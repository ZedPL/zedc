/-!
# Nested Structural Equality of Tagged Unions Inside Tuples/Arrays Without NULL Deref (C56)

Standalone zero-trust Lean 4.36 formalization of ZedC's `C56` fix across:
- `zed/selfhost/stage1_driver/lower_zset_ops.zed` (`common_eq_target`, `merge_seq_eq_target`,
  `coerce_eq_pair`, `desc_child_id`, `desc_tagged_child_id`, `build_eq_desc_table`),
- `zed/selfhost/stage1_driver/lower_surface_sort_eq.zed` (`emit_composite_eq_typed`,
  `emit_arr_eq_typed`), and
- `zed/selfhost/stage1_driver/rt_shim.c` (`s1_val_eq_desc_id`, `s1_tagged_eq_desc`,
  `s1_val_eq_scalar_vs_rc`).

## Structure
- **Section 1 — IEEE-754 Binary64 Bit-Level Equality (`s1_f64_bits_eq`)**:
  Exact 64-bit `f64BitsEq` with `NaN != NaN` and `+0.0 == -0.0`, symmetry, transitivity,
  and reflexivity characterization.
- **Section 2 — Static Type System, Union Tags, and Recursive `commonEqTarget` (`C56`)**:
  Models `Ty` (`int`, `f64`, `str`, `atom`, `atomVal`, `tuple`, `array`, `union`),
  `wordIsRc`, `hasFloatDeep`, `CoerceCompat`, and `commonEqTarget` / `mergeSeqEqTarget`,
  proving reflexivity (`commonEqTarget t t = none`), bilateral coercion compatibility,
  and lifting across nested tuples and arrays.
- **Section 3 — `.rodata` Equality Descriptor Encoding (`build_eq_desc_table`, `EQD_SCALAR = -2`)**:
  Exact descriptor constants (`EQD_NORM = 0`, `EQD_F64 = 1`, `EQD_RC = -1`, `EQD_SCALAR = -2`,
  `EQD_ARR = 1`, `EQD_MAP = 2`, `EQD_BOX = 3`, `EQD_TAG = 4`), descriptor compiler `compileDesc`,
  and proof that every non-RC scalar leaf and union arm receives `EQD_SCALAR = -2` (never a
  dereferenceable pointer tag).
- **Section 4 — Runtime Heap, Tagged-Pair Representation, and NULL-Deref-Free Evaluator**:
  Explicit heap model with NULL address `0` guaranteed unallocated (`Heap.Inv : h.mem 0 = none`),
  fault-tracking `EqOutcome` (`ok`, `nullDerefFault`, `badPtrFault`), well-typed runtime
  representation `WTVal`, value-preserving coercion `coerceWord`, and operational evaluator
  `evalDesc` mirroring `s1_val_eq_desc_id`.
- **Section 5 — Soundness, NULL-Deref Freedom, and End-to-End C56 Pipeline Preservation**:
  Proves `evalDesc` on any well-typed or C56-coerced pair (including scalar `0` / NULL payloads
  inside nested unions, tuples, and arrays) never faults (`≠ nullDerefFault`, `≠ badPtrFault`)
  and returns `EqOutcome.ok (semEq va vb)` matching mathematical deep structural equality.
- **Section 6 — Concrete Negative-Control Counterexample & Refutation Theorems**:
  Four concrete refutations demonstrating why each part of C56 is necessary:
  1. Uncoerced `(int, int | (f64, int))` vs `(int, int)` with plain `0` triggers `nullDerefFault`
     under naive pair dereference.
  2. Missing `EQD_SCALAR = -2` (emitting naive RC deref on scalar `int` union arm) triggers
     `nullDerefFault` on `#int(0)` vs `#int(42)`.
  3. Uncoerced `[int | (f64, int)]` vs `[int]` causes bad pointer deref (`badPtrFault`) on
     scalar `42` compared against a boxed `S1_KIND_PAIR`.
  4. Raw bit-equality without `.rodata` equality descriptors violates IEEE-754 `NaN != NaN` and
     `+0.0 == -0.0` inside nested union tuple arms.
- **Section 7 — Master Soundness Theorem & Zero-Trust Axiom Audit**.

Pure Lean 4 core (`Init` only); zero `sorry`, zero `axiom`, zero `admit`, zero `native_decide`,
zero `unsafe`, zero `implemented_by`. Kernel-verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.UnionNestedStructuralEqSound

-- ============================================================================
-- Section 1: IEEE-754 Binary64 Bit-Level Equality (`s1_f64_bits_eq`)
-- ============================================================================

/-- IEEE-754 binary64 sign bit `2^63 = 0x8000_0000_0000_0000`. -/
def F64_SIGN_BIT : Nat := 9223372036854775808

/-- IEEE-754 binary64 mantissa shift `2^52`. -/
def F64_MANT_SHIFT : Nat := 4503599627370496

/-- IEEE-754 binary64 exponent modulus `2^11 = 2048`. -/
def F64_EXP_MOD : Nat := 2048

/-- IEEE-754 binary64 all-ones exponent `0x7FF = 2047`. -/
def F64_EXP_ALL_ONES : Nat := 2047

/-- Canonical `+0.0` (`0x0000_0000_0000_0000`). -/
def F64_POS_ZERO : Nat := 0

/-- Canonical `-0.0` (`0x8000_0000_0000_0000`). -/
def F64_NEG_ZERO : Nat := 9223372036854775808

/-- Canonical quiet `NaN` (`0x7FF8_0000_0000_0000`). -/
def F64_QNAN : Nat := 9221120237041090560

/-- Canonical `1.0` (`0x3FF0_0000_0000_0000`). -/
def F64_ONE : Nat := 4607182418800017408

/-- Lower 63 magnitude bits of an IEEE-754 binary64 word. -/
def f64AbsBits (w : Nat) : Nat := w % F64_SIGN_BIT

/-- 11-bit biased exponent field of an IEEE-754 binary64 word. -/
def f64Exp (w : Nat) : Nat := (w / F64_MANT_SHIFT) % F64_EXP_MOD

/-- 52-bit mantissa field of an IEEE-754 binary64 word. -/
def f64Mant (w : Nat) : Nat := w % F64_MANT_SHIFT

/-- `true` iff `w` encodes an IEEE-754 NaN (exponent `0x7FF` and non-zero mantissa). -/
def f64IsNaN (w : Nat) : Bool :=
  (f64Exp w == F64_EXP_ALL_ONES) && (f64Mant w != 0)

/-- `true` iff `w` encodes `+0.0` or `-0.0` (lower 63 bits all zero). -/
def f64IsZero (w : Nat) : Bool :=
  f64AbsBits w == 0

/-- Exact IEEE-754 binary64 `==` (`s1_f64_bits_eq`): `NaN != NaN`, `+0.0 == -0.0`. -/
def f64BitsEq (a b : Nat) : Bool :=
  if f64IsNaN a || f64IsNaN b then false
  else if f64IsZero a && f64IsZero b then true
  else a == b

private theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : (a == b) = false := beq_false_of_ne h
    have h2 : (b == a) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

theorem f64BitsEq_qnan_false : f64BitsEq F64_QNAN F64_QNAN = false := by
  decide

theorem f64BitsEq_signed_zero_true : f64BitsEq F64_POS_ZERO F64_NEG_ZERO = true := by
  decide

theorem f64BitsEq_symm (a b : Nat) : f64BitsEq a b = f64BitsEq b a := by
  unfold f64BitsEq
  cases f64IsNaN a <;> cases f64IsNaN b
  · simp
    cases f64IsZero a <;> cases f64IsZero b <;> simp [nat_beq_comm]
  · simp
  · simp
  · simp

theorem f64BitsEq_trans (a b c : Nat)
    (hab : f64BitsEq a b = true) (hbc : f64BitsEq b c = true) :
    f64BitsEq a c = true := by
  unfold f64BitsEq at hab hbc ⊢
  cases hna : f64IsNaN a <;> cases hnb : f64IsNaN b <;> cases hnc : f64IsNaN c
  · simp [hna, hnb] at hab
    simp [hnb, hnc] at hbc
    cases hza : f64IsZero a <;> cases hzb : f64IsZero b <;> cases hzc : f64IsZero c
    · simp [hza, hzb] at hab; simp [hzb, hzc] at hbc
      have h1 : a = c := Eq.trans hab hbc
      simp [h1]
    · simp [hza, hzb] at hab; simp [hzb, hzc] at hbc
      subst hab; subst hbc; simp [hza] at hzc
    · simp [hza, hzb] at hab; subst hab; simp [hza] at hzb
    · simp [hza, hzb] at hab; subst hab; simp [hza] at hzb
    · simp [hza, hzb] at hab; subst hab; simp [hza] at hzb
    · simp [hza, hzb] at hab; subst hab; simp [hza] at hzb
    · simp [hzb, hzc] at hbc; subst hbc; simp [hzb] at hzc
    · simp
  · simp [hnb, hnc] at hbc
  · simp [hna, hnb] at hab
  · simp [hna, hnb] at hab
  · simp [hna, hnb] at hab
  · simp [hna, hnb] at hab
  · simp [hna, hnb] at hab
  · simp [hna, hnb] at hab

theorem f64BitsEq_refl_iff (a : Nat) : f64BitsEq a a = true ↔ f64IsNaN a = false := by
  unfold f64BitsEq
  cases f64IsNaN a
  · cases f64IsZero a <;> simp
  · simp

-- ============================================================================
-- Section 2: Static Type System, Union Tags, and `commonEqTarget` (C56)
-- ============================================================================

/-- ZedC `S1Type` subset relevant to nested tagged-union structural equality (`C56`). -/
inductive Ty where
  | int : Ty
  | f64 : Ty
  | str : Ty
  | atom (id : Nat) : Ty
  | atomVal (id : Nat) (payload : Ty) : Ty
  | tuple (fields : List Ty) : Ty
  | array (elem : Ty) : Ty
  | union (members : List Ty) : Ty
  deriving Repr

-- Structural boolean equality on `Ty` with full `LawfulBEq` proofs.
mutual
def beqTy : Ty → Ty → Bool
  | .int, .int => true
  | .f64, .f64 => true
  | .str, .str => true
  | .atom a, .atom b => a == b
  | .atomVal a pa, .atomVal b pb => (a == b) && beqTy pa pb
  | .tuple ls, .tuple rs => beqTyList ls rs
  | .array la, .array ra => beqTy la ra
  | .union ls, .union rs => beqTyList ls rs
  | _, _ => false

def beqTyList : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqTy x y && beqTyList xs ys
  | _, _ => false
end

instance : BEq Ty where
  beq := beqTy

mutual
theorem beqTy_refl : ∀ t : Ty, beqTy t t = true
  | .int => rfl
  | .f64 => rfl
  | .str => rfl
  | .atom id => by simp [beqTy]
  | .atomVal id p => by simp [beqTy, beqTy_refl p]
  | .tuple fs => beqTyList_refl fs
  | .array e => beqTy_refl e
  | .union ms => beqTyList_refl ms

theorem beqTyList_refl : ∀ ts : List Ty, beqTyList ts ts = true
  | [] => rfl
  | t :: ts => by simp [beqTyList, beqTy_refl t, beqTyList_refl ts]
end

mutual
theorem beqTy_eq : ∀ a b : Ty, beqTy a b = true → a = b
  | .int, .int, _ => rfl
  | .f64, .f64, _ => rfl
  | .str, .str, _ => rfl
  | .atom a, .atom b, h => by
    simp [beqTy] at h; subst h; rfl
  | .atomVal a pa, .atomVal b pb, h => by
    simp [beqTy] at h
    rcases h with ⟨rfl, hp⟩
    rw [beqTy_eq pa pb hp]
  | .tuple ls, .tuple rs, h => by
    rw [beqTyList_eq ls rs h]
  | .array la, .array ra, h => by
    rw [beqTy_eq la ra h]
  | .union ls, .union rs, h => by
    rw [beqTyList_eq ls rs h]
  | .int, .f64, h | .int, .str, h | .int, .atom _, h | .int, .atomVal _ _, h
  | .int, .tuple _, h | .int, .array _, h | .int, .union _, h
  | .f64, .int, h | .f64, .str, h | .f64, .atom _, h | .f64, .atomVal _ _, h
  | .f64, .tuple _, h | .f64, .array _, h | .f64, .union _, h
  | .str, .int, h | .str, .f64, h | .str, .atom _, h | .str, .atomVal _ _, h
  | .str, .tuple _, h | .str, .array _, h | .str, .union _, h
  | .atom _, .int, h | .atom _, .f64, h | .atom _, .str, h | .atom _, .atomVal _ _, h
  | .atom _, .tuple _, h | .atom _, .array _, h | .atom _, .union _, h
  | .atomVal _ _, .int, h | .atomVal _ _, .f64, h | .atomVal _ _, .str, h | .atomVal _ _, .atom _, h
  | .atomVal _ _, .tuple _, h | .atomVal _ _, .array _, h | .atomVal _ _, .union _, h
  | .tuple _, .int, h | .tuple _, .f64, h | .tuple _, .str, h | .tuple _, .atom _, h
  | .tuple _, .atomVal _ _, h | .tuple _, .array _, h | .tuple _, .union _, h
  | .array _, .int, h | .array _, .f64, h | .array _, .str, h | .array _, .atom _, h
  | .array _, .atomVal _ _, h | .array _, .tuple _, h | .array _, .union _, h
  | .union _, .int, h | .union _, .f64, h | .union _, .str, h | .union _, .atom _, h
  | .union _, .atomVal _ _, h | .union _, .tuple _, h | .union _, .array _, h => by
    simp [beqTy] at h

theorem beqTyList_eq : ∀ xs ys : List Ty, beqTyList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp [beqTyList] at h
    rcases h with ⟨hxy, hrest⟩
    rw [beqTy_eq x y hxy, beqTyList_eq xs ys hrest]
  | [], _ :: _, h | _ :: _, [], h => by
    simp [beqTyList] at h
end

instance : LawfulBEq Ty where
  eq_of_beq := fun h => beqTy_eq _ _ h
  rfl := beqTy_refl _

/-- Returns `true` iff `t` is represented as a tagged union (`#union` or `#atomVal`). -/
def Ty.isTagged : Ty → Bool
  | .union _ => true
  | .atomVal _ _ => true
  | _ => false

/-- Returns `true` iff a runtime word of type `t` is a heap-allocated RC pointer.
    Non-RC scalars (`int`, `f64`, `atom`) are raw 64-bit values, NEVER heap pointers. -/
def Ty.wordIsRc : Ty → Bool
  | .int => false
  | .f64 => false
  | .atom _ => false
  | .str => true
  | .atomVal _ _ => true
  | .tuple _ => true
  | .array _ => true
  | .union _ => true

-- Recursive float-bearing check (`s1_type_has_float_deep`).
mutual
/-- Returns `true` iff `t` contains `#f64` at any nesting depth. -/
def Ty.hasFloatDeep : Ty → Bool
  | .f64 => true
  | .atomVal _ p => p.hasFloatDeep
  | .tuple fs => tyListHasFloat fs
  | .array e => e.hasFloatDeep
  | .union ms => tyListHasFloat ms
  | _ => false

def tyListHasFloat : List Ty → Bool
  | [] => false
  | t :: ts => t.hasFloatDeep || tyListHasFloat ts
end

/-- Returns `true` iff `t` requires a recursive `.rodata` equality descriptor (`s1_type_needs_eq_desc`). -/
def Ty.needsEqDesc : Ty → Bool
  | .f64 => false
  | .array e => e.hasFloatDeep && (e != .f64)
  | .tuple fs => tyListHasFloat fs
  | .atomVal _ p => p.hasFloatDeep
  | .union ms => tyListHasFloat ms
  | _ => false

/-- Flattens a union's member list (or singleton list for a non-union type). -/
def unionMembers : Ty → List Ty
  | .union ms => ms
  | t => [t]

/-- Deduplicating union merge (`s1_union_merge`). -/
def mergeMemberLists (ls rs : List Ty) : List Ty :=
  ls ++ rs.filter (fun r => !ls.contains r)

/-- Merges two types into their common union type (`s1_union_merge`). -/
def unionMerge (lt rt : Ty) : Ty :=
  if lt == rt then lt
  else .union (mergeMemberLists (unionMembers lt) (unionMembers rt))

/-- Assigns a deterministic runtime tag ID to a member type inside a union
    (`atom_tag_id` / `s1_non_atom_tag_id`). -/
def memberTagId : Ty → Nat
  | .int => 1
  | .f64 => 2
  | .str => 3
  | .atom id => 1000 + id
  | .atomVal id _ => 2000 + id
  | .tuple _ => 4
  | .array _ => 5
  | .union _ => 6

/-- Returns the payload type carried in slot 1 of `S1_KIND_PAIR` for a union arm. -/
def armPayloadTy : Ty → Ty
  | .atomVal _ p => p
  | .atom id => .atom id
  | m => m

/-- Coercion compatibility judgment (`s1_types_coerce_compat`):
    `CoerceCompat src dst` holds when a value of type `src` can be losslessly coerced
    to `dst` (identity, plain-member-to-union injection, sub-union widening, or structural
    lifting through `tuple` and `array`). -/
inductive CoerceCompat : Ty → Ty → Prop where
  | refl (t : Ty) : CoerceCompat t t
  | toUnion (m : Ty) (ms : List Ty) (hmem : m ∈ ms) : CoerceCompat m (.union ms)
  | unionSub (ls ms : List Ty) (hsub : ∀ x, x ∈ ls → x ∈ ms) :
      CoerceCompat (.union ls) (.union ms)
  | tuple (ls rs : List Ty) (hlen : ls.length = rs.length)
      (hfields : ∀ i (hl : i < ls.length) (hr : i < rs.length),
        CoerceCompat ls[i] rs[i]) :
      CoerceCompat (.tuple ls) (.tuple rs)
  | array (l r : Ty) (h : CoerceCompat l r) :
      CoerceCompat (.array l) (.array r)

-- Decidable check for `CoerceCompat` used by `commonEqTarget`.
mutual
def coerceCompatB : Ty → Ty → Bool
  | s, d =>
    if s == d then true
    else match s, d with
      | .union ls, .union ms => ls.all (fun x => ms.contains x)
      | m, .union ms => ms.contains m
      | .tuple ls, .tuple rs => coerceCompatListB ls rs
      | .array l, .array r => coerceCompatB l r
      | _, _ => false

def coerceCompatListB : List Ty → List Ty → Bool
  | [], [] => true
  | l :: ls, r :: rs => coerceCompatB l r && coerceCompatListB ls rs
  | _, _ => false
end

mutual
theorem coerceCompatB_sound : ∀ (s d : Ty), coerceCompatB s d = true → CoerceCompat s d
  | s, d, h => by
    unfold coerceCompatB at h
    by_cases heq : s == d
    · have hEq : s = d := eq_of_beq heq
      rw [hEq]; exact .refl d
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      match s, d with
      | .union ls, .union ms =>
        simp at h
        exact .unionSub ls ms (fun x hx => h x hx)
      | .int, .union ms =>
        simp at h; exact .toUnion .int ms h
      | .f64, .union ms =>
        simp at h; exact .toUnion .f64 ms h
      | .str, .union ms =>
        simp at h; exact .toUnion .str ms h
      | .atom id, .union ms =>
        simp at h; exact .toUnion (.atom id) ms h
      | .atomVal id p, .union ms =>
        simp at h; exact .toUnion (.atomVal id p) ms h
      | .tuple ls, .union ms =>
        simp at h; exact .toUnion (.tuple ls) ms h
      | .array e, .union ms =>
        simp at h; exact .toUnion (.array e) ms h
      | .tuple ls, .tuple rs =>
        have ⟨hlen, hfn⟩ := coerceCompatListB_sound ls rs h
        exact .tuple ls rs hlen hfn
      | .array l, .array r =>
        exact .array l r (coerceCompatB_sound l r h)
      | .int, .int | .int, .f64 | .int, .str | .int, .atom _ | .int, .atomVal _ _
      | .int, .tuple _ | .int, .array _
      | .f64, .int | .f64, .f64 | .f64, .str | .f64, .atom _ | .f64, .atomVal _ _
      | .f64, .tuple _ | .f64, .array _
      | .str, .int | .str, .f64 | .str, .str | .str, .atom _ | .str, .atomVal _ _
      | .str, .tuple _ | .str, .array _
      | .atom _, .int | .atom _, .f64 | .atom _, .str | .atom _, .atom _ | .atom _, .atomVal _ _
      | .atom _, .tuple _ | .atom _, .array _
      | .atomVal _ _, .int | .atomVal _ _, .f64 | .atomVal _ _, .str | .atomVal _ _, .atom _
      | .atomVal _ _, .atomVal _ _ | .atomVal _ _, .tuple _ | .atomVal _ _, .array _
      | .tuple _, .int | .tuple _, .f64 | .tuple _, .str | .tuple _, .atom _
      | .tuple _, .atomVal _ _ | .tuple _, .array _
      | .array _, .int | .array _, .f64 | .array _, .str | .array _, .atom _
      | .array _, .atomVal _ _ | .array _, .tuple _
      | .union _, .int | .union _, .f64 | .union _, .str | .union _, .atom _
      | .union _, .atomVal _ _ | .union _, .tuple _ | .union _, .array _ =>
        simp at h

theorem coerceCompatListB_sound : ∀ (xs ys : List Ty), coerceCompatListB xs ys = true →
    xs.length = ys.length ∧
    ∀ i (hl : i < xs.length) (hr : i < ys.length), CoerceCompat xs[i] ys[i]
  | [], [], _ => ⟨rfl, fun _ hl _ => by simp at hl⟩
  | x :: xs, y :: ys, h => by
    unfold coerceCompatListB at h
    simp at h
    rcases h with ⟨hxy, hrest⟩
    have ⟨hlen, hfn⟩ := coerceCompatListB_sound xs ys hrest
    refine ⟨by simp [hlen], ?_⟩
    intro i hl hr
    cases i with
    | zero => exact coerceCompatB_sound x y hxy
    | succ j => exact hfn j (by simpa using hl) (by simpa using hr)
  | [], _ :: _, h | _ :: _, [], h => by
    unfold coerceCompatListB at h; simp at h
end

/-- Bilateral coercion guard (`compat_both` in `lower_zset_ops.zed:433`). -/
def compatBoth (a b t : Ty) : Option Ty :=
  if coerceCompatB a t && coerceCompatB b t then some t else none

-- Recursive common union-coerced equality target (`common_eq_target` and
-- `merge_seq_eq_target` in `lower_zset_ops.zed:421-460`).
mutual
def commonEqTarget (lt rt : Ty) : Option Ty :=
  if lt == rt then none
  else if lt.isTagged || rt.isTagged then
    compatBoth lt rt (unionMerge lt rt)
  else
    match lt, rt with
    | .tuple ls, .tuple rs =>
      match mergeSeqEqTarget ls rs with
      | none => none
      | some ms => compatBoth (.tuple ls) (.tuple rs) (.tuple ms)
    | .array la, .array ra =>
      match commonEqTarget la ra with
      | none => none
      | some ca => compatBoth (.array la) (.array ra) (.array ca)
    | _, _ => none

def mergeSeqEqTarget : List Ty → List Ty → Option (List Ty)
  | [], [] => none
  | l :: ls, r :: rs =>
    if ls.length != rs.length then none
    else
      match commonEqTarget l r, mergeSeqEqTarget ls rs with
      | none, none => none
      | some ct, none => some (ct :: ls)
      | none, some rest => some (l :: rest)
      | some ct, some rest => some (ct :: rest)
  | _, _ => none
end

/-- `commonEqTarget` returns `none` on identical types (no spurious coercion). -/
theorem commonEqTarget_refl (t : Ty) : commonEqTarget t t = none := by
  unfold commonEqTarget
  simp

/-- Every `some ct` returned by `commonEqTarget lt rt` is bilaterally coercion-compatible
    with both `lt` and `rt`. -/
theorem commonEqTarget_compat (lt rt ct : Ty)
    (h : commonEqTarget lt rt = some ct) :
    CoerceCompat lt ct ∧ CoerceCompat rt ct := by
  unfold commonEqTarget at h
  by_cases heq : lt == rt
  · simp [heq] at h
  · simp [heq] at h
    by_cases htag : lt.isTagged = true ∨ rt.isTagged = true
    · rcases htag with htl | htr
      · simp [htl, compatBoth] at h
        rcases h with ⟨⟨hl, hr⟩, rfl⟩
        exact ⟨coerceCompatB_sound _ _ hl, coerceCompatB_sound _ _ hr⟩
      · simp [htr, compatBoth] at h
        rcases h with ⟨⟨hl, hr⟩, rfl⟩
        exact ⟨coerceCompatB_sound _ _ hl, coerceCompatB_sound _ _ hr⟩
    · have hnl : lt.isTagged = false := by
        cases h1 : lt.isTagged
        · rfl
        · exact False.elim (htag (Or.inl h1))
      have hnr : rt.isTagged = false := by
        cases h2 : rt.isTagged
        · rfl
        · exact False.elim (htag (Or.inr h2))
      simp [hnl, hnr] at h
      cases lt <;> cases rt <;> simp at h
      · rename_i ls rs
        cases hm : mergeSeqEqTarget ls rs with
        | none => simp [hm] at h
        | some ms =>
          simp [hm, compatBoth] at h
          rcases h with ⟨⟨hl, hr⟩, rfl⟩
          exact ⟨coerceCompatB_sound _ _ hl, coerceCompatB_sound _ _ hr⟩
      · rename_i la ra
        cases hc : commonEqTarget la ra with
        | none => simp [hc] at h
        | some ca =>
          simp [hc, compatBoth] at h
          rcases h with ⟨⟨hl, hr⟩, rfl⟩
          exact ⟨coerceCompatB_sound _ _ hl, coerceCompatB_sound _ _ hr⟩

/-- Concrete C56 RTG witness (`test_c56_desc_and_coercion`):
    `u_ty = int | (f64, int)`, `t_u = (int, u_ty)`, `t_p = (int, int)`. -/
def C56_U_TY : Ty := .union [.int, .tuple [.f64, .int]]
def C56_T_U : Ty := .tuple [.int, C56_U_TY]
def C56_T_P : Ty := .tuple [.int, .int]

theorem c56_commonEqTarget_tuple_witness :
    commonEqTarget C56_T_U C56_T_P = some C56_T_U := by
  rfl

theorem c56_commonEqTarget_array_witness :
    commonEqTarget (.array C56_U_TY) (.array .int) = some (.array C56_U_TY) := by
  rfl

theorem c56_commonEqTarget_same_none :
    commonEqTarget C56_T_P C56_T_P = none := by
  exact commonEqTarget_refl C56_T_P

-- ============================================================================
-- Section 3: `.rodata` Equality Descriptor Encoding (`EQD_SCALAR = -2`)
-- ============================================================================

/-- Exact `.rodata` equality descriptor leaf/node tags from `lower_zset_ops.zed:41`. -/
def EQD_NORM : Int := 0
def EQD_F64 : Int := 1
def EQD_RC : Int := -1
def EQD_SCALAR : Int := -2

def EQD_KIND_ARR : Int := 1
def EQD_KIND_MAP : Int := 2
def EQD_KIND_BOX : Int := 3
def EQD_KIND_TAG : Int := 4

/-- Structured equality descriptor tree compiled from a `Ty`.
    Preserves the exact leaf/node classification of `build_eq_desc_table`:
    - `scalar` corresponds to `EQD_SCALAR = -2` (NEVER dereferenced as a pointer),
    - `f64` corresponds to `EQD_F64 = 1`,
    - `rc` corresponds to `EQD_RC = -1`,
    - `arr` (`EQD_KIND_ARR = 1`), `box` (`EQD_KIND_BOX = 3`), `tag` (`EQD_KIND_TAG = 4`). -/
inductive EqDesc where
  | scalar : EqDesc
  | f64 : EqDesc
  | rc : EqDesc
  | arr (elem : EqDesc) : EqDesc
  | box (fields : List EqDesc) : EqDesc
  | tag (arms : List (Nat × EqDesc)) : EqDesc
  deriving Repr

/-- Numeric leaf/kind tag exported into `.rodata` for an `EqDesc`. -/
def EqDesc.rodataTag : EqDesc → Int
  | .scalar => EQD_SCALAR
  | .f64 => EQD_F64
  | .rc => EQD_RC
  | .arr _ => EQD_KIND_ARR
  | .box _ => EQD_KIND_BOX
  | .tag _ => EQD_KIND_TAG

-- Compiles a `Ty` into its recursive `EqDesc` (`build_eq_desc_table` + `desc_child_id`
-- + `desc_tagged_child_id` in `lower_zset_ops.zed:266-345`).
mutual
def compileDesc : Ty → EqDesc
  | .int => .scalar
  | .f64 => .f64
  | .str => .rc
  | .atom _ => .scalar
  | .atomVal id p => .tag [(memberTagId (.atomVal id p), compileDesc p)]
  | .tuple fs => .box (compileDescList fs)
  | .array e => .arr (compileDesc e)
  | .union ms => .tag (compileDescArms ms)

def compileDescList : List Ty → List EqDesc
  | [] => []
  | t :: ts => compileDesc t :: compileDescList ts

def compileDescArms : List Ty → List (Nat × EqDesc)
  | [] => []
  | .atomVal id p :: ms => (memberTagId (.atomVal id p), compileDesc p) :: compileDescArms ms
  | .atom id :: ms => (memberTagId (.atom id), .scalar) :: compileDescArms ms
  | m :: ms => (memberTagId m, compileDesc m) :: compileDescArms ms
end

/-- Every `compileDescArms` entry equals `(memberTagId m, compileDesc (armPayloadTy m))`. -/
theorem compileDescArms_cons (m : Ty) (ms : List Ty) :
    compileDescArms (m :: ms) = (memberTagId m, compileDesc (armPayloadTy m)) :: compileDescArms ms := by
  cases m <;> rfl

/-- `C56` invariant 1: every non-RC scalar type (`int`, `atom`) compiles strictly to
    `EqDesc.scalar` (`EQD_SCALAR = -2`), NEVER `EqDesc.rc` (`-1`) or `EqDesc.box` (`3`). -/
theorem compileDesc_int_is_scalar :
    compileDesc .int = .scalar ∧ (compileDesc .int).rodataTag = EQD_SCALAR := by
  exact ⟨rfl, rfl⟩

theorem compileDesc_atom_is_scalar (id : Nat) :
    compileDesc (.atom id) = .scalar ∧ (compileDesc (.atom id)).rodataTag = EQD_SCALAR := by
  exact ⟨rfl, rfl⟩

theorem compileDesc_f64_is_f64 :
    compileDesc .f64 = .f64 ∧ (compileDesc .f64).rodataTag = EQD_F64 := by
  exact ⟨rfl, rfl⟩

theorem compileDesc_nonRc_nonFloat_is_scalar (t : Ty)
    (hnrc : t.wordIsRc = false) (hnf : t != .f64) :
    compileDesc t = .scalar ∧ (compileDesc t).rodataTag = EQD_SCALAR := by
  cases t with
  | int => exact ⟨rfl, rfl⟩
  | atom _ => exact ⟨rfl, rfl⟩
  | f64 =>
    have hcontra : (Ty.f64 != Ty.f64) = false := rfl
    rw [hcontra] at hnf
    cases hnf
  | str => simp [Ty.wordIsRc] at hnrc
  | atomVal _ _ => simp [Ty.wordIsRc] at hnrc
  | tuple _ => simp [Ty.wordIsRc] at hnrc
  | array _ => simp [Ty.wordIsRc] at hnrc
  | union _ => simp [Ty.wordIsRc] at hnrc

-- Counts explicit `EQD_SCALAR = -2` leaves inside a compiled `EqDesc`.
mutual
def EqDesc.countScalars : EqDesc → Nat
  | .scalar => 1
  | .f64 => 0
  | .rc => 0
  | .arr e => e.countScalars
  | .box fs => countScalarsList fs
  | .tag arms => countScalarsArms arms

def countScalarsList : List EqDesc → Nat
  | [] => 0
  | d :: ds => d.countScalars + countScalarsList ds

def countScalarsArms : List (Nat × EqDesc) → Nat
  | [] => 0
  | (_, d) :: arms => d.countScalars + countScalarsArms arms
end

/-- Matches `test_c56_desc_and_coercion` (`scalar_cnt >= 3` for `(int, int | (f64, int))`):
    1. Outer tuple slot 0 (`int`),
    2. Union arm 0 (`int`),
    3. Inner tuple slot 1 (`int`). -/
theorem c56_desc_has_three_scalar_tags :
    (compileDesc C56_T_U).countScalars = 3 := by
  rfl

-- Nesting depth of an `EqDesc`, used as exact fuel bound for structurally recursive `evalDesc`.
mutual
def EqDesc.depth : EqDesc → Nat
  | .scalar => 1
  | .f64 => 1
  | .rc => 1
  | .arr e => 1 + e.depth
  | .box fs => 1 + depthList fs
  | .tag arms => 1 + depthArms arms

def depthList : List EqDesc → Nat
  | [] => 0
  | d :: ds => Nat.max d.depth (depthList ds)

def depthArms : List (Nat × EqDesc) → Nat
  | [] => 0
  | (_, d) :: arms => Nat.max d.depth (depthArms arms)
end

theorem depthList_ge_mem : ∀ (ds : List EqDesc) (d : EqDesc), d ∈ ds → d.depth ≤ depthList ds
  | [], _, h => by simp at h
  | hd :: tl, d, h => by
    simp only [depthList]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (depthList_ge_mem tl d htl) (Nat.le_max_right _ _)

theorem depthArms_ge_mem : ∀ (arms : List (Nat × EqDesc)) (tid : Nat) (d : EqDesc),
    (tid, d) ∈ arms → d.depth ≤ depthArms arms
  | [], _, _, h => by simp at h
  | (_, hd) :: tl, tid, d, h => by
    simp only [depthArms]
    rcases List.mem_cons.mp h with heq | htl
    · cases heq; exact Nat.le_max_left _ _
    · exact Nat.le_trans (depthArms_ge_mem tl tid d htl) (Nat.le_max_right _ _)

-- ============================================================================
-- Section 4: Runtime Heap, Tagged-Pair Representation & Operational Semantics
-- ============================================================================

/-- 64-bit runtime word (0 represents NULL pointer OR scalar integer `0` / `+0.0`). -/
abbrev Word := Nat

/-- Heap object kinds in ZedC's `rt_shim.c`. -/
inductive HeapObj where
  | str (bytes : List Nat) : HeapObj
  | arr (elemRc : Bool) (elems : List Word) : HeapObj
  | box (rcMask : List Bool) (fields : List Word) : HeapObj
  | pair (tag : Nat) (w1Rc : Bool) (payload : Word) : HeapObj
  deriving Repr, BEq

/-- Runtime heap mapping addresses to allocated objects.
    Address `0` is NULL and must NEVER be allocated (`Heap.Inv`). -/
structure Heap where
  nextAddr : Nat
  mem : Nat → Option HeapObj

/-- Fundamental memory-safety invariant: NULL (`0`) is never mapped, and all allocated
    addresses are strictly positive (`1 ≤ addr < nextAddr`). -/
structure Heap.Inv (h : Heap) : Prop where
  next_pos : 1 ≤ h.nextAddr
  null_unmapped : h.mem 0 = none
  bounded : ∀ a, h.mem a ≠ none → a < h.nextAddr

/-- Empty heap starting fresh allocations at address `1`. -/
def Heap.empty : Heap := { nextAddr := 1, mem := fun _ => none }

theorem Heap.empty_inv : Heap.empty.Inv where
  next_pos := Nat.le_refl 1
  null_unmapped := rfl
  bounded := fun _ h => False.elim (h rfl)

/-- Allocates a new heap object at `h.nextAddr`, returning `(h', addr)`. -/
def Heap.alloc (h : Heap) (obj : HeapObj) : Heap × Word :=
  let addr := h.nextAddr
  let h' : Heap := {
    nextAddr := addr + 1
    mem := fun a => if a == addr then some obj else h.mem a
  }
  (h', addr)

theorem Heap.alloc_inv (h : Heap) (hinv : h.Inv) (obj : HeapObj) :
    (h.alloc obj).1.Inv := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Heap.alloc]
  · simp only [Heap.alloc]
    have hne : (0 == h.nextAddr) = false := beq_false_of_ne (by have := hinv.next_pos; omega)
    rw [hne]
    exact hinv.null_unmapped
  · intro a ha
    simp only [Heap.alloc] at ha ⊢
    by_cases hEq : a == h.nextAddr
    · have h1 : a = h.nextAddr := eq_of_beq hEq
      omega
    · simp only [hEq] at ha
      have hlt := hinv.bounded a ha
      omega

theorem Heap.alloc_nonzero (h : Heap) (hinv : h.Inv) (obj : HeapObj) :
    (h.alloc obj).2 ≠ 0 :=
  Nat.ne_of_gt hinv.next_pos

theorem Heap.alloc_lookup_self (h : Heap) (obj : HeapObj) :
    (h.alloc obj).1.mem (h.alloc obj).2 = some obj := by
  simp [Heap.alloc]

/-- Heap monotonicity: `h2` extends `h1` without mutating any existing allocation. -/
def Heap.Extends (h1 h2 : Heap) : Prop :=
  ∀ a obj, h1.mem a = some obj → h2.mem a = some obj

theorem Heap.extends_refl (h : Heap) : h.Extends h :=
  fun _ _ hx => hx

theorem Heap.extends_trans {h1 h2 h3 : Heap}
    (h12 : h1.Extends h2) (h23 : h2.Extends h3) : h1.Extends h3 :=
  fun a obj ha => h23 a obj (h12 a obj ha)

theorem Heap.alloc_extends (h : Heap) (hinv : h.Inv) (obj : HeapObj) :
    h.Extends (h.alloc obj).1 := by
  intro a o ha
  simp only [Heap.alloc]
  have hlt : a < h.nextAddr := hinv.bounded a (by simp [ha])
  have hne : (a == h.nextAddr) = false := beq_false_of_ne (by omega)
  rw [hne]
  exact ha

/-- Explicit fault-tracking outcome for runtime equality evaluation.
    Dereferencing `0` yields `nullDerefFault`; dereferencing an unmapped non-zero
    integer (e.g., scalar `42` treated as a pointer) yields `badPtrFault`. -/
inductive EqOutcome where
  | ok (res : Bool) : EqOutcome
  | nullDerefFault : EqOutcome
  | badPtrFault : EqOutcome
  deriving Repr, BEq, DecidableEq

/-- Checked heap dereference (`(const S1RcHdr *)addr`). -/
def heapDeref (h : Heap) (addr : Word) : Except EqOutcome HeapObj :=
  if addr == 0 then .error .nullDerefFault
  else match h.mem addr with
    | some obj => .ok obj
    | none => .error .badPtrFault

/-- Mathematical semantic value tree (independent of heap addresses). -/
inductive SemVal where
  | svInt (n : Nat) : SemVal
  | svF64 (bits : Nat) : SemVal
  | svStr (bytes : List Nat) : SemVal
  | svAtom (id : Nat) : SemVal
  | svTuple (fields : List SemVal) : SemVal
  | svArr (elems : List SemVal) : SemVal
  | svTagged (tag : Nat) (payload : SemVal) : SemVal
  deriving Repr

-- Mathematical structural equality on `SemVal` with IEEE-754 `f64BitsEq` on floats.
mutual
def semEq : SemVal → SemVal → Bool
  | .svInt a, .svInt b => a == b
  | .svF64 a, .svF64 b => f64BitsEq a b
  | .svStr a, .svStr b => a == b
  | .svAtom a, .svAtom b => a == b
  | .svTuple as, .svTuple bs => semEqList as bs
  | .svArr as, .svArr bs => semEqList as bs
  | .svTagged ta pa, .svTagged tb pb => (ta == tb) && semEq pa pb
  | _, _ => false

def semEqList : List SemVal → List SemVal → Bool
  | [], [] => true
  | a :: as, b :: bs => semEq a b && semEqList as bs
  | _, _ => false
end

private theorem list_nat_beq_comm : ∀ xs ys : List Nat, (xs == ys) = (ys == xs)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show ((x == y) && (xs == ys)) = ((y == x) && (ys == xs))
    rw [nat_beq_comm x y, list_nat_beq_comm xs ys]

mutual
theorem semEq_symm : ∀ a b : SemVal, semEq a b = semEq b a
  | .svInt a, .svInt b => nat_beq_comm a b
  | .svF64 a, .svF64 b => f64BitsEq_symm a b
  | .svStr a, .svStr b => list_nat_beq_comm a b
  | .svAtom a, .svAtom b => nat_beq_comm a b
  | .svTuple as, .svTuple bs => semEqList_symm as bs
  | .svArr as, .svArr bs => semEqList_symm as bs
  | .svTagged ta pa, .svTagged tb pb => by
    simp only [semEq]
    rw [nat_beq_comm ta tb, semEq_symm pa pb]
  | .svInt _, .svF64 _ | .svInt _, .svStr _ | .svInt _, .svAtom _
  | .svInt _, .svTuple _ | .svInt _, .svArr _ | .svInt _, .svTagged _ _
  | .svF64 _, .svInt _ | .svF64 _, .svStr _ | .svF64 _, .svAtom _
  | .svF64 _, .svTuple _ | .svF64 _, .svArr _ | .svF64 _, .svTagged _ _
  | .svStr _, .svInt _ | .svStr _, .svF64 _ | .svStr _, .svAtom _
  | .svStr _, .svTuple _ | .svStr _, .svArr _ | .svStr _, .svTagged _ _
  | .svAtom _, .svInt _ | .svAtom _, .svF64 _ | .svAtom _, .svStr _
  | .svAtom _, .svTuple _ | .svAtom _, .svArr _ | .svAtom _, .svTagged _ _
  | .svTuple _, .svInt _ | .svTuple _, .svF64 _ | .svTuple _, .svStr _
  | .svTuple _, .svAtom _ | .svTuple _, .svArr _ | .svTuple _, .svTagged _ _
  | .svArr _, .svInt _ | .svArr _, .svF64 _ | .svArr _, .svStr _
  | .svArr _, .svAtom _ | .svArr _, .svTuple _ | .svArr _, .svTagged _ _
  | .svTagged _ _, .svInt _ | .svTagged _ _, .svF64 _ | .svTagged _ _, .svStr _
  | .svTagged _ _, .svAtom _ | .svTagged _ _, .svTuple _ | .svTagged _ _, .svArr _ => rfl

theorem semEqList_symm : ∀ xs ys : List SemVal, semEqList xs ys = semEqList ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [semEqList]
    rw [semEq_symm x y, semEqList_symm xs ys]
end

/-- Runtime well-typedness relation `WTVal h ty w sv`:
    word `w` in heap `h` faithfully represents semantic value `sv` at static type `ty`. -/
inductive WTVal (h : Heap) : Ty → Word → SemVal → Prop where
  | wtInt (n : Nat) : WTVal h .int n (.svInt n)
  | wtF64 (bits : Nat) : WTVal h .f64 bits (.svF64 bits)
  | wtAtom (id : Nat) : WTVal h (.atom id) id (.svAtom id)
  | wtStr (addr : Word) (bs : List Nat)
      (hnz : addr ≠ 0) (hmem : h.mem addr = some (.str bs)) :
      WTVal h .str addr (.svStr bs)
  | wtAtomVal (id : Nat) (pt : Ty) (addr : Word) (pw : Word) (psv : SemVal)
      (hnz : addr ≠ 0)
      (hmem : h.mem addr = some (.pair (memberTagId (.atomVal id pt)) pt.wordIsRc pw))
      (hp : WTVal h pt pw psv) :
      WTVal h (.atomVal id pt) addr (.svTagged (memberTagId (.atomVal id pt)) psv)
  | wtTuple (fs : List Ty) (addr : Word) (ws : List Word) (svs : List SemVal)
      (hnz : addr ≠ 0)
      (hmem : h.mem addr = some (.box (fs.map Ty.wordIsRc) ws))
      (hlenW : ws.length = fs.length)
      (hlenS : svs.length = fs.length)
      (hfields : ∀ i (hf : i < fs.length) (hw : i < ws.length) (hs : i < svs.length),
        WTVal h fs[i] ws[i] svs[i]) :
      WTVal h (.tuple fs) addr (.svTuple svs)
  | wtArrEmpty (et : Ty) :
      WTVal h (.array et) 0 (.svArr [])
  | wtArr (et : Ty) (addr : Word) (ws : List Word) (svs : List SemVal)
      (hnz : addr ≠ 0)
      (hmem : h.mem addr = some (.arr et.wordIsRc ws))
      (hlen : ws.length = svs.length)
      (helems : ∀ i (hw : i < ws.length) (hs : i < svs.length),
        WTVal h et ws[i] svs[i]) :
      WTVal h (.array et) addr (.svArr svs)
  | wtUnion (ms : List Ty) (m : Ty) (addr : Word) (pw : Word) (psv : SemVal)
      (hmemM : m ∈ ms)
      (hnz : addr ≠ 0)
      (hmem : h.mem addr = some (.pair (memberTagId m) (armPayloadTy m).wordIsRc pw))
      (hp : WTVal h (armPayloadTy m) pw psv) :
      WTVal h (.union ms) addr (.svTagged (memberTagId m) psv)

/-- Heap monotonicity preserves `WTVal`. -/
theorem WTVal.mono {h1 h2 : Heap} (hext : h1.Extends h2)
    {ty : Ty} {w : Word} {sv : SemVal} (hwt : WTVal h1 ty w sv) :
    WTVal h2 ty w sv := by
  induction hwt with
  | wtInt n => exact .wtInt n
  | wtF64 b => exact .wtF64 b
  | wtAtom id => exact .wtAtom id
  | wtStr addr bs hnz hmem => exact .wtStr addr bs hnz (hext addr _ hmem)
  | wtAtomVal id pt addr pw psv hnz hmem _ ih =>
    exact .wtAtomVal id pt addr pw psv hnz (hext addr _ hmem) ih
  | wtTuple fs addr ws svs hnz hmem hlenW hlenS _ ih =>
    exact .wtTuple fs addr ws svs hnz (hext addr _ hmem) hlenW hlenS
      (fun i hf hw hs => ih i hf hw hs)
  | wtArrEmpty et => exact .wtArrEmpty et
  | wtArr et addr ws svs hnz hmem hlen _ ih =>
    exact .wtArr et addr ws svs hnz (hext addr _ hmem) hlen
      (fun i hw hs => ih i hw hs)
  | wtUnion ms m addr pw psv hmemM hnz hmem _ ih =>
    exact .wtUnion ms m addr pw psv hmemM hnz (hext addr _ hmem) ih

/-- Tag-uniqueness predicate on union member lists (guaranteed in ZedC because
    `atom_tag_id` / `s1_non_atom_tag_id` assign distinct tags per distinct member kind). -/
def DistinctUnionTags (ms : List Ty) : Prop :=
  ∀ m1 m2, m1 ∈ ms → m2 ∈ ms → memberTagId m1 = memberTagId m2 → m1 = m2

/-- Every type's nested unions have distinct tags. -/
inductive WellFormedTy : Ty → Prop where
  | int : WellFormedTy .int
  | f64 : WellFormedTy .f64
  | str : WellFormedTy .str
  | atom (id : Nat) : WellFormedTy (.atom id)
  | atomVal (id : Nat) (p : Ty) (hp : WellFormedTy p) : WellFormedTy (.atomVal id p)
  | tuple (fs : List Ty) (hfs : ∀ t, t ∈ fs → WellFormedTy t) : WellFormedTy (.tuple fs)
  | array (e : Ty) (he : WellFormedTy e) : WellFormedTy (.array e)
  | union (ms : List Ty) (hdist : DistinctUnionTags ms)
      (hms : ∀ m, m ∈ ms → WellFormedTy (armPayloadTy m)) : WellFormedTy (.union ms)

/-- Looks up an arm descriptor by tag ID in a `tag` node's arm list. -/
def lookupArmDesc : List (Nat × EqDesc) → Nat → Option EqDesc
  | [], _ => none
  | (tid, d) :: rest, t => if tid == t then some d else lookupArmDesc rest t

theorem lookupArmDesc_compileDescArms (ms : List Ty) (m : Ty)
    (hdist : DistinctUnionTags ms) (hmem : m ∈ ms) :
    lookupArmDesc (compileDescArms ms) (memberTagId m) = some (compileDesc (armPayloadTy m)) := by
  induction ms with
  | nil => simp at hmem
  | cons hd tl ih =>
    rw [compileDescArms_cons]
    simp only [lookupArmDesc]
    by_cases htid : memberTagId hd == memberTagId m
    · have heqTag : memberTagId hd = memberTagId m := eq_of_beq htid
      have hhd_eq : hd = m := hdist hd m (by simp) hmem heqTag
      subst hhd_eq
      simp
    · simp only [htid, Bool.false_eq_true, ite_false]
      have hm_tl : m ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | htl
        · simp at htid
        · exact htl
      have hdist_tl : DistinctUnionTags tl :=
        fun m1 m2 h1 h2 => hdist m1 m2 (List.mem_cons_of_mem hd h1) (List.mem_cons_of_mem hd h2)
      exact ih hdist_tl hm_tl

/-- Elementwise array equality helper using an element comparator `cmp`. -/
def evalArrElems (cmp : Word → Word → EqOutcome) : List Word → List Word → EqOutcome
  | [], [] => .ok true
  | x :: xs, y :: ys =>
    match cmp x y with
    | .ok true => evalArrElems cmp xs ys
    | .ok false => .ok false
    | .nullDerefFault => .nullDerefFault
    | .badPtrFault => .badPtrFault
  | _, _ => .ok false

/-- Fieldwise box equality helper using a descriptor evaluator `ev`. -/
def evalBoxFields (ev : EqDesc → Word → Word → EqOutcome) :
    List EqDesc → List Word → List Word → EqOutcome
  | [], [], [] => .ok true
  | d :: ds, x :: xs, y :: ys =>
    match ev d x y with
    | .ok true => evalBoxFields ev ds xs ys
    | .ok false => .ok false
    | .nullDerefFault => .nullDerefFault
    | .badPtrFault => .badPtrFault
  | _, _, _ => .ok false

/-- Structurally recursive fuel-bounded descriptor evaluator (`s1_val_eq_desc_id` in
    `rt_shim.c:13124-13340`). Explicitly checks for NULL (`0`) and unmapped pointers via
    `heapDeref`, returning `EqOutcome.nullDerefFault` or `EqOutcome.badPtrFault` on any
    invalid dereference. -/
def evalDescFuel : Nat → Heap → EqDesc → Word → Word → EqOutcome
  | 0, _, _, _, _ => .ok false
  | fuel + 1, h, d, a, b =>
    match d with
    | .scalar =>
      -- EQD_SCALAR (-2): direct scalar comparison, ZERO heap dereference!
      .ok (a == b)
    | .f64 =>
      -- EQD_F64 (1): IEEE-754 binary64 equality, ZERO heap dereference!
      .ok (f64BitsEq a b)
    | .rc =>
      -- EQD_RC (-1): heap-allocated string/RC equality (NULL-checked)
      match heapDeref h a, heapDeref h b with
      | .error e, _ => e
      | _, .error e => e
      | .ok (.str sa), .ok (.str sb) => .ok (sa == sb)
      | .ok _, .ok _ => .ok false
    | .arr elemDesc =>
      -- EQD_KIND_ARR (1): NULL word `0` maps to `g_empty_arr_ptr` (length 0, NO NULL deref!)
      let la : Except EqOutcome (List Word) :=
        if a == 0 then .ok []
        else match heapDeref h a with
          | .ok (.arr _ xs) => .ok xs
          | .ok _ => .error .badPtrFault
          | .error e => .error e
      let lb : Except EqOutcome (List Word) :=
        if b == 0 then .ok []
        else match heapDeref h b with
          | .ok (.arr _ ys) => .ok ys
          | .ok _ => .error .badPtrFault
          | .error e => .error e
      match la, lb with
      | .error e, _ => e
      | _, .error e => e
      | .ok xs, .ok ys => evalArrElems (evalDescFuel fuel h elemDesc) xs ys
    | .box fieldDescs =>
      -- EQD_KIND_BOX (3): tuple/record/struct box equality
      match heapDeref h a, heapDeref h b with
      | .error e, _ => e
      | _, .error e => e
      | .ok (.box _ xs), .ok (.box _ ys) =>
        evalBoxFields (evalDescFuel fuel h) fieldDescs xs ys
      | .ok _, .ok _ => .badPtrFault
    | .tag arms =>
      -- EQD_KIND_TAG (4): tagged union (`S1_KIND_PAIR`) equality
      match heapDeref h a, heapDeref h b with
      | .error e, _ => e
      | _, .error e => e
      | .ok (.pair ta _ va), .ok (.pair tb _ vb) =>
        if ta != tb then .ok false
        else match lookupArmDesc arms ta with
          | some armDesc => evalDescFuel fuel h armDesc va vb
          | none => .ok (va == vb)
      | .ok _, .ok _ => .badPtrFault

/-- Top-level descriptor evaluator initialized with exact tree depth `d.depth`. -/
def evalDesc (h : Heap) (d : EqDesc) (a b : Word) : EqOutcome :=
  evalDescFuel d.depth h d a b

-- ============================================================================
-- Section 5: Coercion Soundness, NULL-Deref Freedom & Semantic Equivalence
-- ============================================================================

-- Runtime coercion (`coerce_and_box_word` in `lower_box.zed` / `lower_zset_ops.zed:478`):
-- wraps plain member values into `S1_KIND_PAIR` heap boxes when coerced to a union,
-- and recursively coerces tuple fields and array elements into the common target type.
def coerceTupleFieldsWith (f : Heap → Ty → Ty → Word → Heap × Word)
    (h : Heap) : List Ty → List Ty → List Word → Heap × List Word
  | l :: ls, r :: rs, w :: ws =>
    let (h1, w') := f h l r w
    let (h2, ws') := coerceTupleFieldsWith f h1 ls rs ws
    (h2, w' :: ws')
  | _, _, ws => (h, ws)

def coerceArrayElemsWith (f : Heap → Word → Heap × Word)
    (h : Heap) : List Word → Heap × List Word
  | [] => (h, [])
  | w :: ws =>
    let (h1, w') := f h w
    let (h2, ws') := coerceArrayElemsWith f h1 ws
    (h2, w' :: ws')

/-- Structurally recursive fuel-bounded runtime coercion (`coerce_and_box_word`). -/
def coerceWordFuel : Nat → Heap → Ty → Ty → Word → Heap × Word
  | 0, h, _, _, w => (h, w)
  | fuel + 1, h, src, dst, w =>
    if src == dst then (h, w)
    else match src, dst with
      | .union _, .union _ => (h, w)
      | .atomVal _ _, .union _ => (h, w)
      | m, .union _ =>
        -- Allocate `S1_KIND_PAIR(tag = memberTagId m, w1Rc = m.wordIsRc, payload = w)`
        h.alloc (.pair (memberTagId m) m.wordIsRc w)
      | .tuple ls, .tuple rs =>
        match h.mem w with
        | some (.box _ ws) =>
          let (h1, ws') := coerceTupleFieldsWith (coerceWordFuel fuel) h ls rs ws
          h1.alloc (.box (rs.map Ty.wordIsRc) ws')
        | _ => (h, w)
      | .array la, .array ra =>
        if w == 0 then (h, 0)
        else match h.mem w with
          | some (.arr _ ws) =>
            let (h1, ws') := coerceArrayElemsWith (fun h' w' => coerceWordFuel fuel h' la ra w') h ws
            h1.alloc (.arr ra.wordIsRc ws')
          | _ => (h, w)
      | _, _ => (h, w)

/-- Top-level runtime coercion initialized with exact descriptor depth `(compileDesc dst).depth`. -/
def coerceWord (h : Heap) (src dst : Ty) (w : Word) : Heap × Word :=
  coerceWordFuel (compileDesc dst).depth h src dst w

/-- Helper: `evalArrElems` matches `semEqList` whenever each element pair is sound. -/
theorem evalArrElems_sound (h : Heap) (et : Ty) (cmp : Word → Word → EqOutcome)
    (he : ∀ wa wb sva svb,
      WTVal h et wa sva → WTVal h et wb svb → cmp wa wb = .ok (semEq sva svb))
    (wa wb : List Word) (sva svb : List SemVal)
    (hla : wa.length = sva.length) (hlb : wb.length = svb.length)
    (hwta : ∀ i (hw : i < wa.length) (hs : i < sva.length), WTVal h et wa[i] sva[i])
    (hwtb : ∀ i (hw : i < wb.length) (hs : i < svb.length), WTVal h et wb[i] svb[i]) :
    evalArrElems cmp wa wb = .ok (semEqList sva svb) := by
  induction wa generalizing wb sva svb with
  | nil =>
    cases sva with
    | cons _ _ => simp at hla
    | nil =>
      cases wb with
      | nil =>
        cases svb with
        | nil => rfl
        | cons _ _ => simp at hlb
      | cons _ _ =>
        cases svb with
        | nil => simp at hlb
        | cons _ _ => rfl
  | cons xa xas iha =>
    cases sva with
    | nil => simp at hla
    | cons va vas =>
      cases wb with
      | nil =>
        cases svb with
        | nil => rfl
        | cons _ _ => simp at hlb
      | cons xb xbs =>
        cases svb with
        | nil => simp at hlb
        | cons vb vbs =>
          simp only [evalArrElems, semEqList]
          have hhead : cmp xa xb = .ok (semEq va vb) :=
            he xa xb va vb (hwta 0 (by simp) (by simp)) (hwtb 0 (by simp) (by simp))
          rw [hhead]
          cases hres : semEq va vb
          · simp
          · simp
            exact iha xbs vas vbs (by simpa using hla) (by simpa using hlb)
              (fun i hw hs => hwta (i + 1) (by simpa using hw) (by simpa using hs))
              (fun i hw hs => hwtb (i + 1) (by simpa using hw) (by simpa using hs))

/-- Helper: `evalBoxFields` matches `semEqList` whenever each field type is sound. -/
theorem evalBoxFields_sound (h : Heap) (fs : List Ty) (ev : EqDesc → Word → Word → EqOutcome)
    (hfs : ∀ t, t ∈ fs → ∀ wa wb sva svb,
      WTVal h t wa sva → WTVal h t wb svb →
      ev (compileDesc t) wa wb = .ok (semEq sva svb))
    (wa wb : List Word) (sva svb : List SemVal)
    (hla : wa.length = fs.length) (hsa : sva.length = fs.length)
    (hlb : wb.length = fs.length) (hsb : svb.length = fs.length)
    (hwta : ∀ i (hf : i < fs.length) (hw : i < wa.length) (hs : i < sva.length),
      WTVal h fs[i] wa[i] sva[i])
    (hwtb : ∀ i (hf : i < fs.length) (hw : i < wb.length) (hs : i < svb.length),
      WTVal h fs[i] wb[i] svb[i]) :
    evalBoxFields ev (compileDescList fs) wa wb = .ok (semEqList sva svb) := by
  induction fs generalizing wa wb sva svb with
  | nil =>
    cases wa <;> cases wb <;> cases sva <;> cases svb <;> simp_all [compileDescList, evalBoxFields, semEqList]
  | cons f ftl ih =>
    cases wa with
    | nil => simp at hla
    | cons xa xas =>
      cases wb with
      | nil => simp at hlb
      | cons xb xbs =>
        cases sva with
        | nil => simp at hsa
        | cons va vas =>
          cases svb with
          | nil => simp at hsb
          | cons vb vbs =>
            simp only [compileDescList, evalBoxFields, semEqList]
            have hhead : ev (compileDesc f) xa xb = .ok (semEq va vb) :=
              hfs f (by simp) xa xb va vb
                (hwta 0 (by simp) (by simp) (by simp))
                (hwtb 0 (by simp) (by simp) (by simp))
            rw [hhead]
            cases hres : semEq va vb
            · simp
            · simp
              exact ih (fun t ht => hfs t (List.mem_cons_of_mem f ht))
                xas xbs vas vbs
                (by simpa using hla) (by simpa using hsa)
                (by simpa using hlb) (by simpa using hsb)
                (fun i hf hw hs => hwta (i + 1) (by simpa using hf) (by simpa using hw) (by simpa using hs))
                (fun i hf hw hs => hwtb (i + 1) (by simpa using hf) (by simpa using hw) (by simpa using hs))

private theorem compileDesc_mem_compileDescList (t : Ty) (fs : List Ty) (h : t ∈ fs) :
    compileDesc t ∈ compileDescList fs := by
  induction fs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · simp [compileDescList]
    · simp [compileDescList, ih htl]

private theorem compileDesc_mem_compileDescArms (m : Ty) (ms : List Ty) (h : m ∈ ms) :
    (memberTagId m, compileDesc (armPayloadTy m)) ∈ compileDescArms ms := by
  induction ms with
  | nil => simp at h
  | cons hd tl ih =>
    rw [compileDescArms_cons]
    rcases List.mem_cons.mp h with rfl | htl
    · simp
    · exact List.mem_cons_of_mem _ (ih htl)

/-- **Fuel-Parametric Soundness Theorem (`evalDescFuel_sound`)**:
    For any `fuel ≥ (compileDesc ty).depth` and any well-typed runtime words `wa, wb`
    denoting `sva, svb` in heap `h`, `evalDescFuel fuel h (compileDesc ty) wa wb`
    ALWAYS returns `EqOutcome.ok (semEq sva svb)`. -/
theorem evalDescFuel_sound (h : Heap) (ty : Ty) (hwf : WellFormedTy ty) :
    ∀ fuel, (compileDesc ty).depth ≤ fuel →
    ∀ wa wb sva svb,
      WTVal h ty wa sva → WTVal h ty wb svb →
      evalDescFuel fuel h (compileDesc ty) wa wb = .ok (semEq sva svb) := by
  induction hwf with
  | int =>
    intro fuel hfuel wa wb sva svb ha hb
    cases ha; cases hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f => rfl
  | f64 =>
    intro fuel hfuel wa wb sva svb ha hb
    cases ha; cases hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f => rfl
  | str =>
    intro fuel hfuel wa wb sva svb ha hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f =>
      cases ha with
      | wtStr _ bsa hnza hmema =>
        cases hb with
        | wtStr _ bsb hnzb hmemb =>
          simp [compileDesc, evalDescFuel, heapDeref, beq_false_of_ne hnza,
                beq_false_of_ne hnzb, hmema, hmemb, semEq]
  | atom id =>
    intro fuel hfuel wa wb sva svb ha hb
    cases ha; cases hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f => rfl
  | atomVal id p _ ihp =>
    intro fuel hfuel wa wb sva svb ha hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f =>
      have hf : (compileDesc p).depth ≤ f := by
        simp [compileDesc, EqDesc.depth, depthArms] at hfuel
        omega
      cases ha with
      | wtAtomVal _ _ _ pwa psva hnza hmema hpa =>
        cases hb with
        | wtAtomVal _ _ _ pwb psvb hnzb hmemb hpb =>
          simp [compileDesc, evalDescFuel, heapDeref, lookupArmDesc,
                beq_false_of_ne hnza, beq_false_of_ne hnzb, hmema, hmemb, semEq]
          exact ihp f hf pwa pwb psva psvb hpa hpb
  | tuple fs _ ihfs =>
    intro fuel hfuel wa wb sva svb ha hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f =>
      have hf_all : ∀ t, t ∈ fs → (compileDesc t).depth ≤ f := by
        intro t ht
        have hmem := compileDesc_mem_compileDescList t fs ht
        have hle := depthList_ge_mem (compileDescList fs) (compileDesc t) hmem
        simp [compileDesc, EqDesc.depth] at hfuel
        omega
      cases ha with
      | wtTuple _ _ wsa svsa hnza hmema hlenWa hlenSa hfa =>
        cases hb with
        | wtTuple _ _ wsb svsb hnzb hmemb hlenWb hlenSb hfb =>
          simp only [compileDesc, evalDescFuel, heapDeref,
                     beq_false_of_ne hnza, beq_false_of_ne hnzb,
                     Bool.false_eq_true, ite_false, hmema, hmemb, semEq]
          exact evalBoxFields_sound h fs (evalDescFuel f h)
            (fun t ht => ihfs t ht f (hf_all t ht))
            wsa wsb svsa svsb hlenWa hlenSa hlenWb hlenSb hfa hfb
  | array et _ ihe =>
    intro fuel hfuel wa wb sva svb ha hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f =>
      have hf : (compileDesc et).depth ≤ f := by
        simp [compileDesc, EqDesc.depth] at hfuel
        omega
      cases ha with
      | wtArrEmpty _ =>
        cases hb with
        | wtArrEmpty _ =>
          simp [compileDesc, evalDescFuel, evalArrElems, semEq, semEqList]
        | wtArr _ _ wsb svsb hnzb hmemb hlenb _ =>
          simp only [compileDesc, evalDescFuel, beq_self_eq_true, ite_true,
                     beq_false_of_ne hnzb, Bool.false_eq_true, ite_false,
                     heapDeref, hmemb, semEq]
          cases wsb with
          | nil =>
            cases svsb with
            | nil => rfl
            | cons _ _ => simp at hlenb
          | cons _ _ =>
            cases svsb with
            | nil => simp at hlenb
            | cons _ _ => rfl
      | wtArr _ _ wsa svsa hnza hmema hlena hfa =>
        cases hb with
        | wtArrEmpty _ =>
          simp only [compileDesc, evalDescFuel, beq_self_eq_true, ite_true,
                     beq_false_of_ne hnza, Bool.false_eq_true, ite_false,
                     heapDeref, hmema, semEq]
          cases wsa with
          | nil =>
            cases svsa with
            | nil => rfl
            | cons _ _ => simp at hlena
          | cons _ _ =>
            cases svsa with
            | nil => simp at hlena
            | cons _ _ => rfl
        | wtArr _ _ wsb svsb hnzb hmemb hlenb hfb =>
          simp only [compileDesc, evalDescFuel, beq_false_of_ne hnza, beq_false_of_ne hnzb,
                     Bool.false_eq_true, ite_false, heapDeref, hmema, hmemb, semEq]
          exact evalArrElems_sound h et (evalDescFuel f h (compileDesc et))
            (ihe f hf) wsa wsb svsa svsb hlena hlenb hfa hfb
  | union ms hdist _ ihms =>
    intro fuel hfuel wa wb sva svb ha hb
    cases fuel with
    | zero => simp [compileDesc, EqDesc.depth] at hfuel
    | succ f =>
      cases ha with
      | wtUnion _ ma _ pwa psva hma hnza hmema hpa =>
        cases hb with
        | wtUnion _ mb _ pwb psvb hmb hnzb hmemb hpb =>
          simp only [compileDesc, evalDescFuel, heapDeref,
                     beq_false_of_ne hnza, beq_false_of_ne hnzb,
                     Bool.false_eq_true, ite_false, hmema, hmemb, semEq]
          by_cases htag : memberTagId ma == memberTagId mb
          · have heqTag : memberTagId ma = memberTagId mb := eq_of_beq htag
            have hmeq : ma = mb := hdist ma mb hma hmb heqTag
            subst hmeq
            have hlu := lookupArmDesc_compileDescArms ms ma hdist hma
            have hmemArm := compileDesc_mem_compileDescArms ma ms hma
            have hle := depthArms_ge_mem (compileDescArms ms) (memberTagId ma)
              (compileDesc (armPayloadTy ma)) hmemArm
            have hf : (compileDesc (armPayloadTy ma)).depth ≤ f := by
              simp [compileDesc, EqDesc.depth] at hfuel
              omega
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false,
                       beq_self_eq_true, Bool.true_and, hlu]
            exact ihms ma hma f hf pwa pwb psva psvb hpa hpb
          · have hne : (memberTagId ma != memberTagId mb) = true := by
              simp [bne, htag]
            simp [hne, htag]

/-- **Core Soundness Theorem (`evalDesc_sound`)**:
    For any well-formed type `ty` and any two well-typed runtime words `wa, wb` denoting
    `sva, svb` in heap `h`, evaluating the compiled `.rodata` equality descriptor `compileDesc ty`
    ALWAYS returns `EqOutcome.ok (semEq sva svb)` — with ZERO NULL dereferences and ZERO
    bad pointer dereferences, even when scalar fields or union arms hold `0` (NULL). -/
theorem evalDesc_sound (h : Heap) (ty : Ty) (hwf : WellFormedTy ty)
    (wa wb : Word) (sva svb : SemVal)
    (ha : WTVal h ty wa sva) (hb : WTVal h ty wb svb) :
    evalDesc h (compileDesc ty) wa wb = .ok (semEq sva svb) :=
  evalDescFuel_sound h ty hwf (compileDesc ty).depth (Nat.le_refl _) wa wb sva svb ha hb

/-- **NULL-Deref Freedom Corollary (`evalDesc_no_null_deref`)**:
    Under `WellFormedTy` and `WTVal`, `evalDesc` NEVER triggers `nullDerefFault` or `badPtrFault`. -/
theorem evalDesc_no_null_deref (h : Heap) (ty : Ty) (hwf : WellFormedTy ty)
    (wa wb : Word) (sva svb : SemVal)
    (ha : WTVal h ty wa sva) (hb : WTVal h ty wb svb) :
    evalDesc h (compileDesc ty) wa wb ≠ .nullDerefFault ∧
    evalDesc h (compileDesc ty) wa wb ≠ .badPtrFault := by
  rw [evalDesc_sound h ty hwf wa wb sva svb ha hb]
  exact ⟨by simp, by simp⟩

/-- **Coercion Preservation Theorem (`coerceWord_preserves_wt_int_to_union`)**:
    Coercing a plain scalar `int` (including `0` / NULL!) into a tagged union `.union ms`
    preserves `Heap.Inv`, extends the heap monotonically, and produces a `WTVal` at `.union ms`
    denoting `.svTagged (memberTagId .int) (.svInt n)`. -/
theorem coerceWord_preserves_wt_int_to_union (h : Heap) (hinv : h.Inv)
    (ms : List Ty) (hmem : .int ∈ ms) (n : Nat) :
    let res := coerceWord h .int (.union ms) n
    res.1.Inv ∧ h.Extends res.1 ∧
    WTVal res.1 (.union ms) res.2 (.svTagged (memberTagId .int) (.svInt n)) := by
  simp only [coerceWord, compileDesc, EqDesc.depth]
  have hstep : coerceWordFuel (1 + depthArms (compileDescArms ms)) h .int (.union ms) n =
      h.alloc (.pair (memberTagId .int) false n) := by
    rw [Nat.add_comm]
    rfl
  rw [hstep]
  refine ⟨Heap.alloc_inv h hinv _, Heap.alloc_extends h hinv _, ?_⟩
  exact WTVal.wtUnion ms .int (h.alloc _).2 n (.svInt n)
    hmem
    (Heap.alloc_nonzero h hinv _)
    (Heap.alloc_lookup_self h _)
    (WTVal.wtInt n)

/-- `C56_T_U = (int, int | (f64, int))` is well-formed (all union tags distinct). -/
theorem c56_T_U_wellFormed : WellFormedTy C56_T_U := by
  refine WellFormedTy.tuple [.int, C56_U_TY] ?_
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact .int
  · refine WellFormedTy.union [.int, .tuple [.f64, .int]] ?_ ?_
    · intro m1 m2 h1 h2 htag
      simp at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [memberTagId] at htag ⊢
    · intro m hm
      simp at hm
      rcases hm with rfl | rfl
      · exact .int
      · refine WellFormedTy.tuple [.f64, .int] ?_
        intro f hf
        simp at hf
        rcases hf with rfl | rfl
        · exact .f64
        · exact .int

/-- `[int | (f64, int)]` is well-formed (all union tags distinct). -/
theorem c56_array_U_wellFormed : WellFormedTy (.array C56_U_TY) := by
  refine WellFormedTy.array C56_U_TY ?_
  refine WellFormedTy.union [.int, .tuple [.f64, .int]] ?_ ?_
  · intro m1 m2 h1 h2 htag
    simp at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [memberTagId] at htag ⊢
  · intro m hm
    simp at hm
    rcases hm with rfl | rfl
    · exact .int
    · refine WellFormedTy.tuple [.f64, .int] ?_
      intro f hf
      simp at hf
      rcases hf with rfl | rfl
      · exact .f64
      · exact .int

/-- End-to-end concrete verification: comparing `(0, #int(0))` of type `(int, int | (f64, int))`
    against coerced plain `(0, 0)` of type `(int, int)` succeeds with `EqOutcome.ok true`
    and ZERO NULL dereference! -/
theorem c56_e2e_tuple_zero_vs_plain_zero :
    let (h1, u0) := Heap.empty.alloc (.pair (memberTagId .int) false 0)
    let (h2, tu) := h1.alloc (.box [false, true] [0, u0])
    let (h3, tp) := h2.alloc (.box [false, false] [0, 0])
    let (h4, tpCoerced) := coerceWord h3 C56_T_P C56_T_U tp
    evalDesc h4 (compileDesc C56_T_U) tu tpCoerced = .ok true := by
  decide

/-- End-to-end concrete verification: comparing `[#int(0), #int(42)]` of type `[int | (f64, int)]`
    against coerced plain `[0, 42]` of type `[int]` succeeds with `EqOutcome.ok true`! -/
theorem c56_e2e_array_zero_and_42_vs_plain :
    let (h1, u0) := Heap.empty.alloc (.pair (memberTagId .int) false 0)
    let (h2, u42) := h1.alloc (.pair (memberTagId .int) false 42)
    let (h3, au) := h2.alloc (.arr true [u0, u42])
    let (h4, ap) := h3.alloc (.arr false [0, 42])
    let (h5, apCoerced) := coerceWord h4 (.array .int) (.array C56_U_TY) ap
    evalDesc h5 (compileDesc (.array C56_U_TY)) au apCoerced = .ok true := by
  decide

/-- End-to-end IEEE-754 preservation inside nested union tuple arm:
    `(1, (+0.0, 2)) == (1, (-0.0, 2))` is `ok true`, and
    `(1, (NaN, 2)) == (1, (NaN, 2))` is `ok false`. -/
theorem c56_e2e_nested_union_f64_signed_zero_and_nan :
    (let (h1, fpos) := Heap.empty.alloc (.box [false, false] [F64_POS_ZERO, 2])
     let (h2, fneg) := h1.alloc (.box [false, false] [F64_NEG_ZERO, 2])
     let (h3, upos) := h2.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fpos)
     let (h4, uneg) := h3.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fneg)
     let (h5, tpos) := h4.alloc (.box [false, true] [1, upos])
     let (h6, tneg) := h5.alloc (.box [false, true] [1, uneg])
     evalDesc h6 (compileDesc C56_T_U) tpos tneg = .ok true) ∧
    (let (h1, fnan) := Heap.empty.alloc (.box [false, false] [F64_QNAN, 2])
     let (h2, unan) := h1.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fnan)
     let (h3, tnan) := h2.alloc (.box [false, true] [1, unan])
     evalDesc h3 (compileDesc C56_T_U) tnan tnan = .ok false) := by
  decide

-- ============================================================================
-- Section 6: Concrete Negative-Control Counterexample & Refutation Theorems
-- ============================================================================

/-- **Negative Control 1 (`neg_control_1_uncoerced_tuple_null_deref`)**:
    Without C56 `commonEqTarget` coercion, comparing `(0, #int(0)) : (int, int | (f64, int))`
    directly against raw uncoerced `(0, 0) : (int, int)` using the union tuple descriptor
    dereferences plain scalar `0` as an `S1_KIND_PAIR` pointer and crashes with
    `EqOutcome.nullDerefFault`! -/
theorem neg_control_1_uncoerced_tuple_null_deref :
    let (h1, u0) := Heap.empty.alloc (.pair (memberTagId .int) false 0)
    let (h2, tu) := h1.alloc (.box [false, true] [0, u0])
    let (h3, tp) := h2.alloc (.box [false, false] [0, 0])
    evalDesc h3 (compileDesc C56_T_U) tu tp = .nullDerefFault := by
  decide

/-- **Negative Control 2 (`neg_control_2_missing_scalar_tag_derefs_zero`)**:
    If `build_eq_desc_table` omits `EQD_SCALAR = -2` on a non-RC scalar union arm (`int`)
    and mistakenly emits `EqDesc.rc` (`EQD_RC = -1`), then comparing `#int(0)` against `#int(42)`
    crashes with `EqOutcome.nullDerefFault` instead of returning `EqOutcome.ok false`! -/
theorem neg_control_2_missing_scalar_tag_derefs_zero :
    let buggyDesc : EqDesc := .tag [(memberTagId .int, .rc)]
    let fixedDesc : EqDesc := compileDesc C56_U_TY
    let (h1, u0) := Heap.empty.alloc (.pair (memberTagId .int) false 0)
    let (h2, u42) := h1.alloc (.pair (memberTagId .int) false 42)
    evalDesc h2 buggyDesc u0 u42 = .nullDerefFault ∧
    evalDesc h2 fixedDesc u0 u42 = .ok false := by
  decide

/-- **Negative Control 3 (`neg_control_3_uncoerced_array_union_vs_plain_faults`)**:
    Without C56 `commonEqTarget` coercion on arrays, comparing `[#int(42)] : [int | (f64, int)]`
    directly against uncoerced `[42] : [int]` using the union array descriptor attempts to
    dereference scalar `42` as a heap `S1_KIND_PAIR` pointer and triggers `EqOutcome.badPtrFault`! -/
theorem neg_control_3_uncoerced_array_union_vs_plain_faults :
    let (h1, u42) := Heap.empty.alloc (.pair (memberTagId .int) false 42)
    let (h2, au) := h1.alloc (.arr true [u42])
    let (h3, ap) := h2.alloc (.arr false [42])
    evalDesc h3 (compileDesc (.array C56_U_TY)) au ap = .badPtrFault := by
  decide

/-- **Negative Control 4 (`neg_control_4_raw_bit_eq_fails_nested_union_f64`)**:
    A buggy descriptor that uses `EqDesc.scalar` (raw bit equality) instead of `EqDesc.f64`
    inside a nested union tuple arm violates BOTH IEEE-754 laws:
    - `(1, (+0.0, 2)) == (1, (-0.0, 2))` wrongly returns `ok false`, and
    - `(1, (NaN, 2)) == (1, (NaN, 2))` wrongly returns `ok true`. -/
theorem neg_control_4_raw_bit_eq_fails_nested_union_f64 :
    let buggyDesc : EqDesc :=
      .box [.scalar, .tag [(memberTagId .int, .scalar),
                           (memberTagId (.tuple [.f64, .int]), .box [.scalar, .scalar])]]
    (let (h1, fpos) := Heap.empty.alloc (.box [false, false] [F64_POS_ZERO, 2])
     let (h2, fneg) := h1.alloc (.box [false, false] [F64_NEG_ZERO, 2])
     let (h3, upos) := h2.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fpos)
     let (h4, uneg) := h3.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fneg)
     let (h5, tpos) := h4.alloc (.box [false, true] [1, upos])
     let (h6, tneg) := h5.alloc (.box [false, true] [1, uneg])
     evalDesc h6 buggyDesc tpos tneg = .ok false) ∧
    (let (h1, fnan) := Heap.empty.alloc (.box [false, false] [F64_QNAN, 2])
     let (h2, unan) := h1.alloc (.pair (memberTagId (.tuple [.f64, .int])) true fnan)
     let (h3, tnan) := h2.alloc (.box [false, true] [1, unan])
     evalDesc h3 buggyDesc tnan tnan = .ok true) := by
  decide

-- ============================================================================
-- Section 7: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem (`c56_union_nested_structural_eq_master_soundness`)**:
    Unifies all `C56` formal guarantees:
    1. `commonEqTarget` is reflexive (`none` on equal types), bilaterally coercion-compatible,
       and lifts mixed union-vs-plain tuples and arrays to their common union target.
    2. `compileDesc` emits explicit `EQD_SCALAR = -2` on all non-RC non-float scalar leaves
       and union arms (3 explicit `-2` tags on `(int, int | (f64, int))`).
    3. `evalDesc` is sound and NULL-deref-free (`≠ nullDerefFault`, `≠ badPtrFault`) for all
       well-formed types and well-typed heap values, matching mathematical `semEq` with full
       IEEE-754 `NaN != NaN` and `+0.0 == -0.0` fidelity.
    4. Coercing plain scalar `0` into a union preserves `Heap.Inv`, heap monotonicity, and `WTVal`. -/
theorem c56_union_nested_structural_eq_master_soundness :
    (∀ t, commonEqTarget t t = none) ∧
    (∀ lt rt ct, commonEqTarget lt rt = some ct →
      CoerceCompat lt ct ∧ CoerceCompat rt ct) ∧
    (commonEqTarget C56_T_U C56_T_P = some C56_T_U) ∧
    (commonEqTarget (.array C56_U_TY) (.array .int) = some (.array C56_U_TY)) ∧
    (∀ t, t.wordIsRc = false → t != .f64 →
      compileDesc t = .scalar ∧ (compileDesc t).rodataTag = EQD_SCALAR) ∧
    ((compileDesc C56_T_U).countScalars = 3) ∧
    (∀ h ty, WellFormedTy ty → ∀ wa wb sva svb,
      WTVal h ty wa sva → WTVal h ty wb svb →
      evalDesc h (compileDesc ty) wa wb = .ok (semEq sva svb) ∧
      evalDesc h (compileDesc ty) wa wb ≠ .nullDerefFault ∧
      evalDesc h (compileDesc ty) wa wb ≠ .badPtrFault) ∧
    (∀ h, h.Inv → ∀ ms, .int ∈ ms → ∀ n,
      let res := coerceWord h .int (.union ms) n
      res.1.Inv ∧ h.Extends res.1 ∧
      WTVal res.1 (.union ms) res.2 (.svTagged (memberTagId .int) (.svInt n))) := by
  refine ⟨commonEqTarget_refl,
          commonEqTarget_compat,
          c56_commonEqTarget_tuple_witness,
          c56_commonEqTarget_array_witness,
          compileDesc_nonRc_nonFloat_is_scalar,
          c56_desc_has_three_scalar_tags,
          ?_,
          coerceWord_preserves_wt_int_to_union⟩
  intro h ty hwf wa wb sva svb ha hb
  have heq := evalDesc_sound h ty hwf wa wb sva svb ha hb
  have hno := evalDesc_no_null_deref h ty hwf wa wb sva svb ha hb
  exact ⟨heq, hno.1, hno.2⟩

#print axioms c56_union_nested_structural_eq_master_soundness
#print axioms neg_control_1_uncoerced_tuple_null_deref
#print axioms neg_control_2_missing_scalar_tag_derefs_zero
#print axioms neg_control_3_uncoerced_array_union_vs_plain_faults
#print axioms neg_control_4_raw_bit_eq_fails_nested_union_f64

end ZedVerify.UnionNestedStructuralEqSound
