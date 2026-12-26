/-
  Wave 66 — Bidirectional Contextual Empty-Array Typing in `else` Fallbacks &
  Conditional Narrow-Variant `.push` Union Widening Soundness (ZED-006, ZED-013, ZED-027)
  (`verify/lean/GenieZed006_027ContextualArrayJoinSound.lean`).

  Aligned with `zed/selfhost/stage1_driver/{lower_agg,lower_call_args,lower_ctrl_shape,
  lower_rt_s53,lower_box_pred}.zed`. Pure Lean 4 `Init` only; strictly zero-trust kernel proof.
-/
namespace ZedVerify.GenieZed006_027ContextualArrayJoinSound

/-! ## 1. Type System, Tagged-Union Representation, and Runtime Array Model -/
inductive ScalarTy where | int | f64 | str | bool | atom (tag : Nat) deriving DecidableEq, Repr
inductive Ty where
  | scalar (s : ScalarTy) | array (elem : Ty) | union (lhs rhs : Ty) | any
  deriving DecidableEq, Repr
def Ty.isAtom : Ty → Bool | .scalar (.atom _) => true | _ => false
def Ty.isTagged : Ty → Bool | .scalar (.atom _) => true | .union _ _ => true | _ => false
def Ty.isAnyFree : Ty → Bool
  | .any => false | .scalar _ => true | .array e => e.isAnyFree
  | .union a b => a.isAnyFree && b.isAnyFree
def flattenUnion : Ty → List Ty
  | .union a b => flattenUnion a ++ flattenUnion b | t => [t]
def nonAtomCount (t : Ty) : Nat := ((flattenUnion t).filter (fun m => !m.isAtom)).length
def multiNonAtom (t : Ty) : Bool := decide (1 < nonAtomCount t)
inductive ReprKind where | flatScalar | singleTagged | multiTagged | boxedAny
  deriving DecidableEq, Repr
def reprOf : Ty → ReprKind
  | .any => .boxedAny | .scalar (.atom _) => .singleTagged
  | .union a b => if multiNonAtom (.union a b) then .multiTagged else .singleTagged
  | .scalar _ | .array _ => .flatScalar
def unionMerge (a b : Ty) : Ty := if a == b then a else .union a b
def memberOf (t : Ty) : List Ty → Bool
  | [] => false | m :: ms => (m == .any) || (t == m) || memberOf t ms
def isSubtype (sub sup : Ty) : Bool :=
  (flattenUnion sub).all (fun m => memberOf m (flattenUnion sup))
inductive RtVal where
  | vInt (n : Int) | vF64 (bits : Int) | vStr (id : Nat)
  | vBool (b : Bool) | vAtom (tag : Nat) | vArr (elems : List RtVal)
  deriving BEq, Repr
def valHasType (v : RtVal) : Ty → Bool
  | .any => true
  | .scalar .int => match v with | .vInt _ => true | _ => false
  | .scalar .f64 => match v with | .vF64 _ => true | _ => false
  | .scalar .str => match v with | .vStr _ => true | _ => false
  | .scalar .bool => match v with | .vBool _ => true | _ => false
  | .scalar (.atom u) => match v with | .vAtom t => decide (t = u) | _ => false
  | .array ety => match v with | .vArr xs => xs.all (fun x => valHasType x ety) | _ => false
  | .union a b => valHasType v a || valHasType v b
def anyMemberHasType (v : RtVal) : List Ty → Bool
  | [] => false | m :: ms => valHasType v m || anyMemberHasType v ms
theorem anyMemberHasType_append (v : RtVal) (a b : List Ty) :
    anyMemberHasType v (a ++ b) = (anyMemberHasType v a || anyMemberHasType v b) := by
  induction a with
  | nil => simp [anyMemberHasType] | cons _ _ ih => simp [anyMemberHasType, ih, Bool.or_assoc]
theorem anyMemberHasType_iff (v : RtVal) (ms : List Ty) :
    anyMemberHasType v ms = true ↔ ∃ m ∈ ms, valHasType v m = true := by
  induction ms with
  | nil => simp [anyMemberHasType] | cons _ _ ih => simp [anyMemberHasType, Bool.or_eq_true, ih]
theorem valHasType_flattenUnion (v : RtVal) (t : Ty) :
    valHasType v t = anyMemberHasType v (flattenUnion t) := by
  induction t with
  | scalar _ | array _ | any => simp [flattenUnion, anyMemberHasType]
  | union _ _ iha ihb => simp only [valHasType, flattenUnion, anyMemberHasType_append, iha, ihb]
theorem memberOf_sound {v : RtVal} {t : Ty} {ms : List Ty}
    (hm : memberOf t ms = true) (hv : valHasType v t = true) :
    anyMemberHasType v ms = true := by
  induction ms with
  | nil => cases hm
  | cons _ _ ih =>
    simp only [memberOf, Bool.or_eq_true, beq_iff_eq] at hm
    simp only [anyMemberHasType, Bool.or_eq_true]
    rcases hm with (rfl | rfl) | ht
    · exact Or.inl (by simp [valHasType])
    · exact Or.inl hv
    · exact Or.inr (ih ht)
theorem isSubtype_sound {sub sup : Ty} {v : RtVal}
    (hsub : isSubtype sub sup = true) (hv : valHasType v sub = true) :
    valHasType v sup = true := by
  rw [valHasType_flattenUnion] at hv ⊢
  rcases (anyMemberHasType_iff v (flattenUnion sub)).mp hv with ⟨m, hm, hvm⟩
  exact memberOf_sound ((List.all_eq_true.mp hsub) m hm) hvm
theorem valHasType_unionMerge_left {v : RtVal} {a b : Ty}
    (h : valHasType v a = true) : valHasType v (unionMerge a b) = true := by
  unfold unionMerge; by_cases hab : a = b
  · subst hab; simp [h]
  · simp [beq_false_of_ne hab, valHasType, h]
theorem valHasType_unionMerge_right {v : RtVal} {a b : Ty}
    (h : valHasType v b = true) : valHasType v (unionMerge a b) = true := by
  unfold unionMerge; by_cases hab : a = b
  · subst hab; simp [h]
  · simp [beq_false_of_ne hab, valHasType, h]
structure BoxedArr where
  elems : List (ReprKind × RtVal)
  deriving BEq, Repr
structure ArrShape where
  elemTy : Ty
  staticLen : Option Nat
  deriving DecidableEq, Repr
def boxedArrWellTyped (a : BoxedArr) (ety : Ty) : Bool :=
  a.elems.all (fun p => (p.1 == reprOf ety) && valHasType p.2 ety)
def lenMatches (a : BoxedArr) : Option Nat → Bool
  | none => true | some n => decide (a.elems.length = n)
def shapeSound (a : BoxedArr) (s : ArrShape) : Bool :=
  boxedArrWellTyped a s.elemTy && lenMatches a s.staticLen
def coerceArr (a : BoxedArr) (dstTy : Ty) : BoxedArr :=
  ⟨a.elems.map (fun p => (reprOf dstTy, p.2))⟩
theorem coerceArr_length (a : BoxedArr) (dstTy : Ty) :
    (coerceArr a dstTy).elems.length = a.elems.length := by simp [coerceArr]
theorem coerceArr_wellTyped {a : BoxedArr} {dstTy : Ty}
    (hvals : ∀ p ∈ a.elems, valHasType p.2 dstTy = true) :
    boxedArrWellTyped (coerceArr a dstTy) dstTy = true := by
  simp only [boxedArrWellTyped, coerceArr, List.all_eq_true, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩; simp [hvals p hp]
theorem boxedArrWellTyped_elems {a : BoxedArr} {ety : Ty}
    (h : boxedArrWellTyped a ety = true) :
    ∀ p ∈ a.elems, p.1 = reprOf ety ∧ valHasType p.2 ety = true := by
  intro p hp; have h1 := (List.all_eq_true.mp h) p hp
  simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1
/-! ## 2. Bidirectional Contextual Empty-Array Typing & `else`-Fallback Join (ZED-006, ZED-013) -/
def typeEmptyArr (expected : Option Ty) : ArrShape :=
  match expected with | some (.array et) => ⟨et, some 0⟩ | _ => ⟨.any, some 0⟩
theorem typeEmptyArr_sound (exp : Option Ty) : shapeSound ⟨[]⟩ (typeEmptyArr exp) = true := by
  cases exp with
  | none => simp [typeEmptyArr, shapeSound, boxedArrWellTyped, lenMatches]
  | some t => cases t <;> simp [typeEmptyArr, shapeSound, boxedArrWellTyped, lenMatches]
theorem typeEmptyArr_preserves_anyFree {et : Ty} (h : et.isAnyFree = true) :
    (typeEmptyArr (some (.array et))).elemTy.isAnyFree = true := by simpa [typeEmptyArr] using h
/-- Sound `if-else` array join (`lower_ctrl_shape.zed:147-151`): refines `staticLen = some 0`. -/
def joinArrShapes (sa sb : ArrShape) : ArrShape :=
  let et :=
    if sa.staticLen == some 0 && !(sb.elemTy == .any) then sb.elemTy
    else if sb.staticLen == some 0 && !(sa.elemTy == .any) then sa.elemTy
    else unionMerge sa.elemTy sb.elemTy
  ⟨et, if sa.staticLen == sb.staticLen then sa.staticLen else none⟩
def buggyJoinDropAnyNoLenGuard (sa sb : ArrShape) : ArrShape :=
  ⟨if sa.elemTy == .any then sb.elemTy
   else if sb.elemTy == .any then sa.elemTy
   else unionMerge sa.elemTy sb.elemTy, none⟩
def buggyJoinNaiveUnion (sa sb : ArrShape) : ArrShape := ⟨unionMerge sa.elemTy sb.elemTy, none⟩
theorem shapeSound_empty_of_staticLen_zero {a : BoxedArr} {s : ArrShape}
    (hs : shapeSound a s = true) (hz : s.staticLen = some 0) : a.elems = [] := by
  simp only [shapeSound, hz, lenMatches, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact List.eq_nil_of_length_eq_zero hs.2
theorem lenMatches_coerceArr (a : BoxedArr) (dstTy : Ty) (sl : Option Nat) :
    lenMatches (coerceArr a dstTy) sl = lenMatches a sl := by
  cases sl <;> simp [lenMatches, coerceArr_length]
theorem joinArrShapes_sound_left {a : BoxedArr} {sa sb : ArrShape}
    (ha : shapeSound a sa = true) :
    shapeSound (coerceArr a (joinArrShapes sa sb).elemTy) (joinArrShapes sa sb) = true := by
  have hwt := (Bool.and_eq_true _ _).mp ha |>.1; have hlen := (Bool.and_eq_true _ _).mp ha |>.2
  simp only [shapeSound, Bool.and_eq_true, lenMatches_coerceArr]
  constructor
  · apply coerceArr_wellTyped; intro p hp; simp only [joinArrShapes]
    by_cases h1 : (sa.staticLen == some 0 && !(sb.elemTy == .any)) = true
    · simp only [h1, ↓reduceIte]
      have hz : sa.staticLen = some 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
      rw [shapeSound_empty_of_staticLen_zero ha hz] at hp; cases hp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (sb.staticLen == some 0 && !(sa.elemTy == .any)) = true
      · simp only [h2, ↓reduceIte]; exact (boxedArrWellTyped_elems hwt p hp).2
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact valHasType_unionMerge_left (boxedArrWellTyped_elems hwt p hp).2
  · simp only [joinArrShapes]
    by_cases heq : sa.staticLen = sb.staticLen
    · simp only [heq, beq_self_eq_true, ↓reduceIte]; rw [← heq]; exact hlen
    · simp [beq_false_of_ne heq, lenMatches]
theorem joinArrShapes_sound_right {b : BoxedArr} {sa sb : ArrShape}
    (hb : shapeSound b sb = true) :
    shapeSound (coerceArr b (joinArrShapes sa sb).elemTy) (joinArrShapes sa sb) = true := by
  have hwt := (Bool.and_eq_true _ _).mp hb |>.1; have hlen := (Bool.and_eq_true _ _).mp hb |>.2
  simp only [shapeSound, Bool.and_eq_true, lenMatches_coerceArr]
  constructor
  · apply coerceArr_wellTyped; intro p hp; simp only [joinArrShapes]
    by_cases h1 : (sa.staticLen == some 0 && !(sb.elemTy == .any)) = true
    · simp only [h1, ↓reduceIte]; exact (boxedArrWellTyped_elems hwt p hp).2
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (sb.staticLen == some 0 && !(sa.elemTy == .any)) = true
      · simp only [h2, ↓reduceIte]
        have hz : sb.staticLen = some 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
        rw [shapeSound_empty_of_staticLen_zero hb hz] at hp; cases hp
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact valHasType_unionMerge_right (boxedArrWellTyped_elems hwt p hp).2
  · simp only [joinArrShapes]
    by_cases heq : sa.staticLen = sb.staticLen
    · simp [heq, hlen]
    · simp [beq_false_of_ne heq, lenMatches]
theorem joinArrShapes_else_empty_exact {et : Ty} {la : Option Nat} (hNe : et ≠ .any) :
    (joinArrShapes ⟨et, la⟩ (typeEmptyArr none)).elemTy = et := by
  simp only [joinArrShapes, typeEmptyArr, beq_self_eq_true, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hNe, Bool.not_false, Bool.and_true]
theorem joinArrShapes_then_empty_exact {et : Ty} {lb : Option Nat} (hNe : et ≠ .any) :
    (joinArrShapes (typeEmptyArr none) ⟨et, lb⟩).elemTy = et := by
  simp only [joinArrShapes, typeEmptyArr, beq_self_eq_true, beq_false_of_ne hNe,
    Bool.not_false, Bool.and_true, ↓reduceIte]
/-! ## 3. Conditional Narrow-Variant `.push` Union Widening (ZED-027) -/
/-- Mirrors `refine_any` (`lower_rt_s53.zed:43-74`) with multi-non-atom representation guard. -/
def widenPushElemTy (oldTy gotTy : Ty) (allowMix : Bool) : Option Ty :=
  if oldTy == .any then some gotTy
  else if isSubtype gotTy oldTy then some oldTy
  else if (oldTy.isTagged && gotTy.isTagged) ||
      (allowMix && (oldTy.isTagged || gotTy.isTagged)) then
    if !multiNonAtom (unionMerge oldTy gotTy) || multiNonAtom oldTy then
      some (unionMerge oldTy gotTy)
    else none
  else none
def execSoundPush (a : BoxedArr) (oldTy : Ty) (v : RtVal) (gotTy : Ty)
    (allowMix : Bool) : Option (BoxedArr × ArrShape) :=
  match widenPushElemTy oldTy gotTy allowMix with
  | none => none
  | some ety2 => some (⟨(coerceArr a ety2).elems ++ [(reprOf ety2, v)]⟩, ⟨ety2, none⟩)
def buggyPushNoCoerce (a : BoxedArr) (oldTy : Ty) (v : RtVal) (gotTy : Ty)
    (allowMix : Bool) : Option (BoxedArr × ArrShape) :=
  match widenPushElemTy oldTy gotTy allowMix with
  | none => none
  | some ety2 => some (⟨a.elems ++ [(reprOf ety2, v)]⟩, ⟨ety2, none⟩)
def buggyWidenNoMultiNonAtomGuard (oldTy gotTy : Ty) : Ty := unionMerge oldTy gotTy

theorem widenPushElemTy_preserves_old {oldTy gotTy ety2 : Ty} {allowMix : Bool}
    (hNe : oldTy ≠ .any) (hw : widenPushElemTy oldTy gotTy allowMix = some ety2)
    {x : RtVal} (hx : valHasType x oldTy = true) : valHasType x ety2 = true := by
  unfold widenPushElemTy at hw
  simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · injection hw with heq; subst heq; exact hx
  · split at hw
    · split at hw
      · injection hw with heq; subst heq; exact valHasType_unionMerge_left hx
      · cases hw
    · cases hw
theorem widenPushElemTy_covers_got {oldTy gotTy ety2 : Ty} {allowMix : Bool}
    (hw : widenPushElemTy oldTy gotTy allowMix = some ety2)
    {v : RtVal} (hv : valHasType v gotTy = true) : valHasType v ety2 = true := by
  unfold widenPushElemTy at hw
  split at hw
  · injection hw with heq; subst heq; exact hv
  · split at hw
    · rename_i _ hsub; injection hw with heq; subst heq; exact isSubtype_sound hsub hv
    · split at hw
      · split at hw
        · injection hw with heq; subst heq; exact valHasType_unionMerge_right hv
        · cases hw
      · cases hw
theorem widenPushElemTy_narrow_variant_stable {oldTy gotTy : Ty} {allowMix : Bool}
    (hNe : oldTy ≠ .any) (hsub : isSubtype gotTy oldTy = true) :
    widenPushElemTy oldTy gotTy allowMix = some oldTy := by
  simp [widenPushElemTy, beq_false_of_ne hNe, hsub]
theorem widenPushElemTy_multiNonAtom_guard {oldTy gotTy ety2 : Ty} {allowMix : Bool}
    (hNe : oldTy ≠ .any) (hSingle : multiNonAtom oldTy = false)
    (hw : widenPushElemTy oldTy gotTy allowMix = some ety2) :
    multiNonAtom ety2 = false := by
  unfold widenPushElemTy at hw
  simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte] at hw
  split at hw
  · injection hw with heq; subst heq; exact hSingle
  · split at hw
    · split at hw
      · rename_i _ _ hguard; injection hw with heq; subst heq
        simp only [hSingle, Bool.or_false, Bool.not_eq_true'] at hguard; exact hguard
      · cases hw
    · cases hw
theorem execSoundPush_sound {a : BoxedArr} {oldTy gotTy : Ty} {v : RtVal} {allowMix : Bool}
    {a' : BoxedArr} {sh' : ArrShape}
    (ha : boxedArrWellTyped a oldTy = true) (hEmptyAny : oldTy = .any → a.elems = [])
    (hv : valHasType v gotTy = true)
    (hpush : execSoundPush a oldTy v gotTy allowMix = some (a', sh')) :
    shapeSound a' sh' = true ∧ a'.elems.length = a.elems.length + 1 := by
  unfold execSoundPush at hpush
  cases hw : widenPushElemTy oldTy gotTy allowMix with
  | none => simp [hw] at hpush
  | some ety2 =>
    simp only [hw, Option.some.injEq, Prod.mk.injEq] at hpush; rcases hpush with ⟨rfl, rfl⟩
    refine ⟨?_, by simp [coerceArr_length]⟩
    simp only [shapeSound, lenMatches, Bool.and_true, boxedArrWellTyped, List.all_append,
      List.all_cons, List.all_nil, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
    refine ⟨?_, widenPushElemTy_covers_got hw hv⟩
    apply coerceArr_wellTyped; intro p hp
    by_cases hany : oldTy = .any
    · rw [hEmptyAny hany] at hp; cases hp
    · exact widenPushElemTy_preserves_old hany hw (boxedArrWellTyped_elems ha p hp).2

/-! ## 4. End-to-End Bidirectional Array Expression Soundness -/
inductive ArrExpr where
  | emptyArr | arrLit (elemTy : Ty) (items : List RtVal) | var (idx : Nat)
  | push (recv : ArrExpr) (val : RtVal) (valTy : Ty) (allowMix : Bool)
  | ifElse (cond : Bool) (thenBr elseBr : ArrExpr)
  deriving Repr
def checkArrExpr (tenv : List ArrShape) (expected : Option Ty) : ArrExpr → Option ArrShape
  | .emptyArr => some (typeEmptyArr expected)
  | .arrLit et xs => if xs.all (fun x => valHasType x et) then some ⟨et, some xs.length⟩ else none
  | .var i => tenv[i]?
  | .push recv v vt allowMix =>
    match checkArrExpr tenv none recv with
    | none => none
    | some sr =>
      if sr.elemTy == .any && sr.staticLen != some 0 then none
      else match widenPushElemTy sr.elemTy vt allowMix with
        | none => none | some et2 => if valHasType v vt then some ⟨et2, none⟩ else none
  | .ifElse _ t e =>
    match checkArrExpr tenv expected t, checkArrExpr tenv expected e with
    | some st, some se => some (joinArrShapes st se) | _, _ => none
def evalArrExpr (renv : List BoxedArr) (tenv : List ArrShape)
    (expected : Option Ty) : ArrExpr → Option BoxedArr
  | .emptyArr => some ⟨[]⟩
  | .arrLit et xs =>
    if xs.all (fun x => valHasType x et) then some ⟨xs.map (fun x => (reprOf et, x))⟩ else none
  | .var i => renv[i]?
  | .push recv v vt allowMix =>
    match checkArrExpr tenv none recv, evalArrExpr renv tenv none recv with
    | some sr, some ra =>
      if sr.elemTy == .any && sr.staticLen != some 0 then none
      else if valHasType v vt then
        match execSoundPush ra sr.elemTy v vt allowMix with | some (res, _) => some res | none => none
      else none
    | _, _ => none
  | .ifElse c t e =>
    match checkArrExpr tenv expected t, checkArrExpr tenv expected e with
    | some st, some se =>
      let j := joinArrShapes st se
      if c then (evalArrExpr renv tenv expected t).map (fun a => coerceArr a j.elemTy)
      else (evalArrExpr renv tenv expected e).map (fun b => coerceArr b j.elemTy)
    | _, _ => none
structure EnvSound (renv : List BoxedArr) (tenv : List ArrShape) : Prop where
  lenEq : renv.length = tenv.length
  itemSound : ∀ i (h : i < tenv.length), shapeSound (renv[i]'(lenEq ▸ h)) tenv[i] = true

/-- End-to-End Bidirectional Contextual Empty-Array & Conditional `.push` Widening Soundness. -/
theorem evalArrExpr_sound {renv : List BoxedArr} {tenv : List ArrShape} (hEnv : EnvSound renv tenv) :
    ∀ (e : ArrExpr) (expected : Option Ty) (sh : ArrShape),
      checkArrExpr tenv expected e = some sh →
      ∃ res, evalArrExpr renv tenv expected e = some res ∧ shapeSound res sh = true := by
  intro e; induction e with
  | emptyArr =>
    intro exp sh hc; simp only [checkArrExpr, Option.some.injEq] at hc; subst hc
    exact ⟨⟨[]⟩, rfl, typeEmptyArr_sound exp⟩
  | arrLit et xs =>
    intro exp sh hc; simp only [checkArrExpr] at hc
    by_cases hall : xs.all (fun x => valHasType x et) = true
    · simp only [hall, ↓reduceIte, Option.some.injEq] at hc; subst hc
      refine ⟨⟨xs.map (fun x => (reprOf et, x))⟩, by simp [evalArrExpr, hall], ?_⟩
      simp only [shapeSound, boxedArrWellTyped, lenMatches, List.all_eq_true, List.mem_map,
        List.length_map, decide_true, Bool.and_true]
      rintro _ ⟨x, hx, rfl⟩; simp [List.all_eq_true.mp hall x hx]
    · simp [hall] at hc
  | var i =>
    intro exp sh hc; simp only [checkArrExpr] at hc
    by_cases hi : i < tenv.length
    · have hi' : i < renv.length := hEnv.lenEq ▸ hi
      simp only [List.getElem?_eq_getElem hi, Option.some.injEq] at hc; subst hc
      exact ⟨renv[i]'hi', by simp [evalArrExpr, List.getElem?_eq_getElem hi'], hEnv.itemSound i hi⟩
    · simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)] at hc
  | push recv v vt allowMix ih =>
    intro exp sh hc; simp only [checkArrExpr] at hc
    cases hr : checkArrExpr tenv none recv with
    | none => simp [hr] at hc
    | some sr =>
      simp only [hr] at hc
      by_cases hbad : (sr.elemTy == .any && sr.staticLen != some 0) = true
      · simp [hbad] at hc
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hc
        cases hw : widenPushElemTy sr.elemTy vt allowMix with
        | none => simp [hw] at hc
        | some et2 =>
          simp only [hw] at hc
          by_cases hvt : valHasType v vt = true
          · simp only [hvt, ↓reduceIte, Option.some.injEq] at hc; subst hc
            rcases ih none sr hr with ⟨ra, hra, hsound⟩
            have hwt := (Bool.and_eq_true _ _).mp hsound |>.1
            have hemp : sr.elemTy = .any → ra.elems = [] := by
              intro hany; apply shapeSound_empty_of_staticLen_zero hsound
              by_cases h0 : sr.staticLen = some 0
              · exact h0
              · exfalso; apply hbad; simp [hany, bne_iff_ne, h0]
            have hpush : execSoundPush ra sr.elemTy v vt allowMix =
                some (⟨(coerceArr ra et2).elems ++ [(reprOf et2, v)]⟩, ⟨et2, none⟩) := by
              simp [execSoundPush, hw]
            exact ⟨_, by simp [evalArrExpr, hr, hra, hbad, hvt, hpush],
              (execSoundPush_sound hwt hemp hvt hpush).1⟩
          · simp [hvt] at hc
  | ifElse c t e iht ihe =>
    intro exp sh hc; simp only [checkArrExpr] at hc
    cases ht : checkArrExpr tenv exp t with
    | none => simp [ht] at hc
    | some st =>
      cases he : checkArrExpr tenv exp e with
      | none => simp [ht, he] at hc
      | some se =>
        simp only [ht, he, Option.some.injEq] at hc; subst hc; cases c
        · rcases ihe exp se he with ⟨rb, hrb, hsb⟩
          exact ⟨_, by simp [evalArrExpr, ht, he, hrb], joinArrShapes_sound_right hsb⟩
        · rcases iht exp st ht with ⟨ra, hra, hsa⟩
          exact ⟨_, by simp [evalArrExpr, ht, he, hra], joinArrShapes_sound_left hsa⟩

/-! ## 5. Executable Counterexample & Negative-Control Refutation Theorems -/
theorem cex1_missing_len_guard_unsound_refinement :
    let sa : ArrShape := ⟨.any, none⟩; let sb : ArrShape := ⟨.scalar .int, some 1⟩
    let a  : BoxedArr := ⟨[(.boxedAny, .vStr 5)]⟩
    shapeSound a sa = true ∧ (buggyJoinDropAnyNoLenGuard sa sb).elemTy = .scalar .int ∧
    boxedArrWellTyped (coerceArr a (buggyJoinDropAnyNoLenGuard sa sb).elemTy)
      (buggyJoinDropAnyNoLenGuard sa sb).elemTy = false ∧
    shapeSound (coerceArr a (joinArrShapes sa sb).elemTy) (joinArrShapes sa sb) = true := by decide

theorem cex2_naive_union_poisons_else_empty_fallback :
    let st : ArrShape := ⟨.scalar .int, some 1⟩; let se : ArrShape := typeEmptyArr none
    (buggyJoinNaiveUnion st se).elemTy.isAnyFree = false ∧
    (joinArrShapes st se).elemTy = .scalar .int ∧
    (joinArrShapes st se).elemTy.isAnyFree = true := by decide

theorem cex3_push_widening_without_elem_coerce_corrupts_repr :
    let a0 : BoxedArr := ⟨[(.flatScalar, .vInt 7)]⟩; let et0 : Ty := .scalar .int
    let vt : Ty := .scalar (.atom 1); let want : Ty := .union et0 vt
    (match buggyPushNoCoerce a0 et0 (.vAtom 1) vt true with
     | some (aBad, shBad) => shBad.elemTy == want && !boxedArrWellTyped aBad shBad.elemTy
     | none => false) = true ∧
    (match execSoundPush a0 et0 (.vAtom 1) vt true with
     | some (aOk, shOk) => shOk.elemTy == want && shapeSound aOk shOk
     | none => false) = true := by decide

theorem cex4_unchecked_multi_non_atom_widening_breaks_layout :
    let oldTy : Ty := .union (.scalar .int) (.scalar (.atom 1)); let gotTy : Ty := .scalar .str
    multiNonAtom oldTy = false ∧ multiNonAtom (buggyWidenNoMultiNonAtomGuard oldTy gotTy) = true ∧
    widenPushElemTy oldTy gotTy true = none := by decide

theorem cex5_end_to_end_conditional_push_and_else_empty :
    let p := ArrExpr.push (.push .emptyArr (.vInt 10) (.scalar .int) true)
      (.vAtom 1) (.scalar (.atom 1)) true
    let eT : ArrExpr := .ifElse true p .emptyArr; let eF : ArrExpr := .ifElse false p .emptyArr
    let wantTy : Ty := .union (.scalar .int) (.scalar (.atom 1)); let xsTy : Ty := .scalar (.atom 0)
    let eCond : ArrExpr := .ifElse false
      (.push (.var 0) (.vAtom 1) (.scalar (.atom 1)) true)
      (.push (.var 0) (.vAtom 2) (.scalar (.atom 2)) true)
    let wantCond : Ty := .union (.union xsTy (.scalar (.atom 1))) (.union xsTy (.scalar (.atom 2)))
    checkArrExpr [] none eT = some ⟨wantTy, none⟩ ∧
    checkArrExpr [] none eF = some ⟨wantTy, none⟩ ∧
    (match evalArrExpr [] [] none eT with
     | some r => shapeSound r ⟨wantTy, none⟩ && decide (r.elems.length = 2) | none => false) = true ∧
    (match evalArrExpr [] [] none eF with
     | some r => shapeSound r ⟨wantTy, none⟩ && decide (r.elems.length = 0) | none => false) = true ∧
    checkArrExpr [⟨xsTy, some 1⟩] none eCond = some ⟨wantCond, none⟩ ∧
    (match evalArrExpr [⟨[(.singleTagged, .vAtom 0)]⟩] [⟨xsTy, some 1⟩] none eCond with
     | some r => shapeSound r ⟨wantCond, none⟩ && decide (r.elems.length = 2)
     | none => false) = true := by decide

end ZedVerify.GenieZed006_027ContextualArrayJoinSound
