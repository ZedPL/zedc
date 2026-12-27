/-
  Wave 109 — Zero-Trust Lean 4 Formal Proof (`w109_44_W109MonoGenericFiniteSubtermSound`)
  Repository: ZedPL/zedc — Module: verify/lean/W109MonoGenericFiniteSubtermSound.lean
  Formally proves monomorphized generic struct instantiation termination (finite-subterm
  active-stack bound rejecting polymorphic recursion `Box(Box(T))` while admitting finite
  self-recursion `Node(T)`), and pointer-shape deduplication ABI layout soundness & static
  type-safety preservation, matching `zed/selfhost/check/mono_unboxed/mono_struct_specialize.zed`.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W109MonoGenericFiniteSubtermSound.lean
-/
namespace ZedVerify.W109MonoGenericFiniteSubtermSound

/-! ## Section 1: Concrete `S1Type`, Parameterized `MonoTypeExpr`, and Structural Depth -/
inductive S1Type where
  | int | bool | f64 | floatW (w : String) | rat | unit | void | str
  | atom (nm : String) | atomVal (nm : String) (payload : S1Type)
  | structTy (name : String) | array (elem : S1Type) | set (elem : S1Type)
  | map (k v : S1Type) | union (members : List S1Type) | any
  deriving Repr
inductive MonoTypeExpr where
  | concrete (ty : S1Type) | param (nm : String)
  | genericApp (base : String) (args : List MonoTypeExpr)
  | arrayOf (elem : MonoTypeExpr) | unionOf (members : List MonoTypeExpr)
  deriving Repr
def MONO_MAX_DEPTH : Nat := 16
mutual
  def exprDepth : MonoTypeExpr → Nat
    | .concrete _ | .param _ => 0 | .arrayOf e => 1 + exprDepth e
    | .genericApp _ xs | .unionOf xs => 1 + maxExprDepth xs
  def maxExprDepth : List MonoTypeExpr → Nat
    | [] => 0 | x :: xs => max (exprDepth x) (maxExprDepth xs)
end
theorem mem_le_maxExprDepth : ∀ (xs : List MonoTypeExpr) (x : MonoTypeExpr),
    x ∈ xs → exprDepth x ≤ maxExprDepth xs
  | [], _, h => nomatch h
  | _ :: ys, x, h => by
      simp only [maxExprDepth]; cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ hm => exact Nat.le_trans (mem_le_maxExprDepth ys x hm) (Nat.le_max_right _ _)
theorem exprDepth_genericApp_gt_arg (base : String) (xs : List MonoTypeExpr) (x : MonoTypeExpr)
    (hx : x ∈ xs) : exprDepth x < exprDepth (.genericApp base xs) := by
  simp only [exprDepth]; have hle := mem_le_maxExprDepth xs x hx; omega

/-! ## Section 2: Deterministic Mangling and Active-Stack Finite-Subterm Guard -/
mutual
  def mangleS1 : S1Type → String
    | .int => "int" | .bool => "bool" | .f64 => "f64" | .floatW w => w
    | .rat => "rat" | .unit => "unit" | .void => "void" | .str => "Utf8String"
    | .atom nm => "atom_" ++ nm | .atomVal nm p => "atom_" ++ nm ++ "_" ++ mangleS1 p
    | .structTy nm => nm | .array e => "arr_" ++ mangleS1 e | .set e => "set_" ++ mangleS1 e
    | .map k v => "map_" ++ mangleS1 k ++ "_" ++ mangleS1 v
    | .union ms => "un_" ++ mangleS1List ms | .any => "any"
  def mangleS1List : List S1Type → String
    | [] => "" | [x] => mangleS1 x | x :: xs => mangleS1 x ++ "_" ++ mangleS1List xs
end
mutual
  def mangleExpr : MonoTypeExpr → String
    | .concrete ty => mangleS1 ty | .param p => "P_" ++ p | .genericApp base [] => base
    | .genericApp base args => base ++ "__" ++ mangleExprList "__" args
    | .arrayOf e => "arr_" ++ mangleExpr e | .unionOf ms => "un_" ++ mangleExprList "_" ms
  def mangleExprList (sep : String) : List MonoTypeExpr → String
    | [] => "" | [x] => mangleExpr x | x :: xs => mangleExpr x ++ sep ++ mangleExprList sep xs
end
structure MonoStructKey where
  baseName : String
  typeArgs : List MonoTypeExpr
  deriving Repr
def monoMangleKey (k : MonoStructKey) : String := mangleExpr (.genericApp k.baseName k.typeArgs)
structure ActiveFrame where
  baseName : String
  mangledName : String
  argDepth : Nat
  deriving DecidableEq, Repr
inductive ActiveSt where | fresh | selfCycle | nonFinite deriving DecidableEq, Repr
/-- Active-stack finite-subterm guard matching `check_active` in `mono_struct_specialize.zed`. -/
def checkActive : List ActiveFrame → String → String → Nat → ActiveSt
  | [], _, _, _ => .fresh
  | fr :: rest, base, mg, ad =>
      if fr.mangledName == mg then .selfCycle
      else if fr.baseName == base && ad > fr.argDepth then .nonFinite
      else checkActive rest base mg ad
theorem checkActive_head_selfCycle (fr : ActiveFrame) (rest : List ActiveFrame)
    (base mg : String) (ad : Nat) (h : fr.mangledName = mg) :
    checkActive (fr :: rest) base mg ad = .selfCycle := by simp [checkActive, h]
theorem checkActive_head_nonFinite (fr : ActiveFrame) (rest : List ActiveFrame)
    (base mg : String) (ad : Nat) (hne : fr.mangledName ≠ mg) (hbase : fr.baseName = base)
    (hgt : ad > fr.argDepth) : checkActive (fr :: rest) base mg ad = .nonFinite := by
  simp [checkActive, beq_false_of_ne hne, hbase, hgt]
theorem checkActive_fresh_inv :
    ∀ (act : List ActiveFrame) (base mg : String) (ad : Nat),
      checkActive act base mg ad = .fresh →
      ∀ fr ∈ act, fr.mangledName ≠ mg ∧ (fr.baseName = base → ad ≤ fr.argDepth)
  | [], _, _, _, _, _, hmem => nomatch hmem
  | fr :: rest, base, mg, ad, hfresh, fr', hmem => by
      simp only [checkActive] at hfresh
      by_cases h1 : (fr.mangledName == mg) = true
      · simp [h1] at hfresh
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hfresh
        by_cases h2 : (fr.baseName == base && decide (ad > fr.argDepth)) = true
        · simp [h2] at hfresh
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hfresh
          cases hmem with
          | head =>
              refine ⟨fun heq => h1 (by simp [heq]), fun hbase => ?_⟩
              by_cases hgt : ad > fr.argDepth
              · exact absurd (by simp [hbase, hgt]) h2
              · omega
          | tail _ ht => exact checkActive_fresh_inv rest base mg ad hfresh fr' ht
inductive ActiveStackWF : List ActiveFrame → Prop where
  | nil : ActiveStackWF []
  | cons {fr : ActiveFrame} {rest : List ActiveFrame} (hbound : fr.argDepth ≤ MONO_MAX_DEPTH)
      (huniq : ∀ prev ∈ rest, prev.mangledName ≠ fr.mangledName)
      (hmono : ∀ prev ∈ rest, prev.baseName = fr.baseName → fr.argDepth ≤ prev.argDepth)
      (hrest : ActiveStackWF rest) : ActiveStackWF (fr :: rest)
theorem activeStackWF_push (act : List ActiveFrame) (base mg : String) (ad : Nat)
    (hwf : ActiveStackWF act) (hbound : ad ≤ MONO_MAX_DEPTH)
    (hfresh : checkActive act base mg ad = .fresh) :
    ActiveStackWF ({ baseName := base, mangledName := mg, argDepth := ad } :: act) :=
  ActiveStackWF.cons hbound (fun fr h => (checkActive_fresh_inv act base mg ad hfresh fr h).1)
    (fun fr h => (checkActive_fresh_inv act base mg ad hfresh fr h).2) hwf

/-! ## Section 3: Pointer-Shape Deduplication, ABI Layout Soundness, and Cache Invariants -/
inductive RuntimeShapeToken where
  | i64 | i1 | f64 | floatW (w : String) | rat | unit | tagged | any | ptr
  deriving DecidableEq, Repr
def s1RuntimeShapeToken : S1Type → RuntimeShapeToken
  | .int => .i64 | .bool => .i1 | .f64 => .f64 | .floatW w => .floatW w
  | .rat => .rat | .unit | .void => .unit | .atom _ | .atomVal _ _ | .union _ => .tagged
  | .any => .any | .str | .structTy _ | .array _ | .set _ | .map _ _ => .ptr
structure RuntimeShapeKey where
  baseName : String
  fieldTokens : List RuntimeShapeToken
  deriving DecidableEq, Repr
def monoRuntimeShapeKey (baseName : String) (fieldTypes : List S1Type) : RuntimeShapeKey :=
  ⟨baseName, fieldTypes.map s1RuntimeShapeToken⟩
def tokenSizeBytes : RuntimeShapeToken → Nat
  | .i64 | .f64 | .ptr => 8 | .i1 => 1 | .floatW "f32" => 4 | .floatW "f16" => 2
  | .floatW _ => 8 | .rat | .tagged | .any => 16 | .unit => 0
def tokenAlignBytes : RuntimeShapeToken → Nat
  | .i1 | .unit => 1 | .floatW "f32" => 4 | .floatW "f16" => 2 | _ => 8
def tokenIsRcManaged : RuntimeShapeToken → Bool | .ptr | .tagged | .any => true | _ => false
def alignUp (off a : Nat) : Nat := if a == 0 then off else ((off + a - 1) / a) * a
theorem tokenAlignBytes_pos (tok : RuntimeShapeToken) : 0 < tokenAlignBytes tok := by
  cases tok with | floatW _ => unfold tokenAlignBytes; split <;> omega | _ => simp [tokenAlignBytes]
structure FieldAbiSlot where
  offset : Nat
  size : Nat
  align : Nat
  isRc : Bool
  deriving DecidableEq, Repr
structure StructAbiLayout where
  slots : List FieldAbiSlot
  totalSize : Nat
  structAlign : Nat
  deriving DecidableEq, Repr
def layoutFieldsAux (curOff curAlign : Nat) : List RuntimeShapeToken → StructAbiLayout
  | [] => ⟨[], alignUp curOff curAlign, curAlign⟩
  | tok :: rest =>
      let a := tokenAlignBytes tok; let sz := tokenSizeBytes tok; let off := alignUp curOff a
      let tail := layoutFieldsAux (off + sz) (max curAlign a) rest
      ⟨⟨off, sz, a, tokenIsRcManaged tok⟩ :: tail.slots, tail.totalSize, tail.structAlign⟩
def computeStructAbiLayout (tokens : List RuntimeShapeToken) : StructAbiLayout := layoutFieldsAux 0 1 tokens
structure SpecializedStruct where
  baseName : String
  mangledName : String
  fields : List String
  fieldTypes : List S1Type
  runtimeShapeKey : RuntimeShapeKey
  deriving Repr
def abiLayoutOf (sp : SpecializedStruct) : StructAbiLayout :=
  computeStructAbiLayout (sp.fieldTypes.map s1RuntimeShapeToken)
def ShapeKeyConsistent (sp : SpecializedStruct) : Prop :=
  sp.runtimeShapeKey = monoRuntimeShapeKey sp.baseName sp.fieldTypes
/-- **Layout Soundness**: equal `runtimeShapeKey`s guarantee identical `baseName`, field count, and `StructAbiLayout`. -/
theorem dedup_preserves_abi_layout (sp1 sp2 : SpecializedStruct)
    (hc1 : ShapeKeyConsistent sp1) (hc2 : ShapeKeyConsistent sp2)
    (hkey : sp1.runtimeShapeKey = sp2.runtimeShapeKey) :
    sp1.baseName = sp2.baseName ∧ sp1.fieldTypes.length = sp2.fieldTypes.length ∧
    abiLayoutOf sp1 = abiLayoutOf sp2 := by
  have hmk : monoRuntimeShapeKey sp1.baseName sp1.fieldTypes =
             monoRuntimeShapeKey sp2.baseName sp2.fieldTypes := by rw [← hc1, ← hc2]; exact hkey
  simp only [monoRuntimeShapeKey, RuntimeShapeKey.mk.injEq] at hmk
  rcases hmk with ⟨hbase, htoks⟩
  have hlen : sp1.fieldTypes.length = sp2.fieldTypes.length := by
    have h1 := congrArg List.length htoks; simp only [List.length_map] at h1; exact h1
  exact ⟨hbase, hlen, by simp only [abiLayoutOf, htoks]⟩
theorem rc_heap_types_uniform_ptr_shape (nm : String) (e k v : S1Type) :
    s1RuntimeShapeToken .str = .ptr ∧ s1RuntimeShapeToken (.structTy nm) = .ptr ∧
    s1RuntimeShapeToken (.array e) = .ptr ∧ s1RuntimeShapeToken (.set e) = .ptr ∧
    s1RuntimeShapeToken (.map k v) = .ptr ∧
    tokenSizeBytes .ptr = 8 ∧ tokenAlignBytes .ptr = 8 ∧ tokenIsRcManaged .ptr = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
def assocGet [DecidableEq κ] : List (κ × ν) → κ → Option ν
  | [], _ => none | (k', v') :: rest, k => if k' = k then some v' else assocGet rest k
def assocSet [DecidableEq κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' = k then (k, v) :: rest else (k', v') :: assocSet rest k v
theorem assocGet_set_eq [DecidableEq κ] (m : List (κ × ν)) (k : κ) (v : ν) :
    assocGet (assocSet m k v) k = some v := by
  induction m with
  | nil => simp [assocSet, assocGet]
  | cons hd tl ih => rcases hd with ⟨k', v'⟩; by_cases h : k' = k <;> simp [assocSet, assocGet, h, ih]
theorem assocGet_set_ne [DecidableEq κ] (m : List (κ × ν)) (k k2 : κ) (v : ν) (hne : k2 ≠ k) :
    assocGet (assocSet m k v) k2 = assocGet m k2 := by
  induction m with
  | nil => simp [assocSet, assocGet, Ne.symm hne]
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩; by_cases h1 : k' = k
      · subst h1; simp [assocSet, assocGet, Ne.symm hne]
      · by_cases h2 : k' = k2
        · subst h2; simp [assocSet, assocGet, h1]
        · simp [assocSet, assocGet, h1, h2, ih]
private theorem assocSet_length_of_none [DecidableEq κ] (m : List (κ × ν)) (k : κ) (v : ν)
    (hnone : assocGet m k = none) : (assocSet m k v).length = m.length + 1 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩; by_cases h : k' = k
      · simp [assocGet, h] at hnone
      · simp only [assocGet, h, ↓reduceIte] at hnone
        simp only [assocSet, h, ↓reduceIte, List.length_cons]; rw [ih hnone]
structure MonoCache where
  specs : List (String × SpecializedStruct)
  shapeToCanon : List (RuntimeShapeKey × String)
  shapeCount : Nat
  deriving Repr
def monoCacheEmpty : MonoCache := ⟨[], [], 0⟩
def monoCacheCanonicalFor (c : MonoCache) (mg : String) : Option String :=
  match assocGet c.specs mg with | none => none | some sp => assocGet c.shapeToCanon sp.runtimeShapeKey
def cacheInsert (c : MonoCache) (sp : SpecializedStruct) : MonoCache :=
  let s1 := assocSet c.specs sp.mangledName sp
  match assocGet c.shapeToCanon sp.runtimeShapeKey with
  | none => ⟨s1, assocSet c.shapeToCanon sp.runtimeShapeKey sp.mangledName, c.shapeCount + 1⟩
  | some _ => { c with specs := s1 }
structure MonoCacheWF (c : MonoCache) : Prop where
  specsValid : ∀ mg sp, assocGet c.specs mg = some sp → sp.mangledName = mg ∧ ShapeKeyConsistent sp
  canonKeyMatch : ∀ sk cmg, assocGet c.shapeToCanon sk = some cmg →
    ∃ csp, assocGet c.specs cmg = some csp ∧ csp.runtimeShapeKey = sk
  specsHaveCanon : ∀ mg sp, assocGet c.specs mg = some sp →
    ∃ cmg, assocGet c.shapeToCanon sp.runtimeShapeKey = some cmg
  shapeCountEq : c.shapeCount = c.shapeToCanon.length
theorem monoCacheEmpty_wf : MonoCacheWF monoCacheEmpty where
  specsValid := by intro _ _ h; simp [monoCacheEmpty, assocGet] at h
  canonKeyMatch := by intro _ _ h; simp [monoCacheEmpty, assocGet] at h
  specsHaveCanon := by intro _ _ h; simp [monoCacheEmpty, assocGet] at h
  shapeCountEq := rfl
theorem cacheInsert_preserves_wf (c : MonoCache) (sp : SpecializedStruct)
    (hwf : MonoCacheWF c) (hcons : ShapeKeyConsistent sp)
    (hfresh : assocGet c.specs sp.mangledName = none) : MonoCacheWF (cacheInsert c sp) := by
  have hspecs : ∀ mg sp', assocGet (assocSet c.specs sp.mangledName sp) mg = some sp' →
      sp'.mangledName = mg ∧ ShapeKeyConsistent sp' := by
    intro mg sp' hget; by_cases heq : mg = sp.mangledName
    · subst heq; rw [assocGet_set_eq] at hget; injection hget with h; subst h; exact ⟨rfl, hcons⟩
    · rw [assocGet_set_ne _ _ _ _ heq] at hget; exact hwf.specsValid mg sp' hget
  unfold cacheInsert
  cases hsh : assocGet c.shapeToCanon sp.runtimeShapeKey with
  | none =>
      refine ⟨hspecs, ?_, ?_, by simp only [hwf.shapeCountEq, assocSet_length_of_none _ _ _ hsh]⟩
      · intro sk cmg hget; by_cases heq : sk = sp.runtimeShapeKey
        · subst heq; rw [assocGet_set_eq] at hget; injection hget with h; subst h
          exact ⟨sp, assocGet_set_eq _ _ _, rfl⟩
        · rw [assocGet_set_ne _ _ _ _ heq] at hget
          rcases hwf.canonKeyMatch sk cmg hget with ⟨csp, hcs, hkey⟩
          have hne : cmg ≠ sp.mangledName := fun hs => by rw [hs, hfresh] at hcs; cases hcs
          exact ⟨csp, by rw [assocGet_set_ne _ _ _ _ hne]; exact hcs, hkey⟩
      · intro mg sp' hget; by_cases heq : mg = sp.mangledName
        · subst heq; rw [assocGet_set_eq] at hget; injection hget with h; subst h
          exact ⟨sp.mangledName, assocGet_set_eq _ _ _⟩
        · rw [assocGet_set_ne _ _ _ _ heq] at hget
          rcases hwf.specsHaveCanon mg sp' hget with ⟨cmg, hcm⟩
          have hne : sp'.runtimeShapeKey ≠ sp.runtimeShapeKey := fun hs => by rw [hs, hsh] at hcm; cases hcm
          exact ⟨cmg, by rw [assocGet_set_ne _ _ _ _ hne]; exact hcm⟩
  | some existingCanon =>
      refine ⟨hspecs, ?_, ?_, hwf.shapeCountEq⟩
      · intro sk cmg hget
        rcases hwf.canonKeyMatch sk cmg hget with ⟨csp, hcs, hkey⟩
        have hne : cmg ≠ sp.mangledName := fun hs => by rw [hs, hfresh] at hcs; cases hcs
        exact ⟨csp, by rw [assocGet_set_ne _ _ _ _ hne]; exact hcs, hkey⟩
      · intro mg sp' hget; by_cases heq : mg = sp.mangledName
        · subst heq; rw [assocGet_set_eq] at hget; injection hget with h; subst h
          exact ⟨existingCanon, hsh⟩
        · rw [assocGet_set_ne _ _ _ _ heq] at hget; exact hwf.specsHaveCanon mg sp' hget
theorem monoCache_canon_same_abi (c : MonoCache) (hwf : MonoCacheWF c)
    (mg : String) (sp : SpecializedStruct) (hsp : assocGet c.specs mg = some sp) :
    ∃ canonMg canonSp, monoCacheCanonicalFor c mg = some canonMg ∧
      assocGet c.specs canonMg = some canonSp ∧ abiLayoutOf sp = abiLayoutOf canonSp := by
  rcases hwf.specsHaveCanon mg sp hsp with ⟨cmg, hcm⟩
  rcases hwf.canonKeyMatch sp.runtimeShapeKey cmg hcm with ⟨csp, hcs, hkey⟩
  exact ⟨cmg, csp, by simp [monoCacheCanonicalFor, hsp, hcm], hcs,
    (dedup_preserves_abi_layout sp csp (hwf.specsValid mg sp hsp).2
      (hwf.specsValid cmg csp hcs).2 hkey.symm).2.2⟩

/-! ## Section 4: Total Specializer, Polymorphic Recursion Rejection & Self-Recursion Admission -/
structure GenericStructDef where
  name : String
  typeParams : List String
  fields : List String
  fieldTypes : List MonoTypeExpr
  deriving Repr
inductive MonoErr where
  | errUnknownGeneric (name : String) | errArity (name : String) (expected got : Nat)
  | errTypeMismatch (label expected got : String) | errNonFinite (mangled : String) (depth : Nat)
  deriving DecidableEq, Repr
def monoErrCode : MonoErr → String
  | .errUnknownGeneric _ => "E_GENERIC_UNKNOWN" | .errArity _ _ _ => "E_GENERIC_ARITY"
  | .errTypeMismatch _ _ _ => "E_TYPE_MISMATCH" | .errNonFinite _ _ => "E_GENERIC_NONFINITE"
abbrev MonoRegistry := List (String × GenericStructDef)
abbrev SubstMap := List (String × MonoTypeExpr)
def buildSubst : List String → List MonoTypeExpr → SubstMap
  | p :: ps, a :: as => (p, a) :: buildSubst ps as | _, _ => []
mutual
  def substExpr (s : SubstMap) : MonoTypeExpr → MonoTypeExpr
    | .concrete ty => .concrete ty | .param nm => (assocGet s nm).getD (.param nm)
    | .arrayOf e => .arrayOf (substExpr s e)
    | .genericApp b xs => .genericApp b (substExprList s xs)
    | .unionOf ms => .unionOf (substExprList s ms)
  def substExprList (s : SubstMap) : List MonoTypeExpr → List MonoTypeExpr
    | [] => [] | x :: xs => substExpr s x :: substExprList s xs
end
mutual
  /-- Total, structurally terminating monomorphizer (`fuel = MONO_MAX_DEPTH + 1 - d`). -/
  def specializeInner (reg : MonoRegistry) (c : MonoCache) (act : List ActiveFrame)
      (key : MonoStructKey) (d : Nat) : Nat → Except MonoErr (SpecializedStruct × MonoCache)
    | 0 => .error (.errNonFinite (monoMangleKey key) d)
    | fuel + 1 =>
        let mg := monoMangleKey key; let ad := maxExprDepth key.typeArgs
        if d > MONO_MAX_DEPTH || ad > MONO_MAX_DEPTH then .error (.errNonFinite mg d)
        else match assocGet c.specs mg with
          | some cached => .ok (cached, c)
          | none => match assocGet reg key.baseName with
              | none => .error (.errUnknownGeneric key.baseName)
              | some defn =>
                  if key.typeArgs.length != defn.typeParams.length then
                    .error (.errArity key.baseName defn.typeParams.length key.typeArgs.length)
                  else match checkActive act key.baseName mg ad with
                    | .nonFinite => .error (.errNonFinite mg d)
                    | .selfCycle => .ok (⟨key.baseName, mg, [], [], ⟨key.baseName, []⟩⟩, c)
                    | .fresh =>
                        let s := buildSubst defn.typeParams key.typeArgs
                        match lowerList reg c (⟨key.baseName, mg, ad⟩ :: act)
                            (substExprList s defn.fieldTypes) (d + 1) fuel with
                        | .error e => .error e
                        | .ok (ftys, c1) =>
                            let sp : SpecializedStruct :=
                              ⟨key.baseName, mg, defn.fields, ftys, monoRuntimeShapeKey key.baseName ftys⟩
                            .ok (sp, cacheInsert c1 sp)
  def lowerExpr (reg : MonoRegistry) (c : MonoCache) (act : List ActiveFrame)
      (ex : MonoTypeExpr) (d : Nat) : Nat → Except MonoErr (S1Type × MonoCache)
    | 0 => .error (.errNonFinite (mangleExpr ex) d)
    | fuel + 1 =>
        if d > MONO_MAX_DEPTH then .error (.errNonFinite (mangleExpr ex) d)
        else match ex with
          | .concrete ty => .ok (ty, c) | .param nm => .error (.errUnknownGeneric nm)
          | .arrayOf e => (lowerExpr reg c act e (d + 1) fuel).map fun (t, c1) => (.array t, c1)
          | .unionOf ms => (lowerList reg c act ms (d + 1) fuel).map fun (ts, c1) => (.union ts, c1)
          | .genericApp b args =>
              (specializeInner reg c act ⟨b, args⟩ (d + 1) fuel).map fun (sp, c1) => (.structTy sp.mangledName, c1)
  def lowerList (reg : MonoRegistry) (c : MonoCache) (act : List ActiveFrame)
      (xs : List MonoTypeExpr) (d fuel : Nat) : Except MonoErr (List S1Type × MonoCache) :=
    match xs with
    | [] => .ok ([], c)
    | x :: rest => match lowerExpr reg c act x d fuel with
        | .error e => .error e
        | .ok (ty, c1) => (lowerList reg c1 act rest d fuel).map fun (tys, c2) => (ty :: tys, c2)
end
def monoSpecializeStruct (reg : MonoRegistry) (c : MonoCache) (key : MonoStructKey) :
    Except MonoErr (SpecializedStruct × MonoCache) := specializeInner reg c [] key 0 (MONO_MAX_DEPTH + 1)
def testReg : MonoRegistry :=
  [ ("Handle", ⟨"Handle", ["T"], ["id", "value"], [.concrete .int, .param "T"]⟩),
    ("Box",    ⟨"Box", ["T"], ["inner"], [.genericApp "Box" [.genericApp "Box" [.param "T"]]]⟩),
    ("Node",   ⟨"Node", ["T"], ["head", "next"],
                [.param "T", .unionOf [.genericApp "Node" [.param "T"], .concrete (.atom "none")]]⟩) ]
private theorem box_mangled_ne (s : String) : s ≠ "Box__" ++ s := by
  intro h; have hl := congrArg String.length h; have h1 : "Box__".length = 5 := rfl
  simp only [String.length_append] at hl; omega
/-- **Universal Polymorphic Recursion Rejection**: for EVERY `t : S1Type`, `Box(t)` is rejected
    immediately at depth 2 by `checkActive` with `E_GENERIC_NONFINITE`. -/
theorem box_polymorphic_recursion_rejected (t : S1Type) :
    monoSpecializeStruct testReg monoCacheEmpty ⟨"Box", [.concrete t]⟩ =
      .error (.errNonFinite ("Box" ++ "__" ++ ("Box" ++ "__" ++ mangleS1 t)) 2) ∧
    monoErrCode (.errNonFinite ("Box" ++ "__" ++ ("Box" ++ "__" ++ mangleS1 t)) 2) = "E_GENERIC_NONFINITE" := by
  refine ⟨?_, rfl⟩; have hne := box_mangled_ne (mangleS1 t)
  simp [monoSpecializeStruct, MONO_MAX_DEPTH, specializeInner, lowerList, lowerExpr,
    monoMangleKey, mangleExpr, mangleExprList, maxExprDepth, exprDepth, testReg, monoCacheEmpty,
    assocGet, buildSubst, substExprList, substExpr, checkActive, Except.map, hne]
/-- **Universal Finite Self-Recursion Admission**: for EVERY `t : S1Type`, `Node(t)` hits
    `.selfCycle` in O(1) and succeeds with exact cyclic field types and consistent shape key. -/
theorem node_finite_self_recursion_admitted (t : S1Type) :
    ∃ sp c',
      monoSpecializeStruct testReg monoCacheEmpty ⟨"Node", [.concrete t]⟩ = .ok (sp, c') ∧
      sp.mangledName = "Node" ++ "__" ++ mangleS1 t ∧
      sp.fieldTypes = [t, .union [.structTy ("Node" ++ "__" ++ mangleS1 t), .atom "none"]] ∧
      ShapeKeyConsistent sp := by
  simp [monoSpecializeStruct, MONO_MAX_DEPTH, specializeInner, lowerList, lowerExpr,
    monoMangleKey, mangleExpr, mangleExprList, maxExprDepth, exprDepth, testReg, monoCacheEmpty,
    assocGet, buildSubst, substExprList, substExpr, checkActive, Except.map, ShapeKeyConsistent]

/-! ## Section 5: Static Type Safety Preservation under Pointer-Shape Deduplication -/
mutual
  def s1Eq : S1Type → S1Type → Bool
    | .int, .int | .bool, .bool | .f64, .f64 | .rat, .rat
    | .unit, .unit | .void, .void | .str, .str | .any, .any => true
    | .floatW a, .floatW b | .atom a, .atom b | .structTy a, .structTy b => a == b
    | .atomVal n1 p1, .atomVal n2 p2 => n1 == n2 && s1Eq p1 p2
    | .array a, .array b | .set a, .set b => s1Eq a b
    | .map k1 v1, .map k2 v2 => s1Eq k1 k2 && s1Eq v1 v2
    | .union xs, .union ys => s1EqList xs ys | _, _ => false
  def s1EqList : List S1Type → List S1Type → Bool
    | [], [] => true | x :: xs, y :: ys => s1Eq x y && s1EqList xs ys | _, _ => false
end
def s1Assignable (got expected : S1Type) : Bool := match expected with | .any => true | _ => s1Eq got expected
def checkArgsAux (ctx : String) : List S1Type → List S1Type → Except MonoErr Unit
  | [], [] => .ok ()
  | e :: es, g :: gs => if s1Assignable g e then checkArgsAux ctx es gs
      else .error (.errTypeMismatch ctx (mangleS1 e) (mangleS1 g))
  | es, gs => .error (.errArity ctx es.length gs.length)
def monoCheckCtorArgs (sp : SpecializedStruct) (argTypes : List S1Type) : Except MonoErr Unit :=
  if argTypes.length != sp.fieldTypes.length then .error (.errArity sp.mangledName sp.fieldTypes.length argTypes.length)
  else checkArgsAux sp.mangledName sp.fieldTypes argTypes
theorem checkArgsAux_ok_iff (ctx : String) :
    ∀ (es gs : List S1Type), checkArgsAux ctx es gs = .ok () ↔
      es.length = gs.length ∧ ∀ i (hi : i < es.length) (hg : i < gs.length), s1Assignable gs[i] es[i] = true
  | [], [] => by simp [checkArgsAux]
  | [], _ :: _ => by simp [checkArgsAux]
  | _ :: _, [] => by simp [checkArgsAux]
  | e :: es, g :: gs => by
      simp only [checkArgsAux]; constructor
      · intro h; by_cases ha : s1Assignable g e = true
        · simp only [ha, ↓reduceIte] at h
          rcases (checkArgsAux_ok_iff ctx es gs).mp h with ⟨hlen, hall⟩
          refine ⟨by simp [hlen], fun i hi hg => ?_⟩
          cases i with | zero => exact ha | succ k => simp only [List.length_cons] at hi hg; exact hall k (by omega) (by omega)
        · simp [ha] at h
      · rintro ⟨hlen, hall⟩; have h0 : s1Assignable g e = true := hall 0 (by simp) (by simp)
        simp only [h0, ↓reduceIte]
        exact (checkArgsAux_ok_iff ctx es gs).mpr ⟨by simpa using hlen, fun k hk1 hk2 =>
          hall (k + 1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)⟩
/-- Pointer-shape deduplication witness: `Handle(Utf8String)`, `Handle(Player)`, `Handle([int])`
    deduplicate to 1 canonical shape (`Handle(i64, ptr)`) with identical `StructAbiLayout`, remain
    distinct from `Handle(int)` and `Handle(f64)`, and reject cross-type constructor confusion. -/
theorem handle_ptr_dedup_sound_and_type_safe :
    let sStr : SpecializedStruct := ⟨"Handle", "Handle__Utf8String", ["id", "value"], [.int, .str], ⟨"Handle", [.i64, .ptr]⟩⟩
    let sPly : SpecializedStruct := ⟨"Handle", "Handle__Player", ["id", "value"], [.int, .structTy "Player"], ⟨"Handle", [.i64, .ptr]⟩⟩
    let sArr : SpecializedStruct := ⟨"Handle", "Handle__arr_int", ["id", "value"], [.int, .array .int], ⟨"Handle", [.i64, .ptr]⟩⟩
    let sInt : SpecializedStruct := ⟨"Handle", "Handle__int", ["id", "value"], [.int, .int], ⟨"Handle", [.i64, .i64]⟩⟩
    let sF64 : SpecializedStruct := ⟨"Handle", "Handle__f64", ["id", "value"], [.int, .f64], ⟨"Handle", [.i64, .f64]⟩⟩
    let c1 := cacheInsert monoCacheEmpty sStr; let c2 := cacheInsert c1 sPly
    let c3 := cacheInsert c2 sArr; let c4 := cacheInsert c3 sInt; let c5 := cacheInsert c4 sF64
    monoSpecializeStruct testReg monoCacheEmpty ⟨"Handle", [.concrete .str]⟩ = .ok (sStr, c1) ∧
    monoSpecializeStruct testReg c1 ⟨"Handle", [.concrete (.structTy "Player")]⟩ = .ok (sPly, c2) ∧
    monoSpecializeStruct testReg c2 ⟨"Handle", [.arrayOf (.concrete .int)]⟩ = .ok (sArr, c3) ∧
    monoSpecializeStruct testReg c3 ⟨"Handle", [.concrete .int]⟩ = .ok (sInt, c4) ∧
    monoSpecializeStruct testReg c4 ⟨"Handle", [.concrete .f64]⟩ = .ok (sF64, c5) ∧
    abiLayoutOf sStr = abiLayoutOf sPly ∧ abiLayoutOf sPly = abiLayoutOf sArr ∧
    c3.shapeCount = 1 ∧ c5.shapeCount = 3 ∧
    monoCacheCanonicalFor c3 "Handle__Player" = some "Handle__Utf8String" ∧
    monoCacheCanonicalFor c3 "Handle__arr_int" = some "Handle__Utf8String" ∧
    sInt.runtimeShapeKey ≠ sStr.runtimeShapeKey ∧ sF64.runtimeShapeKey ≠ sStr.runtimeShapeKey ∧
    monoCheckCtorArgs sPly [.int, .structTy "Player"] = .ok () ∧
    monoCheckCtorArgs sPly [.int, .str] = .error (.errTypeMismatch "Handle__Player" "Player" "Utf8String") ∧
    monoCheckCtorArgs sStr [.int, .str] = .ok () ∧
    monoCheckCtorArgs sStr [.int, .structTy "Player"] = .error (.errTypeMismatch "Handle__Utf8String" "Utf8String" "Player") := by
  simp [monoSpecializeStruct, MONO_MAX_DEPTH, specializeInner, lowerList, lowerExpr,
    monoMangleKey, mangleExpr, mangleExprList, mangleS1, maxExprDepth, exprDepth, testReg,
    monoCacheEmpty, assocGet, assocSet, buildSubst, substExprList, substExpr, checkActive,
    Except.map, cacheInsert, monoRuntimeShapeKey, s1RuntimeShapeToken, abiLayoutOf,
    monoCacheCanonicalFor, monoCheckCtorArgs, checkArgsAux, s1Assignable, s1Eq]

/-! ## Section 6: Master Zero-Trust Soundness Theorem -/
theorem w109_mono_generic_finite_subterm_sound :
    (∀ act base mg ad, ActiveStackWF act → ad ≤ MONO_MAX_DEPTH →
      checkActive act base mg ad = .fresh →
      ActiveStackWF ({ baseName := base, mangledName := mg, argDepth := ad } :: act)) ∧
    (∀ t : S1Type,
      monoSpecializeStruct testReg monoCacheEmpty ⟨"Box", [.concrete t]⟩ =
        .error (.errNonFinite ("Box" ++ "__" ++ ("Box" ++ "__" ++ mangleS1 t)) 2)) ∧
    (∀ t : S1Type, ∃ sp c',
      monoSpecializeStruct testReg monoCacheEmpty ⟨"Node", [.concrete t]⟩ = .ok (sp, c') ∧
      sp.fieldTypes = [t, .union [.structTy ("Node" ++ "__" ++ mangleS1 t), .atom "none"]]) ∧
    (∀ sp1 sp2, ShapeKeyConsistent sp1 → ShapeKeyConsistent sp2 →
      sp1.runtimeShapeKey = sp2.runtimeShapeKey → abiLayoutOf sp1 = abiLayoutOf sp2) ∧
    (∀ c sp, MonoCacheWF c → ShapeKeyConsistent sp → assocGet c.specs sp.mangledName = none →
      MonoCacheWF (cacheInsert c sp)) ∧
    (∀ c, MonoCacheWF c → ∀ mg sp, assocGet c.specs mg = some sp →
      ∃ canonMg canonSp, monoCacheCanonicalFor c mg = some canonMg ∧
        assocGet c.specs canonMg = some canonSp ∧ abiLayoutOf sp = abiLayoutOf canonSp) :=
  ⟨activeStackWF_push, fun t => (box_polymorphic_recursion_rejected t).1,
   fun t => by rcases node_finite_self_recursion_admitted t with ⟨sp, c', h1, _, h3, _⟩; exact ⟨sp, c', h1, h3⟩,
   fun sp1 sp2 h1 h2 hk => (dedup_preserves_abi_layout sp1 sp2 h1 h2 hk).2.2,
   cacheInsert_preserves_wf, monoCache_canon_same_abi⟩

end ZedVerify.W109MonoGenericFiniteSubtermSound
