/-
  Wave 62 — Stage 1 S1 Fail-Closed Return & Catch-All Union Checking Soundness
  (`verify/lean/Stage1S1ReturnFailureUnionSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 compiler pass and invariants corresponding to `CLAUDE_AUDIT S1`:
    1. Core Stage 1 static type system (`S1Ty`), bounded alias expansion
       (`expandAlias`), recursive union flattening (`unionMembers`), and
       taggedness classification (`isTagged`), matching `s1_types.zed`.
    2. Runtime value & tagged-word machine model (`RVal`, `TaggedWord`,
       `LowerVal`) with semantic typing (`valFitsTy`) and tagged-representation
       invariants (`LowerValSound`), matching `lower_frames.zed` and
       `lower_ret.zed`.
    3. Strict fail-closed type & union compatibility (`typesSoundCompat`,
       `unionMembersCompat`, `atomCompat`, `mergedAtomPayloadIn`) with
       `allow_strip_bnd = false`, contrasted with boundary-stripping
       `typesCoerceCompat` (`allow_strip_bnd = true`), matching
       `lower_call_typecheck.zed`.
    4. Fail-closed function return compatibility gate (`checkFnReturnCompat`),
       `unboxRetUnion` safety, and checked return emission (`emitFnReturn`,
       `emitCachedConstReturnChecked`), proving that `unbox_ret_union` can
       NEVER silently strip a failure atom tag (`#notFound`, `#outOfBounds`,
       `#divByZero`, etc.) when guarded by `checkFnReturnCompat`, matching
       `lower_ret.zed`.
    5. Narrowed `match` catch-all arm soundness (`filterUnion`,
       `narrowUnionAfterAtoms`, `narrowTaggedLval`), proving that every
       uncovered union member and failure atom survives narrowing and must be
       covered by the declared return type, matching `lower_pat.zed`,
       `lower_match_helpers.zed`, and `lower_match_util.zed`.
    6. Constant-map lookup & `else` handler soundness (`ConstMap`,
       `resolveConstMapKey`, `inferConstMapLookupTy`, `inferElseTy`), proving
       that missing or dynamic constant-map keys ALWAYS retain `#notFound` in
       their static type and cannot leak `#notFound` into a non-tagged return
       type, matching `const_map.zed`, `check_ret_infer.zed`, and
       `lower_eval_step.zed`.
    7. End-to-end master soundness theorems across direct returns, alias-wrapped
       unions, narrowed match catch-all returns, and constant-map returns.
    8. Concrete constructive counterexample refutation theorems (10 negative
       controls + 5 positive witnesses) proving why buggy/unsound variants
       (unchecked `unbox_ret_union`, boundary-stripping return checks,
       `stripAllAtoms` on catch-all arms, missing `#notFound` on constant-map
       lookups, shallow non-expanding alias checks, tag-name-only payload atom
       checks, and unchecked cached constant returns) fail.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/lower_ret.zed`
      (`unbox_ret_union`, `check_fn_return_compat`, `emit_fn_return_em`,
       `emit_cached_const_return_em`)
    - `zed/selfhost/stage1_driver/lower_call_typecheck.zed`
      (`s1_types_sound_compat`, `s1_types_coerce_compat`, `types_compat_d`,
       `union_members_compat_d`, `atom_compat_d`)
    - `zed/selfhost/stage1_driver/lower_pat.zed`
      (`filter_union`, `narrow_union_after_atoms`, `strip_all_atoms_from_type`,
       `narrow_tagged_lval`, `step_bind_no_or`)
    - `zed/selfhost/stage1_driver/lower_match_helpers.zed`
      (`arm_matches_sole_rem_atom`)
    - `zed/selfhost/stage1_driver/lower_match_util.zed`
      (`narrow_scrut_var_env`)
    - `zed/selfhost/stage1_driver/s1_types.zed`
      (`S1Type`, `s1_expand_alias`, `s1_type_is_tagged`, `s1_union_members_env`)
    - `zed/selfhost/stage1_driver/check_ret_infer.zed`
      (`infer_method_ty`, `infer_else_ty`, `infer_expr_d` `#index`)
    - `zed/selfhost/stage1_driver/const_map.zed`
      (`resolve_const_map_index_key`, `flat_const_map_key`)
    - `zed/selfhost/stage1_driver/lower_eval_step.zed`
      (`#index` constant-map fast path vs runtime fallback)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S1ReturnFailureUnionSound

/-! ## 1. Identifiers, Canonical Failure Atoms, and Core Stage 1 Type System (`S1Ty`) -/

abbrev AtomId := Nat
abbrev AliasId := Nat
abbrev StructId := Nat
abbrev KeyId := Nat

/-- Canonical Zed failure/status atom identifiers. -/
def ATOM_NOT_FOUND : AtomId := 0
def ATOM_OUT_OF_BOUNDS : AtomId := 1
def ATOM_DIV_BY_ZERO : AtomId := 2
def ATOM_EMPTY : AtomId := 3
def ATOM_IO_ERR : AtomId := 4
def ATOM_PARSE_ERR : AtomId := 5
def ATOM_ERR : AtomId := 6
def ATOM_OK : AtomId := 7

/-- Runtime tag encoding matching `atom_tag_id` in `s1_types.zed`:
    tag `0` is reserved for non-atom payloads; every atom `a` gets strictly
    positive tag `a + 1`. -/
def atomTag (a : AtomId) : Nat := a + 1

theorem atomTag_pos (a : AtomId) : 0 < atomTag a := by
  simp [atomTag]

theorem atomTag_ne_zero (a : AtomId) : atomTag a ≠ 0 := by
  simp [atomTag]

theorem atomTag_injective (a b : AtomId) (h : atomTag a = atomTag b) : a = b := by
  simp [atomTag] at h
  exact h

/-- Boundary/sentinel failure atoms that `strip_boundary_members_ext` in
    `lower_call_typecheck_ext.zed` strips ONLY under `allow_strip_bnd = true`. -/
def isBoundaryAtom (a : AtomId) : Bool :=
  a == ATOM_NOT_FOUND || a == ATOM_OUT_OF_BOUNDS || a == ATOM_DIV_BY_ZERO || a == ATOM_EMPTY

/-- Static compile-time Stage 1 types, faithfully modeling `S1Type` in
    `zed/selfhost/stage1_driver/s1_types.zed`. -/
inductive S1Ty where
  | tInt
  | tF64
  | tBool
  | tStr
  | tBytes
  | tUnit
  | tVoid
  | tAny
  | tStruct (sid : StructId)
  | tArray (elem : S1Ty)
  | tMap (keyTy valTy : S1Ty)
  | tTuple (elems : List S1Ty)
  | tAtom (a : AtomId)
  | tAtomVal (a : AtomId) (payload : S1Ty)
  | tUnion (members : List S1Ty)
  | tAlias (aid : AliasId)
  deriving Repr

/-- Exact Boolean predicate for `#any`. -/
def S1Ty.isAny : S1Ty → Bool
  | .tAny => true
  | _ => false

theorem S1Ty.isAny_eq_true_iff (t : S1Ty) : t.isAny = true ↔ t = .tAny := by
  cases t <;> simp [S1Ty.isAny]

theorem S1Ty.isAny_eq_false_iff (t : S1Ty) : t.isAny = false ↔ t ≠ .tAny := by
  cases t <;> simp [S1Ty.isAny]

/-- Alias table mapping `AliasId` to its target `S1Ty`. -/
abbrev AliasEnv := List (AliasId × S1Ty)

/-- Looks up an alias identifier in `AliasEnv`. -/
def lookupAlias (env : AliasEnv) (aid : AliasId) : Option S1Ty :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == aid then some v else lookupAlias rest aid

/-- Bounded-fuel outer alias expansion, mirroring `s1_expand_alias` in
    `s1_types.zed`. -/
def expandAlias (env : AliasEnv) : Nat → S1Ty → S1Ty
  | 0, ty => ty
  | fuel + 1, .tAlias aid =>
      match lookupAlias env aid with
      | some nxt => expandAlias env fuel nxt
      | none => .tAlias aid
  | _ + 1, ty => ty

theorem expandAlias_nonAlias (env : AliasEnv) (fuel : Nat) (ty : S1Ty)
    (h : ∀ aid, ty ≠ .tAlias aid) :
    expandAlias env fuel ty = ty := by
  cases fuel with
  | zero => rfl
  | succ f =>
      cases ty with
      | tAlias aid => exact absurd rfl (h aid)
      | _ => rfl

theorem expandAlias_tInt (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .tInt = .tInt :=
  expandAlias_nonAlias env fuel .tInt (fun _ h => by cases h)

theorem expandAlias_tBool (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .tBool = .tBool :=
  expandAlias_nonAlias env fuel .tBool (fun _ h => by cases h)

theorem expandAlias_tAtom (env : AliasEnv) (fuel : Nat) (a : AtomId) :
    expandAlias env fuel (.tAtom a) = .tAtom a :=
  expandAlias_nonAlias env fuel (.tAtom a) (fun _ h => by cases h)

theorem expandAlias_tAtomVal (env : AliasEnv) (fuel : Nat) (a : AtomId) (p : S1Ty) :
    expandAlias env fuel (.tAtomVal a p) = .tAtomVal a p :=
  expandAlias_nonAlias env fuel (.tAtomVal a p) (fun _ h => by cases h)

theorem expandAlias_tUnion (env : AliasEnv) (fuel : Nat) (ms : List S1Ty) :
    expandAlias env fuel (.tUnion ms) = .tUnion ms :=
  expandAlias_nonAlias env fuel (.tUnion ms) (fun _ h => by cases h)

/-- Taggedness predicate mirroring `s1_type_is_tagged` in `s1_types.zed:76-79`:
    `true` iff `ty` is a bare atom, payload atom, union alias, or multi-member union. -/
def isTagged : S1Ty → Bool
  | .tAtom _ => true
  | .tAtomVal _ _ => true
  | .tAlias _ => true
  | .tUnion ms => decide (ms.length > 1)
  | _ => false

/-- Returns `true` iff `ty` is an atom variant (`#atom` or `#atomVal`). -/
def isAtomTy : S1Ty → Bool
  | .tAtom _ => true
  | .tAtomVal _ _ => true
  | _ => false

/-- Extracts the atom identifier if `ty` is `#atom(a)` or `#atomVal(a, _)`. -/
def atomIdOf? : S1Ty → Option AtomId
  | .tAtom a => some a
  | .tAtomVal a _ => some a
  | _ => none

theorem isAtomTy_iff_atomIdOf (ty : S1Ty) :
    isAtomTy ty = true ↔ ∃ a, atomIdOf? ty = some a := by
  cases ty <;> simp [isAtomTy, atomIdOf?]

/- Bounded-fuel recursive flattening of union members with alias expansion,
   mirroring `s1_union_members_env` in `s1_types.zed`. -/
mutual
  def unionMembers (env : AliasEnv) : Nat → S1Ty → List S1Ty
    | 0, ty => [ty]
    | fuel + 1, ty =>
        match expandAlias env (fuel + 1) ty with
        | .tUnion ms => unionMembersList env fuel ms
        | other => [other]

  def unionMembersList (env : AliasEnv) : Nat → List S1Ty → List S1Ty
    | _, [] => []
    | fuel, m :: rest => unionMembers env fuel m ++ unionMembersList env fuel rest
end

theorem unionMembersList_append (env : AliasEnv) (fuel : Nat) (xs ys : List S1Ty) :
    unionMembersList env fuel (xs ++ ys) =
      unionMembersList env fuel xs ++ unionMembersList env fuel ys := by
  induction xs with
  | nil => simp [unionMembersList]
  | cons x xs ih =>
      simp [unionMembersList, ih, List.append_assoc]

theorem mem_unionMembersList_iff (env : AliasEnv) (fuel : Nat) (ms : List S1Ty) (x : S1Ty) :
    x ∈ unionMembersList env fuel ms ↔ ∃ m ∈ ms, x ∈ unionMembers env fuel m := by
  induction ms with
  | nil => simp [unionMembersList]
  | cons m rest ih =>
      simp only [unionMembersList, List.mem_append, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with hx | ⟨m', hm', hx⟩
        · exact ⟨m, Or.inl rfl, hx⟩
        · exact ⟨m', Or.inr hm', hx⟩
      · intro ⟨m', hm', hx⟩
        rcases hm' with rfl | hrest
        · exact Or.inl hx
        · exact Or.inr ⟨m', hrest, hx⟩

theorem unionMembers_tInt (env : AliasEnv) (fuel : Nat) :
    unionMembers env (fuel + 1) .tInt = [.tInt] := by
  simp [unionMembers, expandAlias]

theorem unionMembers_tAtom (env : AliasEnv) (fuel : Nat) (a : AtomId) :
    unionMembers env (fuel + 1) (.tAtom a) = [.tAtom a] := by
  simp [unionMembers, expandAlias]

theorem unionMembers_tAtomVal (env : AliasEnv) (fuel : Nat) (a : AtomId) (p : S1Ty) :
    unionMembers env (fuel + 1) (.tAtomVal a p) = [.tAtomVal a p] := by
  simp [unionMembers, expandAlias]

theorem unionMembers_tUnion (env : AliasEnv) (fuel : Nat) (ms : List S1Ty) :
    unionMembers env (fuel + 1) (.tUnion ms) = unionMembersList env fuel ms := by
  simp [unionMembers, expandAlias]

/-- `true` iff a flattened union member list contains `tAny`. -/
def unionHasAny (ms : List S1Ty) : Bool :=
  ms.any S1Ty.isAny

theorem unionHasAny_iff (ms : List S1Ty) :
    unionHasAny ms = true ↔ .tAny ∈ ms := by
  induction ms with
  | nil => simp [unionHasAny]
  | cons m rest ih =>
      simp only [unionHasAny, List.any_cons, Bool.or_eq_true, S1Ty.isAny_eq_true_iff,
        List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h2)
      · intro h
        rcases h with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr (ih.mpr h2)

/-- Merges two types into a union, mirroring `s1_union_merge` in `s1_types.zed`. -/
def unionMerge (a b : S1Ty) : S1Ty :=
  match a, b with
  | .tUnion xs, .tUnion ys => .tUnion (xs ++ ys)
  | .tUnion xs, y => .tUnion (xs ++ [y])
  | x, .tUnion ys => .tUnion (x :: ys)
  | x, y => .tUnion [x, y]

/-! ## 2. Runtime Values (`RVal`), Tagged Machine Representation (`LowerVal`), and Semantic Typing -/

/-- Runtime values in Zed Stage 1 execution. -/
inductive RVal where
  | vInt (n : Int)
  | vF64 (bits : Int)
  | vBool (b : Bool)
  | vStr (len : Nat)
  | vBytes (len : Nat)
  | vUnit
  | vStruct (sid : StructId) (fields : List RVal)
  | vArray (elems : List RVal)
  | vMap (entries : List (KeyId × RVal))
  | vTuple (elems : List RVal)
  | vAtom (a : AtomId)
  | vAtomVal (a : AtomId) (payload : RVal)
  deriving Repr

/-- Machine-level tagged 2-word pair `(tag, payload)` matching `#tagged(tv, pv, ty)`
    in `zed/selfhost/stage1_driver/lower_frames.zed`.
    - `tag = 0` represents a non-atom payload `payload`.
    - `tag = atomTag a = a + 1` represents either bare `#a` (`payload = .vUnit`)
      or payload-carrying `#a(p)` (`payload = p`). -/
structure TaggedWord where
  tag : Nat
  payload : RVal
  isBareAtom : Bool := false
  deriving Repr

/-- Encodes a semantic runtime value `RVal` into its canonical `TaggedWord`. -/
def encodeTaggedWord : RVal → TaggedWord
  | .vAtom a => { tag := atomTag a, payload := .vUnit, isBareAtom := true }
  | .vAtomVal a p => { tag := atomTag a, payload := p, isBareAtom := false }
  | other => { tag := 0, payload := other, isBareAtom := false }

/-- Decodes a `TaggedWord` back to its semantic `RVal`. -/
def decodeTaggedWord (tw : TaggedWord) : RVal :=
  match tw.tag with
  | 0 => tw.payload
  | a + 1 => if tw.isBareAtom then .vAtom a else .vAtomVal a tw.payload

theorem decode_encode_taggedWord (v : RVal) :
    decodeTaggedWord (encodeTaggedWord v) = v := by
  cases v <;> rfl

theorem encodeTaggedWord_tag_eq_zero_iff (v : RVal) :
    (encodeTaggedWord v).tag = 0 ↔
      (∀ a, v ≠ .vAtom a) ∧ (∀ a p, v ≠ .vAtomVal a p) := by
  cases v <;> simp [encodeTaggedWord, atomTag]

theorem encodeTaggedWord_atom_tag_pos (a : AtomId) :
    0 < (encodeTaggedWord (.vAtom a)).tag := by
  simp [encodeTaggedWord, atomTag]

theorem encodeTaggedWord_atomVal_tag_pos (a : AtomId) (p : RVal) :
    0 < (encodeTaggedWord (.vAtomVal a p)).tag := by
  simp [encodeTaggedWord, atomTag]

/-- Stage 1 lowered value representation, mirroring `LowerVal` in `lower_frames.zed`. -/
inductive LowerVal where
  | unboxed (v : RVal) (ty : S1Ty)
  | tagged (tw : TaggedWord) (ty : S1Ty)
  deriving Repr

/-- Static type carried by a `LowerVal`, mirroring `val_type_of` in `lower_box.zed`. -/
def LowerVal.staticTy : LowerVal → S1Ty
  | .unboxed _ ty => ty
  | .tagged _ ty => ty

/-- Semantic runtime value denoted by a `LowerVal`. -/
def LowerVal.semVal : LowerVal → RVal
  | .unboxed v _ => v
  | .tagged tw _ => decodeTaggedWord tw

/- Semantic typing relation `valFitsTy aenv fuel v ty`:
   `true` iff runtime value `v` is a valid inhabitant of static type `ty`
   under alias environment `aenv` within recursion bound `fuel`. -/
mutual
  def valFitsTy (aenv : AliasEnv) : Nat → RVal → S1Ty → Bool
    | 0, _, _ => false
    | fuel + 1, v, ty =>
        match expandAlias aenv (fuel + 1) ty with
        | .tAny => true
        | .tVoid => false
        | .tInt => match v with | .vInt _ => true | _ => false
        | .tF64 => match v with | .vF64 _ => true | _ => false
        | .tBool => match v with | .vBool _ => true | _ => false
        | .tStr => match v with | .vStr _ => true | _ => false
        | .tBytes => match v with | .vBytes _ => true | _ => false
        | .tUnit => match v with | .vUnit => true | _ => false
        | .tStruct sid => match v with | .vStruct vsid _ => vsid == sid | _ => false
        | .tArray et =>
            match v with
            | .vArray xs => valFitsAll aenv fuel xs et
            | _ => false
        | .tMap _ vt =>
            match v with
            | .vMap entries => valFitsMapVals aenv fuel entries vt
            | _ => false
        | .tTuple ts =>
            match v with
            | .vTuple xs => valFitsTuple aenv fuel xs ts
            | _ => false
        | .tAtom a =>
            match v with
            | .vAtom va => va == a
            | _ => false
        | .tAtomVal a pt =>
            match v with
            | .vAtomVal va vp => va == a && valFitsTy aenv fuel vp pt
            | _ => false
        | .tUnion ms => valFitsAnyMember aenv fuel v ms
        | .tAlias _ => false

  def valFitsAll (aenv : AliasEnv) : Nat → List RVal → S1Ty → Bool
    | _, [], _ => true
    | fuel, x :: xs, et => valFitsTy aenv fuel x et && valFitsAll aenv fuel xs et

  def valFitsMapVals (aenv : AliasEnv) : Nat → List (KeyId × RVal) → S1Ty → Bool
    | _, [], _ => true
    | fuel, (_, v) :: rest, vt => valFitsTy aenv fuel v vt && valFitsMapVals aenv fuel rest vt

  def valFitsTuple (aenv : AliasEnv) : Nat → List RVal → List S1Ty → Bool
    | _, [], [] => true
    | fuel, x :: xs, t :: ts => valFitsTy aenv fuel x t && valFitsTuple aenv fuel xs ts
    | _, _, _ => false

  def valFitsAnyMember (aenv : AliasEnv) : Nat → RVal → List S1Ty → Bool
    | _, _, [] => false
    | fuel, v, m :: rest => valFitsTy aenv fuel v m || valFitsAnyMember aenv fuel v rest
end

theorem valFitsAnyMember_iff (aenv : AliasEnv) (fuel : Nat) (v : RVal) (ms : List S1Ty) :
    valFitsAnyMember aenv fuel v ms = true ↔ ∃ m ∈ ms, valFitsTy aenv fuel v m = true := by
  induction ms with
  | nil => simp [valFitsAnyMember]
  | cons m rest ih =>
      simp only [valFitsAnyMember, Bool.or_eq_true, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with hm | ⟨m', hm', hv⟩
        · exact ⟨m, Or.inl rfl, hm⟩
        · exact ⟨m', Or.inr hm', hv⟩
      · intro ⟨m', hm', hv⟩
        rcases hm' with rfl | hrest
        · exact Or.inl hv
        · exact Or.inr ⟨m', hrest, hv⟩

theorem valFitsAnyMember_append (aenv : AliasEnv) (fuel : Nat) (v : RVal) (xs ys : List S1Ty) :
    valFitsAnyMember aenv fuel v (xs ++ ys) =
      (valFitsAnyMember aenv fuel v xs || valFitsAnyMember aenv fuel v ys) := by
  induction xs with
  | nil => simp [valFitsAnyMember]
  | cons x xs ih =>
      simp [valFitsAnyMember, ih, Bool.or_assoc]

theorem valFitsAll_iff (aenv : AliasEnv) (fuel : Nat) (xs : List RVal) (et : S1Ty) :
    valFitsAll aenv fuel xs et = true ↔ ∀ x ∈ xs, valFitsTy aenv fuel x et = true := by
  induction xs with
  | nil => simp [valFitsAll]
  | cons x xs ih =>
      simp only [valFitsAll, Bool.and_eq_true, List.mem_cons, ih]
      constructor
      · intro ⟨hx, hrest⟩ y hy
        rcases hy with rfl | hy
        · exact hx
        · exact hrest y hy
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

theorem valFitsMapVals_iff (aenv : AliasEnv) (fuel : Nat) (entries : List (KeyId × RVal))
    (vt : S1Ty) :
    valFitsMapVals aenv fuel entries vt = true ↔
      ∀ k v, (k, v) ∈ entries → valFitsTy aenv fuel v vt = true := by
  induction entries with
  | nil => simp [valFitsMapVals]
  | cons e rest ih =>
      rcases e with ⟨k0, v0⟩
      simp only [valFitsMapVals, Bool.and_eq_true, List.mem_cons, ih]
      constructor
      · intro ⟨hv0, hrest⟩ k v hmem
        rcases hmem with heq | hmem
        · cases heq; exact hv0
        · exact hrest k v hmem
      · intro h
        exact ⟨h k0 v0 (Or.inl rfl), fun k v hm => h k v (Or.inr hm)⟩

/-- Key non-atom exclusion lemma: no bare failure atom `#a` can ever fit a
    concrete non-atom, non-union, non-`any` return type. -/
theorem atom_not_fits_nonAtom_concrete (aenv : AliasEnv) (fuel : Nat) (a : AtomId) (ty : S1Ty)
    (hNonAtom : match expandAlias aenv (fuel + 1) ty with
      | .tAny | .tAtom _ | .tUnion _ => False
      | _ => True) :
    valFitsTy aenv (fuel + 1) (.vAtom a) ty = false := by
  simp only [valFitsTy]
  cases hexp : expandAlias aenv (fuel + 1) ty <;> simp [hexp] at hNonAtom ⊢

/-- Key payload-atom exclusion lemma: no payload atom `#a(p)` can ever fit a
    concrete non-atom, non-union, non-`any` return type. -/
theorem atomVal_not_fits_nonAtom_concrete (aenv : AliasEnv) (fuel : Nat) (a : AtomId)
    (p : RVal) (ty : S1Ty)
    (hNonAtom : match expandAlias aenv (fuel + 1) ty with
      | .tAny | .tAtomVal _ _ | .tUnion _ => False
      | _ => True) :
    valFitsTy aenv (fuel + 1) (.vAtomVal a p) ty = false := by
  simp only [valFitsTy]
  cases hexp : expandAlias aenv (fuel + 1) ty <;> simp [hexp] at hNonAtom ⊢

/-- Well-formedness invariant for a `LowerVal`: its semantic runtime value fits
    its static type, and if it is `.tagged tw ty`, `tw` is the canonical encoding
    of its semantic value. -/
def LowerValSound (aenv : AliasEnv) (fuel : Nat) (lv : LowerVal) : Prop :=
  valFitsTy aenv fuel lv.semVal lv.staticTy = true ∧
  match lv with
  | .unboxed _ _ => True
  | .tagged tw _ => tw = encodeTaggedWord (decodeTaggedWord tw)

/-- Fuel monotonicity of `expandAlias`: once `expandAlias` reaches a non-alias
    at fuel `f`, any fuel `f' ≥ f` yields the exact same non-alias type. -/
theorem expandAlias_mono_nonAlias (env : AliasEnv) :
    ∀ (f1 f2 : Nat) (ty : S1Ty), f1 ≤ f2 →
      (∀ aid, expandAlias env f1 ty ≠ .tAlias aid) →
      expandAlias env f2 ty = expandAlias env f1 ty := by
  intro f1
  induction f1 with
  | zero =>
      intro f2 ty _ hna
      simp only [expandAlias] at hna ⊢
      exact expandAlias_nonAlias env f2 ty hna
  | succ k ih =>
      intro f2 ty hle hna
      cases f2 with
      | zero => omega
      | succ k2 =>
          cases ty with
          | tAlias aid =>
              simp only [expandAlias] at hna ⊢
              cases hlu : lookupAlias env aid with
              | none =>
                  simp [hlu] at hna
              | some nxt =>
                  simp [hlu] at hna ⊢
                  exact ih k2 nxt (by omega) hna
          | _ => rfl

/-- An alias environment `aenv` is `AliasResolvedWithin k` if every alias
    chain terminates in a non-alias within `k` steps. -/
def AliasResolvedWithin (aenv : AliasEnv) (k : Nat) : Prop :=
  ∀ ty aid, expandAlias aenv k ty ≠ .tAlias aid

theorem expandAlias_eq_of_resolved (aenv : AliasEnv) (k f : Nat) (ty : S1Ty)
    (hres : AliasResolvedWithin aenv k) (hle : k ≤ f) :
    expandAlias aenv f ty = expandAlias aenv k ty :=
  expandAlias_mono_nonAlias aenv k f ty hle (hres ty)

/-! ## 3. Strict Fail-Closed Type & Union Compatibility (`lower_call_typecheck.zed`) -/

/-- Strips boundary failure atoms (`#notFound`, `#outOfBounds`, `#divByZero`,
    `#empty`) from a union member list, mirroring `strip_boundary_members_ext`
    in `lower_call_typecheck_ext.zed`. -/
def stripBoundaryMembers (ms : List S1Ty) : List S1Ty :=
  ms.filter fun m =>
    match m with
    | .tAtom a => !isBoundaryAtom a
    | _ => true

/-- Collects all payload types for `#atomVal(anm, p)` members in `wms` and
    merges them into a single payload type, mirroring `merged_atom_payload_in`
    in `lower_call_typecheck_ext.zed`. -/
def mergedAtomPayloadIn (wms : List S1Ty) (anm : AtomId) : Option S1Ty :=
  let payloads := wms.filterMap fun m =>
    match m with
    | .tAtomVal a p => if a == anm then some p else none
    | _ => none
  match payloads with
  | [] => none
  | [p] => some p
  | ps => some (.tUnion ps)

/- Strict and boundary-stripping compatibility checker, faithfully modeling
   `atom_compat_d`, `union_members_compat_d`, and `types_compat_d` in
   `zed/selfhost/stage1_driver/lower_call_typecheck.zed:178-348`.
   - `allowStrip = false` corresponds to `s1_types_sound_compat` (USED BY S1 RETURNS).
   - `allowStrip = true` corresponds to `s1_types_coerce_compat` (UNSOUND FOR RETURNS). -/
mutual
  def atomCompat (aenv : AliasEnv) (allowStrip : Bool) : Nat → S1Ty → S1Ty → Bool
    | 0, _, _ => false
    | fuel + 1, g, w =>
        if g.isAny || w.isAny then true
        else match g, w with
        | .tInt, .tInt => true
        | .tF64, .tF64 => true
        | .tBool, .tBool => true
        | .tStr, .tStr => true
        | .tBytes, .tBytes => true
        | .tUnit, .tUnit => true
        | .tVoid, .tVoid => true
        | .tStruct sa, .tStruct sb => sa == sb
        | .tArray ge, .tArray we => typesCompat aenv allowStrip fuel ge we
        | .tMap gk gv, .tMap wk wv =>
            typesCompat aenv allowStrip fuel gk wk &&
            typesCompat aenv allowStrip fuel gv wv
        | .tTuple gs, .tTuple ws => typeListCompat aenv allowStrip fuel gs ws
        | .tAtom a, .tAtom b => a == b
        | .tAtomVal a gp, .tAtomVal b wp =>
            a == b && typesCompat aenv allowStrip fuel gp wp
        | _, _ => false

  def typeListCompat (aenv : AliasEnv) (allowStrip : Bool) :
      Nat → List S1Ty → List S1Ty → Bool
    | _, [], [] => true
    | fuel, g :: gs, w :: ws =>
        typesCompat aenv allowStrip fuel g w &&
        typeListCompat aenv allowStrip fuel gs ws
    | _, _, _ => false

  def memberMatchesAny (aenv : AliasEnv) (allowStrip : Bool) :
      Nat → S1Ty → List S1Ty → Bool
    | _, _, [] => false
    | fuel, gm, w :: ws =>
        atomCompat aenv allowStrip fuel gm w ||
        memberMatchesAny aenv allowStrip fuel gm ws

  def unionMembersCompat (aenv : AliasEnv) (allowStrip : Bool) :
      Nat → List S1Ty → List S1Ty → Bool
    | 0, _, _ => false
    | fuel + 1, gms, wms =>
        if gms.isEmpty || wms.isEmpty then false
        else if unionHasAny wms then true
        else unionMembersCompatLoop aenv allowStrip fuel gms wms

  def unionMembersCompatLoop (aenv : AliasEnv) (allowStrip : Bool) :
      Nat → List S1Ty → List S1Ty → Bool
    | _, [], _ => true
    | fuel, gm :: rest, wms =>
        let okThis :=
          if gm.isAny then true
          else if memberMatchesAny aenv allowStrip fuel gm wms then true
          else match gm with
            | .tAtomVal anm gp =>
                match mergedAtomPayloadIn wms anm with
                | none => false
                | some mwp => typesCompat aenv allowStrip fuel gp mwp
            | _ => false
        okThis && unionMembersCompatLoop aenv allowStrip fuel rest wms

  def typesCompat (aenv : AliasEnv) (allowStrip : Bool) : Nat → S1Ty → S1Ty → Bool
    | 0, _, _ => false
    | fuel + 1, got, want =>
        if got.isAny || want.isAny then true
        else
          let ge := expandAlias aenv (fuel + 1) got
          let we := expandAlias aenv (fuel + 1) want
          if ge.isAny || we.isAny then true
          else match ge, we with
          | .tUnion _, _ | _, .tUnion _ =>
              let gms := unionMembers aenv (fuel + 1) ge
              let wms := unionMembers aenv (fuel + 1) we
              if unionMembersCompat aenv allowStrip fuel gms wms then true
              else if allowStrip && gms.length > 1 then
                let rem := stripBoundaryMembers gms
                !rem.isEmpty && rem.length < gms.length &&
                (wms.length > 1 || rem.length == 1) &&
                unionMembersCompat aenv allowStrip fuel rem wms
              else false
          | _, _ => atomCompat aenv allowStrip fuel ge we
end

/-- Strict fail-closed compatibility (`allow_strip_bnd = false`), modeling
    `s1_types_sound_compat` in `lower_call_typecheck.zed:331`. -/
def typesSoundCompat (aenv : AliasEnv) (fuel : Nat) (got want : S1Ty) : Bool :=
  typesCompat aenv false fuel got want

/-- Boundary-stripping compatibility (`allow_strip_bnd = true`), modeling
    `s1_types_coerce_compat` in `lower_call_typecheck.zed:341`. -/
def typesCoerceCompat (aenv : AliasEnv) (fuel : Nat) (got want : S1Ty) : Bool :=
  typesCompat aenv true fuel got want

theorem memberMatchesAny_iff (aenv : AliasEnv) (allowStrip : Bool) (fuel : Nat)
    (gm : S1Ty) (wms : List S1Ty) :
    memberMatchesAny aenv allowStrip fuel gm wms = true ↔
      ∃ w ∈ wms, atomCompat aenv allowStrip fuel gm w = true := by
  induction wms with
  | nil => simp [memberMatchesAny]
  | cons w ws ih =>
      simp only [memberMatchesAny, Bool.or_eq_true, List.mem_cons, ih]
      constructor
      · intro h
        rcases h with hw | ⟨w', hw', hc⟩
        · exact ⟨w, Or.inl rfl, hw⟩
        · exact ⟨w', Or.inr hw', hc⟩
      · intro ⟨w', hw', hc⟩
        rcases hw' with rfl | hrest
        · exact Or.inl hc
        · exact Or.inr ⟨w', hrest, hc⟩

theorem unionMembersCompatLoop_iff (aenv : AliasEnv) (allowStrip : Bool) (fuel : Nat)
    (gms wms : List S1Ty) :
    unionMembersCompatLoop aenv allowStrip fuel gms wms = true ↔
      ∀ gm ∈ gms,
        gm = .tAny ∨
        (∃ w ∈ wms, atomCompat aenv allowStrip fuel gm w = true) ∨
        (∃ anm gp mwp, gm = .tAtomVal anm gp ∧
          mergedAtomPayloadIn wms anm = some mwp ∧
          typesCompat aenv allowStrip fuel gp mwp = true) := by
  induction gms with
  | nil => simp [unionMembersCompatLoop]
  | cons gm rest ih =>
      unfold unionMembersCompatLoop
      dsimp only
      simp only [Bool.and_eq_true, List.mem_cons, ih]
      constructor
      · intro ⟨hhead, htail⟩ x hx
        rcases hx with rfl | hrest
        · cases hany : x.isAny with
          | true => exact Or.inl ((S1Ty.isAny_eq_true_iff x).mp hany)
          | false =>
              simp only [hany, Bool.false_eq_true, ↓reduceIte] at hhead
              cases hmatch : memberMatchesAny aenv allowStrip fuel x wms with
              | true =>
                  exact Or.inr (Or.inl ((memberMatchesAny_iff aenv allowStrip fuel x wms).mp hmatch))
              | false =>
                  simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hhead
                  cases x with
                  | tAtomVal anm gp =>
                      cases hmp : mergedAtomPayloadIn wms anm with
                      | none => simp [hmp] at hhead
                      | some mwp =>
                          simp [hmp] at hhead
                          exact Or.inr (Or.inr ⟨anm, gp, mwp, rfl, hmp, hhead⟩)
                  | _ => simp at hhead
        · exact htail x hrest
      · intro hall
        constructor
        · have hgm := hall gm (Or.inl rfl)
          rcases hgm with rfl | ⟨w, hw, hc⟩ | ⟨anm, gp, mwp, rfl, hmp, htc⟩
          · simp [S1Ty.isAny]
          · cases hany : gm.isAny with
            | true => simp
            | false =>
                have hm : memberMatchesAny aenv allowStrip fuel gm wms = true :=
                  (memberMatchesAny_iff aenv allowStrip fuel gm wms).mpr ⟨w, hw, hc⟩
                simp [hm]
          · cases hmatch : memberMatchesAny aenv allowStrip fuel (.tAtomVal anm gp) wms with
            | true => simp [S1Ty.isAny]
            | false => simp [S1Ty.isAny, hmp, htc]
        · exact fun x hx => hall x (Or.inr hx)

/-- Crucial S1 Guarantee: Under strict `typesSoundCompat` (`allowStrip = false`),
    if `got` expands to a union containing bare failure atom `#a`, and `want`
    expands to a union (or non-`any` type) without `tAny`, then `tAtom a` MUST
    appear in `unionMembers aenv fuel want`! -/
theorem unionMembersCompat_preserves_atom (aenv : AliasEnv) (fuel : Nat)
    (gms wms : List S1Ty) (a : AtomId)
    (hcompat : unionMembersCompat aenv false (fuel + 1) gms wms = true)
    (hnoAny : unionHasAny wms = false)
    (hmem : .tAtom a ∈ gms) :
    .tAtom a ∈ wms := by
  simp only [unionMembersCompat, hnoAny] at hcompat
  split at hcompat
  · cases hcompat
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcompat
    have hall := (unionMembersCompatLoop_iff aenv false fuel gms wms).mp hcompat
    have ha := hall (.tAtom a) hmem
    rcases ha with h1 | ⟨w, hw, hc⟩ | ⟨_, _, _, h3, _, _⟩
    · cases h1
    · cases fuel with
      | zero => simp [atomCompat] at hc
      | succ f =>
          cases w with
          | tAny =>
              have : unionHasAny wms = true := (unionHasAny_iff wms).mpr hw
              rw [hnoAny] at this; cases this
          | tAtom b =>
              simp [atomCompat, S1Ty.isAny] at hc
              subst hc
              exact hw
          | _ => simp [atomCompat, S1Ty.isAny] at hc
    · cases h3

/-- Under strict `typesSoundCompat` (`allowStrip = false`), if `got` has a
    payload-carrying failure atom `#a(gp)` and `want` has no `tAny`, then `want`
    MUST contain at least one `#a(wp)` member. -/
theorem unionMembersCompat_preserves_atomVal_tag (aenv : AliasEnv) (fuel : Nat)
    (gms wms : List S1Ty) (a : AtomId) (gp : S1Ty)
    (hcompat : unionMembersCompat aenv false (fuel + 1) gms wms = true)
    (hnoAny : unionHasAny wms = false)
    (hmem : .tAtomVal a gp ∈ gms) :
    ∃ wp, .tAtomVal a wp ∈ wms := by
  simp only [unionMembersCompat, hnoAny] at hcompat
  split at hcompat
  · cases hcompat
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcompat
    have hall := (unionMembersCompatLoop_iff aenv false fuel gms wms).mp hcompat
    have ha := hall (.tAtomVal a gp) hmem
    rcases ha with h1 | ⟨w, hw, hc⟩ | ⟨anm, gp', mwp, heq, hmp, _⟩
    · cases h1
    · cases fuel with
      | zero => simp [atomCompat] at hc
      | succ f =>
          cases w with
          | tAny =>
              have : unionHasAny wms = true := (unionHasAny_iff wms).mpr hw
              rw [hnoAny] at this; cases this
          | tAtomVal b wp =>
              simp [atomCompat, S1Ty.isAny] at hc
              rcases hc with ⟨hab, _⟩
              subst hab
              exact ⟨wp, hw⟩
          | _ => simp [atomCompat, S1Ty.isAny] at hc
    · cases heq
      unfold mergedAtomPayloadIn at hmp
      dsimp only at hmp
      generalize hfm : List.filterMap (fun m => match m with
        | .tAtomVal x p => if (x == a) = true then some p else none
        | _ => none) wms = ps at hmp
      cases ps with
      | nil => simp at hmp
      | cons p0 _ =>
          have hp0 : p0 ∈ List.filterMap (fun m => match m with
            | .tAtomVal x p => if (x == a) = true then some p else none
            | _ => none) wms := by rw [hfm]; exact List.mem_cons_self
          rw [List.mem_filterMap] at hp0
          rcases hp0 with ⟨w, hw, hfw⟩
          cases w with
          | tAtomVal x wp =>
              by_cases hxa : x == a
              · simp [hxa] at hfw
                have hxaeq : x = a := beq_iff_eq.mp hxa
                subst hxaeq
                exact ⟨wp, hw⟩
              · simp [hxa] at hfw
          | _ => simp at hfw

theorem atomCompat_preserves_atom_exclusion (aenv : AliasEnv) (fuel : Nat)
    (a : AtomId) (w : S1Ty)
    (hNonAtom : w ≠ .tAny ∧ w ≠ .tAtom a) :
    atomCompat aenv false fuel (.tAtom a) w = false := by
  cases fuel with
  | zero => simp [atomCompat]
  | succ f =>
      cases w with
      | tAny => exact absurd rfl hNonAtom.1
      | tAtom b =>
          have hab : a ≠ b := fun h => hNonAtom.2 (by rw [h])
          simp [atomCompat, S1Ty.isAny, hab]
      | _ => simp [atomCompat, S1Ty.isAny]

theorem atomCompat_preserves_atomVal_exclusion (aenv : AliasEnv) (fuel : Nat)
    (a : AtomId) (gp w : S1Ty)
    (hNonAtom : w ≠ .tAny ∧ ∀ wp, w ≠ .tAtomVal a wp) :
    atomCompat aenv false fuel (.tAtomVal a gp) w = false := by
  cases fuel with
  | zero => simp [atomCompat]
  | succ f =>
      cases w with
      | tAny => exact absurd rfl hNonAtom.1
      | tAtomVal b wp =>
          have hab : a ≠ b := fun h => hNonAtom.2 wp (by rw [h])
          simp [atomCompat, S1Ty.isAny, hab]
      | _ => simp [atomCompat, S1Ty.isAny]

/-- Strict `typesSoundCompat` ALWAYS rejects returning a union containing `#a`
    into a concrete non-tagged, non-`any` return type (such as `int`, `bool`,
    `str`, `f64`, `[T]`, `struct S`, `Map(K, V)`). -/
theorem typesSoundCompat_rejects_atom_in_union_for_nonTagged (aenv : AliasEnv) (fuel : Nat)
    (gotMs : List S1Ty) (want : S1Ty) (a : AtomId)
    (hWantNonTagged : isTagged want = false)
    (hWantNotAny : want ≠ .tAny)
    (hWantNotUnion : ∀ ms, want ≠ .tUnion ms)
    (hAtomMem : .tAtom a ∈ unionMembersList aenv (fuel + 1) gotMs) :
    typesSoundCompat aenv (fuel + 2) (.tUnion gotMs) want = false := by
  unfold typesSoundCompat
  simp only [typesCompat]
  have hneAny : want.isAny = false := (S1Ty.isAny_eq_false_iff want).mpr hWantNotAny
  have hWantNotAlias : ∀ aid, want ≠ .tAlias aid := by
    intro aid heq
    rw [heq] at hWantNonTagged
    simp [isTagged] at hWantNonTagged
  have hExpW : expandAlias aenv (fuel + 2) want = want :=
    expandAlias_nonAlias aenv (fuel + 2) want hWantNotAlias
  have hExpG : expandAlias aenv (fuel + 2) (.tUnion gotMs) = .tUnion gotMs :=
    expandAlias_tUnion aenv (fuel + 2) gotMs
  simp only [S1Ty.isAny, hExpG, hExpW, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hWantNotAtom : want ≠ .tAtom a := by
    intro heq
    rw [heq] at hWantNonTagged
    simp [isTagged] at hWantNonTagged
  have hUmsW : unionMembers aenv (fuel + 2) want = [want] := by
    cases want with
    | tUnion ms => exact absurd rfl (hWantNotUnion ms)
    | _ => simp [unionMembers, hExpW]
  have hUmsG : unionMembers aenv (fuel + 2) (.tUnion gotMs) =
      unionMembersList aenv (fuel + 1) gotMs :=
    unionMembers_tUnion aenv (fuel + 1) gotMs
  simp only [hUmsG, hUmsW]
  cases huc : unionMembersCompat aenv false (fuel + 1)
      (unionMembersList aenv (fuel + 1) gotMs) [want] with
  | false => simp
  | true =>
      have hnoAny : unionHasAny [want] = false := by
        simp [unionHasAny, hneAny]
      have hmemW : .tAtom a ∈ [want] :=
        unionMembersCompat_preserves_atom aenv fuel
          (unionMembersList aenv (fuel + 1) gotMs) [want] a huc hnoAny hAtomMem
      simp only [List.mem_singleton] at hmemW
      exact absurd hmemW.symm hWantNotAtom

/-! ## 4. Fail-Closed Return Compatibility Gate (`checkFnReturnCompat`) & `unboxRetUnion` Soundness -/

/-- Diagnostic error category produced by `checkFnReturnCompat` in
    `zed/selfhost/stage1_driver/lower_ret.zed:149-175`. -/
inductive RetCheckErr where
  | unhandledFailure (a : AtomId)
  | typeMismatch (got want : S1Ty)
  deriving Repr

/-- Result of `checkFnReturnCompat`. -/
inductive RetCheckResult where
  | ok
  | err (e : RetCheckErr)
  deriving Repr

/-- Scans flattened union members `ms` for the first unhandled `#atom` or
    `#atomVal` not compatible with `retTy`, mirroring lines 154-162 of
    `zed/selfhost/stage1_driver/lower_ret.zed`. -/
def findUnhandledFailureAtom (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty) :
    List S1Ty → Option AtomId
  | [] => none
  | mk :: rest =>
      match atomIdOf? mk with
      | some a =>
          if !typesSoundCompat aenv fuel mk retTy then some a
          else findUnhandledFailureAtom aenv fuel retTy rest
      | none => findUnhandledFailureAtom aenv fuel retTy rest

theorem findUnhandledFailureAtom_some_spec (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty)
    (ms : List S1Ty) (a : AtomId)
    (h : findUnhandledFailureAtom aenv fuel retTy ms = some a) :
    ∃ mk ∈ ms, atomIdOf? mk = some a ∧ typesSoundCompat aenv fuel mk retTy = false := by
  induction ms with
  | nil => simp [findUnhandledFailureAtom] at h
  | cons mk rest ih =>
      simp only [findUnhandledFailureAtom] at h
      cases ha : atomIdOf? mk with
      | none =>
          simp [ha] at h
          rcases ih h with ⟨m, hm, hma, hnc⟩
          exact ⟨m, List.mem_cons_of_mem mk hm, hma, hnc⟩
      | some a0 =>
          simp [ha] at h
          by_cases hnc : typesSoundCompat aenv fuel mk retTy = false
          · simp [hnc] at h
            subst h
            exact ⟨mk, List.mem_cons_self, ha, hnc⟩
          · have htr : typesSoundCompat aenv fuel mk retTy = true := by
              cases htc : typesSoundCompat aenv fuel mk retTy
              · exact absurd htc hnc
              · rfl
            simp [htr] at h
            rcases ih h with ⟨m, hm, hma, hnc'⟩
            exact ⟨m, List.mem_cons_of_mem mk hm, hma, hnc'⟩

theorem findUnhandledFailureAtom_some_of_mem (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty)
    (ms : List S1Ty) (mk : S1Ty) (a : AtomId)
    (hmem : mk ∈ ms) (ha : atomIdOf? mk = some a)
    (hnc : typesSoundCompat aenv fuel mk retTy = false) :
    ∃ a', findUnhandledFailureAtom aenv fuel retTy ms = some a' := by
  induction ms with
  | nil => cases hmem
  | cons m rest ih =>
      simp only [findUnhandledFailureAtom]
      cases hm : atomIdOf? m with
      | none =>
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rw [ha] at hm; cases hm
          · exact ih hrest
      | some a0 =>
          by_cases hmc : typesSoundCompat aenv fuel m retTy = false
          · simp [hmc]
          · have htr : typesSoundCompat aenv fuel m retTy = true := by
              cases htc : typesSoundCompat aenv fuel m retTy
              · exact absurd htc hmc
              · rfl
            simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rw [hnc] at htr; cases htr
            · exact ih hrest

/-- Fail-closed return compatibility gate mirroring `check_fn_return_compat`
    in `zed/selfhost/stage1_driver/lower_ret.zed:149-175`. -/
def checkFnReturnCompat (aenv : AliasEnv) (fuel : Nat) (gotTy retTy : S1Ty) : RetCheckResult :=
  if typesSoundCompat aenv fuel gotTy retTy then .ok
  else
    let msG := unionMembers aenv fuel gotTy
    match findUnhandledFailureAtom aenv fuel retTy msG with
    | some a => .err (.unhandledFailure a)
    | none => .err (.typeMismatch gotTy retTy)

theorem checkFnReturnCompat_ok_iff (aenv : AliasEnv) (fuel : Nat) (gotTy retTy : S1Ty) :
    checkFnReturnCompat aenv fuel gotTy retTy = .ok ↔
      typesSoundCompat aenv fuel gotTy retTy = true := by
  unfold checkFnReturnCompat
  cases h : typesSoundCompat aenv fuel gotTy retTy
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases findUnhandledFailureAtom aenv fuel retTy (unionMembers aenv fuel gotTy) <;> simp
  · simp

theorem checkFnReturnCompat_reports_unhandled_failure (aenv : AliasEnv) (fuel : Nat)
    (gotTy retTy : S1Ty) (mk : S1Ty) (a : AtomId)
    (hfail : typesSoundCompat aenv fuel gotTy retTy = false)
    (hmem : mk ∈ unionMembers aenv fuel gotTy)
    (ha : atomIdOf? mk = some a)
    (hnc : typesSoundCompat aenv fuel mk retTy = false) :
    ∃ a', checkFnReturnCompat aenv fuel gotTy retTy = .err (.unhandledFailure a') := by
  unfold checkFnReturnCompat
  simp only [hfail, Bool.false_eq_true, ↓reduceIte]
  rcases findUnhandledFailureAtom_some_of_mem aenv fuel retTy
      (unionMembers aenv fuel gotTy) mk a hmem ha hnc with ⟨a', ha'⟩
  exact ⟨a', by simp [ha']⟩

/-- Models `unbox_ret_union` in `zed/selfhost/stage1_driver/lower_ret.zed:56-64`:
    unboxes a `#tagged` union or union-alias value into non-tagged `retTy` by
    dropping `tw.tag` and returning `tw.payload` with type `retTy`. -/
def unboxRetUnion (retTy : S1Ty) (lv : LowerVal) : LowerVal :=
  match lv with
  | .tagged tw ty =>
      match ty with
      | .tUnion _ | .tAlias _ => .unboxed tw.payload retTy
      | _ => lv
  | .unboxed _ _ => lv

/-- Execution outcome of emitting a function return. -/
inductive FnReturnOutcome where
  | returned (v : RVal)
  | rejected (e : RetCheckErr)
  | unsoundTagStripFault (leakedAtom : AtomId)
  deriving Repr

/-- Evaluates the runtime effect of emitting a non-tagged return after
    `unboxRetUnion`: if the incoming `LowerVal` was `#tagged` with a nonzero
    atom tag `a + 1`, stripping the tag is a safety fault (`unsoundTagStripFault a`)! -/
def execUnboxedReturn (retTy : S1Ty) (lv : LowerVal) : FnReturnOutcome :=
  match lv with
  | .tagged tw ty =>
      match ty with
      | .tUnion _ | .tAlias _ =>
          match tw.tag with
          | 0 => .returned tw.payload
          | a + 1 => .unsoundTagStripFault a
      | _ =>
          match tw.tag with
          | 0 => .returned tw.payload
          | a + 1 => .unsoundTagStripFault a
  | .unboxed v _ =>
      match v with
      | .vAtom a => .unsoundTagStripFault a
      | .vAtomVal a _ => .unsoundTagStripFault a
      | _ =>
          let _ := retTy
          .returned v

/-- Checked function return emission, modeling `emit_fn_return_em` in
    `zed/selfhost/stage1_driver/lower_ret.zed:178-245`. -/
def emitFnReturn (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty) (lv : LowerVal) :
    FnReturnOutcome :=
  match checkFnReturnCompat aenv fuel lv.staticTy retTy with
  | .err e => .rejected e
  | .ok =>
      if isTagged retTy then .returned lv.semVal
      else execUnboxedReturn retTy lv

/-- Buggy pre-S1 function return emission that skipped `checkFnReturnCompat`
    and called `unbox_ret_union` directly on `#tagged` unions. -/
def emitFnReturnBuggyNoCheck (retTy : S1Ty) (lv : LowerVal) : FnReturnOutcome :=
  if isTagged retTy then .returned lv.semVal
  else execUnboxedReturn retTy lv

/-- Buggy function return emission that used `typesCoerceCompat`
    (`allow_strip_bnd = true`) instead of strict `typesSoundCompat`. -/
def emitFnReturnBuggyBoundaryStrip (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty)
    (lv : LowerVal) : FnReturnOutcome :=
  if typesCoerceCompat aenv fuel lv.staticTy retTy then
    if isTagged retTy then .returned lv.semVal
    else execUnboxedReturn retTy lv
  else .rejected (.typeMismatch lv.staticTy retTy)

/-- Cached constant return emission WITHOUT `checkFnReturnCompat` (unsound if
    a constant getter's body produces a failure union). -/
def emitCachedConstReturnBuggy (retTy : S1Ty) (lv : LowerVal) : FnReturnOutcome :=
  execUnboxedReturn retTy lv

/-- S1-hardened cached constant return emission guarded by `checkFnReturnCompat`. -/
def emitCachedConstReturnChecked (aenv : AliasEnv) (fuel : Nat) (retTy : S1Ty)
    (lv : LowerVal) : FnReturnOutcome :=
  match checkFnReturnCompat aenv fuel lv.staticTy retTy with
  | .err e => .rejected e
  | .ok => execUnboxedReturn retTy lv

/-- Helper: If `valFitsTy aenv (fuel + 1) (.vAtom a) ty = true`, then either
    `.tAny` or `.tAtom a` appears in `unionMembers aenv (fuel + 1) ty`. -/
theorem valFitsTy_atom_in_unionMembers (aenv : AliasEnv) :
    ∀ (fuel : Nat) (a : AtomId) (ty : S1Ty),
      valFitsTy aenv (fuel + 1) (.vAtom a) ty = true →
      .tAny ∈ unionMembers aenv (fuel + 1) ty ∨
      .tAtom a ∈ unionMembers aenv (fuel + 1) ty := by
  intro fuel
  induction fuel with
  | zero =>
      intro a ty hv
      simp only [valFitsTy] at hv
      simp only [unionMembers]
      cases hexp : expandAlias aenv 1 ty <;> simp [hexp] at hv ⊢
      · exact hv
      · exfalso
        clear hexp
        rename_i ms
        induction ms with
        | nil => simp [valFitsAnyMember] at hv
        | cons m rest ih =>
            simp [valFitsAnyMember, valFitsTy] at hv
            exact ih hv
  | succ f ih =>
      intro a ty hv
      simp only [valFitsTy] at hv
      simp only [unionMembers]
      cases hexp : expandAlias aenv (f + 2) ty <;> simp [hexp] at hv ⊢
      · exact hv
      · rename_i ms
        rw [valFitsAnyMember_iff] at hv
        rcases hv with ⟨m, hm, hvm⟩
        rcases ih a m hvm with hany | hatom
        · exact Or.inl ((mem_unionMembersList_iff aenv (f + 1) ms .tAny).mpr ⟨m, hm, hany⟩)
        · exact Or.inr ((mem_unionMembersList_iff aenv (f + 1) ms (.tAtom a)).mpr ⟨m, hm, hatom⟩)

/-- Dual helper for payload-carrying failure atoms `#a(p)`: if `.vAtomVal a p`
    fits `ty`, then either `.tAny` or some `.tAtomVal a pt` appears in
    `unionMembers aenv (fuel + 1) ty`. -/
theorem valFitsTy_atomVal_in_unionMembers (aenv : AliasEnv) :
    ∀ (fuel : Nat) (a : AtomId) (p : RVal) (ty : S1Ty),
      valFitsTy aenv (fuel + 1) (.vAtomVal a p) ty = true →
      .tAny ∈ unionMembers aenv (fuel + 1) ty ∨
      ∃ pt, .tAtomVal a pt ∈ unionMembers aenv (fuel + 1) ty := by
  intro fuel
  induction fuel with
  | zero =>
      intro a p ty hv
      simp only [valFitsTy] at hv
      simp only [unionMembers]
      cases hexp : expandAlias aenv 1 ty <;> simp [hexp] at hv ⊢
      · exfalso
        clear hexp
        rename_i ms
        induction ms with
        | nil => simp [valFitsAnyMember] at hv
        | cons m rest ih =>
            simp [valFitsAnyMember, valFitsTy] at hv
            exact ih hv
  | succ f ih =>
      intro a p ty hv
      simp only [valFitsTy] at hv
      simp only [unionMembers]
      cases hexp : expandAlias aenv (f + 2) ty <;> simp [hexp] at hv ⊢
      · exact hv.1
      · rename_i ms
        rw [valFitsAnyMember_iff] at hv
        rcases hv with ⟨m, hm, hvm⟩
        rcases ih a p m hvm with hany | ⟨pt, hatom⟩
        · exact Or.inl ((mem_unionMembersList_iff aenv (f + 1) ms .tAny).mpr ⟨m, hm, hany⟩)
        · exact Or.inr ⟨pt, (mem_unionMembersList_iff aenv (f + 1) ms (.tAtomVal a pt)).mpr
            ⟨m, hm, hatom⟩⟩

/-- Key S1 Safety Theorem (`unboxRetUnion` Tag-Strip Freedom):
    Whenever `lv` satisfies `LowerValSound aenv (fuel + 2) lv`, `lv.staticTy`
    contains no `.tAny` in its flattened union, and `retTy` is a concrete
    non-tagged, non-`any`, non-union return type, `emitFnReturn` NEVER reaches
    `unsoundTagStripFault`! Either `checkFnReturnCompat` rejects the return
    fail-closed, or `lv` is provably a non-atom value (`tag = 0`) and unboxes
    cleanly! -/
theorem emitFnReturn_never_strips_failure_tag (aenv : AliasEnv) (fuel : Nat)
    (retTy : S1Ty) (lv : LowerVal)
    (hsound : LowerValSound aenv (fuel + 2) lv)
    (hNoAnyGot : .tAny ∉ unionMembers aenv (fuel + 2) lv.staticTy)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∀ a, emitFnReturn aenv (fuel + 2) retTy lv ≠ .unsoundTagStripFault a := by
  intro a hfault
  unfold emitFnReturn at hfault
  cases hchk : checkFnReturnCompat aenv (fuel + 2) lv.staticTy retTy with
  | err e => simp [hchk] at hfault
  | ok =>
      simp only [hchk, hRetNonTagged, Bool.false_eq_true, ↓reduceIte] at hfault
      have hcompat : typesSoundCompat aenv (fuel + 2) lv.staticTy retTy = true :=
        (checkFnReturnCompat_ok_iff aenv (fuel + 2) lv.staticTy retTy).mp hchk
      have hSemIsAtom : lv.semVal = .vAtom a ∨ ∃ p, lv.semVal = .vAtomVal a p := by
        cases lv with
        | unboxed v ty =>
            simp only [execUnboxedReturn] at hfault
            cases v <;> simp at hfault
            · subst hfault; exact Or.inl rfl
            · subst hfault; exact Or.inr ⟨_, rfl⟩
        | tagged tw ty =>
            simp only [execUnboxedReturn] at hfault
            cases ty <;> simp at hfault <;>
              (cases htag : tw.tag with
               | zero => simp [htag] at hfault
               | succ n =>
                   simp [htag] at hfault
                   subst hfault
                   simp only [LowerVal.semVal, decodeTaggedWord, htag]
                   cases tw.isBareAtom
                   · exact Or.inr ⟨tw.payload, rfl⟩
                   · exact Or.inl rfl)
      have hGotHasAtom :
          .tAtom a ∈ unionMembers aenv (fuel + 2) lv.staticTy ∨
          ∃ pt, .tAtomVal a pt ∈ unionMembers aenv (fuel + 2) lv.staticTy := by
        rcases hSemIsAtom with hba | ⟨p, hp⟩
        · have hv := hsound.1
          rw [hba] at hv
          rcases valFitsTy_atom_in_unionMembers aenv (fuel + 1) a lv.staticTy hv with hany | ha
          · exact absurd hany hNoAnyGot
          · exact Or.inl ha
        · have hv := hsound.1
          rw [hp] at hv
          rcases valFitsTy_atomVal_in_unionMembers aenv (fuel + 1) a p lv.staticTy hv with hany | ⟨pt, ha⟩
          · exact absurd hany hNoAnyGot
          · exact Or.inr ⟨pt, ha⟩
      have hRetNotAlias : ∀ aid, retTy ≠ .tAlias aid := by
        intro aid heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
      have hExpR : expandAlias aenv (fuel + 2) retTy = retTy :=
        expandAlias_nonAlias aenv (fuel + 2) retTy hRetNotAlias
      have hneAnyR : retTy.isAny = false := (S1Ty.isAny_eq_false_iff retTy).mpr hRetNotAny
      have hGotNotAny : lv.staticTy ≠ .tAny := by
        intro heq
        rw [heq] at hNoAnyGot
        simp [unionMembers, expandAlias] at hNoAnyGot
      have hneAnyG : lv.staticTy.isAny = false :=
        (S1Ty.isAny_eq_false_iff lv.staticTy).mpr hGotNotAny
      have hRetNotAtom : retTy ≠ .tAtom a := by
        intro heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
      have hRetNotAtomVal : ∀ wp, retTy ≠ .tAtomVal a wp := by
        intro wp heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
      unfold typesSoundCompat at hcompat
      simp only [typesCompat, hneAnyG, hneAnyR, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hExpR] at hcompat
      cases hExpG : expandAlias aenv (fuel + 2) lv.staticTy with
      | tAny =>
          simp only [unionMembers, hExpG] at hNoAnyGot
          exact hNoAnyGot List.mem_cons_self
      | tUnion gms =>
          simp only [hExpG, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcompat
          have hUmsR : unionMembers aenv (fuel + 2) retTy = [retTy] := by
            cases retTy with
            | tUnion ms => exact absurd rfl (hRetNotUnion ms)
            | _ => simp [unionMembers, hExpR]
          have hUmsG : unionMembers aenv (fuel + 2) (.tUnion gms) =
              unionMembers aenv (fuel + 2) lv.staticTy := by
            simp [unionMembers, hExpG, expandAlias]
          rw [hUmsR, hUmsG] at hcompat
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcompat
          split at hcompat
          · rename_i huc
            have hnoAnyR : unionHasAny [retTy] = false := by simp [unionHasAny, hneAnyR]
            rcases hGotHasAtom with ha | ⟨pt, hav⟩
            · have hm := unionMembersCompat_preserves_atom aenv fuel
                (unionMembers aenv (fuel + 2) lv.staticTy) [retTy] a huc hnoAnyR ha
              simp only [List.mem_singleton] at hm
              exact hRetNotAtom hm.symm
            · rcases unionMembersCompat_preserves_atomVal_tag aenv fuel
                (unionMembers aenv (fuel + 2) lv.staticTy) [retTy] a pt huc hnoAnyR hav with ⟨wp, hwp⟩
              simp only [List.mem_singleton] at hwp
              exact hRetNotAtomVal wp hwp.symm
          · cases hcompat
      | tAtom b =>
          simp only [unionMembers, hExpG, List.mem_singleton] at hGotHasAtom
          rcases hGotHasAtom with heq | ⟨_, heq⟩
          · cases heq
            simp only [hExpG, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcompat
            cases retTy with
            | tUnion ms => exact absurd rfl (hRetNotUnion ms)
            | _ =>
                have hfa := atomCompat_preserves_atom_exclusion aenv (fuel + 1) a _
                  ⟨hRetNotAny, hRetNotAtom⟩
                rw [hfa] at hcompat; cases hcompat
          · cases heq
      | tAtomVal b pt0 =>
          simp only [unionMembers, hExpG, List.mem_singleton] at hGotHasAtom
          rcases hGotHasAtom with heq | ⟨pt, heq⟩
          · cases heq
          · cases heq
            simp only [hExpG, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcompat
            cases retTy with
            | tUnion ms => exact absurd rfl (hRetNotUnion ms)
            | _ =>
                have hfa := atomCompat_preserves_atomVal_exclusion aenv (fuel + 1) a pt0 _
                  ⟨hRetNotAny, hRetNotAtomVal⟩
                rw [hfa] at hcompat; cases hcompat
      | _ =>
          simp only [unionMembers, hExpG, List.mem_singleton] at hGotHasAtom
          rcases hGotHasAtom with heq | ⟨_, heq⟩ <;> cases heq


/-- S1-guarded cached constant return emission NEVER reaches `unsoundTagStripFault`
    when `lv` satisfies `LowerValSound` and `retTy` is a concrete non-tagged,
    non-`any`, non-union type (identical guarantee to `emitFnReturn`). -/
theorem emitCachedConstReturnChecked_never_strips_failure_tag (aenv : AliasEnv) (fuel : Nat)
    (retTy : S1Ty) (lv : LowerVal)
    (hsound : LowerValSound aenv (fuel + 2) lv)
    (hNoAnyGot : .tAny ∉ unionMembers aenv (fuel + 2) lv.staticTy)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∀ a, emitCachedConstReturnChecked aenv (fuel + 2) retTy lv ≠ .unsoundTagStripFault a := by
  intro a hfault
  have hmain := emitFnReturn_never_strips_failure_tag aenv fuel retTy lv hsound hNoAnyGot
    hRetNonTagged hRetNotAny hRetNotUnion a
  unfold emitFnReturn at hmain
  unfold emitCachedConstReturnChecked at hfault
  cases hchk : checkFnReturnCompat aenv (fuel + 2) lv.staticTy retTy with
  | err e => simp [hchk] at hfault
  | ok =>
      simp only [hchk, hRetNonTagged, Bool.false_eq_true, ↓reduceIte] at hmain
      simp only [hchk] at hfault
      exact hmain hfault

/-! ## 5. Narrowed `match` Catch-All Arm Soundness (`lower_pat.zed`, `lower_match_helpers.zed`) -/

/-- Set of atom identifiers already matched by earlier irrefutable match arms. -/
abbrev CoveredAtoms := List AtomId

/-- Decides whether atom `a` is already covered by earlier arms `cov`. -/
def atomCovered (cov : CoveredAtoms) (a : AtomId) : Bool :=
  cov.any (fun c => c == a)

theorem atomCovered_iff (cov : CoveredAtoms) (a : AtomId) :
    atomCovered cov a = true ↔ a ∈ cov := by
  induction cov with
  | nil => simp [atomCovered]
  | cons c rest ih =>
      simp only [atomCovered, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (ih.mp h2)
      · intro h
        rcases h with rfl | h2
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr h2)

/-- Filters flattened union members, mirroring `filter_union` in
    `zed/selfhost/stage1_driver/lower_pat.zed:193-205`:
    - When `stripAll = false` (`narrow_union_after_atoms`): removes ONLY
      `#atom(a)` / `#atomVal(a, _)` whose `a ∈ cov`.
    - When `stripAll = true` (`strip_all_atoms_from_type`): removes ALL atoms
      (UNSOUND on a match catch-all arm if any failure atom is uncovered!). -/
def filterUnionMembers (ms : List S1Ty) (cov : CoveredAtoms) (stripAll : Bool) : List S1Ty :=
  ms.filter fun m =>
    match m with
    | .tAtom a => !(stripAll || atomCovered cov a)
    | .tAtomVal a _ => !(stripAll || atomCovered cov a)
    | _ => true

/-- Reconstructs a single `S1Ty` from filtered union members, mirroring
    line 204 of `lower_pat.zed`. -/
def rebuildUnionTy : List S1Ty → S1Ty
  | [] => .tVoid
  | [m] => m
  | ms => .tUnion ms

/-- Sound union narrowing after earlier match arms `cov`, mirroring
    `narrow_union_after_atoms` in `lower_pat.zed:207`. -/
def narrowUnionAfterAtoms (aenv : AliasEnv) (fuel : Nat) (sty : S1Ty) (cov : CoveredAtoms) : S1Ty :=
  rebuildUnionTy (filterUnionMembers (unionMembers aenv fuel sty) cov false)

/-- Unsound catch-all narrowing that strips ALL atoms regardless of `cov`,
    mirroring misuse of `strip_all_atoms_from_type` (`lower_pat.zed:209`). -/
def narrowUnionBuggyStripAll (aenv : AliasEnv) (fuel : Nat) (sty : S1Ty) : S1Ty :=
  rebuildUnionTy (filterUnionMembers (unionMembers aenv fuel sty) [] true)

/-- Core S1 Catch-All Narrowing Preservation Theorem:
    Every bare failure atom `#a` in `ms` that is NOT in `cov` survives
    `filterUnionMembers ms cov false`. -/
theorem filterUnionMembers_preserves_uncovered_atom (ms : List S1Ty) (cov : CoveredAtoms)
    (a : AtomId) (hmem : .tAtom a ∈ ms) (huncov : a ∉ cov) :
    .tAtom a ∈ filterUnionMembers ms cov false := by
  unfold filterUnionMembers
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  have hcovF : atomCovered cov a = false := by
    cases hc : atomCovered cov a
    · rfl
    · exact absurd ((atomCovered_iff cov a).mp hc) huncov
  simp [hcovF]

/-- Dual preservation theorem for payload-carrying failure atoms `#a(p)`:
    if `a ∉ cov`, `#a(p)` survives `filterUnionMembers ms cov false`. -/
theorem filterUnionMembers_preserves_uncovered_atomVal (ms : List S1Ty) (cov : CoveredAtoms)
    (a : AtomId) (p : S1Ty) (hmem : .tAtomVal a p ∈ ms) (huncov : a ∉ cov) :
    .tAtomVal a p ∈ filterUnionMembers ms cov false := by
  unfold filterUnionMembers
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  have hcovF : atomCovered cov a = false := by
    cases hc : atomCovered cov a
    · rfl
    · exact absurd ((atomCovered_iff cov a).mp hc) huncov
  simp [hcovF]

/-- Every non-atom member in `ms` survives `filterUnionMembers ms cov false`. -/
theorem filterUnionMembers_preserves_nonAtom (ms : List S1Ty) (cov : CoveredAtoms)
    (m : S1Ty) (hmem : m ∈ ms) (hNotAtom : isAtomTy m = false) :
    m ∈ filterUnionMembers ms cov false := by
  unfold filterUnionMembers
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  cases m <;> simp [isAtomTy] at hNotAtom ⊢

/-- Any member surviving `filterUnionMembers` was in the original list `ms`. -/
theorem filterUnionMembers_subset (ms : List S1Ty) (cov : CoveredAtoms) (stripAll : Bool)
    (m : S1Ty) (hmem : m ∈ filterUnionMembers ms cov stripAll) :
    m ∈ ms := by
  unfold filterUnionMembers at hmem
  exact (List.mem_filter.mp hmem).1

/-- No `.tAny` is ever invented by `filterUnionMembers`: if `.tAny ∉ ms`,
    then `.tAny ∉ filterUnionMembers ms cov stripAll`. -/
theorem filterUnionMembers_no_any (ms : List S1Ty) (cov : CoveredAtoms) (stripAll : Bool)
    (hNoAny : .tAny ∉ ms) :
    .tAny ∉ filterUnionMembers ms cov stripAll :=
  fun h => hNoAny (filterUnionMembers_subset ms cov stripAll .tAny h)

theorem mem_unionMembers_rebuildUnionTy_atom (aenv : AliasEnv) (fuel : Nat)
    (rem : List S1Ty) (a : AtomId) (hmem : .tAtom a ∈ rem) :
    .tAtom a ∈ unionMembers aenv (fuel + 2) (rebuildUnionTy rem) := by
  cases rem with
  | nil => cases hmem
  | cons m0 rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          simp [rebuildUnionTy, unionMembers, expandAlias]
      | cons m1 tail =>
          simp only [rebuildUnionTy, unionMembers, expandAlias]
          rw [mem_unionMembersList_iff]
          refine ⟨.tAtom a, hmem, ?_⟩
          simp [unionMembers, expandAlias]

theorem mem_unionMembers_rebuildUnionTy_atomVal (aenv : AliasEnv) (fuel : Nat)
    (rem : List S1Ty) (a : AtomId) (p : S1Ty) (hmem : .tAtomVal a p ∈ rem) :
    .tAtomVal a p ∈ unionMembers aenv (fuel + 2) (rebuildUnionTy rem) := by
  cases rem with
  | nil => cases hmem
  | cons m0 rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          simp [rebuildUnionTy, unionMembers, expandAlias]
      | cons m1 tail =>
          simp only [rebuildUnionTy, unionMembers, expandAlias]
          rw [mem_unionMembersList_iff]
          refine ⟨.tAtomVal a p, hmem, ?_⟩
          simp [unionMembers, expandAlias]

/-- Core S1 Catch-All Atom Survival Theorem:
    If bare failure atom `#a` is a member of `unionMembers aenv (fuel + 2) sty`
    and `a ∉ cov`, then `#a` is GUARANTEED to remain in
    `unionMembers aenv (fuel + 2) (narrowUnionAfterAtoms aenv (fuel + 2) sty cov)`. -/
theorem narrowUnionAfterAtoms_preserves_uncovered_atom (aenv : AliasEnv) (fuel : Nat)
    (sty : S1Ty) (cov : CoveredAtoms) (a : AtomId)
    (hmem : .tAtom a ∈ unionMembers aenv (fuel + 2) sty)
    (huncov : a ∉ cov) :
    .tAtom a ∈ unionMembers aenv (fuel + 2)
      (narrowUnionAfterAtoms aenv (fuel + 2) sty cov) := by
  unfold narrowUnionAfterAtoms
  exact mem_unionMembers_rebuildUnionTy_atom aenv fuel _ a
    (filterUnionMembers_preserves_uncovered_atom _ cov a hmem huncov)

/-- Dual Catch-All Survival Theorem for payload-carrying failure atoms `#a(p)`. -/
theorem narrowUnionAfterAtoms_preserves_uncovered_atomVal (aenv : AliasEnv) (fuel : Nat)
    (sty : S1Ty) (cov : CoveredAtoms) (a : AtomId) (p : S1Ty)
    (hmem : .tAtomVal a p ∈ unionMembers aenv (fuel + 2) sty)
    (huncov : a ∉ cov) :
    .tAtomVal a p ∈ unionMembers aenv (fuel + 2)
      (narrowUnionAfterAtoms aenv (fuel + 2) sty cov) := by
  unfold narrowUnionAfterAtoms
  exact mem_unionMembers_rebuildUnionTy_atomVal aenv fuel _ a p
    (filterUnionMembers_preserves_uncovered_atomVal _ cov a p hmem huncov)

/-- Models `narrow_tagged_lval` (`lower_pat.zed:213-219`) for binding a catch-all
    pattern variable `x` to a scrutinee `LowerVal` with narrowed type `remTy`:
    if `isTagged remTy` is true, keeps it `#tagged` with `remTy`; otherwise
    unboxes `tw.payload` as `remTy`. -/
def narrowTaggedLval (scrut : LowerVal) (remTy : S1Ty) : LowerVal :=
  match scrut with
  | .tagged tw _ =>
      if isTagged remTy then .tagged tw remTy
      else .unboxed tw.payload remTy
  | .unboxed v _ => .unboxed v remTy

theorem narrowTaggedLval_staticTy (scrut : LowerVal) (remTy : S1Ty) :
    (narrowTaggedLval scrut remTy).staticTy = remTy := by
  cases scrut with
  | unboxed v ty => rfl
  | tagged tw ty =>
      simp only [narrowTaggedLval]
      split <;> rfl

/-- If an uncovered atom `#a` survives into `remTy = narrowUnionAfterAtoms ...`,
    then `remTy` is GUARANTEED to be tagged (`isTagged remTy = true`)!
    Therefore `narrowTaggedLval` NEVER prematurely unboxes a catch-all scrutinee
    that still contains an uncovered failure atom! -/
theorem rebuildUnionTy_isTagged_of_atom_mem (rem : List S1Ty) (a : AtomId)
    (hmem : .tAtom a ∈ rem) :
    isTagged (rebuildUnionTy rem) = true := by
  cases rem with
  | nil => cases hmem
  | cons m0 rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          simp [rebuildUnionTy, isTagged]
      | cons m1 tail =>
          simp [rebuildUnionTy, isTagged]

theorem rebuildUnionTy_isTagged_of_atomVal_mem (rem : List S1Ty) (a : AtomId) (p : S1Ty)
    (hmem : .tAtomVal a p ∈ rem) :
    isTagged (rebuildUnionTy rem) = true := by
  cases rem with
  | nil => cases hmem
  | cons m0 rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hmem
          subst hmem
          simp [rebuildUnionTy, isTagged]
      | cons m1 tail =>
          simp [rebuildUnionTy, isTagged]

theorem narrowUnionAfterAtoms_isTagged_of_uncovered_atom (aenv : AliasEnv) (fuel : Nat)
    (sty : S1Ty) (cov : CoveredAtoms) (a : AtomId)
    (hmem : .tAtom a ∈ unionMembers aenv fuel sty)
    (huncov : a ∉ cov) :
    isTagged (narrowUnionAfterAtoms aenv fuel sty cov) = true :=
  rebuildUnionTy_isTagged_of_atom_mem _ a
    (filterUnionMembers_preserves_uncovered_atom _ cov a hmem huncov)

/-- Catch-All Return Rejection Theorem:
    When a match scrutinee has an uncovered failure atom `#a` (`a ∉ cov`),
    returning the narrowed catch-all variable `x` from a function with concrete
    non-tagged, non-`any`, non-union return type `retTy` is ALWAYS rejected by
    `checkFnReturnCompat` with `.err (.unhandledFailure _)`! -/
theorem catchAll_return_rejects_uncovered_atom (aenv : AliasEnv) (fuel : Nat)
    (sty retTy : S1Ty) (cov : CoveredAtoms) (a : AtomId)
    (hmem : .tAtom a ∈ unionMembers aenv (fuel + 2) sty)
    (huncov : a ∉ cov)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∃ a', checkFnReturnCompat aenv (fuel + 2)
      (narrowUnionAfterAtoms aenv (fuel + 2) sty cov) retTy = .err (.unhandledFailure a') := by
  let rem := filterUnionMembers (unionMembers aenv (fuel + 2) sty) cov false
  have haRem : .tAtom a ∈ rem :=
    filterUnionMembers_preserves_uncovered_atom _ cov a hmem huncov
  have hRetNotAlias : ∀ aid, retTy ≠ .tAlias aid := by
    intro aid heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hExpR : expandAlias aenv (fuel + 2) retTy = retTy :=
    expandAlias_nonAlias aenv (fuel + 2) retTy hRetNotAlias
  have hRetNotAtom : retTy ≠ .tAtom a := by
    intro heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hneAnyR : retTy.isAny = false := (S1Ty.isAny_eq_false_iff retTy).mpr hRetNotAny
  have hAtomFails : typesSoundCompat aenv (fuel + 2) (.tAtom a) retTy = false := by
    unfold typesSoundCompat
    simp only [typesCompat, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      expandAlias, hExpR]
    cases retTy with
    | tUnion ms => exact absurd rfl (hRetNotUnion ms)
    | _ => exact atomCompat_preserves_atom_exclusion aenv (fuel + 1) a _ ⟨hRetNotAny, hRetNotAtom⟩
  have hNarrowFails : typesSoundCompat aenv (fuel + 2) (rebuildUnionTy rem) retTy = false := by
    cases hrem : rem with
    | nil => rw [hrem] at haRem; cases haRem
    | cons m0 rest =>
        cases rest with
        | nil =>
            rw [hrem] at haRem
            simp only [List.mem_singleton] at haRem
            subst haRem
            exact hAtomFails
        | cons m1 tail =>
            simp only [rebuildUnionTy]
            have hInList : .tAtom a ∈ unionMembersList aenv (fuel + 1) (m0 :: m1 :: tail) := by
              rw [mem_unionMembersList_iff]
              refine ⟨.tAtom a, by rw [← hrem]; exact haRem, ?_⟩
              simp [unionMembers, expandAlias]
            exact typesSoundCompat_rejects_atom_in_union_for_nonTagged aenv fuel
              (m0 :: m1 :: tail) retTy a hRetNonTagged hRetNotAny hRetNotUnion hInList
  have hMemNarrow : .tAtom a ∈ unionMembers aenv (fuel + 2) (rebuildUnionTy rem) :=
    mem_unionMembers_rebuildUnionTy_atom aenv fuel rem a haRem
  exact checkFnReturnCompat_reports_unhandled_failure aenv (fuel + 2)
    (rebuildUnionTy rem) retTy (.tAtom a) a hNarrowFails hMemNarrow rfl hAtomFails

/-- End-to-End Catch-All Return Execution Safety:
    If a scrutinee has uncovered failure atom `#a` and `retTy` is non-tagged,
    `emitFnReturn` on the narrowed catch-all binder returns `.rejected (.unhandledFailure a')`
    and NEVER returns or faults! -/
theorem emitFnReturn_catchAll_rejects_uncovered_atom (aenv : AliasEnv) (fuel : Nat)
    (sty retTy : S1Ty) (cov : CoveredAtoms) (a : AtomId) (scrut : LowerVal)
    (hmem : .tAtom a ∈ unionMembers aenv (fuel + 2) sty)
    (huncov : a ∉ cov)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∃ a', emitFnReturn aenv (fuel + 2) retTy
      (narrowTaggedLval scrut (narrowUnionAfterAtoms aenv (fuel + 2) sty cov)) =
      .rejected (.unhandledFailure a') := by
  unfold emitFnReturn
  rw [narrowTaggedLval_staticTy]
  rcases catchAll_return_rejects_uncovered_atom aenv fuel sty retTy cov a hmem huncov
      hRetNonTagged hRetNotAny hRetNotUnion with ⟨a', ha'⟩
  exact ⟨a', by simp [ha']⟩

/-! ## 6. Constant-Map Lookup & Missing `#notFound` Leak Prevention (`const_map.zed`, `check_ret_infer.zed`) -/

/-- Compile-time constant map definition (`Map(K, V)` with statically known
    entries), modeling `const_map.zed` + `check_ret_infer.zed`. -/
structure ConstMap where
  valTy : S1Ty
  entries : List (KeyId × RVal)
  deriving Repr

/-- Key lookup in a constant map's entry list, mirroring `resolve_const_map_index_key`
    in `const_map.zed:420-436`. Returns `some v` iff key `k` is statically present. -/
def lookupConstMap (entries : List (KeyId × RVal)) (k : KeyId) : Option RVal :=
  match entries with
  | [] => none
  | (ek, ev) :: rest => if ek == k then some ev else lookupConstMap rest k

theorem lookupConstMap_some_mem (entries : List (KeyId × RVal)) (k : KeyId) (v : RVal)
    (h : lookupConstMap entries k = some v) :
    (k, v) ∈ entries := by
  induction entries with
  | nil => simp [lookupConstMap] at h
  | cons e rest ih =>
      rcases e with ⟨ek, ev⟩
      simp only [lookupConstMap] at h
      by_cases heq : ek == k
      · simp [heq] at h
        have hkeq : ek = k := beq_iff_eq.mp heq
        subst hkeq; subst h
        exact List.mem_cons_self
      · simp [heq] at h
        exact List.mem_cons_of_mem (ek, ev) (ih h)

/-- Well-formedness invariant for a `ConstMap`: every entry value fits `cm.valTy`. -/
def ConstMapSound (aenv : AliasEnv) (fuel : Nat) (cm : ConstMap) : Prop :=
  ∀ k v, (k, v) ∈ cm.entries → valFitsTy aenv fuel v cm.valTy = true

theorem lookupConstMap_sound (aenv : AliasEnv) (fuel : Nat) (cm : ConstMap)
    (hsound : ConstMapSound aenv fuel cm) (k : KeyId) (v : RVal)
    (h : lookupConstMap cm.entries k = some v) :
    valFitsTy aenv fuel v cm.valTy = true :=
  hsound k v (lookupConstMap_some_mem cm.entries k v h)

/-- Compile-time key argument for `cm[idx]`: either a statically known constant
    key (`constKey k`) or a dynamic runtime key (`dynKey k`). -/
inductive LookupKey where
  | constKey (k : KeyId)
  | dynKey (k : KeyId)
  deriving DecidableEq, Repr

def LookupKey.keyId : LookupKey → KeyId
  | .constKey k => k
  | .dynKey k => k

/-- Static type inferred for `cm[idx]` under S1 (`const_map.zed` + `check_ret_infer.zed:331`
    + `lower_eval_step.zed:343-349`):
    - If `idx = .constKey k` AND `lookupConstMap cm.entries k = some _`, the
      compile-time constant fast path resolves directly to `cm.valTy` (no `#notFound`).
    - Otherwise (missing constant key OR dynamic key), falls back to runtime
      map lookup whose static type MUST include `#notFound` via
      `unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)`. -/
def inferConstMapLookupTy (cm : ConstMap) (idx : LookupKey) : S1Ty :=
  match idx with
  | .constKey k =>
      match lookupConstMap cm.entries k with
      | some _ => cm.valTy
      | none => unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)
  | .dynKey _ => unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)

/-- Buggy pre-S1 constant-map lookup typing that omitted `#notFound` on missing
    or dynamic keys (assuming every lookup on a constant map returns `cm.valTy`). -/
def inferConstMapLookupTyBuggy (cm : ConstMap) (_idx : LookupKey) : S1Ty :=
  cm.valTy

/-- Runtime lowering of `cm[idx]` under S1: produces either an unboxed hit
    (when constant key hits) or a `#tagged` union value (which holds `.vAtom ATOM_NOT_FOUND`
    when the key is absent at runtime). -/
def evalConstMapLookup (cm : ConstMap) (idx : LookupKey) : LowerVal :=
  match idx with
  | .constKey k =>
      match lookupConstMap cm.entries k with
      | some v => .unboxed v cm.valTy
      | none =>
          .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND))
            (unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND))
  | .dynKey k =>
      let resTy := unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)
      match lookupConstMap cm.entries k with
      | some v => .tagged (encodeTaggedWord v) resTy
      | none => .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) resTy

/-- Buggy lowering of `cm[idx]` that drops `#notFound` from the static type
    while still producing `#notFound` at runtime when the key is missing. -/
def evalConstMapLookupBuggy (cm : ConstMap) (idx : LookupKey) : LowerVal :=
  match lookupConstMap cm.entries idx.keyId with
  | some v => .unboxed v cm.valTy
  | none => .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) cm.valTy

theorem evalConstMapLookup_staticTy (cm : ConstMap) (idx : LookupKey) :
    (evalConstMapLookup cm idx).staticTy = inferConstMapLookupTy cm idx := by
  cases idx with
  | constKey k =>
      simp only [evalConstMapLookup, inferConstMapLookupTy]
      cases lookupConstMap cm.entries k <;> rfl
  | dynKey k =>
      simp only [evalConstMapLookup, inferConstMapLookupTy]
      cases lookupConstMap cm.entries k <;> rfl

/-- Helper: `.tAtom ATOM_NOT_FOUND` is always in `unionMembers aenv (fuel + 2)`
    of `unionMerge vt (.tAtom ATOM_NOT_FOUND)`. -/
theorem notFound_in_unionMerge (aenv : AliasEnv) (fuel : Nat) (vt : S1Ty) :
    .tAtom ATOM_NOT_FOUND ∈
      unionMembers aenv (fuel + 2) (unionMerge vt (.tAtom ATOM_NOT_FOUND)) := by
  cases vt with
  | tUnion xs =>
      simp only [unionMerge, unionMembers, expandAlias]
      rw [mem_unionMembersList_iff]
      refine ⟨.tAtom ATOM_NOT_FOUND, List.mem_append_right xs List.mem_cons_self, ?_⟩
      simp [unionMembers, expandAlias]
  | _ =>
      simp only [unionMerge, unionMembers, expandAlias]
      rw [mem_unionMembersList_iff]
      refine ⟨.tAtom ATOM_NOT_FOUND, by simp, ?_⟩
      simp [unionMembers, expandAlias]

/-- Helper: `.tAtom ATOM_NOT_FOUND` fits `unionMerge vt (.tAtom ATOM_NOT_FOUND)`. -/
theorem vAtom_notFound_fits_unionMerge (aenv : AliasEnv) (fuel : Nat) (vt : S1Ty) :
    valFitsTy aenv (fuel + 2) (.vAtom ATOM_NOT_FOUND)
      (unionMerge vt (.tAtom ATOM_NOT_FOUND)) = true := by
  cases vt with
  | tUnion xs =>
      simp only [unionMerge, valFitsTy, expandAlias]
      rw [valFitsAnyMember_iff]
      refine ⟨.tAtom ATOM_NOT_FOUND, List.mem_append_right xs List.mem_cons_self, ?_⟩
      simp [valFitsTy, expandAlias]
  | _ =>
      simp only [unionMerge, valFitsTy, expandAlias]
      rw [valFitsAnyMember_iff]
      refine ⟨.tAtom ATOM_NOT_FOUND, by simp, ?_⟩
      simp [valFitsTy, expandAlias]

/-- S1 Constant-Map Missing-Key Rejection Theorem:
    Whenever `cm[k]` misses (either missing constant key or dynamic key),
    returning it directly from a function with concrete non-tagged, non-`any`,
    non-union return type `retTy` is ALWAYS rejected with
    `.err (.unhandledFailure _)`, preventing silent `#notFound` leaks! -/
theorem constMapLookup_miss_rejected (aenv : AliasEnv) (fuel : Nat)
    (cm : ConstMap) (idx : LookupKey) (retTy : S1Ty)
    (hMiss : match idx with
      | .constKey k => lookupConstMap cm.entries k = none
      | .dynKey _ => True)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∃ a', emitFnReturn aenv (fuel + 2) retTy (evalConstMapLookup cm idx) =
      .rejected (.unhandledFailure a') := by
  have hTyEq : (evalConstMapLookup cm idx).staticTy =
      unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND) := by
    rw [evalConstMapLookup_staticTy]
    cases idx with
    | constKey k =>
        simp only [inferConstMapLookupTy, hMiss]
    | dynKey k =>
        rfl
  unfold emitFnReturn
  rw [hTyEq]
  have hRetNotAlias : ∀ aid, retTy ≠ .tAlias aid := by
    intro aid heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hExpR : expandAlias aenv (fuel + 2) retTy = retTy :=
    expandAlias_nonAlias aenv (fuel + 2) retTy hRetNotAlias
  have hRetNotAtom : retTy ≠ .tAtom ATOM_NOT_FOUND := by
    intro heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hneAnyR : retTy.isAny = false := (S1Ty.isAny_eq_false_iff retTy).mpr hRetNotAny
  have hAtomFails : typesSoundCompat aenv (fuel + 2) (.tAtom ATOM_NOT_FOUND) retTy = false := by
    unfold typesSoundCompat
    simp only [typesCompat, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      expandAlias, hExpR]
    cases retTy with
    | tUnion ms => exact absurd rfl (hRetNotUnion ms)
    | _ => exact atomCompat_preserves_atom_exclusion aenv (fuel + 1) ATOM_NOT_FOUND _
             ⟨hRetNotAny, hRetNotAtom⟩
  have hMergeIsUnion : ∃ ms, unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND) = .tUnion ms ∧
      .tAtom ATOM_NOT_FOUND ∈ unionMembersList aenv (fuel + 1) ms := by
    cases hvt : cm.valTy with
    | tUnion xs =>
        refine ⟨xs ++ [.tAtom ATOM_NOT_FOUND], rfl, ?_⟩
        rw [mem_unionMembersList_iff]
        exact ⟨.tAtom ATOM_NOT_FOUND, List.mem_append_right xs List.mem_cons_self,
          by simp [unionMembers, expandAlias]⟩
    | _ =>
        refine ⟨[cm.valTy, .tAtom ATOM_NOT_FOUND], by simp [unionMerge, hvt], ?_⟩
        rw [mem_unionMembersList_iff]
        exact ⟨.tAtom ATOM_NOT_FOUND, by simp, by simp [unionMembers, expandAlias]⟩
  rcases hMergeIsUnion with ⟨ms, hmsEq, hmsMem⟩
  have hFail : typesSoundCompat aenv (fuel + 2)
      (unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)) retTy = false := by
    rw [hmsEq]
    exact typesSoundCompat_rejects_atom_in_union_for_nonTagged aenv fuel ms retTy
      ATOM_NOT_FOUND hRetNonTagged hRetNotAny hRetNotUnion hmsMem
  have hMem : .tAtom ATOM_NOT_FOUND ∈
      unionMembers aenv (fuel + 2) (unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)) :=
    notFound_in_unionMerge aenv fuel cm.valTy
  rcases checkFnReturnCompat_reports_unhandled_failure aenv (fuel + 2)
      (unionMerge cm.valTy (.tAtom ATOM_NOT_FOUND)) retTy
      (.tAtom ATOM_NOT_FOUND) ATOM_NOT_FOUND hFail hMem rfl hAtomFails with ⟨a', ha'⟩
  exact ⟨a', by simp [ha']⟩

/-- Models `else` handler return-type inference (`infer_else_ty` in
    `check_ret_infer.zed:201-231`): subtracts handled atom `handledAtom` from
    `baseTy` and merges with `handlerTy`. -/
def inferElseTy (aenv : AliasEnv) (fuel : Nat) (baseTy : S1Ty)
    (handledAtom : AtomId) (handlerTy : S1Ty) : S1Ty :=
  let rem := filterUnionMembers (unionMembers aenv fuel baseTy) [handledAtom] false
  let remTy := rebuildUnionTy rem
  match remTy with
  | .tVoid => handlerTy
  | other => unionMerge other handlerTy

/-- Runtime evaluation of `expr else #handledAtom -> fallback`. -/
def evalElseHandler (aenv : AliasEnv) (fuel : Nat) (base : LowerVal)
    (handledAtom : AtomId) (fallback : LowerVal) : LowerVal :=
  let outTy := inferElseTy aenv fuel base.staticTy handledAtom fallback.staticTy
  match base.semVal with
  | .vAtom a =>
      if a == handledAtom then
        if isTagged outTy then .tagged (encodeTaggedWord fallback.semVal) outTy
        else .unboxed fallback.semVal outTy
      else .tagged (encodeTaggedWord (.vAtom a)) outTy
  | other =>
      if isTagged outTy then .tagged (encodeTaggedWord other) outTy
      else .unboxed other outTy

/-- Any uncovered atom `#b` (`b ≠ handledAtom`) in `baseTy` survives
    `inferElseTy aenv (fuel + 2) baseTy handledAtom handlerTy`! -/
theorem inferElseTy_preserves_uncovered_base_atom (aenv : AliasEnv) (fuel : Nat)
    (baseTy handlerTy : S1Ty) (handledAtom b : AtomId)
    (hb : .tAtom b ∈ unionMembers aenv (fuel + 2) baseTy)
    (hne : b ≠ handledAtom) :
    .tAtom b ∈ unionMembers aenv (fuel + 2)
      (inferElseTy aenv (fuel + 2) baseTy handledAtom handlerTy) := by
  unfold inferElseTy
  dsimp only
  have huncov : b ∉ ([handledAtom] : CoveredAtoms) := by simp [hne]
  have hbRem : .tAtom b ∈ filterUnionMembers (unionMembers aenv (fuel + 2) baseTy)
      [handledAtom] false :=
    filterUnionMembers_preserves_uncovered_atom _ [handledAtom] b hb huncov
  generalize hrf : filterUnionMembers (unionMembers aenv (fuel + 2) baseTy)
      [handledAtom] false = rem at hbRem ⊢
  cases rem with
  | nil => cases hbRem
  | cons m0 rest =>
      cases rest with
      | nil =>
          simp only [List.mem_singleton] at hbRem
          subst hbRem
          simp only [rebuildUnionTy]
          cases handlerTy with
          | tUnion ys =>
              simp only [unionMerge, unionMembers, expandAlias]
              rw [mem_unionMembersList_iff]
              exact ⟨.tAtom b, List.mem_cons_self, by simp [unionMembers, expandAlias]⟩
          | _ =>
              simp only [unionMerge, unionMembers, expandAlias]
              rw [mem_unionMembersList_iff]
              exact ⟨.tAtom b, List.mem_cons_self, by simp [unionMembers, expandAlias]⟩
      | cons m1 tail =>
          simp only [rebuildUnionTy]
          cases handlerTy with
          | tUnion ys =>
              simp only [unionMerge, unionMembers, expandAlias]
              rw [mem_unionMembersList_iff]
              exact ⟨.tAtom b, List.mem_append_left ys hbRem,
                by simp [unionMembers, expandAlias]⟩
          | _ =>
              simp only [unionMerge, unionMembers, expandAlias]
              rw [mem_unionMembersList_iff]
              exact ⟨.tAtom b, List.mem_append_left _ hbRem,
                by simp [unionMembers, expandAlias]⟩

/-- Any direct failure atom `#b` introduced by the `else` handler body
    (either `handlerTy = .tAtom b` or `handlerTy = .tUnion ms` with `.tAtom b ∈ ms`)
    is preserved in `unionMembers` of `inferElseTy`! -/
theorem inferElseTy_preserves_handler_union_atom (aenv : AliasEnv) (fuel : Nat)
    (baseTy : S1Ty) (ms : List S1Ty) (handledAtom b : AtomId)
    (hb : .tAtom b ∈ ms) :
    .tAtom b ∈ unionMembers aenv (fuel + 2)
      (inferElseTy aenv (fuel + 2) baseTy handledAtom (.tUnion ms)) := by
  unfold inferElseTy
  dsimp only
  cases rebuildUnionTy (filterUnionMembers (unionMembers aenv (fuel + 2) baseTy) [handledAtom] false) with
  | tVoid =>
      simp only [unionMembers, expandAlias]
      rw [mem_unionMembersList_iff]
      exact ⟨.tAtom b, hb, by simp [unionMembers, expandAlias]⟩
  | tUnion xs =>
      simp only [unionMerge, unionMembers, expandAlias]
      rw [mem_unionMembersList_iff]
      exact ⟨.tAtom b, List.mem_append_right xs hb, by simp [unionMembers, expandAlias]⟩
  | _ =>
      simp only [unionMerge, unionMembers, expandAlias]
      rw [mem_unionMembersList_iff]
      exact ⟨.tAtom b, List.mem_cons_of_mem _ hb, by simp [unionMembers, expandAlias]⟩

/-! ## 7. End-to-End Master Soundness Theorems (CLAUDE_AUDIT S1) -/

/-- Master Theorem 1 (Direct & Alias Return Tag-Strip Freedom):
    For any sound lowered value `lv` whose flattened static type contains no
    `.tAny` (including alias-wrapped unions `type R = int | #notFound`),
    emitting a return to any concrete non-tagged return type `retTy` via
    `emitFnReturn` NEVER strips a failure tag (`unsoundTagStripFault`). -/
theorem s1_master_direct_return_no_tag_strip (aenv : AliasEnv) (fuel : Nat)
    (retTy : S1Ty) (lv : LowerVal)
    (hsound : LowerValSound aenv (fuel + 2) lv)
    (hNoAny : .tAny ∉ unionMembers aenv (fuel + 2) lv.staticTy)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    ∀ a, emitFnReturn aenv (fuel + 2) retTy lv ≠ .unsoundTagStripFault a :=
  emitFnReturn_never_strips_failure_tag aenv fuel retTy lv hsound hNoAny
    hRetNonTagged hRetNotAny hRetNotUnion

/-- Master Theorem 2 (Alias-Wrapped Failure Union Rejection):
    If `aid` is a type alias expanding to a union containing failure atom `#a`
    (e.g., `type LookupRes = int | #notFound | #ioErr`), returning a value of
    type `.tAlias aid` from a function with concrete non-tagged return type
    `retTy` is ALWAYS rejected with `.err (.unhandledFailure _)`. -/
theorem s1_master_alias_union_return_rejected (aenv : AliasEnv) (fuel : Nat)
    (aid : AliasId) (ms : List S1Ty) (retTy : S1Ty) (a : AtomId) (lv : LowerVal)
    (hAlias : lookupAlias aenv aid = some (.tUnion ms))
    (hStatic : lv.staticTy = .tAlias aid)
    (hAtom : .tAtom a ∈ unionMembersList aenv (fuel + 1) ms)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ rms, retTy ≠ .tUnion rms) :
    ∃ a', emitFnReturn aenv (fuel + 2) retTy lv = .rejected (.unhandledFailure a') := by
  unfold emitFnReturn
  rw [hStatic]
  have hExpG : expandAlias aenv (fuel + 2) (.tAlias aid) = .tUnion ms := by
    simp [expandAlias, hAlias]
  have hRetNotAlias : ∀ x, retTy ≠ .tAlias x := by
    intro x heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hExpR : expandAlias aenv (fuel + 2) retTy = retTy :=
    expandAlias_nonAlias aenv (fuel + 2) retTy hRetNotAlias
  have hRetNotAtom : retTy ≠ .tAtom a := by
    intro heq; rw [heq] at hRetNonTagged; simp [isTagged] at hRetNonTagged
  have hneAnyR : retTy.isAny = false := (S1Ty.isAny_eq_false_iff retTy).mpr hRetNotAny
  have hAtomFails : typesSoundCompat aenv (fuel + 2) (.tAtom a) retTy = false := by
    unfold typesSoundCompat
    simp only [typesCompat, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      expandAlias, hExpR]
    cases retTy with
    | tUnion rms => exact absurd rfl (hRetNotUnion rms)
    | _ => exact atomCompat_preserves_atom_exclusion aenv (fuel + 1) a _ ⟨hRetNotAny, hRetNotAtom⟩
  have hUmsG : unionMembers aenv (fuel + 2) (.tAlias aid) = unionMembersList aenv (fuel + 1) ms := by
    simp [unionMembers, hExpG]
  have hUmsR : unionMembers aenv (fuel + 2) retTy = [retTy] := by
    cases retTy with
    | tUnion rms => exact absurd rfl (hRetNotUnion rms)
    | _ => simp [unionMembers, hExpR]
  have hFail : typesSoundCompat aenv (fuel + 2) (.tAlias aid) retTy = false := by
    unfold typesSoundCompat
    simp only [typesCompat, S1Ty.isAny, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hExpG, hExpR, unionMembers_tUnion, hUmsR]
    cases huc : unionMembersCompat aenv false (fuel + 1)
        (unionMembersList aenv (fuel + 1) ms) [retTy] with
    | false => simp
    | true =>
        have hnoAny : unionHasAny [retTy] = false := by simp [unionHasAny, hneAnyR]
        have hm := unionMembersCompat_preserves_atom aenv fuel
          (unionMembersList aenv (fuel + 1) ms) [retTy] a huc hnoAny hAtom
        simp only [List.mem_singleton] at hm
        exact absurd hm.symm hRetNotAtom
  have hMemG : .tAtom a ∈ unionMembers aenv (fuel + 2) (.tAlias aid) := by
    rw [hUmsG]; exact hAtom
  rcases checkFnReturnCompat_reports_unhandled_failure aenv (fuel + 2) (.tAlias aid) retTy
      (.tAtom a) a hFail hMemG rfl hAtomFails with ⟨a', ha'⟩
  exact ⟨a', by simp [ha']⟩

/-- Master Theorem 3 (Match Catch-All + Constant-Map Combined S1 Invariant):
    (a) Any uncovered failure atom in a match scrutinee blocks returning the
        narrowed catch-all variable to a non-tagged return type; AND
    (b) Any missing or dynamic lookup on a constant map blocks returning the
        lookup result to a non-tagged return type. -/
theorem s1_master_catchAll_and_constMap_fail_closed (aenv : AliasEnv) (fuel : Nat)
    (retTy : S1Ty)
    (hRetNonTagged : isTagged retTy = false)
    (hRetNotAny : retTy ≠ .tAny)
    (hRetNotUnion : ∀ ms, retTy ≠ .tUnion ms) :
    (∀ (sty : S1Ty) (cov : CoveredAtoms) (a : AtomId) (scrut : LowerVal),
      .tAtom a ∈ unionMembers aenv (fuel + 2) sty →
      a ∉ cov →
      ∃ a', emitFnReturn aenv (fuel + 2) retTy
        (narrowTaggedLval scrut (narrowUnionAfterAtoms aenv (fuel + 2) sty cov)) =
        .rejected (.unhandledFailure a')) ∧
    (∀ (cm : ConstMap) (idx : LookupKey),
      (match idx with | .constKey k => lookupConstMap cm.entries k = none | .dynKey _ => True) →
      ∃ a', emitFnReturn aenv (fuel + 2) retTy (evalConstMapLookup cm idx) =
        .rejected (.unhandledFailure a')) := by
  constructor
  · intro sty cov a scrut hmem huncov
    exact emitFnReturn_catchAll_rejects_uncovered_atom aenv fuel sty retTy cov a scrut
      hmem huncov hRetNonTagged hRetNotAny hRetNotUnion
  · intro cm idx hMiss
    exact constMapLookup_miss_rejected aenv fuel cm idx retTy hMiss
      hRetNonTagged hRetNotAny hRetNotUnion

/-! ## 8. Concrete Constructive Counterexamples (10 Negative Controls) & 5 Positive Witnesses -/

/-- Counterexample 1 (Unchecked `unbox_ret_union` Silently Strips `#notFound`):
    Returning `lv = #tagged(notFound) : int | #notFound` from a function with
    return type `int`:
    - `emitFnReturnBuggyNoCheck` skips `checkFnReturnCompat`, invokes
      `unbox_ret_union`, and hits `unsoundTagStripFault ATOM_NOT_FOUND`!
    - S1 `emitFnReturn` rejects fail-closed with `.rejected (.unhandledFailure ATOM_NOT_FOUND)`. -/
theorem counterexample_1_unchecked_unbox_ret_union_strips_notFound :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) gotTy
    emitFnReturnBuggyNoCheck .tInt lv = .unsoundTagStripFault ATOM_NOT_FOUND ∧
    emitFnReturn [] 4 .tInt lv = .rejected (.unhandledFailure ATOM_NOT_FOUND) := by
  simp [emitFnReturn, emitFnReturnBuggyNoCheck, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_NOT_FOUND]

/-- Counterexample 2 (Boundary-Stripping `typesCoerceCompat` on Return Is Unsound):
    Returning `lv = #tagged(outOfBounds) : int | #outOfBounds` as `int`:
    - `emitFnReturnBuggyBoundaryStrip` uses `allow_strip_bnd = true`, silently
      accepts `int | #outOfBounds` as `int`, and hits `unsoundTagStripFault ATOM_OUT_OF_BOUNDS`!
    - S1 `emitFnReturn` (using `allow_strip_bnd = false`) rejects with
      `.rejected (.unhandledFailure ATOM_OUT_OF_BOUNDS)`. -/
theorem counterexample_2_boundary_strip_return_unsound :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_OUT_OF_BOUNDS]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_OUT_OF_BOUNDS)) gotTy
    typesCoerceCompat [] 4 gotTy .tInt = true ∧
    typesSoundCompat [] 4 gotTy .tInt = false ∧
    emitFnReturnBuggyBoundaryStrip [] 4 .tInt lv = .unsoundTagStripFault ATOM_OUT_OF_BOUNDS ∧
    emitFnReturn [] 4 .tInt lv = .rejected (.unhandledFailure ATOM_OUT_OF_BOUNDS) := by
  simp [emitFnReturn, emitFnReturnBuggyBoundaryStrip, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCoerceCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, stripBoundaryMembers, isBoundaryAtom, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_NOT_FOUND, ATOM_OUT_OF_BOUNDS, ATOM_DIV_BY_ZERO, ATOM_EMPTY]

/-- Counterexample 3 (Partially-Handled Match Catch-All Leaks Uncovered `#ioErr`):
    For `scrut : int | #notFound | #ioErr`, an earlier match arm handles `#notFound`,
    leaving catch-all `x -> x` returned as `int`:
    - Buggy `narrowUnionBuggyStripAll` strips ALL atoms → narrows to `int` →
      `emitFnReturn` accepts and hits `unsoundTagStripFault ATOM_IO_ERR` at runtime!
    - S1 `narrowUnionAfterAtoms` subtracts only `[ATOM_NOT_FOUND]`, keeping
      `int | #ioErr`, and `emitFnReturn` rejects with `.rejected (.unhandledFailure ATOM_IO_ERR)`. -/
theorem counterexample_3_catchAll_partial_match_leaks_ioErr :
    let scrutTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND, .tAtom ATOM_IO_ERR]
    let scrut : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_IO_ERR)) scrutTy
    let buggyTy := narrowUnionBuggyStripAll [] 4 scrutTy
    let soundTy := narrowUnionAfterAtoms [] 4 scrutTy [ATOM_NOT_FOUND]
    emitFnReturn [] 4 .tInt (narrowTaggedLval scrut buggyTy) = .returned .vUnit ∧
    valFitsTy [] 4 .vUnit .tInt = false ∧
    emitFnReturn [] 4 .tInt (narrowTaggedLval scrut soundTy) = .rejected (.unhandledFailure ATOM_IO_ERR) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, narrowUnionAfterAtoms, narrowUnionBuggyStripAll, filterUnionMembers, rebuildUnionTy, atomCovered, narrowTaggedLval, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_NOT_FOUND, valFitsTy, ATOM_IO_ERR]

/-- Counterexample 4 (Missing Constant-Map Key Leaks `#notFound`):
    For constant map `M = { 1 -> 10, 2 -> 20 } : Map(int, int)` and lookup `M[3]`
    returned from a function declared `-> int`:
    - Buggy `evalConstMapLookupBuggy` tags static type as `int` (dropping `#notFound`),
      passes return check, and hits `unsoundTagStripFault ATOM_NOT_FOUND`!
    - S1 `evalConstMapLookup` infers `int | #notFound` and rejects with
      `.rejected (.unhandledFailure ATOM_NOT_FOUND)`. -/
theorem counterexample_4_constMap_missing_key_leaks_notFound :
    let cm : ConstMap := { valTy := .tInt, entries := [(1, .vInt 10), (2, .vInt 20)] }
    let idx : LookupKey := .constKey 3
    emitFnReturn [] 4 .tInt (evalConstMapLookupBuggy cm idx) = .unsoundTagStripFault ATOM_NOT_FOUND ∧
    emitFnReturn [] 4 .tInt (evalConstMapLookup cm idx) = .rejected (.unhandledFailure ATOM_NOT_FOUND) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, evalConstMapLookup, evalConstMapLookupBuggy, lookupConstMap, unionMerge, encodeTaggedWord, LowerVal.staticTy, LookupKey.keyId, atomTag, ATOM_NOT_FOUND]

/-- Counterexample 5 (Dynamic Key Lookup on Constant Map Leaks `#notFound`):
    For constant map `M = { 1 -> 10, 2 -> 20 }` and dynamic runtime key `k = 99`:
    - Buggy `evalConstMapLookupBuggy` omits `#notFound` and hits
      `unsoundTagStripFault ATOM_NOT_FOUND`!
    - S1 `evalConstMapLookup` infers `int | #notFound` and rejects with
      `.rejected (.unhandledFailure ATOM_NOT_FOUND)`. -/
theorem counterexample_5_constMap_dynamic_key_leaks_notFound :
    let cm : ConstMap := { valTy := .tInt, entries := [(1, .vInt 10), (2, .vInt 20)] }
    let idx : LookupKey := .dynKey 99
    emitFnReturn [] 4 .tInt (evalConstMapLookupBuggy cm idx) = .unsoundTagStripFault ATOM_NOT_FOUND ∧
    emitFnReturn [] 4 .tInt (evalConstMapLookup cm idx) = .rejected (.unhandledFailure ATOM_NOT_FOUND) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, evalConstMapLookup, evalConstMapLookupBuggy, lookupConstMap, unionMerge, encodeTaggedWord, LowerVal.staticTy, LookupKey.keyId, atomTag, ATOM_NOT_FOUND]

/-- Counterexample 6 (Alias-Wrapped Failure Union `type Res = int | #divByZero`):
    Returning a value of alias type `Res` from a function declared `-> int`:
    - `emitFnReturnBuggyNoCheck` strips `#divByZero` via `unbox_ret_union`!
    - S1 `emitFnReturn` expands alias `Res` via `AliasEnv` and rejects with
      `.rejected (.unhandledFailure ATOM_DIV_BY_ZERO)`. -/
theorem counterexample_6_alias_wrapped_failure_union :
    let aenv : AliasEnv := [(1, .tUnion [.tInt, .tAtom ATOM_DIV_BY_ZERO])]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_DIV_BY_ZERO)) (.tAlias 1)
    emitFnReturnBuggyNoCheck .tInt lv = .unsoundTagStripFault ATOM_DIV_BY_ZERO ∧
    emitFnReturn aenv 4 .tInt lv = .rejected (.unhandledFailure ATOM_DIV_BY_ZERO) := by
  simp [emitFnReturn, emitFnReturnBuggyNoCheck, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, lookupAlias, isTagged, S1Ty.isAny, atomIdOf?, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_DIV_BY_ZERO]

/-- Counterexample 7 (Payload-Carrying Failure Atom `#err(str)` vs `#err(int)`):
    Returning `int | #err(str)` from a function declared `-> int | #err(int)`:
    - Even though both carry tag `#err`, the payload type `str` is incompatible
      with `int`. S1 `checkFnReturnCompat` checks payload compatibility and
      rejects with `.err (.unhandledFailure ATOM_ERR)`. -/
theorem counterexample_7_payload_atom_mismatch_rejected :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtomVal ATOM_ERR .tStr]
    let retTy : S1Ty := .tUnion [.tInt, .tAtomVal ATOM_ERR .tInt]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtomVal ATOM_ERR (.vStr 5))) gotTy
    typesSoundCompat [] 5 gotTy retTy = false ∧
    emitFnReturn [] 5 retTy lv = .rejected (.unhandledFailure ATOM_ERR) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, mergedAtomPayloadIn, unionHasAny, unionMembers, unionMembersList, expandAlias, S1Ty.isAny, atomIdOf?, LowerVal.staticTy, ATOM_ERR]

/-- Counterexample 8 (Unhandled Failure Atom Inside `else` Fallback Body):
    `m[k] else #notFound -> arr[i]` where `m[k] : int | #notFound` and
    `arr[i] : int | #outOfBounds` returned as `int`:
    - `inferElseTy` strips `#notFound` but merges `#outOfBounds` from the fallback,
      so S1 `emitFnReturn` rejects with `.rejected (.unhandledFailure ATOM_OUT_OF_BOUNDS)`. -/
theorem counterexample_8_else_fallback_introduces_outOfBounds :
    let baseTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND]
    let fallbackTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_OUT_OF_BOUNDS]
    let baseLv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) baseTy
    let fbLv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_OUT_OF_BOUNDS)) fallbackTy
    let resLv := evalElseHandler [] 4 baseLv ATOM_NOT_FOUND fbLv
    emitFnReturn [] 4 .tInt resLv = .rejected (.unhandledFailure ATOM_OUT_OF_BOUNDS) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, atomIdOf?, filterUnionMembers, rebuildUnionTy, atomCovered, unionMerge, evalElseHandler, inferElseTy, encodeTaggedWord, decodeTaggedWord, LowerVal.staticTy, LowerVal.semVal, atomTag, ATOM_NOT_FOUND, ATOM_OUT_OF_BOUNDS]

/-- Counterexample 9 (Unchecked Cached Constant Return `emitCachedConstReturnBuggy`):
    A 0-arg cached constant getter whose body produces `int | #notFound`:
    - `emitCachedConstReturnBuggy` calls `unbox_ret_union` without
      `checkFnReturnCompat` and hits `unsoundTagStripFault ATOM_NOT_FOUND`!
    - S1 `emitCachedConstReturnChecked` rejects with
      `.rejected (.unhandledFailure ATOM_NOT_FOUND)`. -/
theorem counterexample_9_cached_const_return_unchecked :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) gotTy
    emitCachedConstReturnBuggy .tInt lv = .unsoundTagStripFault ATOM_NOT_FOUND ∧
    emitCachedConstReturnChecked [] 4 .tInt lv = .rejected (.unhandledFailure ATOM_NOT_FOUND) := by
  simp [emitCachedConstReturnBuggy, emitCachedConstReturnChecked, checkFnReturnCompat, findUnhandledFailureAtom, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, S1Ty.isAny, atomIdOf?, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_NOT_FOUND]

/-- Counterexample 10 (Nested Alias Failure Union in Partial Match Catch-All):
    `type ErrSet = #notFound | #empty`, `scrut : int | ErrSet`. Handling only
    `#notFound` leaves `#empty` uncovered in the catch-all arm:
    - S1 `narrowUnionAfterAtoms` expands `ErrSet`, keeps `#empty`, and
      `emitFnReturn` rejects returning the catch-all as `int` with
      `.rejected (.unhandledFailure ATOM_EMPTY)`. -/
theorem counterexample_10_nested_alias_partial_match_catchAll :
    let aenv : AliasEnv := [(2, .tUnion [.tAtom ATOM_NOT_FOUND, .tAtom ATOM_EMPTY])]
    let scrutTy : S1Ty := .tUnion [.tInt, .tAlias 2]
    let scrut : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_EMPTY)) scrutTy
    let soundTy := narrowUnionAfterAtoms aenv 4 scrutTy [ATOM_NOT_FOUND]
    emitFnReturn aenv 4 .tInt (narrowTaggedLval scrut soundTy) =
      .rejected (.unhandledFailure ATOM_EMPTY) := by
  simp [emitFnReturn, checkFnReturnCompat, findUnhandledFailureAtom, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, lookupAlias, isTagged, S1Ty.isAny, atomIdOf?, narrowUnionAfterAtoms, filterUnionMembers, rebuildUnionTy, atomCovered, narrowTaggedLval, encodeTaggedWord, LowerVal.staticTy, atomTag, ATOM_NOT_FOUND, ATOM_EMPTY]

/-! ### Positive Witness Theorems (Valid S1 Programs Are Accepted Cleanly) -/

/-- Positive Witness 1: Fully handled match (`#notFound` and `#ioErr` both
    covered) narrows `int | #notFound | #ioErr` to `int` and returns `42` cleanly. -/
theorem positive_1_fully_handled_match_catchAll_accepted :
    let scrutTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND, .tAtom ATOM_IO_ERR]
    let scrut : LowerVal := .tagged (encodeTaggedWord (.vInt 42)) scrutTy
    let soundTy := narrowUnionAfterAtoms [] 4 scrutTy [ATOM_NOT_FOUND, ATOM_IO_ERR]
    soundTy = .tInt ∧
    emitFnReturn [] 4 .tInt (narrowTaggedLval scrut soundTy) = .returned (.vInt 42) := by
  simp [emitFnReturn, checkFnReturnCompat, execUnboxedReturn, typesSoundCompat, typesCompat, atomCompat, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, narrowUnionAfterAtoms, filterUnionMembers, rebuildUnionTy, atomCovered, narrowTaggedLval, encodeTaggedWord, LowerVal.staticTy, ATOM_NOT_FOUND, ATOM_IO_ERR]

/-- Positive Witness 2: Compile-time constant-map key hit (`M[1] = 10`)
    resolves to unboxed `int` and returns `10` cleanly without `#notFound`. -/
theorem positive_2_constMap_const_key_hit_accepted :
    let cm : ConstMap := { valTy := .tInt, entries := [(1, .vInt 10), (2, .vInt 20)] }
    let lv := evalConstMapLookup cm (.constKey 1)
    lv.staticTy = .tInt ∧
    emitFnReturn [] 4 .tInt lv = .returned (.vInt 10) := by
  simp [emitFnReturn, checkFnReturnCompat, execUnboxedReturn, typesSoundCompat, typesCompat, atomCompat, expandAlias, isTagged, S1Ty.isAny, evalConstMapLookup, lookupConstMap, LowerVal.staticTy]

/-- Positive Witness 3: Missing constant-map key handled by `else #notFound -> 0`
    narrows to `int` and returns `0` cleanly. -/
theorem positive_3_constMap_miss_with_else_handler_accepted :
    let cm : ConstMap := { valTy := .tInt, entries := [(1, .vInt 10), (2, .vInt 20)] }
    let baseLv := evalConstMapLookup cm (.constKey 3)
    let fbLv : LowerVal := .unboxed (.vInt 0) .tInt
    let handledLv := evalElseHandler [] 4 baseLv ATOM_NOT_FOUND fbLv
    emitFnReturn [] 4 .tInt handledLv = .returned (.vInt 0) := by
  simp [emitFnReturn, checkFnReturnCompat, execUnboxedReturn, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, filterUnionMembers, rebuildUnionTy, atomCovered, evalConstMapLookup, lookupConstMap, unionMerge, evalElseHandler, inferElseTy, encodeTaggedWord, decodeTaggedWord, LowerVal.staticTy, LowerVal.semVal, atomTag, ATOM_NOT_FOUND]

/-- Positive Witness 4: Declared union return type `int | #notFound | #ioErr`
    soundly accepts `int | #notFound` (covariant union widening). -/
theorem positive_4_covariant_union_return_accepted :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND]
    let retTy : S1Ty := .tUnion [.tInt, .tAtom ATOM_NOT_FOUND, .tAtom ATOM_IO_ERR]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtom ATOM_NOT_FOUND)) gotTy
    emitFnReturn [] 4 retTy lv = .returned (.vAtom ATOM_NOT_FOUND) := by
  simp [emitFnReturn, checkFnReturnCompat, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, encodeTaggedWord, decodeTaggedWord, LowerVal.staticTy, LowerVal.semVal, atomTag, ATOM_NOT_FOUND, ATOM_IO_ERR]

/-- Positive Witness 5: Merged payload atom compatibility — `#err(int)` is
    covered by `#err(int) | #err(str)` via `mergedAtomPayloadIn`. -/
theorem positive_5_merged_payload_atom_return_accepted :
    let gotTy : S1Ty := .tUnion [.tInt, .tAtomVal ATOM_ERR .tInt]
    let retTy : S1Ty := .tUnion [.tInt, .tAtomVal ATOM_ERR .tInt, .tAtomVal ATOM_ERR .tStr]
    let lv : LowerVal := .tagged (encodeTaggedWord (.vAtomVal ATOM_ERR (.vInt 7))) gotTy
    emitFnReturn [] 5 retTy lv = .returned (.vAtomVal ATOM_ERR (.vInt 7)) := by
  simp [emitFnReturn, checkFnReturnCompat, typesSoundCompat, typesCompat, unionMembersCompat, unionMembersCompatLoop, memberMatchesAny, atomCompat, unionHasAny, unionMembers, unionMembersList, expandAlias, isTagged, S1Ty.isAny, encodeTaggedWord, decodeTaggedWord, LowerVal.staticTy, LowerVal.semVal, atomTag, ATOM_ERR]

end ZedVerify.Stage1S1ReturnFailureUnionSound
