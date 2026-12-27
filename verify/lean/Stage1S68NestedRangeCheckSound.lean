/-
  Wave 61 — Stage 1 S68 Recursive Nested Range Checking (`value_fits_type`),
  Struct `.len`/`.count`, Builtin Result Ranges & Union Payload Binding
  Soundness (`verify/lean/Stage1S68NestedRangeCheckSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 compiler pass and invariants corresponding to `CLAUDE_AUDIT S68`:
    1. Recursive type-directed range checking (`value_fits_type`) across
       scalars, arrays (to arbitrary nesting depth), built-in collections,
       tuples, unions (bare atoms and tagged payloads), maps (both keys and
       values), records/structs, higher-order function values (contravariant
       in parameters, covariant in return types), and `with` record/struct
       updates.
    2. Struct `.len` / `.byte_len` / `.count` soundness: separating built-in
       collections (guaranteed `0 ≤ len ≤ MAX_LEN_BND`) from user-defined
       structs/records whose fields named `len`, `byte_len`, or `count` may
       hold arbitrary signed integers (including `-1`).
    3. Builtin result range transfer functions (`min`, `max`, `abs` with
       `I64_MIN` guard, `clamp` with `lo_hi ≤ hi_lo` guard, `bitAnd` with
       non-negativity guard, `bitNot`, `byte_at`, collection `.len`/`.count`,
       and interval `+`/`-`/unary `-`).
    4. Union payload binding soundness: `#tag(x)` variant extraction, `match`
       remaining-union narrowing, and `else` non-atom union join (requiring
       every non-atom member to carry a valid range).
    5. End-to-end unchecked division safety (`#divByZero` freedom): proving
       that no out-of-range integer can slip through any container, `with`
       update, union payload, struct field, builtin call, or function-value
       boundary to justify an unchecked division (`n div d`).
    6. Executable negative counterexamples proving that flat `has_range` checks,
       1-level `elem_has_range` checks, stale `with`-update ranges, unconditional
       struct `.len`/`.count` non-negativity, unguarded `clamp`/`bitAnd`, and
       unsound union payload bindings all fail and reach `#divByZero`.

  Aligned with the real Stage 1 implementation in:
    - `zed/selfhost/stage1_driver/static_facets.zed`
      (`StaticTypeMeta`, `meta_in_range`, `interval_in_range`, `meta_hi_incl`)
    - `zed/selfhost/stage1_driver/static_range_check.zed`
      (`check_range_node`, `meta_ok_target`, `check_expr_range_static`)
    - `zed/selfhost/stage1_driver/static_range_check_env.zed`
      (`bind_val_var`, `bind_val_record`, `bind_val_with`, `bind_typed_var`)
    - `zed/selfhost/stage1_driver/static_range_types.zed`
      (`eval_call_meta_vals`, `eval_field_or_idx_meta`, `eval_else_ret_meta`,
       `lookup_struct_field_meta`, `MAX_LEN_BND = 1099511627776`)
    - `zed/selfhost/stage1_driver/static_range_eval.zed`
      (`eval_expr_iv_meta`, `eval_field_expr_meta`, `eval_match_meta`)
    - `zed/selfhost/stage1_driver/static_range_eval_ext.zed`
      (`join_meta`; former helper eval_call_iv_vals was removed/refactored)
    - `zed/selfhost/stage1_driver/static_range_types.zed` (`eval_bit_iv`)
    - `zed/selfhost/stage1_driver/static_range_facts.zed`
      (`bind_match_arm_env_s36`; former helper bind_ctor_pat_s36 was removed/refactored)
    - `zed/selfhost/stage1_driver/s5_div_check.zed`
      (static `#divByZero` verifier)
    - `zed/selfhost/stage1_driver/lower_compat.zed`
      (`def_check_param_range`)

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1S68NestedRangeCheckSound

/-! ## 1. Core Constants, Identifiers, and Signed Integer Intervals (`IntRange`) -/

/-- Minimum signed 64-bit integer (`-2^63`), matching `static_facets.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`), matching `static_facets.zed`. -/
def I64_MAX : Int := 9223372036854775807

/-- Maximum built-in collection length bound (`2^40`), matching `MAX_LEN_BND`
    in `static_range_types.zed`, `static_range_eval_ext.zed`, and
    `static_crypto_iv.zed`. -/
def MAX_LEN_BND : Int := 1099511627776

abbrev FieldId := Nat
abbrev TagId := Nat
abbrev FnId := Nat

/-- Reserved field identifiers modeling `.len`, `.byte_len`, and `.count`. -/
def FIELD_LEN : FieldId := 0
def FIELD_BYTE_LEN : FieldId := 1
def FIELD_COUNT : FieldId := 2

/-- Inclusive integer interval with optional open lower/upper ends, modeling
    `StaticTypeMeta`'s `(range_lo, meta_hi_incl, lo_open, hi_open)` fields
    in `zed/selfhost/stage1_driver/static_facets.zed`. -/
structure IntRange where
  lo : Int
  hi : Int
  loOpen : Bool := false
  hiOpen : Bool := false
  deriving DecidableEq, Repr

/-- Exact semantic membership of integer `x` in interval `r`. -/
def IntRange.contains (r : IntRange) (x : Int) : Bool :=
  (r.loOpen || decide (r.lo ≤ x)) && (r.hiOpen || decide (x ≤ r.hi))

/-- Exact interval inclusion `src ⊆ tgt`, mirroring `meta_in_range` in
    `zed/selfhost/stage1_driver/static_facets.zed`. -/
def IntRange.subrange (src tgt : IntRange) : Bool :=
  (tgt.loOpen || (!src.loOpen && decide (tgt.lo ≤ src.lo))) &&
  (tgt.hiOpen || (!src.hiOpen && decide (src.hi ≤ tgt.hi)))

/-- `true` iff interval `r` provably excludes `0` (either `0 < lo` with closed
    lower bound, or `hi < 0` with closed upper bound). -/
def IntRange.excludesZero (r : IntRange) : Bool :=
  (!r.loOpen && decide (0 < r.lo)) || (!r.hiOpen && decide (r.hi < 0))

/-- Sound interval join (least upper bound in the interval lattice), mirroring
    `join_meta` in `zed/selfhost/stage1_driver/static_range_eval_ext.zed`. -/
def IntRange.join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
    hi := if a.hi ≥ b.hi then a.hi else b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

/-- Unbounded open-both-sides interval (equivalent to `int`). -/
def IntRange.unbounded : IntRange :=
  { lo := I64_MIN, hi := I64_MAX, loOpen := true, hiOpen := true }

/-- Closed interval constructor `[lo..=hi]`. -/
def IntRange.closed (lo hi : Int) : IntRange :=
  { lo := lo, hi := hi, loOpen := false, hiOpen := false }

theorem IntRange.contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔
      (r.loOpen = true ∨ r.lo ≤ x) ∧ (r.hiOpen = true ∨ x ≤ r.hi) := by
  simp [IntRange.contains, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.subrange_iff (src tgt : IntRange) :
    src.subrange tgt = true ↔
      (tgt.loOpen = true ∨ (src.loOpen = false ∧ tgt.lo ≤ src.lo)) ∧
      (tgt.hiOpen = true ∨ (src.hiOpen = false ∧ src.hi ≤ tgt.hi)) := by
  simp [IntRange.subrange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem IntRange.subrange_sound (src tgt : IntRange) (x : Int)
    (hsub : src.subrange tgt = true) (hmem : src.contains x = true) :
    tgt.contains x = true := by
  rw [IntRange.subrange_iff] at hsub
  rw [IntRange.contains_iff] at hmem ⊢
  rcases hsub with ⟨hlo, hhi⟩
  rcases hmem with ⟨hxlo, hxhi⟩
  constructor
  · rcases hlo with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxlo with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hle hxle)
  · rcases hhi with hopen | ⟨hsrcOpen, hle⟩
    · exact Or.inl hopen
    · rcases hxhi with hso | hxle
      · rw [hsrcOpen] at hso; cases hso
      · exact Or.inr (Int.le_trans hxle hle)

theorem IntRange.subrange_refl (r : IntRange) : r.subrange r = true := by
  rw [IntRange.subrange_iff]
  constructor
  · cases r.loOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.lo⟩
    · exact Or.inl rfl
  · cases r.hiOpen
    · exact Or.inr ⟨rfl, Int.le_refl r.hi⟩
    · exact Or.inl rfl

theorem IntRange.subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [IntRange.subrange_iff] at hab hbc ⊢
  rcases hab with ⟨halo, hahi⟩
  rcases hbc with ⟨hblo, hbhi⟩
  constructor
  · rcases hblo with hcOpen | ⟨hbClosed, hcb⟩
    · exact Or.inl hcOpen
    · rcases halo with hbOpen | ⟨haClosed, hba⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hcb hba⟩
  · rcases hbhi with hcOpen | ⟨hbClosed, hbc'⟩
    · exact Or.inl hcOpen
    · rcases hahi with hbOpen | ⟨haClosed, hab'⟩
      · rw [hbClosed] at hbOpen; cases hbOpen
      · exact Or.inr ⟨haClosed, Int.le_trans hab' hbc'⟩

theorem IntRange.excludesZero_sound (r : IntRange) (x : Int)
    (hex : r.excludesZero = true) (hmem : r.contains x = true) :
    x ≠ 0 := by
  rw [IntRange.contains_iff] at hmem
  rcases hmem with ⟨hlo, hhi⟩
  simp [IntRange.excludesZero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨hloClosed, hpos⟩ | ⟨hhiClosed, hneg⟩
  · rcases hlo with hopen | hle
    · rw [hloClosed] at hopen; cases hopen
    · omega
  · rcases hhi with hopen | hle
    · rw [hhiClosed] at hopen; cases hopen
    · omega

theorem IntRange.join_left (a b : IntRange) (x : Int)
    (ha : a.contains x = true) : (a.join b).contains x = true := by
  rw [IntRange.contains_iff] at ha ⊢
  rcases ha with ⟨hlo, hhi⟩
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · rcases hlo with ho | hle
    · exact Or.inl (Or.inl ho)
    · right
      split <;> omega
  · rcases hhi with ho | hle
    · exact Or.inl (Or.inl ho)
    · right
      split <;> omega

theorem IntRange.join_right (a b : IntRange) (x : Int)
    (hb : b.contains x = true) : (a.join b).contains x = true := by
  rw [IntRange.contains_iff] at hb ⊢
  rcases hb with ⟨hlo, hhi⟩
  simp only [IntRange.join, Bool.or_eq_true]
  constructor
  · rcases hlo with ho | hle
    · exact Or.inl (Or.inr ho)
    · right
      split <;> omega
  · rcases hhi with ho | hle
    · exact Or.inl (Or.inr ho)
    · right
      split <;> omega

/-! ## 2. Checked Division Semantics (`s5_div_check.zed`) -/

/-- Runtime result of integer division (`div` / `mod`), matching Zed's
    `#divByZero` failure semantics in `s5_div_check.zed`. -/
inductive DivResult where
  | ok (q : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked integer division: returns `.divByZeroTrap` iff `den = 0`. -/
def checkedDiv (num den : Int) : DivResult :=
  if den = 0 then .divByZeroTrap else .ok (num / den)

theorem checkedDiv_safe_of_ne_zero (num den : Int) (hne : den ≠ 0) :
    checkedDiv num den ≠ .divByZeroTrap := by
  simp [checkedDiv, hne]

theorem checkedDiv_safe_of_range (r : IntRange) (num den : Int)
    (hex : r.excludesZero = true) (hmem : r.contains den = true) :
    checkedDiv num den ≠ .divByZeroTrap :=
  checkedDiv_safe_of_ne_zero num den (IntRange.excludesZero_sound r den hex hmem)

/-! ## 3. Recursive Zed Type Universe (`ZType`), Values (`ZVal`), Subtyping, and `valueFitsType` -/

/-- Recursive Zed type universe covering scalar ranges, unbounded `int`,
    atoms, tagged union payloads, arrays, built-in collections, tuples,
    maps, records/structs, unions, and higher-order function values. -/
inductive ZType where
  | intAny
  | intRange (r : IntRange)
  | atom (tag : TagId)
  | tagged (tag : TagId) (payload : ZType)
  | array (elem : ZType)
  | builtinColl (elem : ZType)
  | tuple (elems : List ZType)
  | map (key : ZType) (val : ZType)
  | record (fields : List (FieldId × ZType))
  | union (members : List ZType)
  | fn (param : ZType) (ret : ZType)

/-- Runtime Zed values corresponding to `ZType`.
    A function value `.vFn pSrc rSrc fid` carries its verified closure signature
    `pSrc → rSrc` and closure identifier `fid`. -/
inductive ZVal where
  | vInt (n : Int)
  | vAtom (tag : TagId)
  | vTagged (tag : TagId) (payload : ZVal)
  | vArray (elems : List ZVal)
  | vBuiltinColl (elems : List ZVal)
  | vTuple (elems : List ZVal)
  | vMap (entries : List (ZVal × ZVal))
  | vRecord (fields : List (FieldId × ZVal))
  | vFn (paramTy : ZType) (retTy : ZType) (fnId : FnId)

/-- Lookup a field's type in a record/struct type definition. -/
def lookupFieldType : List (FieldId × ZType) → FieldId → Option ZType
  | [], _ => none
  | (f, t) :: rest, fid => if f == fid then some t else lookupFieldType rest fid

/-- Lookup a field's runtime value in a record/struct value. -/
def lookupFieldVal : List (FieldId × ZVal) → FieldId → Option ZVal
  | [], _ => none
  | (f, v) :: rest, fid => if f == fid then some v else lookupFieldVal rest fid

/- Structural size measure on `ZType` for clean total recursion (zero `partial`). -/
mutual
  /-- Structural size of a `ZType`. -/
  def ZType.size : ZType → Nat
    | .intAny => 1
    | .intRange _ => 1
    | .atom _ => 1
    | .tagged _ p => 1 + p.size
    | .array e => 1 + e.size
    | .builtinColl e => 1 + e.size
    | .tuple ts => 1 + ZType.listSize ts
    | .map k v => 1 + k.size + v.size
    | .record fs => 1 + ZType.recordSize fs
    | .union ms => 1 + ZType.listSize ms
    | .fn p r => 1 + p.size + r.size

  /-- Structural size of a `List ZType`. -/
  def ZType.listSize : List ZType → Nat
    | [] => 0
    | t :: ts => 1 + t.size + ZType.listSize ts

  /-- Structural size of a record field type list. -/
  def ZType.recordSize : List (FieldId × ZType) → Nat
    | [] => 0
    | (_, t) :: fs => 1 + t.size + ZType.recordSize fs
end

theorem ZType.size_pos (t : ZType) : 0 < t.size := by
  cases t <;> simp [ZType.size] <;> omega

theorem ZType.lookupFieldType_size {fs : List (FieldId × ZType)} {fid : FieldId} {t : ZType}
    (h : lookupFieldType fs fid = some t) : t.size < ZType.recordSize fs := by
  induction fs with
  | nil => simp [lookupFieldType] at h
  | cons hd tl ih =>
    rcases hd with ⟨f, ft⟩
    simp only [lookupFieldType] at h
    by_cases heq : (f == fid) = true
    · simp only [heq, ite_true, Option.some.injEq] at h
      subst h
      simp only [ZType.recordSize]
      omega
    · simp only [heq, Bool.false_eq_true, ite_false] at h
      have hlt := ih h
      simp only [ZType.recordSize]
      omega

theorem ZType.mem_listSize {m : ZType} {ms : List ZType} (hm : m ∈ ms) :
    m.size < ZType.listSize ms := by
  induction ms with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => simp [ZType.listSize]; omega
    | tail _ htl =>
      have := ih htl
      simp [ZType.listSize]; omega

/- Recursive structural subtyping `subType src tgt` for `ZType`:
   - `intRange r1 <: intRange r2` iff `r1.subrange r2`
   - `intAny <: intRange r` iff `r.loOpen && r.hiOpen`
   - `fn p1 r1 <: fn p2 r2` iff `p2 <: p1` (contravariant) and `r1 <: r2` (covariant)
   - `union ms <: tgt` iff every `m ∈ ms` satisfies `m <: tgt`
   - `src <: union ms` iff some `m ∈ ms` satisfies `src <: m`
   - `record fs1 <: record fs2` iff every target field `(f, t2) ∈ fs2` exists
     in `fs1` with `t1 <: t2`. -/
mutual
  /-- Recursive structural subtyping relation `src <: tgt`. -/
  def subType (src tgt : ZType) : Bool :=
    match src, tgt with
    | .union ms, t => subTypeAllSrc ms t
    | s, .union ms => subTypeAnyTgt s ms
    | .intAny, .intAny => true
    | .intRange _, .intAny => true
    | .intAny, .intRange r => r.loOpen && r.hiOpen
    | .intRange r1, .intRange r2 => r1.subrange r2
    | .atom t1, .atom t2 => t1 == t2
    | .tagged t1 p1, .tagged t2 p2 => (t1 == t2) && subType p1 p2
    | .array e1, .array e2 => subType e1 e2
    | .builtinColl e1, .builtinColl e2 => subType e1 e2
    | .tuple ts1, .tuple ts2 => subTypeTuple ts1 ts2
    | .map k1 v1, .map k2 v2 => subType k1 k2 && subType v1 v2
    | .record fs1, .record fs2 => subTypeRecord fs1 fs2
    | .fn p1 r1, .fn p2 r2 => subType p2 p1 && subType r1 r2
    | _, _ => false
  termination_by src.size + tgt.size
  decreasing_by
    all_goals simp [ZType.size]
    all_goals omega

  /-- Every member of union `ms` is a subtype of `tgt`. -/
  def subTypeAllSrc (ms : List ZType) (tgt : ZType) : Bool :=
    match ms with
    | [] => true
    | m :: rest => subType m tgt && subTypeAllSrc rest tgt
  termination_by ZType.listSize ms + tgt.size
  decreasing_by
    all_goals simp [ZType.listSize]
    all_goals omega

  /-- `src` is a subtype of at least one member of union `ms`. -/
  def subTypeAnyTgt (src : ZType) (ms : List ZType) : Bool :=
    match ms with
    | [] => false
    | m :: rest => subType src m || subTypeAnyTgt src rest
  termination_by src.size + ZType.listSize ms
  decreasing_by
    all_goals simp [ZType.listSize]
    all_goals omega

  /-- Pointwise tuple subtyping. -/
  def subTypeTuple (ts1 ts2 : List ZType) : Bool :=
    match ts1, ts2 with
    | [], [] => true
    | t1 :: r1, t2 :: r2 => subType t1 t2 && subTypeTuple r1 r2
    | _, _ => false
  termination_by ZType.listSize ts1 + ZType.listSize ts2
  decreasing_by
    all_goals simp [ZType.listSize]
    all_goals omega

  /-- Width + depth record/struct subtyping. -/
  def subTypeRecord (fs1 fs2 : List (FieldId × ZType)) : Bool :=
    match fs2 with
    | [] => true
    | (fid, t2) :: rest =>
      (match h : lookupFieldType fs1 fid with
       | none => false
       | some t1 =>
         have _ : t1.size < ZType.recordSize fs1 := ZType.lookupFieldType_size h
         subType t1 t2) &&
      subTypeRecord fs1 rest
  termination_by ZType.recordSize fs1 + ZType.recordSize fs2
  decreasing_by
    all_goals simp [ZType.recordSize]
    all_goals omega
end

/- S68 recursive type-directed range checker `valueFitsType v t`.
   Recursively verifies every integer leaf inside arrays (at any nesting
   depth), built-in collections, tuples, maps (both keys and values),
   records/structs, tagged union payloads, unions, and higher-order function
   values (contravariant in parameters, covariant in returns). -/
mutual
  /-- Recursive S68 type-directed range checker `value_fits_type`. -/
  def valueFitsType (v : ZVal) (t : ZType) : Bool :=
    match v, t with
    | v, .union ms => valueFitsAny v ms
    | .vInt _, .intAny => true
    | .vInt n, .intRange r => r.contains n
    | .vAtom t1, .atom t2 => t1 == t2
    | .vTagged t1 pv, .tagged t2 pt => (t1 == t2) && valueFitsType pv pt
    | .vArray vs, .array et => valueFitsAllElems vs et
    | .vBuiltinColl vs, .builtinColl et => valueFitsAllElems vs et
    | .vTuple vs, .tuple ts => valueFitsTuple vs ts
    | .vMap kvs, .map kt vt => valueFitsMap kvs kt vt
    | .vRecord fvs, .record fts => valueFitsRecord fvs fts
    | .vFn pSrc rSrc _, .fn pTgt rTgt => subType pTgt pSrc && subType rSrc rTgt
    | _, _ => false
  termination_by (t.size, 0)
  decreasing_by
    all_goals exact Prod.Lex.left _ _ (by simp [ZType.size]; try omega)

  /-- Disjunctive union membership check. -/
  def valueFitsAny (v : ZVal) (ms : List ZType) : Bool :=
    match ms with
    | [] => false
    | m :: rest => valueFitsType v m || valueFitsAny v rest
  termination_by (ZType.listSize ms, 0)
  decreasing_by
    all_goals exact Prod.Lex.left _ _ (by simp [ZType.listSize]; omega)

  /-- Homogeneous container element check (arrays and built-in collections). -/
  def valueFitsAllElems (vs : List ZVal) (et : ZType) : Bool :=
    match vs with
    | [] => true
    | v :: rest => valueFitsType v et && valueFitsAllElems rest et
  termination_by (et.size, vs.length + 1)
  decreasing_by
    · exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.right _ (by simp)

  /-- Pointwise tuple element check. -/
  def valueFitsTuple (vs : List ZVal) (ts : List ZType) : Bool :=
    match vs, ts with
    | [], [] => true
    | v :: vr, t :: tr => valueFitsType v t && valueFitsTuple vr tr
    | _, _ => false
  termination_by (ZType.listSize ts, 0)
  decreasing_by
    all_goals exact Prod.Lex.left _ _ (by simp [ZType.listSize]; omega)

  /-- Map key and value entry check. -/
  def valueFitsMap (kvs : List (ZVal × ZVal)) (kt vt : ZType) : Bool :=
    match kvs with
    | [] => true
    | (k, v) :: rest =>
      valueFitsType k kt && valueFitsType v vt && valueFitsMap rest kt vt
  termination_by (kt.size + vt.size, kvs.length + 1)
  decreasing_by
    · exact Prod.Lex.left _ _ (by have := ZType.size_pos vt; omega)
    · exact Prod.Lex.left _ _ (by have := ZType.size_pos kt; omega)
    · exact Prod.Lex.right _ (by simp)

  /-- Record/struct field check. -/
  def valueFitsRecord (fvs : List (FieldId × ZVal)) (fts : List (FieldId × ZType)) : Bool :=
    match fts with
    | [] => true
    | (fid, ft) :: rest =>
      (match lookupFieldVal fvs fid with
       | none => false
       | some fv => valueFitsType fv ft) &&
      valueFitsRecord fvs rest
  termination_by (ZType.recordSize fts, 0)
  decreasing_by
    all_goals exact Prod.Lex.left _ _ (by simp [ZType.recordSize]; omega)
end

/-! ## 4. Extraction & Container Element Soundness Theorems -/

/-- Element extraction from `valueFitsAllElems`: every element in an array
    or built-in collection satisfies the element type `et`. -/
theorem valueFitsAllElems_mem {vs : List ZVal} {et : ZType} {v : ZVal}
    (hall : valueFitsAllElems vs et = true) (hmem : v ∈ vs) :
    valueFitsType v et = true := by
  induction vs with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold valueFitsAllElems at hall
    rw [Bool.and_eq_true] at hall
    cases hmem with
    | head => exact hall.1
    | tail _ htl => exact ih hall.2 htl

/-- Indexed array lookup soundness: `xs[i]` inherits `et` from `xs : [et]`. -/
theorem array_get_fits_type {vs : List ZVal} {et : ZType} {i : Nat} {v : ZVal}
    (hfit : valueFitsType (.vArray vs) (.array et) = true)
    (hget : vs[i]? = some v) :
    valueFitsType v et = true := by
  unfold valueFitsType at hfit
  exact valueFitsAllElems_mem hfit (List.mem_of_getElem? hget)

/-- Arbitrary-depth 2D nested array lookup soundness: `xss[i][j]` inherits `et`
    from `xss : [[et]]` (impossible under 1-level `elem_has_range`). -/
theorem nested_array_get_fits_type {xss : List ZVal} {et : ZType}
    {i j : Nat} {inner : List ZVal} {v : ZVal}
    (hfit : valueFitsType (.vArray xss) (.array (.array et)) = true)
    (hget1 : xss[i]? = some (.vArray inner))
    (hget2 : inner[j]? = some v) :
    valueFitsType v et = true := by
  have hinner : valueFitsType (.vArray inner) (.array et) = true :=
    array_get_fits_type hfit hget1
  exact array_get_fits_type hinner hget2

/-- Tuple projection soundness: `t.i` inherits `ts[i]` from `t : (T0, ..., Tk)`. -/
theorem valueFitsTuple_get {vs : List ZVal} {ts : List ZType}
    {i : Nat} {v : ZVal} {t : ZType}
    (hfit : valueFitsTuple vs ts = true)
    (hv : vs[i]? = some v) (ht : ts[i]? = some t) :
    valueFitsType v t = true := by
  induction vs generalizing ts i with
  | nil => simp at hv
  | cons vh vt ih =>
    cases ts with
    | nil => simp at ht
    | cons th tt =>
      unfold valueFitsTuple at hfit
      rw [Bool.and_eq_true] at hfit
      cases i with
      | zero =>
        simp at hv ht
        subst hv; subst ht
        exact hfit.1
      | succ i' =>
        simp at hv ht
        exact ih hfit.2 hv ht

theorem tuple_proj_fits_type {vs : List ZVal} {ts : List ZType}
    {i : Nat} {v : ZVal} {t : ZType}
    (hfit : valueFitsType (.vTuple vs) (.tuple ts) = true)
    (hv : vs[i]? = some v) (ht : ts[i]? = some t) :
    valueFitsType v t = true := by
  unfold valueFitsType at hfit
  exact valueFitsTuple_get hfit hv ht

/-- Map entry soundness: every `(k, v)` stored in `m : Map(K, V)` satisfies
    BOTH `valueFitsType k K` AND `valueFitsType v V`. -/
theorem valueFitsMap_mem {kvs : List (ZVal × ZVal)} {kt vt : ZType} {k v : ZVal}
    (hfit : valueFitsMap kvs kt vt = true) (hmem : (k, v) ∈ kvs) :
    valueFitsType k kt = true ∧ valueFitsType v vt = true := by
  induction kvs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨kh, vh⟩
    unfold valueFitsMap at hfit
    rw [Bool.and_eq_true, Bool.and_eq_true] at hfit
    cases hmem with
    | head => exact ⟨hfit.1.1, hfit.1.2⟩
    | tail _ htl => exact ih hfit.2 htl

theorem map_entry_fits_type {kvs : List (ZVal × ZVal)} {kt vt : ZType} {k v : ZVal}
    (hfit : valueFitsType (.vMap kvs) (.map kt vt) = true) (hmem : (k, v) ∈ kvs) :
    valueFitsType k kt = true ∧ valueFitsType v vt = true := by
  unfold valueFitsType at hfit
  exact valueFitsMap_mem hfit hmem

/-- Record/struct field extraction soundness: if `r : { ..., f: T, ... }`
    satisfies `valueFitsType`, then reading `r.f` always succeeds and
    satisfies `valueFitsType fv T`. -/
theorem valueFitsRecord_lookup {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {fid : FieldId} {ft : ZType}
    (hfit : valueFitsRecord fvs fts = true)
    (hft : lookupFieldType fts fid = some ft) :
    ∃ fv, lookupFieldVal fvs fid = some fv ∧ valueFitsType fv ft = true := by
  induction fts with
  | nil => simp [lookupFieldType] at hft
  | cons hd tl ih =>
    rcases hd with ⟨f, t⟩
    unfold valueFitsRecord at hfit
    rw [Bool.and_eq_true] at hfit
    simp only [lookupFieldType] at hft
    by_cases heq : (f == fid) = true
    · simp only [heq, ite_true, Option.some.injEq] at hft
      subst hft
      have hf : f = fid := beq_iff_eq.mp heq
      subst hf
      cases hval : lookupFieldVal fvs f with
      | none =>
        rw [hval] at hfit
        simp at hfit
      | some fv =>
        rw [hval] at hfit
        exact ⟨fv, rfl, hfit.1⟩
    · simp only [heq, Bool.false_eq_true, ite_false] at hft
      exact ih hfit.2 hft

theorem record_field_fits_type {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {fid : FieldId} {ft : ZType}
    (hfit : valueFitsType (.vRecord fvs) (.record fts) = true)
    (hft : lookupFieldType fts fid = some ft) :
    ∃ fv, lookupFieldVal fvs fid = some fv ∧ valueFitsType fv ft = true := by
  unfold valueFitsType at hfit
  exact valueFitsRecord_lookup hfit hft

/-- Tagged union payload extraction soundness (single tagged type). -/
theorem tagged_payload_fits_type {t1 t2 : TagId} {pv : ZVal} {pt : ZType}
    (hfit : valueFitsType (.vTagged t1 pv) (.tagged t2 pt) = true) :
    t1 = t2 ∧ valueFitsType pv pt = true := by
  unfold valueFitsType at hfit
  rw [Bool.and_eq_true] at hfit
  exact ⟨beq_iff_eq.mp hfit.1, hfit.2⟩

/-- Union membership extraction: `valueFitsAny v ms = true` iff `∃ m ∈ ms, valueFitsType v m = true`. -/
theorem valueFitsAny_iff {v : ZVal} {ms : List ZType} :
    valueFitsAny v ms = true ↔ ∃ m ∈ ms, valueFitsType v m = true := by
  induction ms with
  | nil =>
    unfold valueFitsAny
    simp
  | cons hd tl ih =>
    unfold valueFitsAny
    rw [Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hhd | ⟨m, hm, hfit⟩
      · exact ⟨hd, List.Mem.head _, hhd⟩
      · exact ⟨m, List.Mem.tail _ hm, hfit⟩
    · intro ⟨m, hm, hfit⟩
      cases hm with
      | head => exact Or.inl hfit
      | tail _ htl => exact Or.inr ⟨m, htl, hfit⟩

/-! ## 5. Subtyping Transitivity & Fundamental Subsumption Theorem (`subType_sound`) -/

theorem subTypeAllSrc_iff {ms : List ZType} {tgt : ZType} :
    subTypeAllSrc ms tgt = true ↔ ∀ m ∈ ms, subType m tgt = true := by
  induction ms with
  | nil =>
    unfold subTypeAllSrc
    simp
  | cons hd tl ih =>
    unfold subTypeAllSrc
    rw [Bool.and_eq_true, ih]
    constructor
    · intro ⟨hhd, htl⟩ m hm
      cases hm with
      | head => exact hhd
      | tail _ hmem => exact htl m hmem
    · intro hall
      exact ⟨hall hd (List.Mem.head _), fun m hm => hall m (List.Mem.tail _ hm)⟩

theorem subTypeAnyTgt_iff {src : ZType} {ms : List ZType} :
    subTypeAnyTgt src ms = true ↔ ∃ m ∈ ms, subType src m = true := by
  induction ms with
  | nil =>
    unfold subTypeAnyTgt
    simp
  | cons hd tl ih =>
    unfold subTypeAnyTgt
    rw [Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hhd | ⟨m, hm, hsub⟩
      · exact ⟨hd, List.Mem.head _, hhd⟩
      · exact ⟨m, List.Mem.tail _ hm, hsub⟩
    · intro ⟨m, hm, hsub⟩
      cases hm with
      | head => exact Or.inl hsub
      | tail _ htl => exact Or.inr ⟨m, htl, hsub⟩

/-- Helper: `subTypeRecord fs1 fs2 = true` implies every field `(fid, t2)` in
    `fs2` exists in `fs1` with `subType t1 t2 = true`. -/
theorem subTypeRecord_lookup {fs1 fs2 : List (FieldId × ZType)} {fid : FieldId} {t2 : ZType}
    (hsub : subTypeRecord fs1 fs2 = true)
    (hft : lookupFieldType fs2 fid = some t2) :
    ∃ t1, lookupFieldType fs1 fid = some t1 ∧ subType t1 t2 = true := by
  induction fs2 with
  | nil => simp [lookupFieldType] at hft
  | cons hd tl ih =>
    rcases hd with ⟨f, ft⟩
    unfold subTypeRecord at hsub
    rw [Bool.and_eq_true] at hsub
    simp only [lookupFieldType] at hft
    by_cases heq : (f == fid) = true
    · simp only [heq, ite_true, Option.some.injEq] at hft
      subst hft
      have hf : f = fid := beq_iff_eq.mp heq
      subst hf
      rcases hsub with ⟨h1, _⟩
      split at h1
      · simp at h1
      · rename_i t1 hlook
        exact ⟨t1, hlook, h1⟩
    · simp only [heq, Bool.false_eq_true, ite_false] at hft
      exact ih hsub.2 hft

/-- Helper: `subType` on a non-union left argument and union right argument. -/
theorem subType_nonUnion_union (s : ZType) (ms : List ZType)
    (hne : ∀ ms0, s ≠ .union ms0) :
    subType s (.union ms) = subTypeAnyTgt s ms := by
  cases s with
  | union ms0 => exact False.elim (hne ms0 rfl)
  | intAny | intRange _ | atom _ | tagged _ _ | array _ | builtinColl _
  | tuple _ | map _ _ | record _ | fn _ _ =>
    unfold subType; rfl

/-- Subtyping transitivity (`a <: b → b <: c → a <: c`) proved by strong
    induction on `a.size + b.size + c.size`. -/
theorem subType_trans_aux (n : Nat) :
    ∀ a b c : ZType, a.size + b.size + c.size ≤ n →
      subType a b = true → subType b c = true → subType a c = true := by
  induction n with
  | zero =>
    intro a _ _ hle
    have := ZType.size_pos a
    omega
  | succ n ih =>
    intro a b c hle hab hbc
    by_cases haU : ∃ ms, a = .union ms
    · rcases haU with ⟨ms, rfl⟩
      unfold subType at hab ⊢
      rw [subTypeAllSrc_iff] at hab ⊢
      intro m hm
      have hmsize : m.size < (ZType.union ms).size := by
        simp [ZType.size]; have := ZType.mem_listSize hm; omega
      exact ih m b c (by omega) (hab m hm) hbc
    · have haNotU : ∀ ms, a ≠ .union ms := fun ms h => haU ⟨ms, h⟩
      by_cases hbU : ∃ ms, b = .union ms
      · rcases hbU with ⟨ms, rfl⟩
        rw [subType_nonUnion_union a ms haNotU, subTypeAnyTgt_iff] at hab
        unfold subType at hbc
        rw [subTypeAllSrc_iff] at hbc
        rcases hab with ⟨m, hm, ham⟩
        have hmsize : m.size < (ZType.union ms).size := by
          simp [ZType.size]; have := ZType.mem_listSize hm; omega
        exact ih a m c (by omega) ham (hbc m hm)
      · have hbNotU : ∀ ms, b ≠ .union ms := fun ms h => hbU ⟨ms, h⟩
        by_cases hcU : ∃ ms, c = .union ms
        · rcases hcU with ⟨ms, rfl⟩
          rw [subType_nonUnion_union b ms hbNotU, subTypeAnyTgt_iff] at hbc
          rw [subType_nonUnion_union a ms haNotU, subTypeAnyTgt_iff]
          rcases hbc with ⟨m, hm, hbm⟩
          have hmsize : m.size < (ZType.union ms).size := by
            simp [ZType.size]; have := ZType.mem_listSize hm; omega
          exact ⟨m, hm, ih a b m (by omega) hab hbm⟩
        · have hcNotU : ∀ ms, c ≠ .union ms := fun ms h => hcU ⟨ms, h⟩
          -- None of `a`, `b`, `c` is a `.union`: dispatch on `b` then `c` then `a`!
          cases b with
          | union ms => exact False.elim (hbNotU ms rfl)
          | intAny =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | intAny => exact hab
            | intRange rc =>
              unfold subType at hbc
              rw [Bool.and_eq_true] at hbc
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | intAny => unfold subType; simp [hbc.1, hbc.2]
              | intRange ra => unfold subType; simp [IntRange.subrange, hbc.1, hbc.2]
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | intRange rb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | intAny =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | intAny => unfold subType; rfl
              | intRange _ => unfold subType; rfl
              | _ => unfold subType at hab; simp at hab
            | intRange rc =>
              unfold subType at hbc
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | intAny =>
                unfold subType at hab ⊢
                rw [Bool.and_eq_true] at hab ⊢
                rw [IntRange.subrange_iff] at hbc
                rcases hab with ⟨hblo, hbhi⟩
                rcases hbc with ⟨hclo, hchi⟩
                constructor
                · rcases hclo with ho | ⟨hbcl, _⟩
                  · exact ho
                  · rw [hblo] at hbcl; cases hbcl
                · rcases hchi with ho | ⟨hbcl, _⟩
                  · exact ho
                  · rw [hbhi] at hbcl; cases hbcl
              | intRange ra =>
                unfold subType at hab ⊢
                exact IntRange.subrange_trans ra rb rc hab hbc
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | atom tb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | atom tc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | atom ta =>
                unfold subType at hab hbc ⊢
                have h1 : ta = tb := beq_iff_eq.mp hab
                have h2 : tb = tc := beq_iff_eq.mp hbc
                subst h1; subst h2; simp
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | tagged tb pb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | tagged tc pc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | tagged ta pa =>
                unfold subType at hab hbc ⊢
                rw [Bool.and_eq_true] at hab hbc ⊢
                have h1 : ta = tb := beq_iff_eq.mp hab.1
                have h2 : tb = tc := beq_iff_eq.mp hbc.1
                subst h1; subst h2
                refine ⟨by simp, ih pa pb pc ?_ hab.2 hbc.2⟩
                simp [ZType.size] at hle; omega
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | array eb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | array ec =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | array ea =>
                unfold subType at hab hbc ⊢
                refine ih ea eb ec ?_ hab hbc
                simp [ZType.size] at hle; omega
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | builtinColl eb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | builtinColl ec =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | builtinColl ea =>
                unfold subType at hab hbc ⊢
                refine ih ea eb ec ?_ hab hbc
                simp [ZType.size] at hle; omega
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | tuple tsb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | tuple tsc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | tuple tsa =>
                unfold subType at hab hbc ⊢
                simp [ZType.size] at hle
                have hlist : ∀ l1 l2 l3 : List ZType,
                    ZType.listSize l1 + ZType.listSize l2 + ZType.listSize l3 ≤ n →
                    subTypeTuple l1 l2 = true → subTypeTuple l2 l3 = true →
                    subTypeTuple l1 l3 = true := by
                  intro l1
                  induction l1 with
                  | nil =>
                    intro l2 l3 _ h12 h23
                    cases l2 with
                    | nil => exact h23
                    | cons _ _ => unfold subTypeTuple at h12; simp at h12
                  | cons x1 r1 ihr =>
                    intro l2 l3 hsz h12 h23
                    cases l2 with
                    | nil => unfold subTypeTuple at h12; simp at h12
                    | cons x2 r2 =>
                      cases l3 with
                      | nil => unfold subTypeTuple at h23; simp at h23
                      | cons x3 r3 =>
                        unfold subTypeTuple at h12 h23 ⊢
                        rw [Bool.and_eq_true] at h12 h23 ⊢
                        simp [ZType.listSize] at hsz
                        exact ⟨ih x1 x2 x3 (by omega) h12.1 h23.1,
                               ihr r2 r3 (by omega) h12.2 h23.2⟩
                exact hlist tsa tsb tsc (by omega) hab hbc
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | map kb vb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | map kc vc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | map ka va =>
                unfold subType at hab hbc ⊢
                rw [Bool.and_eq_true] at hab hbc ⊢
                simp [ZType.size] at hle
                exact ⟨ih ka kb kc (by omega) hab.1 hbc.1,
                       ih va vb vc (by omega) hab.2 hbc.2⟩
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | record fsb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | record fsc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | record fsa =>
                unfold subType at hab hbc ⊢
                simp [ZType.size] at hle
                have hrec : ∀ fsc' : List (FieldId × ZType),
                    ZType.recordSize fsa + ZType.recordSize fsb + ZType.recordSize fsc' ≤ n →
                    subTypeRecord fsb fsc' = true →
                    subTypeRecord fsa fsc' = true := by
                  intro fsc'
                  induction fsc' with
                  | nil => intro _ _; unfold subTypeRecord; rfl
                  | cons hd tl ihr =>
                    rcases hd with ⟨fid, tc⟩
                    intro hsz hbc'
                    unfold subTypeRecord at hbc' ⊢
                    rw [Bool.and_eq_true] at hbc' ⊢
                    simp [ZType.recordSize] at hsz
                    rcases hbc' with ⟨hb1, hb2⟩
                    split at hb1
                    · simp at hb1
                    · rename_i tb hlookB
                      have ⟨ta, ha, hta_tb⟩ := subTypeRecord_lookup hab hlookB
                      have hsz_a := ZType.lookupFieldType_size ha
                      have hsz_b := ZType.lookupFieldType_size hlookB
                      refine ⟨?_, ihr (by omega) hb2⟩
                      split
                      · rename_i hnone; rw [ha] at hnone; cases hnone
                      · rename_i ta' hsome
                        rw [ha] at hsome
                        cases hsome
                        exact ih ta tb tc (by omega) hta_tb hb1
                exact hrec fsc (by omega) hbc
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc
          | fn pb rb =>
            cases c with
            | union ms => exact False.elim (hcNotU ms rfl)
            | fn pc rc =>
              cases a with
              | union ms => exact False.elim (haNotU ms rfl)
              | fn pa ra =>
                unfold subType at hab hbc ⊢
                rw [Bool.and_eq_true] at hab hbc ⊢
                simp [ZType.size] at hle
                exact ⟨ih pc pb pa (by omega) hbc.1 hab.1,
                       ih ra rb rc (by omega) hab.2 hbc.2⟩
              | _ => unfold subType at hab; simp at hab
            | _ => unfold subType at hbc; simp at hbc

/-- Universal subtyping transitivity (`a <: b → b <: c → a <: c`). -/
theorem subType_trans (a b c : ZType)
    (hab : subType a b = true) (hbc : subType b c = true) :
    subType a c = true :=
  subType_trans_aux (a.size + b.size + c.size) a b c (Nat.le_refl _) hab hbc

/-- Fundamental Subsumption Theorem (`subType_sound`):
    If `s <: t` (`subType s t = true`) and `valueFitsType v s = true`, then
    `valueFitsType v t = true`. Works across EVERY container, union, record,
    and higher-order function value (using contravariance + covariance). -/
theorem subType_sound_aux (n : Nat) :
    ∀ s t : ZType, s.size + t.size ≤ n →
      subType s t = true → ∀ v : ZVal, valueFitsType v s = true → valueFitsType v t = true := by
  induction n with
  | zero =>
    intro s _ hle
    have := ZType.size_pos s
    omega
  | succ n ih =>
    intro s t hle hsub v hfit
    by_cases hsU : ∃ ms, s = .union ms
    · rcases hsU with ⟨ms, rfl⟩
      unfold valueFitsType at hfit
      rw [valueFitsAny_iff] at hfit
      unfold subType at hsub
      rw [subTypeAllSrc_iff] at hsub
      rcases hfit with ⟨m, hm, hvm⟩
      have hmsize : m.size < (ZType.union ms).size := by
        simp [ZType.size]; have := ZType.mem_listSize hm; omega
      exact ih m t (by omega) (hsub m hm) v hvm
    · have hsNotU : ∀ ms, s ≠ .union ms := fun ms h => hsU ⟨ms, h⟩
      by_cases htU : ∃ ms, t = .union ms
      · rcases htU with ⟨ms, rfl⟩
        rw [subType_nonUnion_union s ms hsNotU, subTypeAnyTgt_iff] at hsub
        unfold valueFitsType
        rw [valueFitsAny_iff]
        rcases hsub with ⟨m, hm, hsm⟩
        have hmsize : m.size < (ZType.union ms).size := by
          simp [ZType.size]; have := ZType.mem_listSize hm; omega
        exact ⟨m, hm, ih s m (by omega) hsm v hfit⟩
      · have htNotU : ∀ ms, t ≠ .union ms := fun ms h => htU ⟨ms, h⟩
        cases t with
        | union ms => exact False.elim (htNotU ms rfl)
        | intAny =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | intAny => exact hfit
          | intRange _ =>
            cases v with
            | vInt _ => unfold valueFitsType; rfl
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | intRange rt =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | intAny =>
            unfold subType at hsub
            rw [Bool.and_eq_true] at hsub
            cases v with
            | vInt x =>
              unfold valueFitsType
              simp [IntRange.contains, hsub.1, hsub.2]
            | _ => unfold valueFitsType at hfit; simp at hfit
          | intRange rs =>
            unfold subType at hsub
            cases v with
            | vInt x =>
              unfold valueFitsType at hfit ⊢
              exact IntRange.subrange_sound rs rt x hsub hfit
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | atom tt =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | atom ts =>
            unfold subType at hsub
            have heq : ts = tt := beq_iff_eq.mp hsub
            subst heq; exact hfit
          | _ => unfold subType at hsub; simp at hsub
        | tagged tt pt =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | tagged ts ps =>
            unfold subType at hsub
            rw [Bool.and_eq_true] at hsub
            have heq : ts = tt := beq_iff_eq.mp hsub.1
            subst heq
            cases v with
            | vTagged tv pv =>
              unfold valueFitsType at hfit ⊢
              rw [Bool.and_eq_true] at hfit ⊢
              simp [ZType.size] at hle
              exact ⟨hfit.1, ih ps pt (by omega) hsub.2 pv hfit.2⟩
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | array et =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | array es =>
            unfold subType at hsub
            cases v with
            | vArray vs =>
              unfold valueFitsType at hfit ⊢
              simp [ZType.size] at hle
              have hall : ∀ xs : List ZVal,
                  valueFitsAllElems xs es = true → valueFitsAllElems xs et = true := by
                intro xs
                induction xs with
                | nil => intro _; unfold valueFitsAllElems; rfl
                | cons x xr ihr =>
                  intro hx
                  unfold valueFitsAllElems at hx ⊢
                  rw [Bool.and_eq_true] at hx ⊢
                  exact ⟨ih es et (by omega) hsub x hx.1, ihr hx.2⟩
              exact hall vs hfit
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | builtinColl et =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | builtinColl es =>
            unfold subType at hsub
            cases v with
            | vBuiltinColl vs =>
              unfold valueFitsType at hfit ⊢
              simp [ZType.size] at hle
              have hall : ∀ xs : List ZVal,
                  valueFitsAllElems xs es = true → valueFitsAllElems xs et = true := by
                intro xs
                induction xs with
                | nil => intro _; unfold valueFitsAllElems; rfl
                | cons x xr ihr =>
                  intro hx
                  unfold valueFitsAllElems at hx ⊢
                  rw [Bool.and_eq_true] at hx ⊢
                  exact ⟨ih es et (by omega) hsub x hx.1, ihr hx.2⟩
              exact hall vs hfit
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | tuple tst =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | tuple tss =>
            unfold subType at hsub
            cases v with
            | vTuple vs =>
              unfold valueFitsType at hfit ⊢
              simp [ZType.size] at hle
              have htup : ∀ (xs : List ZVal) (l1 l2 : List ZType),
                  ZType.listSize l1 + ZType.listSize l2 ≤ n →
                  subTypeTuple l1 l2 = true →
                  valueFitsTuple xs l1 = true → valueFitsTuple xs l2 = true := by
                intro xs
                induction xs with
                | nil =>
                  intro l1 l2 _ h12 h1
                  cases l1 with
                  | nil =>
                    cases l2 with
                    | nil => unfold valueFitsTuple; rfl
                    | cons _ _ => unfold subTypeTuple at h12; simp at h12
                  | cons _ _ => unfold valueFitsTuple at h1; simp at h1
                | cons x xr ihr =>
                  intro l1 l2 hsz h12 h1
                  cases l1 with
                  | nil => unfold valueFitsTuple at h1; simp at h1
                  | cons t1 r1 =>
                    cases l2 with
                    | nil => unfold subTypeTuple at h12; simp at h12
                    | cons t2 r2 =>
                      unfold subTypeTuple at h12
                      unfold valueFitsTuple at h1 ⊢
                      rw [Bool.and_eq_true] at h12 h1 ⊢
                      simp [ZType.listSize] at hsz
                      exact ⟨ih t1 t2 (by omega) h12.1 x h1.1,
                             ihr r1 r2 (by omega) h12.2 h1.2⟩
              exact htup vs tss tst (by omega) hsub hfit
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | map kt vt =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | map ks vs =>
            unfold subType at hsub
            rw [Bool.and_eq_true] at hsub
            cases v with
            | vMap kvs =>
              unfold valueFitsType at hfit ⊢
              simp [ZType.size] at hle
              have hmp : ∀ entries : List (ZVal × ZVal),
                  valueFitsMap entries ks vs = true → valueFitsMap entries kt vt = true := by
                intro entries
                induction entries with
                | nil => intro _; unfold valueFitsMap; rfl
                | cons hd tl ihr =>
                  rcases hd with ⟨ek, ev⟩
                  intro he
                  unfold valueFitsMap at he ⊢
                  rw [Bool.and_eq_true, Bool.and_eq_true] at he ⊢
                  exact ⟨⟨ih ks kt (by omega) hsub.1 ek he.1.1,
                          ih vs vt (by omega) hsub.2 ev he.1.2⟩,
                         ihr he.2⟩
              exact hmp kvs hfit
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | record fst =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | record fss =>
            unfold subType at hsub
            cases v with
            | vRecord fvs =>
              unfold valueFitsType at hfit ⊢
              simp [ZType.size] at hle
              have hrec : ∀ fst' : List (FieldId × ZType),
                  ZType.recordSize fss + ZType.recordSize fst' ≤ n →
                  subTypeRecord fss fst' = true →
                  valueFitsRecord fvs fst' = true := by
                intro fst'
                induction fst' with
                | nil => intro _ _; unfold valueFitsRecord; rfl
                | cons hd tl ihr =>
                  rcases hd with ⟨fid, ft⟩
                  intro hsz hsr
                  unfold subTypeRecord at hsr
                  unfold valueFitsRecord
                  rw [Bool.and_eq_true] at hsr ⊢
                  simp [ZType.recordSize] at hsz
                  rcases hsr with ⟨hsr1, hsr2⟩
                  split at hsr1
                  · simp at hsr1
                  · rename_i fs hlook1
                    have ⟨fv, hfv, hvfit⟩ := valueFitsRecord_lookup hfit hlook1
                    have hsz_s := ZType.lookupFieldType_size hlook1
                    refine ⟨?_, ihr (by omega) hsr2⟩
                    simp only [hfv]
                    exact ih fs ft (by omega) hsr1 fv hvfit
              exact hrec fst (by omega) hsub
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub
        | fn pt rt =>
          cases s with
          | union ms => exact False.elim (hsNotU ms rfl)
          | fn ps rs =>
            unfold subType at hsub
            rw [Bool.and_eq_true] at hsub
            cases v with
            | vFn p0 r0 fid =>
              unfold valueFitsType at hfit ⊢
              rw [Bool.and_eq_true] at hfit ⊢
              exact ⟨subType_trans pt ps p0 hsub.1 hfit.1,
                     subType_trans r0 rs rt hfit.2 hsub.2⟩
            | _ => unfold valueFitsType at hfit; simp at hfit
          | _ => unfold subType at hsub; simp at hsub

/-- Fundamental Subsumption Theorem: `subType s t = true → valueFitsType v s = true → valueFitsType v t = true`. -/
theorem subType_sound (s t : ZType) (v : ZVal)
    (hsub : subType s t = true) (hfit : valueFitsType v s = true) :
    valueFitsType v t = true :=
  subType_sound_aux (s.size + t.size) s t (Nat.le_refl _) hsub v hfit

/-! ## 6. Higher-Order Function Value Soundness (Contravariant Param, Covariant Return) -/

/-- A runtime closure environment mapping `FnId → ZVal → ZVal` is well-typed
    for a closure `.vFn pSrc rSrc fid` when every argument fitting `pSrc`
    produces a return value fitting `rSrc`. -/
def ClosureSound (fnEnv : FnId → ZVal → ZVal) (pSrc rSrc : ZType) (fid : FnId) : Prop :=
  ∀ arg : ZVal, valueFitsType arg pSrc = true → valueFitsType (fnEnv fid arg) rSrc = true

/-- Higher-order function application soundness:
    If closure `f = .vFn pSrc rSrc fid` satisfies its own contract `ClosureSound`,
    AND passes `valueFitsType f (.fn pTgt rTgt)` (requiring contravariant
    `subType pTgt pSrc` and covariant `subType rSrc rTgt`), then calling `f` on
    ANY argument `arg` fitting `pTgt` is guaranteed to:
      1. Satisfy `f`'s internal parameter precondition `valueFitsType arg pSrc = true`
         (so `f`'s body cannot divide by zero on its parameter!), AND
      2. Produce a return value fitting `rTgt` (so the caller cannot divide by
         zero on `f(arg)`!). -/
theorem fn_value_apply_sound
    (fnEnv : FnId → ZVal → ZVal)
    (pSrc rSrc pTgt rTgt : ZType) (fid : FnId) (arg : ZVal)
    (hclo : ClosureSound fnEnv pSrc rSrc fid)
    (hfitFn : valueFitsType (.vFn pSrc rSrc fid) (.fn pTgt rTgt) = true)
    (hfitArg : valueFitsType arg pTgt = true) :
    valueFitsType arg pSrc = true ∧ valueFitsType (fnEnv fid arg) rTgt = true := by
  unfold valueFitsType at hfitFn
  rw [Bool.and_eq_true] at hfitFn
  have hArgSrc : valueFitsType arg pSrc = true :=
    subType_sound pTgt pSrc arg hfitFn.1 hfitArg
  have hResSrc : valueFitsType (fnEnv fid arg) rSrc = true :=
    hclo arg hArgSrc
  have hResTgt : valueFitsType (fnEnv fid arg) rTgt = true :=
    subType_sound rSrc rTgt (fnEnv fid arg) hfitFn.2 hResSrc
  exact ⟨hArgSrc, hResTgt⟩

/-! ## 7. `with` Update Soundness & Stale-Field-Range Prevention (`static_range_check_env.zed:349-369`) -/

/-- Functional single-field update on a record value (prepends/overwrites `fid`). -/
def updateFieldVal (fvs : List (FieldId × ZVal)) (fid : FieldId) (nv : ZVal) :
    List (FieldId × ZVal) :=
  (fid, nv) :: fvs

/-- Multi-field `with` update `base with { f1 = v1, ..., fk = vk }`. -/
def applyWithUpdates (fvs : List (FieldId × ZVal)) (updates : List (FieldId × ZVal)) :
    List (FieldId × ZVal) :=
  updates.foldl (fun acc (f, v) => updateFieldVal acc f v) fvs

theorem lookupFieldVal_update_eq (fvs : List (FieldId × ZVal)) (fid : FieldId) (nv : ZVal) :
    lookupFieldVal (updateFieldVal fvs fid nv) fid = some nv := by
  simp [updateFieldVal, lookupFieldVal]

theorem lookupFieldVal_update_ne (fvs : List (FieldId × ZVal)) (fid f2 : FieldId) (nv : ZVal)
    (hne : fid ≠ f2) :
    lookupFieldVal (updateFieldVal fvs fid nv) f2 = lookupFieldVal fvs f2 := by
  have hbeq : (fid == f2) = false := beq_false_of_ne hne
  simp [updateFieldVal, lookupFieldVal, hbeq]

/-- S68 single-field `with` update preservation (handles arbitrary field lists,
    even without a distinct-keys precondition). -/
theorem updateFieldVal_preserves_valueFitsRecord_mem
    {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {fid : FieldId} {nv : ZVal}
    (hbase : valueFitsRecord fvs fts = true)
    (hupd : ∀ ft, (fid, ft) ∈ fts → valueFitsType nv ft = true) :
    valueFitsRecord (updateFieldVal fvs fid nv) fts = true := by
  induction fts with
  | nil => unfold valueFitsRecord; rfl
  | cons hd tl ih =>
    rcases hd with ⟨f, ft⟩
    unfold valueFitsRecord at hbase ⊢
    rw [Bool.and_eq_true] at hbase ⊢
    constructor
    · by_cases heq : fid = f
      · subst heq
        rw [lookupFieldVal_update_eq]
        exact hupd ft (List.Mem.head _)
      · rw [lookupFieldVal_update_ne fvs fid f nv heq]
        exact hbase.1
    · exact ih hbase.2 (fun ft' hm => hupd ft' (List.Mem.tail _ hm))

/-- Multi-field `with` update preservation: `base with { f1 = v1, ..., fk = vk }`
    preserves `valueFitsType` for `.record fts` whenever every updated field value
    recursively fits its declared field type. -/
theorem applyWithUpdates_preserves_valueFitsType
    {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {updates : List (FieldId × ZVal)}
    (hbase : valueFitsType (.vRecord fvs) (.record fts) = true)
    (hupds : ∀ f nv, (f, nv) ∈ updates → ∀ ft, (f, ft) ∈ fts → valueFitsType nv ft = true) :
    valueFitsType (.vRecord (applyWithUpdates fvs updates)) (.record fts) = true := by
  unfold valueFitsType at hbase ⊢
  unfold applyWithUpdates
  induction updates generalizing fvs with
  | nil => exact hbase
  | cons hd tl ih =>
    rcases hd with ⟨f, nv⟩
    simp only [List.foldl_cons]
    apply ih
    · intro f' nv' hmem ft' hft'
      exact hupds f' nv' (List.Mem.tail _ hmem) ft' hft'
    · exact updateFieldVal_preserves_valueFitsRecord_mem hbase
        (fun ft hft => hupds f nv (List.Mem.head _) ft hft)

/-- Flow-sensitive field-range environment modeling `bind_val_with` in
    `zed/selfhost/stage1_driver/static_range_check_env.zed:349-369`. -/
abbrev FieldRangeEnv := List (FieldId × Option IntRange)

def lookupFieldRange : FieldRangeEnv → FieldId → Option IntRange
  | [], _ => none
  | (f, mr) :: rest, fid => if f == fid then mr else lookupFieldRange rest fid

/-- Semantic soundness of a `FieldRangeEnv` with respect to a concrete record. -/
def FieldRangeEnvSound (env : FieldRangeEnv) (fvs : List (FieldId × ZVal)) : Prop :=
  ∀ fid r, lookupFieldRange env fid = some r →
    ∃ n, lookupFieldVal fvs fid = some (.vInt n) ∧ r.contains n = true

/-- Pre-S68 buggy `bind_val_with` (exact mirror of `static_range_check_env.zed:368`:
    `if um.has_range then ew.set(fk, um) else ew`), which FAILS to clear stale
    ranges when an updated field has unknown/unbounded range `none`. -/
def bindValWithBuggy (env : FieldRangeEnv) (fid : FieldId) (newMeta : Option IntRange) :
    FieldRangeEnv :=
  match newMeta with
  | some r => (fid, some r) :: env
  | none => env

/-- S68 sound `bind_val_with`: ALWAYS writes `(fid, newMeta)`, clearing stale
    bounds whenever `newMeta = none`. -/
def bindValWithSound (env : FieldRangeEnv) (fid : FieldId) (newMeta : Option IntRange) :
    FieldRangeEnv :=
  (fid, newMeta) :: env

theorem bindValWithSound_sound
    (env : FieldRangeEnv) (fvs : List (FieldId × ZVal))
    (fid : FieldId) (nv : ZVal) (newMeta : Option IntRange)
    (henv : FieldRangeEnvSound env fvs)
    (hnew : ∀ r, newMeta = some r → ∃ n, nv = .vInt n ∧ r.contains n = true) :
    FieldRangeEnvSound (bindValWithSound env fid newMeta) (updateFieldVal fvs fid nv) := by
  intro f r hlook
  unfold bindValWithSound at hlook
  simp only [lookupFieldRange] at hlook
  by_cases heq : (fid == f) = true
  · simp only [heq, ite_true] at hlook
    have hf : fid = f := beq_iff_eq.mp heq
    subst hf
    rcases hnew r hlook with ⟨n, hnv, hcon⟩
    subst hnv
    exact ⟨n, lookupFieldVal_update_eq fvs fid (.vInt n), hcon⟩
  · simp only [heq, Bool.false_eq_true, ite_false] at hlook
    have hne : fid ≠ f := fun h => heq (by subst h; simp)
    rw [lookupFieldVal_update_ne fvs fid f nv hne]
    exact henv f r hlook

/-! ## 8. Struct `.len` / `.byte_len` / `.count` Soundness (`static_range_types.zed:238-246`) -/

/-- Receiver classification distinguishing built-in collections from user-defined
    structs/records. -/
inductive ReceiverKind where
  | builtinArray
  | builtinStr
  | builtinBytes
  | builtinMap
  | builtinSet
  | userStruct (fields : List (FieldId × ZType))

/-- Built-in collection length range `[0..=MAX_LEN_BND]`. -/
def builtinLenRange : IntRange := IntRange.closed 0 MAX_LEN_BND

/-- Pre-S68 buggy field-length range rule (mirroring `static_range_types.zed:240`
    and `static_crypto_iv.zed:219`): unconditionally assigns `[0..=MAX_LEN_BND]`
    to `.len`, `.byte_len`, and `.count` even when the receiver is a user struct. -/
def evalFieldLenBuggy (rk : ReceiverKind) (fid : FieldId) : Option IntRange :=
  if fid == FIELD_LEN || fid == FIELD_BYTE_LEN || fid == FIELD_COUNT then
    some builtinLenRange
  else
    match rk with
    | .userStruct fs =>
      match lookupFieldType fs fid with
      | some (.intRange r) => some r
      | _ => none
    | _ => none

/-- S68 sound field-length range rule: assigns `[0..=MAX_LEN_BND]` ONLY on
    built-in collections; on `userStruct`, looks up the field's declared type. -/
def evalFieldLenSound (rk : ReceiverKind) (fid : FieldId) : Option IntRange :=
  match rk with
  | .builtinArray | .builtinStr | .builtinBytes | .builtinMap | .builtinSet =>
    if fid == FIELD_LEN || fid == FIELD_BYTE_LEN || fid == FIELD_COUNT then
      some builtinLenRange
    else
      none
  | .userStruct fs =>
    match lookupFieldType fs fid with
    | some (.intRange r) => some r
    | _ => none

/-- Soundness of `evalFieldLenSound` for built-in collections: any collection
    of length `len : Nat` with `Int.ofNat len ≤ MAX_LEN_BND` lies in `[0..=MAX_LEN_BND]`. -/
theorem evalFieldLenSound_builtin_sound (len : Nat) (hbound : Int.ofNat len ≤ MAX_LEN_BND) :
    builtinLenRange.contains (Int.ofNat len) = true := by
  rw [IntRange.contains_iff]
  simp only [builtinLenRange, IntRange.closed]
  exact ⟨Or.inr (Int.natCast_nonneg len), Or.inr hbound⟩

/-- Soundness of `evalFieldLenSound` for user structs (including structs that
    have fields named `len`, `byte_len`, or `count`). -/
theorem evalFieldLenSound_userStruct_sound
    {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {fid : FieldId} {r : IntRange}
    (hfit : valueFitsType (.vRecord fvs) (.record fts) = true)
    (heval : evalFieldLenSound (.userStruct fts) fid = some r) :
    ∃ n, lookupFieldVal fvs fid = some (.vInt n) ∧ r.contains n = true := by
  simp only [evalFieldLenSound] at heval
  cases hft : lookupFieldType fts fid with
  | none => rw [hft] at heval; cases heval
  | some ft =>
    rw [hft] at heval
    cases ft with
    | intRange r' =>
      simp only [Option.some.injEq] at heval
      subst heval
      rcases record_field_fits_type hfit hft with ⟨fv, hfv, hvfit⟩
      cases fv with
      | vInt n =>
        unfold valueFitsType at hvfit
        exact ⟨n, hfv, hvfit⟩
      | _ => unfold valueFitsType at hvfit; simp at hvfit
    | _ => cases heval

/-! ## 9. Builtin Result Ranges Soundness (`static_range_types.zed:168-231`, `static_range_eval_ext.zed:274-335`) -/

/-- Interval addition `[a_lo + b_lo .. a_hi + b_hi]`. -/
def evalAddRange (a b : IntRange) : IntRange :=
  { lo := a.lo + b.lo
    hi := a.hi + b.hi
    loOpen := a.loOpen || b.loOpen
    hiOpen := a.hiOpen || b.hiOpen }

theorem evalAddRange_sound (a b : IntRange) (x y : Int)
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (evalAddRange a b).contains (x + y) = true := by
  rw [IntRange.contains_iff] at hx hy ⊢
  simp only [evalAddRange, Bool.or_eq_true]
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  constructor
  · rcases hxlo with h | h
    · exact Or.inl (Or.inl h)
    · rcases hylo with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)
  · rcases hxhi with h | h
    · exact Or.inl (Or.inl h)
    · rcases hyhi with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)

/-- Interval subtraction `[a_lo - b_hi .. a_hi - b_lo]`. -/
def evalSubRange (a b : IntRange) : IntRange :=
  { lo := a.lo - b.hi
    hi := a.hi - b.lo
    loOpen := a.loOpen || b.hiOpen
    hiOpen := a.hiOpen || b.loOpen }

theorem evalSubRange_sound (a b : IntRange) (x y : Int)
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (evalSubRange a b).contains (x - y) = true := by
  rw [IntRange.contains_iff] at hx hy ⊢
  simp only [evalSubRange, Bool.or_eq_true]
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  constructor
  · rcases hxlo with h | h
    · exact Or.inl (Or.inl h)
    · rcases hyhi with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)
  · rcases hxhi with h | h
    · exact Or.inl (Or.inl h)
    · rcases hylo with h2 | h2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (by omega)

/-- Builtin `min(x, y)` interval transfer, mirroring `static_range_types.zed:198-203`. -/
def evalMinRange (l r : IntRange) : IntRange :=
  let lLo := !l.loOpen
  let rLo := !r.loOpen
  let lHi := !l.hiOpen
  let rHi := !r.hiOpen
  { lo := if l.lo ≤ r.lo then l.lo else r.lo
    hi := if lHi && rHi then (if l.hi ≤ r.hi then l.hi else r.hi)
          else if lHi then l.hi else r.hi
    loOpen := !(lLo && rLo)
    hiOpen := !(lHi || rHi) }

theorem evalMinRange_sound (l r : IntRange) (x y : Int)
    (hx : l.contains x = true) (hy : r.contains y = true) :
    (evalMinRange l r).contains (if x ≤ y then x else y) = true := by
  rw [IntRange.contains_iff] at hx hy ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  simp only [evalMinRange]
  constructor
  · cases hlo1 : l.loOpen <;> cases hlo2 : r.loOpen <;> simp
    · rw [hlo1] at hxlo; rw [hlo2] at hylo
      rcases hxlo with h | hxle; · cases h
      rcases hylo with h | hyle; · cases h
      split <;> split <;> omega
  · cases hhi1 : l.hiOpen <;> cases hhi2 : r.hiOpen <;> simp
    · rw [hhi1] at hxhi; rw [hhi2] at hyhi
      rcases hxhi with h | hxle; · cases h
      rcases hyhi with h | hyle; · cases h
      split <;> split <;> omega
    · rw [hhi1] at hxhi
      rcases hxhi with h | hxle; · cases h
      split <;> omega
    · rw [hhi2] at hyhi
      rcases hyhi with h | hyle; · cases h
      split <;> omega

/-- Builtin `max(x, y)` interval transfer, mirroring `static_range_types.zed:204-209`. -/
def evalMaxRange (l r : IntRange) : IntRange :=
  let lLo := !l.loOpen
  let rLo := !r.loOpen
  let lHi := !l.hiOpen
  let rHi := !r.hiOpen
  { lo := if lLo && rLo then (if l.lo ≥ r.lo then l.lo else r.lo)
          else if lLo then l.lo else r.lo
    hi := if l.hi ≥ r.hi then l.hi else r.hi
    loOpen := !(lLo || rLo)
    hiOpen := !(lHi && rHi) }

theorem evalMaxRange_sound (l r : IntRange) (x y : Int)
    (hx : l.contains x = true) (hy : r.contains y = true) :
    (evalMaxRange l r).contains (if x ≥ y then x else y) = true := by
  rw [IntRange.contains_iff] at hx hy ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  rcases hy with ⟨hylo, hyhi⟩
  simp only [evalMaxRange]
  constructor
  · cases hlo1 : l.loOpen <;> cases hlo2 : r.loOpen <;> simp
    · rw [hlo1] at hxlo; rw [hlo2] at hylo
      rcases hxlo with h | hxle; · cases h
      rcases hylo with h | hyle; · cases h
      split <;> split <;> omega
    · rw [hlo1] at hxlo
      rcases hxlo with h | hxle; · cases h
      split <;> omega
    · rw [hlo2] at hylo
      rcases hylo with h | hyle; · cases h
      split <;> omega
  · cases hhi1 : l.hiOpen <;> cases hhi2 : r.hiOpen <;> simp
    · rw [hhi1] at hxhi; rw [hhi2] at hyhi
      rcases hxhi with h | hxle; · cases h
      rcases hyhi with h | hyle; · cases h
      split <;> split <;> omega

/-- Exact mathematical absolute value on `Int`. -/
def absInt (x : Int) : Int := if x < 0 then -x else x

/-- Builtin `abs(x)` interval transfer with `I64_MIN` guard, mirroring
    `static_range_types.zed:210-219`. -/
def evalAbsRange (l : IntRange) : IntRange :=
  let lLo := !l.loOpen
  let lHi := !l.hiOpen
  let lo :=
    if lLo && decide (0 ≤ l.lo) then l.lo
    else if lHi && decide (l.hi ≤ 0) && decide (I64_MIN < l.hi) then -l.hi
    else 0
  let hiFin := lLo && lHi && decide (I64_MIN < l.lo)
  let hi :=
    if hiFin then
      let a := absInt l.lo
      let b := absInt l.hi
      if a ≥ b then a else b
    else I64_MAX
  { lo := lo, hi := hi, loOpen := false, hiOpen := !hiFin }

theorem evalAbsRange_sound (l : IntRange) (x : Int)
    (hx : l.contains x = true) :
    (evalAbsRange l).contains (absInt x) = true := by
  rw [IntRange.contains_iff] at hx ⊢
  rcases hx with ⟨hxlo, hxhi⟩
  simp only [evalAbsRange, absInt]
  constructor
  · right
    by_cases h1 : (!l.loOpen && decide (0 ≤ l.lo)) = true
    · simp only [h1, ite_true]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      rw [h1.1] at hxlo
      rcases hxlo with h | hxle; · cases h
      split <;> omega
    · split
      · rename_i h1'; exact False.elim (h1 h1')
      · split
        · rename_i h2
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
          rw [h2.1.1] at hxhi
          rcases hxhi with h | hxle; · cases h
          split <;> omega
        · split <;> omega
  · cases hlo : l.loOpen <;> cases hhi : l.hiOpen
    · by_cases hmin : I64_MIN < l.lo
      · right
        rw [hlo] at hxlo; rw [hhi] at hxhi
        rcases hxlo with h | hxle; · cases h
        rcases hxhi with h | hyle; · cases h
        simp only [Bool.not_false, Bool.and_self, decide_eq_true hmin, ite_true]
        split <;> split <;> split <;> omega
      · left; simp [hmin]
    · left; simp
    · left; simp
    · left; simp

/-- Runtime `clamp(x, lo, hi) = max(lo, min(x, hi))`. -/
def clampInt (x lo hi : Int) : Int :=
  let m := if x ≤ hi then x else hi
  if m ≥ lo then m else lo

/-- Builtin `clamp(x, lo, hi)` interval transfer with mandatory `loR.hi ≤ hiR.lo`
    guard, mirroring `static_range_types.zed:221-224`. -/
def evalClampRange (loR hiR : IntRange) : Option IntRange :=
  if !loR.loOpen && !loR.hiOpen && !hiR.loOpen && !hiR.hiOpen && decide (loR.hi ≤ hiR.lo) then
    some (IntRange.closed loR.lo hiR.hi)
  else
    none

/-- Pre-S68 unguarded `clamp` range (omitting `loR.hi ≤ hiR.lo`). -/
def evalClampRangeBuggy (loR hiR : IntRange) : Option IntRange :=
  if !loR.loOpen && !loR.hiOpen && !hiR.loOpen && !hiR.hiOpen then
    some (IntRange.closed loR.lo hiR.hi)
  else
    none

theorem evalClampRange_sound (loR hiR res : IntRange) (x lo hi : Int)
    (hlo : loR.contains lo = true) (hhi : hiR.contains hi = true)
    (heval : evalClampRange loR hiR = some res) :
    res.contains (clampInt x lo hi) = true := by
  unfold evalClampRange at heval
  split at heval
  · rename_i hcond
    simp only [Option.some.injEq] at heval
    subst heval
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hord⟩
    rw [IntRange.contains_iff] at hlo hhi ⊢
    rw [h1, h2] at hlo
    rw [h3, h4] at hhi
    rcases hlo with ⟨hlo1, hlo2⟩
    rcases hhi with ⟨hhi1, hhi2⟩
    rcases hlo1 with h | hlole; · cases h
    rcases hlo2 with h | hlohi; · cases h
    rcases hhi1 with h | hhil; · cases h
    rcases hhi2 with h | hhih; · cases h
    simp only [IntRange.closed, clampInt]
    constructor
    · right; split <;> split <;> omega
    · right; split <;> split <;> omega
  · cases heval

/-- Builtin `bitNot(x) = -1 - x` interval transfer, mirroring
    `static_range_eval_ext.zed:282`. -/
def evalBitNotRange (l : IntRange) : Option IntRange :=
  if !l.loOpen && !l.hiOpen then
    some (IntRange.closed (-1 - l.hi) (-1 - l.lo))
  else
    none

theorem evalBitNotRange_sound (l res : IntRange) (x : Int)
    (hx : l.contains x = true) (heval : evalBitNotRange l = some res) :
    res.contains (-1 - x) = true := by
  unfold evalBitNotRange at heval
  split at heval
  · rename_i hcond
    simp only [Option.some.injEq] at heval
    subst heval
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    rw [IntRange.contains_iff] at hx ⊢
    rw [hcond.1, hcond.2] at hx
    rcases hx with ⟨hlo, hhi⟩
    rcases hlo with h | h1; · cases h
    rcases hhi with h | h2; · cases h
    simp only [IntRange.closed]
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · cases heval

/-- Builtin `bitAnd(a, b)` interval transfer on non-negative integers,
    mirroring `static_range_types.zed:179-189`. -/
def evalBitAndRange (l r : IntRange) : Option IntRange :=
  let lLo := !l.loOpen && decide (0 ≤ l.lo)
  let rLo := !r.loOpen && decide (0 ≤ r.lo)
  let lHi := !l.hiOpen
  let rHi := !r.hiOpen
  if lLo && rLo then
    some { lo := 0
           hi := if lHi && rHi then (if l.hi ≤ r.hi then l.hi else r.hi)
                 else if lHi then l.hi else r.hi
           loOpen := false
           hiOpen := !(lHi || rHi) }
  else if lLo then
    some { lo := 0, hi := l.hi, loOpen := false, hiOpen := !lHi }
  else if rLo then
    some { lo := 0, hi := r.hi, loOpen := false, hiOpen := !rHi }
  else
    none

/-- Auxiliary lemmas: `Nat.land a b ≤ a` and `Nat.land a b ≤ b`. -/
theorem nat_land_le_left (a b : Nat) : a &&& b ≤ a := Nat.and_le_left
theorem nat_land_le_right (a b : Nat) : a &&& b ≤ b := Nat.and_le_right

theorem evalBitAndRange_sound_nat (l r res : IntRange) (a b : Nat)
    (ha : l.contains (Int.ofNat a) = true) (hb : r.contains (Int.ofNat b) = true)
    (heval : evalBitAndRange l r = some res) :
    res.contains (Int.ofNat (a &&& b)) = true := by
  have h0 : (0 : Int) ≤ Int.ofNat (a &&& b) := Int.natCast_nonneg (a &&& b)
  have hleA : Int.ofNat (a &&& b) ≤ Int.ofNat a := Int.ofNat_le.mpr (nat_land_le_left a b)
  have hleB : Int.ofNat (a &&& b) ≤ Int.ofNat b := Int.ofNat_le.mpr (nat_land_le_right a b)
  rw [IntRange.contains_iff] at ha hb
  rcases ha with ⟨_, hahi⟩
  rcases hb with ⟨_, hbhi⟩
  unfold evalBitAndRange at heval
  dsimp only at heval
  split at heval
  · simp only [Option.some.injEq] at heval; subst heval
    rw [IntRange.contains_iff]
    constructor
    · exact Or.inr h0
    · cases h1 : l.hiOpen <;> cases h2 : r.hiOpen <;> simp only [Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and, Bool.or_self, Bool.or_false, Bool.false_or, ite_true]
      · right
        rw [h1] at hahi; rw [h2] at hbhi
        rcases hahi with h | ha'; · cases h
        rcases hbhi with h | hb'; · cases h
        split
        · exact Int.le_trans hleA ha'
        · exact Int.le_trans hleB hb'
      · right
        rw [h1] at hahi
        rcases hahi with h | ha'; · cases h
        exact Int.le_trans hleA ha'
      · right
        rw [h2] at hbhi
        rcases hbhi with h | hb'; · cases h
        exact Int.le_trans hleB hb'
      · left; trivial
  · split at heval
    · simp only [Option.some.injEq] at heval; subst heval
      rw [IntRange.contains_iff]
      constructor
      · exact Or.inr h0
      · cases h1 : l.hiOpen <;> simp only [Bool.not_false, Bool.not_true]
        · right
          rw [h1] at hahi
          rcases hahi with h | ha'; · cases h
          exact Int.le_trans hleA ha'
        · left; trivial
    · split at heval
      · simp only [Option.some.injEq] at heval; subst heval
        rw [IntRange.contains_iff]
        constructor
        · exact Or.inr h0
        · cases h2 : r.hiOpen <;> simp only [Bool.not_false, Bool.not_true]
          · right
            rw [h2] at hbhi
            rcases hbhi with h | hb'; · cases h
            exact Int.le_trans hleB hb'
          · left; trivial
      · cases heval

/-- Builtin `byte_at` result range `[0..=255]`, mirroring
    `static_range_types.zed:248`. -/
def byteAtRange : IntRange := IntRange.closed 0 255

theorem byteAtRange_sound (b : Nat) (hb : b ≤ 255) :
    byteAtRange.contains (Int.ofNat b) = true := by
  rw [IntRange.contains_iff]
  simp only [byteAtRange, IntRange.closed]
  exact ⟨Or.inr (Int.natCast_nonneg b), Or.inr (Int.ofNat_le.mpr hb)⟩

/-! ## 10. Union Payload Binding Soundness (`static_range_types.zed:278-315`, `static_range_eval.zed:398-416`) -/

/- Canonical S68 recursive union payload extractor (handles arbitrarily nested
   unions as well as flat unions). -/
mutual
  /-- Recursively collects all payload types of `.tagged tag pt` inside `t`. -/
  def taggedPayloadsFlat (t : ZType) (tag : TagId) : List ZType :=
    match t with
    | .tagged t' pt => if t' == tag then [pt] else []
    | .union ms => taggedPayloadsFlatList ms tag
    | _ => []

  /-- List helper for `taggedPayloadsFlat`. -/
  def taggedPayloadsFlatList (ms : List ZType) (tag : TagId) : List ZType :=
    match ms with
    | [] => []
    | m :: rest => taggedPayloadsFlat m tag ++ taggedPayloadsFlatList rest tag
end

theorem valueFitsAny_append {v : ZVal} {l1 l2 : List ZType} :
    valueFitsAny v (l1 ++ l2) = true ↔
      valueFitsAny v l1 = true ∨ valueFitsAny v l2 = true := by
  simp only [valueFitsAny_iff, List.mem_append]
  constructor
  · intro ⟨m, hm, hfit⟩
    rcases hm with h1 | h2
    · exact Or.inl ⟨m, h1, hfit⟩
    · exact Or.inr ⟨m, h2, hfit⟩
  · intro h
    rcases h with ⟨m, h1, hfit⟩ | ⟨m, h2, hfit⟩
    · exact ⟨m, Or.inl h1, hfit⟩
    · exact ⟨m, Or.inr h2, hfit⟩

/-- Universal union tagged-payload binding soundness (works for arbitrarily
    nested unions). -/
theorem taggedPayloadsFlat_sound_aux (n : Nat) :
    ∀ t : ZType, t.size ≤ n → ∀ tag pv,
      valueFitsType (.vTagged tag pv) t = true →
      valueFitsType pv (.union (taggedPayloadsFlat t tag)) = true := by
  induction n with
  | zero =>
    intro t hle; have := ZType.size_pos t; omega
  | succ n ih =>
    intro t hle tag pv hfit
    cases t with
    | tagged t' pt =>
      unfold valueFitsType at hfit
      rw [Bool.and_eq_true] at hfit
      have heq : tag = t' := beq_iff_eq.mp hfit.1
      subst heq
      unfold taggedPayloadsFlat
      simp only [beq_self_eq_true, ite_true]
      unfold valueFitsType valueFitsAny
      simp [hfit.2]
    | union ms =>
      unfold valueFitsType at hfit
      rw [valueFitsAny_iff] at hfit
      rcases hfit with ⟨m, hm, hvm⟩
      have hmsize : m.size < (ZType.union ms).size := by
        simp [ZType.size]; have := ZType.mem_listSize hm; omega
      have hrec := ih m (by omega) tag pv hvm
      unfold valueFitsType at hrec ⊢
      unfold taggedPayloadsFlat
      have hmemList : ∀ l : List ZType, m ∈ l →
          valueFitsAny pv (taggedPayloadsFlat m tag) = true →
          valueFitsAny pv (taggedPayloadsFlatList l tag) = true := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons hd tl ihr =>
          intro hmem hval
          unfold taggedPayloadsFlatList
          rw [valueFitsAny_append]
          cases hmem with
          | head => exact Or.inl hval
          | tail _ htl => exact Or.inr (ihr htl hval)
      exact hmemList ms hm hrec
    | intAny | intRange _ | atom _ | array _ | builtinColl _
    | tuple _ | map _ _ | record _ | fn _ _ =>
      unfold valueFitsType at hfit; simp at hfit

theorem taggedPayloadsFlat_sound (t : ZType) (tag : TagId) (pv : ZVal)
    (hfit : valueFitsType (.vTagged tag pv) t = true) :
    valueFitsType pv (.union (taggedPayloadsFlat t tag)) = true :=
  taggedPayloadsFlat_sound_aux t.size t (Nat.le_refl _) tag pv hfit

/-- Extracts the joined `IntRange` of a list of payload types ONLY if the list
    is non-empty AND EVERY member is `.intRange r` (fail-closed if any member
    is `.intAny` or non-integer). -/
def joinAllIntRanges : List ZType → Option IntRange
  | [] => none
  | [.intRange r] => some r
  | .intRange r :: rest =>
    match joinAllIntRanges rest with
    | some r2 => some (r.join r2)
    | none => none
  | _ :: _ => none

theorem joinAllIntRanges_sound {ts : List ZType} {r : IntRange} {v : ZVal}
    (hjoin : joinAllIntRanges ts = some r)
    (hfit : valueFitsAny v ts = true) :
    ∃ n, v = .vInt n ∧ r.contains n = true := by
  induction ts generalizing r with
  | nil => simp [joinAllIntRanges] at hjoin
  | cons hd tl ih =>
    cases hd with
    | intRange r1 =>
      cases tl with
      | nil =>
        simp [joinAllIntRanges] at hjoin
        subst hjoin
        simp only [valueFitsAny, Bool.or_false] at hfit
        cases v with
        | vInt n => unfold valueFitsType at hfit; exact ⟨n, rfl, hfit⟩
        | _ => unfold valueFitsType at hfit; simp at hfit
      | cons hd2 tl2 =>
        simp only [joinAllIntRanges] at hjoin
        cases hj : joinAllIntRanges (hd2 :: tl2) with
        | none => rw [hj] at hjoin; cases hjoin
        | some r2 =>
          rw [hj] at hjoin
          simp only [Option.some.injEq] at hjoin
          subst hjoin
          unfold valueFitsAny at hfit
          rw [Bool.or_eq_true] at hfit
          rcases hfit with h1 | h2
          · cases v with
            | vInt n =>
              unfold valueFitsType at h1
              exact ⟨n, rfl, IntRange.join_left r1 r2 n h1⟩
            | _ => unfold valueFitsType at h1; simp at h1
          · rcases ih hj h2 with ⟨n, hv, hcon⟩
            exact ⟨n, hv, IntRange.join_right r1 r2 n hcon⟩
    | intAny | atom _ | tagged _ _ | array _ | builtinColl _ | tuple _ | map _ _ | record _ | union _ | fn _ _ => unfold joinAllIntRanges at hjoin; cases hjoin

/-- S68 sound `else` non-atom union range extractor, exact mirror of
    `eval_else_ret_meta` in `zed/selfhost/stage1_driver/static_range_types.zed:294-315`.
    Filters out `.atom _` and `.tagged _ _`, then requires ALL remaining members
    to be `.intRange _`. If ANY non-atom member is `.intAny`, returns `none`. -/
def nonAtomMembers : List ZType → List ZType
  | [] => []
  | .atom _ :: rest => nonAtomMembers rest
  | .tagged _ _ :: rest => nonAtomMembers rest
  | m :: rest => m :: nonAtomMembers rest

def evalElseNonAtomRange (uMembers : List ZType) : Option IntRange :=
  joinAllIntRanges (nonAtomMembers uMembers)

/-- Pre-S68 buggy `else` join that skips unbounded `.intAny` members instead
    of failing closed. -/
def evalElseNonAtomRangeBuggy : List ZType → Option IntRange
  | [] => none
  | .intRange r :: rest =>
    match evalElseNonAtomRangeBuggy rest with
    | some r2 => some (r.join r2)
    | none => some r
  | _ :: rest => evalElseNonAtomRangeBuggy rest

theorem nonAtomMembers_int_sound {uMembers : List ZType} {n : Int}
    (hfit : valueFitsAny (.vInt n) uMembers = true) :
    valueFitsAny (.vInt n) (nonAtomMembers uMembers) = true := by
  induction uMembers with
  | nil => unfold valueFitsAny at hfit; simp at hfit
  | cons hd tl ih =>
    unfold valueFitsAny at hfit
    rw [Bool.or_eq_true] at hfit
    cases hd with
    | atom _ =>
      unfold nonAtomMembers
      rcases hfit with hhd | htl
      · unfold valueFitsType at hhd; simp at hhd
      · exact ih htl
    | tagged _ _ =>
      unfold nonAtomMembers
      rcases hfit with hhd | htl
      · unfold valueFitsType at hhd; simp at hhd
      · exact ih htl
    | intAny | intRange _ | array _ | builtinColl _ | tuple _
    | map _ _ | record _ | union _ | fn _ _ =>
      unfold nonAtomMembers valueFitsAny
      rw [Bool.or_eq_true]
      rcases hfit with hhd | htl
      · exact Or.inl hhd
      · exact Or.inr (ih htl)

/-- Soundness of `evalElseNonAtomRange`: if a union value `.vInt n` fits
    `.union uMembers` and `evalElseNonAtomRange uMembers = some r`, then
    `r.contains n = true`. -/
theorem evalElseNonAtomRange_sound {uMembers : List ZType} {r : IntRange} {n : Int}
    (hfit : valueFitsType (.vInt n) (.union uMembers) = true)
    (heval : evalElseNonAtomRange uMembers = some r) :
    r.contains n = true := by
  unfold valueFitsType at hfit
  have hna := nonAtomMembers_int_sound hfit
  rcases joinAllIntRanges_sound heval hna with ⟨n', hne, hcon⟩
  cases hne
  exact hcon

/-- Match-arm union narrowing: removes `.atom handledTag` and
    `.tagged handledTag _` after an earlier match arm covers `handledTag`. -/
def narrowUnionExcludingTag (uMembers : List ZType) (handledTag : TagId) : List ZType :=
  match uMembers with
  | [] => []
  | .atom t :: rest =>
    if t == handledTag then narrowUnionExcludingTag rest handledTag
    else .atom t :: narrowUnionExcludingTag rest handledTag
  | .tagged t pt :: rest =>
    if t == handledTag then narrowUnionExcludingTag rest handledTag
    else .tagged t pt :: narrowUnionExcludingTag rest handledTag
  | m :: rest => m :: narrowUnionExcludingTag rest handledTag

theorem narrowUnionExcludingTag_sound {uMembers : List ZType} {handledTag : TagId} {v : ZVal}
    (hfit : valueFitsType v (.union uMembers) = true)
    (hNotAtom : v ≠ .vAtom handledTag)
    (hNotTagged : ∀ pv, v ≠ .vTagged handledTag pv) :
    valueFitsType v (.union (narrowUnionExcludingTag uMembers handledTag)) = true := by
  unfold valueFitsType at hfit ⊢
  induction uMembers with
  | nil => unfold valueFitsAny at hfit; simp at hfit
  | cons hd tl ih =>
    unfold valueFitsAny at hfit
    rw [Bool.or_eq_true] at hfit
    cases hd with
    | atom t =>
      unfold narrowUnionExcludingTag
      by_cases heq : (t == handledTag) = true
      · simp only [heq, ite_true]
        have ht : t = handledTag := beq_iff_eq.mp heq
        subst ht
        rcases hfit with hhd | htl
        · cases v with
          | vAtom tv =>
            unfold valueFitsType at hhd
            have htv : tv = t := beq_iff_eq.mp hhd
            subst htv
            exact False.elim (hNotAtom rfl)
          | _ => unfold valueFitsType at hhd; simp at hhd
        · exact ih htl
      · simp only [heq, Bool.false_eq_true, ite_false]
        unfold valueFitsAny
        rw [Bool.or_eq_true]
        rcases hfit with hhd | htl
        · exact Or.inl hhd
        · exact Or.inr (ih htl)
    | tagged t pt =>
      unfold narrowUnionExcludingTag
      by_cases heq : (t == handledTag) = true
      · simp only [heq, ite_true]
        have ht : t = handledTag := beq_iff_eq.mp heq
        subst ht
        rcases hfit with hhd | htl
        · cases v with
          | vTagged tv pv =>
            unfold valueFitsType at hhd
            rw [Bool.and_eq_true] at hhd
            have htv : tv = t := beq_iff_eq.mp hhd.1
            subst htv
            exact False.elim (hNotTagged pv rfl)
          | _ => unfold valueFitsType at hhd; simp at hhd
        · exact ih htl
      · simp only [heq, Bool.false_eq_true, ite_false]
        unfold valueFitsAny
        rw [Bool.or_eq_true]
        rcases hfit with hhd | htl
        · exact Or.inl hhd
        · exact Or.inr (ih htl)
    | intAny | intRange _ | array _ | builtinColl _ | tuple _
    | map _ _ | record _ | union _ | fn _ _ =>
      unfold narrowUnionExcludingTag valueFitsAny
      rw [Bool.or_eq_true]
      rcases hfit with hhd | htl
      · exact Or.inl hhd
      · exact Or.inr (ih htl)

/-! ## 11. End-to-End Unchecked Division Safety Across Every S68 Boundary -/

/-- End-to-End 1 (Array & Nested Array Boundary): No out-of-range integer can
    slip through `[r]` or `[[r]]` (with `r.excludesZero = true`) to cause
    `#divByZero`. -/
theorem unchecked_div_after_array_extract_safe
    {vs : List ZVal} {r : IntRange} {i : Nat} {num den : Int}
    (hfit : valueFitsType (.vArray vs) (.array (.intRange r)) = true)
    (hex : r.excludesZero = true)
    (hget : vs[i]? = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hv := array_get_fits_type hfit hget
  unfold valueFitsType at hv
  exact checkedDiv_safe_of_range r num den hex hv

theorem unchecked_div_after_nested_array_extract_safe
    {xss : List ZVal} {r : IntRange} {i j : Nat} {inner : List ZVal} {num den : Int}
    (hfit : valueFitsType (.vArray xss) (.array (.array (.intRange r))) = true)
    (hex : r.excludesZero = true)
    (hget1 : xss[i]? = some (.vArray inner))
    (hget2 : inner[j]? = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hv := nested_array_get_fits_type hfit hget1 hget2
  unfold valueFitsType at hv
  exact checkedDiv_safe_of_range r num den hex hv

/-- End-to-End 2 (Tuple Boundary): Projecting an element typed `.intRange r`
    with `r.excludesZero = true` from a checked tuple never causes `#divByZero`. -/
theorem unchecked_div_after_tuple_proj_safe
    {vs : List ZVal} {ts : List ZType} {i : Nat} {r : IntRange} {num den : Int}
    (hfit : valueFitsType (.vTuple vs) (.tuple ts) = true)
    (hv : vs[i]? = some (.vInt den))
    (ht : ts[i]? = some (.intRange r))
    (hex : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hmem := tuple_proj_fits_type hfit hv ht
  unfold valueFitsType at hmem
  exact checkedDiv_safe_of_range r num den hex hmem

/-- End-to-End 3 (Map Boundary): Looking up a value (or key) from a checked
    `Map(K, V)` never causes `#divByZero`. -/
theorem unchecked_div_after_map_val_safe
    {kvs : List (ZVal × ZVal)} {kt : ZType} {r : IntRange} {k : ZVal} {num den : Int}
    (hfit : valueFitsType (.vMap kvs) (.map kt (.intRange r)) = true)
    (hmem : (k, .vInt den) ∈ kvs)
    (hex : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hv := (map_entry_fits_type hfit hmem).2
  unfold valueFitsType at hv
  exact checkedDiv_safe_of_range r num den hex hv

/-- End-to-End 4 (Record / Struct & `with` Update Boundary): Reading a field
    typed `.intRange r` (with `r.excludesZero = true`) after checked `with`
    updates never causes `#divByZero`. -/
theorem unchecked_div_after_with_update_safe
    {fvs : List (FieldId × ZVal)} {fts : List (FieldId × ZType)}
    {updates : List (FieldId × ZVal)} {fid : FieldId} {r : IntRange} {num den : Int}
    (hbase : valueFitsType (.vRecord fvs) (.record fts) = true)
    (hupds : ∀ f nv, (f, nv) ∈ updates → ∀ ft, (f, ft) ∈ fts → valueFitsType nv ft = true)
    (hft : lookupFieldType fts fid = some (.intRange r))
    (hex : r.excludesZero = true)
    (hread : lookupFieldVal (applyWithUpdates fvs updates) fid = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit' := applyWithUpdates_preserves_valueFitsType hbase hupds
  rcases record_field_fits_type hfit' hft with ⟨fv, hfv, hvfit⟩
  rw [hread] at hfv
  cases hfv
  unfold valueFitsType at hvfit
  exact checkedDiv_safe_of_range r num den hex hvfit

/-- End-to-End 5 (Union Tagged Payload Boundary): Extracting payload `den`
    from `#tag(den)` when all `#tag` variants carry ranges excluding zero
    never causes `#divByZero`. -/
theorem unchecked_div_after_union_tagged_extract_safe
    {t : ZType} {tag : TagId} {r : IntRange} {num den : Int}
    (hfit : valueFitsType (.vTagged tag (.vInt den)) t = true)
    (hjoin : joinAllIntRanges (taggedPayloadsFlat t tag) = some r)
    (hex : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hpv := taggedPayloadsFlat_sound t tag (.vInt den) hfit
  unfold valueFitsType at hpv
  rcases joinAllIntRanges_sound hjoin hpv with ⟨n', hne, hcon⟩
  cases hne
  exact checkedDiv_safe_of_range r num den hex hcon

/-- End-to-End 6 (Union `else` Boundary): Unwrapping non-atom integer from
    `e else #none -> ...` when `evalElseNonAtomRange` excludes zero never
    causes `#divByZero`. -/
theorem unchecked_div_after_union_else_extract_safe
    {uMembers : List ZType} {r : IntRange} {num den : Int}
    (hfit : valueFitsType (.vInt den) (.union uMembers) = true)
    (heval : evalElseNonAtomRange uMembers = some r)
    (hex : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hcon := evalElseNonAtomRange_sound hfit heval
  exact checkedDiv_safe_of_range r num den hex hcon

/-- End-to-End 7 (Higher-Order Function Value Boundary): Calling a checked
    function value `f : pTgt -> r` (with `r.excludesZero = true`) on an argument
    fitting `pTgt` never returns `0` and never causes `#divByZero`. -/
theorem unchecked_div_after_fn_call_safe
    (fnEnv : FnId → ZVal → ZVal)
    (pSrc rSrc pTgt : ZType) (r : IntRange) (fid : FnId) (arg : ZVal)
    (num den : Int)
    (hclo : ClosureSound fnEnv pSrc rSrc fid)
    (hfitFn : valueFitsType (.vFn pSrc rSrc fid) (.fn pTgt (.intRange r)) = true)
    (hfitArg : valueFitsType arg pTgt = true)
    (hcall : fnEnv fid arg = .vInt den)
    (hex : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hres := (fn_value_apply_sound fnEnv pSrc rSrc pTgt (.intRange r) fid arg hclo hfitFn hfitArg).2
  rw [hcall] at hres
  unfold valueFitsType at hres
  exact checkedDiv_safe_of_range r num den hex hres

/-- End-to-End 8 (Built-in Collection `.len + 1` Boundary): For any built-in
    collection, `xs.len + 1 ≥ 1 > 0`, so `num div (xs.len + 1)` never traps. -/
theorem unchecked_div_after_builtin_len_plus_one_safe
    (len : Nat) (hbound : Int.ofNat len ≤ MAX_LEN_BND) (num : Int) :
    checkedDiv num (Int.ofNat len + 1) ≠ .divByZeroTrap := by
  have hlen := evalFieldLenSound_builtin_sound len hbound
  have hone : (IntRange.closed 1 1).contains 1 = true := by decide
  have hadd := evalAddRange_sound builtinLenRange (IntRange.closed 1 1) (Int.ofNat len) 1 hlen hone
  have hex : (evalAddRange builtinLenRange (IntRange.closed 1 1)).excludesZero = true := by decide
  exact checkedDiv_safe_of_range _ num (Int.ofNat len + 1) hex hadd

/-- End-to-End 9 (Builtin `clamp` Positive Boundary): `clamp(x, lo, hi)` with
    `loR.lo ≥ 1` and `loR.hi ≤ hiR.lo` never traps on division. -/
theorem unchecked_div_after_clamp_positive_safe
    (loR hiR res : IntRange) (x lo hi num : Int)
    (hlo : loR.contains lo = true) (hhi : hiR.contains hi = true)
    (heval : evalClampRange loR hiR = some res)
    (hex : res.excludesZero = true) :
    checkedDiv num (clampInt x lo hi) ≠ .divByZeroTrap :=
  checkedDiv_safe_of_range res num (clampInt x lo hi) hex
    (evalClampRange_sound loR hiR res x lo hi hlo hhi heval)

/-! ## 12. Pre-S68 Flat `has_range` & 1-Level `elem_has_range` Models (For Counterexamples) -/

/-- Pre-S68 flat `has_range` check (mirroring `if !tgt.has_range { #ok }` in
    `lower_compat.zed:37` and `static_range_check.zed:394`). -/
def hasTopLevelRange : ZType → Bool
  | .intRange r => !(r.loOpen && r.hiOpen)
  | _ => false

def flatRangeCheck (v : ZVal) (t : ZType) : Bool :=
  if !hasTopLevelRange t then true else valueFitsType v t

/-- Pre-S68 1-level `elem_has_range` check (mirroring `StaticTypeMeta.elem_has_range`
    in `static_facets.zed:63`): checks scalar ranges and 1-level `[intRange]` only,
    blindly accepting nested `[[intRange]]`, tuples, unions, maps, records, and fns. -/
def flatOrOneLevelRangeCheck (v : ZVal) (t : ZType) : Bool :=
  match v, t with
  | .vInt n, .intRange r => r.contains n
  | _, .intRange _ => false
  | .vArray vs, .array (.intRange r) => valueFitsAllElems vs (.intRange r)
  | _, _ => true

/-! ## 13. Executable Positive Witnesses & Negative Counterexamples -/

private def posRange : IntRange := IntRange.closed 1 10
private def posTy : ZType := .intRange posRange
private def tagOk : TagId := 1
private def tagErr : TagId := 2
private def tagNone : TagId := 3

/-- Positive Witness 1: Valid nested 2D array `[[1, 5], [10]]` passes
    `valueFitsType` for `[[1..=10]]` and divides safely. -/
theorem witness_pos_nested_array_2d :
    let v : ZVal := .vArray [.vArray [.vInt 1, .vInt 5], .vArray [.vInt 10]]
    valueFitsType v (.array (.array posTy)) = true ∧
    checkedDiv 100 5 = .ok 20 := by
  simp [posTy, posRange, IntRange.closed, valueFitsType, valueFitsAllElems,
        IntRange.contains, checkedDiv]

/-- Positive Witness 2: Valid tuple, map, record, and `with` update all pass
    `valueFitsType` and divide safely. -/
theorem witness_pos_tuple_map_record_with :
    let tup : ZVal := .vTuple [.vInt 2, .vInt 8]
    let mp : ZVal := .vMap [(.vInt 1, .vInt 4), (.vInt 2, .vInt 5)]
    let recTy : ZType := .record [(10, posTy), (11, .intAny)]
    let recVal : ZVal := .vRecord [(10, .vInt 5), (11, .vInt (-3))]
    let updVal : ZVal := .vRecord (applyWithUpdates [(10, .vInt 5), (11, .vInt (-3))] [(10, .vInt 4)])
    valueFitsType tup (.tuple [posTy, posTy]) = true ∧
    valueFitsType mp (.map .intAny posTy) = true ∧
    valueFitsType recVal recTy = true ∧
    valueFitsType updVal recTy = true ∧
    checkedDiv 100 4 = .ok 25 := by
  simp [posTy, posRange, IntRange.closed, valueFitsType, valueFitsTuple, valueFitsMap,
        valueFitsRecord, lookupFieldVal, applyWithUpdates, updateFieldVal,
        IntRange.contains, checkedDiv]

/-- Positive Witness 3: Higher-order function subtyping (contravariant param
    `1..=10 <: int` and covariant return `2..=5 <: 1..=10`; so `(int -> 2..=5)`
    fits `(1..=10 -> 1..=10)`). -/
theorem witness_pos_fn_subtyping_contravariant_covariant :
    let f : ZVal := .vFn .intAny (.intRange (IntRange.closed 2 5)) 0
    valueFitsType f (.fn posTy posTy) = true := by
  simp [posTy, posRange, IntRange.closed, valueFitsType, subType, IntRange.subrange]

/-- Positive Witness 4: Builtin `clamp`, `abs`, `min`, `max`, `bitAnd`, `bitNot`
    produce sound positive/non-zero ranges. -/
theorem witness_pos_builtins :
    evalClampRange (IntRange.closed 1 5) (IntRange.closed 6 10) = some (IntRange.closed 1 10) ∧
    (evalAbsRange (IntRange.closed (-10) (-2))).excludesZero = true ∧
    (evalMinRange (IntRange.closed 2 8) (IntRange.closed 3 9)).excludesZero = true ∧
    (evalMaxRange (IntRange.closed (-5) 10) (IntRange.closed 1 4)).excludesZero = true ∧
    evalBitAndRange (IntRange.closed 0 15) (IntRange.closed 0 7) = some (IntRange.closed 0 7) ∧
    evalBitNotRange (IntRange.closed 0 10) = some (IntRange.closed (-11) (-1)) := by
  decide

/-- Positive Witness 5: Union payload extraction (`#ok(1..=10) | #err(int)`)
    recovers `1..=10` for `#ok` and fails closed (`none`) for `#err`. -/
theorem witness_pos_union_payload_separation :
    let uTy : ZType := .union [.tagged tagOk posTy, .tagged tagErr .intAny]
    joinAllIntRanges (taggedPayloadsFlat uTy tagOk) = some posRange ∧
    joinAllIntRanges (taggedPayloadsFlat uTy tagErr) = none := by
  decide

/-! ### Negative Counterexamples: Proving Every Pre-S68 Bug Class Fails! -/

/-- Counterexample 1 (Flat `has_range` fails on Array `[1..=10]`):
    `[0]` slips past `flatRangeCheck`, extracts `0`, and traps with `.divByZeroTrap`;
    S68 `valueFitsType` strictly rejects it. -/
theorem counterexample_flat_has_range_array :
    let v : ZVal := .vArray [.vInt 0]
    let t : ZType := .array posTy
    flatRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, valueFitsAllElems, IntRange.contains, checkedDiv]

/-- Counterexample 2 (1-Level `elem_has_range` fails on Nested Array `[[1..=10]]`):
    `[[0]]` slips past BOTH `flatRangeCheck` AND `flatOrOneLevelRangeCheck`,
    extracts `0`, and traps with `.divByZeroTrap`; S68 `valueFitsType` rejects it. -/
theorem counterexample_one_level_elem_range_nested_array :
    let v : ZVal := .vArray [.vArray [.vInt 0]]
    let t : ZType := .array (.array posTy)
    flatRangeCheck v t = true ∧
    flatOrOneLevelRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        flatOrOneLevelRangeCheck, valueFitsType, valueFitsAllElems,
        IntRange.contains, checkedDiv]

/-- Counterexample 3 (Flat `has_range` fails on Tuple `(1..=10, 1..=10)`):
    `(0, 5)` slips past `flatRangeCheck`, projects `0`, and traps;
    S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_tuple :
    let v : ZVal := .vTuple [.vInt 0, .vInt 5]
    let t : ZType := .tuple [posTy, posTy]
    flatRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, valueFitsTuple, IntRange.contains, checkedDiv]

/-- Counterexample 4 (Flat `has_range` fails on Union `#ok(1..=10) | #err`):
    `#ok(0)` slips past `flatRangeCheck`, unwraps `0`, and traps;
    S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_union :
    let v : ZVal := .vTagged tagOk (.vInt 0)
    let t : ZType := .union [.tagged tagOk posTy, .atom tagErr]
    flatRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, tagOk, tagErr, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, valueFitsAny, IntRange.contains, checkedDiv]

/-- Counterexample 5 (Flat `has_range` fails on Map `Map(int, 1..=10)`):
    `{1 ↦ 0}` slips past `flatRangeCheck`, looks up `0`, and traps;
    S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_map :
    let v : ZVal := .vMap [(.vInt 1, .vInt 0)]
    let t : ZType := .map .intAny posTy
    flatRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, valueFitsMap, IntRange.contains, checkedDiv]

/-- Counterexample 6 (Flat `has_range` fails on Record `{ d: 1..=10 }`):
    `{ d: 0 }` slips past `flatRangeCheck`, reads `r.d = 0`, and traps;
    S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_record :
    let v : ZVal := .vRecord [(10, .vInt 0)]
    let t : ZType := .record [(10, posTy)]
    flatRangeCheck v t = true ∧
    valueFitsType v t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, valueFitsRecord, lookupFieldVal, IntRange.contains, checkedDiv]

/-- Counterexample 7 (Flat `has_range` fails on Function Return Covariance):
    `f : int -> int` (which may return `0`) passed where `int -> 1..=10` is
    expected slips past `flatRangeCheck` and traps on `100 div f(1)`;
    S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_fn_return :
    let f : ZVal := .vFn .intAny .intAny 1
    let t : ZType := .fn .intAny posTy
    flatRangeCheck f t = true ∧
    valueFitsType f t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, subType, checkedDiv]

/-- Counterexample 8 (Flat `has_range` fails on Function Parameter Contravariance):
    `f : 1..=10 -> int` (which divides by its parameter assuming `p ∈ 1..=10`)
    passed where `int -> int` is expected slips past `flatRangeCheck`, allowing
    a caller to invoke `f(0)` and trap; S68 `valueFitsType` rejects it. -/
theorem counterexample_flat_has_range_fn_param_contravariance :
    let f : ZVal := .vFn posTy .intAny 2
    let t : ZType := .fn .intAny .intAny
    flatRangeCheck f t = true ∧
    valueFitsType f t = false ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, IntRange.closed, flatRangeCheck, hasTopLevelRange,
        valueFitsType, subType, checkedDiv]

/-- Counterexample 9 (Pre-S68 `bind_val_with` Stale Range Bug):
    Updating `s with { d = unknown_zero }` where `s.d` previously had range
    `1..=10`: `bindValWithBuggy` retains stale `some [1..=10]` even though
    `s2.d = 0` -> `.divByZeroTrap`; `bindValWithSound` clears `d` to `none`. -/
theorem counterexample_with_stale_range_bug :
    let env0 : FieldRangeEnv := [(10, some posRange)]
    let fvs0 : List (FieldId × ZVal) := [(10, .vInt 5)]
    let fvs1 : List (FieldId × ZVal) := updateFieldVal fvs0 10 (.vInt 0)
    lookupFieldRange (bindValWithBuggy env0 10 none) 10 = some posRange ∧
    lookupFieldRange (bindValWithSound env0 10 none) 10 = none ∧
    lookupFieldVal fvs1 10 = some (.vInt 0) ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posRange, IntRange.closed, bindValWithBuggy, bindValWithSound,
        lookupFieldRange, lookupFieldVal, updateFieldVal, checkedDiv]

/-- Counterexample 10 (Pre-S68 Struct `.len` / `.count` Unsound Non-Negativity):
    For `struct Packet { len: int, count: int }` with `p = { len: -1, count: -1 }`,
    `evalFieldLenBuggy` falsely claims `p.len ∈ [0..=MAX_LEN_BND]` and
    `p.count ∈ [0..=MAX_LEN_BND]`, so `p.len + 1` and `p.count + 1` appear
    `≥ 1` (excluding zero), justifying unchecked `100 div (p.len + 1)` which
    traps at `(-1) + 1 = 0`. `evalFieldLenSound` returns `none` for both. -/
theorem counterexample_struct_len_count_unsound :
    let pktFields : List (FieldId × ZType) := [(FIELD_LEN, .intAny), (FIELD_COUNT, .intAny)]
    let rk : ReceiverKind := .userStruct pktFields
    evalFieldLenBuggy rk FIELD_LEN = some builtinLenRange ∧
    evalFieldLenBuggy rk FIELD_COUNT = some builtinLenRange ∧
    evalFieldLenSound rk FIELD_LEN = none ∧
    evalFieldLenSound rk FIELD_COUNT = none ∧
    (evalAddRange builtinLenRange (IntRange.closed 1 1)).excludesZero = true ∧
    checkedDiv 100 ((-1) + 1) = .divByZeroTrap := by
  decide

/-- Counterexample 11 (Builtin `clamp` Without `loR.hi ≤ hiR.lo` Guard):
    With `lo = 10 ∈ [10..=10]` and `hi = 0 ∈ [0..=0]`, `evalClampRangeBuggy`
    claims result ∈ `[10..=0]` (empty / falsely `excludesZero`), while
    `clampInt 5 10 0 = 10` is NOT in `[10..=0]`. S68 `evalClampRange` returns `none`. -/
theorem counterexample_clamp_missing_order_guard :
    let loR := IntRange.closed 10 10
    let hiR := IntRange.closed 0 0
    evalClampRangeBuggy loR hiR = some (IntRange.closed 10 0) ∧
    (IntRange.closed 10 0).contains (clampInt 5 10 0) = false ∧
    evalClampRange loR hiR = none := by
  decide

/-- Counterexample 12 (Builtin `bitAnd` Without Non-Negativity Guard):
    Both `-1` and `-2` are negative (`(-1) &&& (-2) = -2 < 0`), so `evalBitAndRange`
    must return `none` rather than `[0..=...]`. -/
theorem counterexample_bitand_negative_operands :
    let negR := IntRange.closed (-10) (-1)
    evalBitAndRange negR negR = none := by
  decide

/-- Counterexample 13 (Union `else` Buggy Join Skipping Unbounded `int`):
    For `1..=10 | int | #none`, `evalElseNonAtomRangeBuggy` skips `int` and
    falsely claims the non-atom payload is `1..=10` (excluding zero), while
    `0` fits the union and traps on division. S68 `evalElseNonAtomRange` returns `none`. -/
theorem counterexample_union_else_skip_unbounded_int :
    let ms : List ZType := [posTy, .intAny, .atom tagNone]
    evalElseNonAtomRangeBuggy ms = some posRange ∧
    evalElseNonAtomRange ms = none ∧
    valueFitsType (.vInt 0) (.union ms) = true ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, tagNone, IntRange.closed, evalElseNonAtomRangeBuggy,
        evalElseNonAtomRange, nonAtomMembers, joinAllIntRanges,
        valueFitsType, valueFitsAny, checkedDiv]

/-- Counterexample 14 (Union Cross-Variant Payload Leakage):
    For `v = #err(0) : #ok(1..=10) | #err(int)`, `#err`'s payload `0` does NOT
    fit `#ok`'s range `1..=10`, and S68 `taggedPayloadsFlat` separates `#err`
    (`[.intAny]` → `joinAllIntRanges = none`) from `#ok` (`[1..=10]` → `some posRange`). -/
theorem counterexample_union_cross_variant_leakage :
    let uTy : ZType := .union [.tagged tagOk posTy, .tagged tagErr .intAny]
    let v : ZVal := .vTagged tagErr (.vInt 0)
    valueFitsType v uTy = true ∧
    posRange.contains 0 = false ∧
    joinAllIntRanges (taggedPayloadsFlat uTy tagErr) = none ∧
    checkedDiv 100 0 = .divByZeroTrap := by
  simp [posTy, posRange, tagOk, tagErr, IntRange.closed, valueFitsType, valueFitsAny,
        IntRange.contains, taggedPayloadsFlat, taggedPayloadsFlatList,
        joinAllIntRanges, checkedDiv]

end ZedVerify.Stage1S68NestedRangeCheckSound
