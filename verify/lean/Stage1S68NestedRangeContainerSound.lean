/-
  Wave 64 — Stage 1 CLAUDE_AUDIT S68: Fail-Closed Recursive `value_fits_type`
  Nested Integer-Range Checking Across Containers, `with`, Function Values,
  Receiver-Checked `.count`/`.len`/`.byte_len`, and Union Payload Pattern
  Binding (`verify/lean/Stage1S68NestedRangeContainerSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1` & `S68`):
  This file is a standalone, zero-trust Lean 4.36 formal soundness proof of the
  Stage 1 fail-closed recursive nested range checker (`value_fits_type`) and
  associated static range-environment invariants corresponding to
  `CLAUDE_AUDIT S68`:
    - `zed/selfhost/stage1_driver/static_range_check.zed`
    - `zed/selfhost/stage1_driver/static_range_check_env.zed` (`bind_val_with`)
    - `zed/selfhost/stage1_driver/static_range_types.zed` (`eval_field_or_idx_meta`,
      `eval_else_ret_meta`)
    - `zed/selfhost/stage1_driver/static_range_eval_ext.zed` (`bind_pat_meta_raw`)

  Core invariants proved:
    1. Signed integer interval lattice (`IntRange`): exact `contains`,
       `subrange` preorder (reflexivity, transitivity, antisymmetry),
       `excludesZero` monotonicity, lattice `join` (least upper bound),
       lattice `meet` (greatest lower bound), and checked division safety.
    2. Recursive container type universe (`CType`) and runtime values (`CVal`)
       covering bounded integers (`lo..=hi`), unbounded `int`, `bool`, `str`,
       `Bytes` (`0..=255` element invariant), bare atoms `#tag`, tagged
       payloads `#tag(T)`, arrays `[T]`, tuples `(T1, ..., Tn)`, maps
       `Map(K, V)`, structural records `{ f: T }`, nominal structs
       `struct S { f: T }` (with nominal `StructId` isolation), unions
       `T1 | ... | Tn`, and multi-parameter function values
       `fn(P1, ..., Pn) -> R`.
    3. Both an inductive semantic specification (`ValFits`, `SubType`) and an
       executable fail-closed depth-bounded checker (`valueFitsTypeFuel`,
       `subTypeFuel`) with:
       - Fail-closed depth-budget soundness (`fuel = 0 -> false`, and
         `valueFitsTypeFuel fuel v t = true -> ValFits v t`);
       - Depth-budget monotonicity (`fuel1 <= fuel2`);
       - Subtyping reflexivity, transitivity (`subType_trans`), and the
         Fundamental Subsumption Theorem (`subType_sound`).
    4. Deep container extraction and mutation soundness across arbitrarily
       nested arrays, tuples, maps (both keys and values), structural records,
       nominal structs (including nominal isolation), `Bytes`, and unions.
    5. Multi-parameter function value soundness: contravariant parameter
       subtyping, covariant return subtyping, higher-order callback
       composition, and function values stored inside containers.
    6. Record/struct `with` updates (`static_range_check_env.zed:325-347`):
       single-field, multi-field, and nested-path `with` updates, plus
       sound `bindValWithSound` that unconditionally overwrites/clears stale
       field and descendant ranges (in contrast to pre-S68 `bindValWithBuggy`).
    7. Receiver-checked `.len` / `.byte_len` / `.count`
       (`static_range_types.zed:255-279`): both field-access and zero-arg
       method-call forms, strictly gated on builtin length-bearing receivers
       (and fail-closed on user structs/records, unions with non-builtin
       members, and non-zero-arg method calls).
    8. Union payload pattern binding (`static_range_eval_ext.zed:360-376`,
       `static_range_types.zed:298-343`): recursive union flattening,
       tag-specific payload projection (`projectTagPayloads`), fail-closed
       range joining, `else` non-atom union stripping (`evalElseNonAtomRange`),
       and full recursive pattern binder soundness (`bindPatTypes_sound`).
    9. End-to-end unchecked division safety theorem across all S68 boundaries,
       plus kernel-verified (`decide`, zero `native_decide`) positive tests
       and negative counterexamples exposing every pre-S68 bug class.

  Zero external dependencies (pure Lean 4.36 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1S68NestedRangeContainerSound

/-! ============================================================================
    SECTION 1: SIGNED INTEGER INTERVAL LATTICE & CHECKED DIVISION SEMANTICS
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Maximum container/string length bound (`2^62 - 1`, matching `static_range_types.zed`). -/
def MAX_LEN_BND : Int := 4611686018427387903

/-- Identifier aliases for fields, nominal structs, union tags/atoms, variables, and functions. -/
abbrev FieldId := Nat
abbrev StructId := Nat
abbrev TagId := Nat
abbrev VarId := Nat
abbrev FnId := Nat

/-- Closed signed integer interval `[lo, hi]`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace IntRange

/-- Interval well-formedness (non-empty: `lo ≤ hi`). -/
def wf (r : IntRange) : Bool := decide (r.lo ≤ r.hi)

/-- Decidable membership: `x ∈ [r.lo, r.hi]`. -/
def contains (r : IntRange) (x : Int) : Bool :=
  decide (r.lo ≤ x ∧ x ≤ r.hi)

/-- Decidable interval inclusion: `src ⊆ tgt` (non-empty `src` inside `tgt`). -/
def subrange (src tgt : IntRange) : Bool :=
  decide (src.lo ≤ src.hi ∧ tgt.lo ≤ src.lo ∧ src.hi ≤ tgt.hi)

/-- Decidable zero-exclusion: `0 ∉ [r.lo, r.hi]`. -/
def excludesZero (r : IntRange) : Bool :=
  decide (r.hi < 0 ∨ 0 < r.lo)

/-- Least upper bound (hull) of two intervals. -/
def join (a b : IntRange) : IntRange :=
  { lo := if a.lo ≤ b.lo then a.lo else b.lo
  , hi := if a.hi ≤ b.hi then b.hi else a.hi }

/-- Greatest lower bound (intersection) of two intervals; `none` if disjoint. -/
def meet (a b : IntRange) : Option IntRange :=
  let lo := if a.lo ≤ b.lo then b.lo else a.lo
  let hi := if a.hi ≤ b.hi then a.hi else b.hi
  if lo ≤ hi then some { lo := lo, hi := hi } else none

/-- Singleton interval `[k, k]`. -/
def singleton (k : Int) : IntRange := { lo := k, hi := k }

/-- Builtin byte range `0..=255`. -/
def u8Range : IntRange := { lo := 0, hi := 255 }

/-- Builtin non-negative length range `0..=MAX_LEN_BND`. -/
def lenRange : IntRange := { lo := 0, hi := MAX_LEN_BND }

theorem wf_iff (r : IntRange) : r.wf = true ↔ r.lo ≤ r.hi := by
  simp [wf]

theorem contains_iff (r : IntRange) (x : Int) :
    r.contains x = true ↔ r.lo ≤ x ∧ x ≤ r.hi := by
  simp [contains]

theorem subrange_iff (src tgt : IntRange) :
    src.subrange tgt = true ↔ src.lo ≤ src.hi ∧ tgt.lo ≤ src.lo ∧ src.hi ≤ tgt.hi := by
  simp [subrange]

theorem excludesZero_iff (r : IntRange) :
    r.excludesZero = true ↔ r.hi < 0 ∨ 0 < r.lo := by
  simp [excludesZero]

theorem subrange_sound (src tgt : IntRange) (x : Int)
    (hsub : src.subrange tgt = true) (hx : src.contains x = true) :
    tgt.contains x = true := by
  rw [subrange_iff] at hsub
  rw [contains_iff] at hx ⊢
  omega

theorem subrange_refl (r : IntRange) (hwf : r.lo ≤ r.hi) :
    r.subrange r = true := by
  rw [subrange_iff]
  omega

theorem subrange_trans (a b c : IntRange)
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  rw [subrange_iff] at hab hbc ⊢
  omega

theorem subrange_antisym (a b : IntRange)
    (hab : a.subrange b = true) (hba : b.subrange a = true) :
    a = b := by
  cases a with | mk la ha =>
  cases b with | mk lb hb =>
  rw [subrange_iff] at hab hba
  simp only at hab hba
  simp only [mk.injEq]
  omega

theorem excludesZero_sound (r : IntRange) (x : Int)
    (hez : r.excludesZero = true) (hx : r.contains x = true) :
    x ≠ 0 := by
  rw [excludesZero_iff] at hez
  rw [contains_iff] at hx
  omega

theorem excludesZero_of_subrange (src tgt : IntRange)
    (hsub : src.subrange tgt = true) (hez : tgt.excludesZero = true) :
    src.excludesZero = true := by
  rw [subrange_iff] at hsub
  rw [excludesZero_iff] at hez ⊢
  omega

theorem join_left (a b : IntRange) (x : Int) (hx : a.contains x = true) :
    (a.join b).contains x = true := by
  rw [contains_iff] at hx ⊢
  simp only [join]
  split <;> split <;> omega

theorem join_right (a b : IntRange) (x : Int) (hx : b.contains x = true) :
    (a.join b).contains x = true := by
  rw [contains_iff] at hx ⊢
  simp only [join]
  split <;> split <;> omega

theorem join_least (a b c : IntRange)
    (ha : a.subrange c = true) (hb : b.subrange c = true) :
    (a.join b).subrange c = true := by
  rw [subrange_iff] at ha hb ⊢
  simp only [join]
  split <;> split <;> omega

theorem join_wf (a b : IntRange) (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (a.join b).lo ≤ (a.join b).hi := by
  simp only [join]
  split <;> split <;> omega

theorem meet_sound (a b m : IntRange) (x : Int)
    (hm : a.meet b = some m) (hx : m.contains x = true) :
    a.contains x = true ∧ b.contains x = true := by
  unfold meet at hm
  dsimp only at hm
  by_cases hle : (if a.lo ≤ b.lo then b.lo else a.lo) ≤ (if a.hi ≤ b.hi then a.hi else b.hi)
  · simp only [hle, ↓reduceIte, Option.some.injEq] at hm
    subst hm
    rw [contains_iff, contains_iff]
    rw [contains_iff] at hx
    simp only at hx
    split at hx <;> split at hx <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · simp only [hle, ↓reduceIte] at hm
    cases hm

theorem meet_complete (a b : IntRange) (x : Int)
    (ha : a.contains x = true) (hb : b.contains x = true) :
    ∃ m, a.meet b = some m ∧ m.contains x = true := by
  rw [contains_iff] at ha hb
  unfold meet
  dsimp only
  have hle : (if a.lo ≤ b.lo then b.lo else a.lo) ≤ (if a.hi ≤ b.hi then a.hi else b.hi) := by
    split <;> split <;> omega
  simp only [hle, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [contains_iff]
  simp only
  split <;> split <;> omega

theorem singleton_contains_iff (k x : Int) :
    (singleton k).contains x = true ↔ x = k := by
  rw [contains_iff]
  simp only [singleton]
  omega

theorem lenRange_add_one_excludesZero :
    ({ lo := 1, hi := MAX_LEN_BND + 1 } : IntRange).excludesZero = true := by
  decide

end IntRange

/-- Checked integer division outcome (mirroring Stage 1 `s5_div_check.zed`). -/
inductive DivResult where
  | ok (q : Int)
  | divByZeroTrap
  deriving DecidableEq, Repr

/-- Checked integer division: traps iff `den = 0`. -/
def checkedDiv (num den : Int) : DivResult :=
  if den == 0 then .divByZeroTrap else .ok (num / den)

theorem checkedDiv_safe_of_ne_zero (num den : Int) (hne : den ≠ 0) :
    checkedDiv num den ≠ .divByZeroTrap := by
  unfold checkedDiv
  have hbeq : (den == 0) = false := by
    cases h : (den == 0)
    · rfl
    · exfalso; exact hne (beq_iff_eq.mp h)
  rw [hbeq]
  simp

theorem checkedDiv_safe_of_range (r : IntRange) (num den : Int)
    (hez : r.excludesZero = true) (hmem : r.contains den = true) :
    checkedDiv num den ≠ .divByZeroTrap :=
  checkedDiv_safe_of_ne_zero num den (IntRange.excludesZero_sound r den hez hmem)

theorem checkedDiv_safe_of_subrange (src tgt : IntRange) (num den : Int)
    (hsub : src.subrange tgt = true) (hez : tgt.excludesZero = true)
    (hmem : src.contains den = true) :
    checkedDiv num den ≠ .divByZeroTrap :=
  checkedDiv_safe_of_range tgt num den hez (IntRange.subrange_sound src tgt den hsub hmem)

/-! ============================================================================
    SECTION 2: RECURSIVE CONTAINER TYPE UNIVERSE (`CType`), VALUES (`CVal`),
               SEMANTIC TYPING (`ValFits`, `SubType`), & FAIL-CLOSED FUEL CHECKER
    ============================================================================ -/

/-- Recursive Zed Stage 1 type universe covering all S68 container, record,
    nominal struct, union, tagged-atom, and multi-parameter function types. -/
inductive CType where
  | intRange (r : IntRange)
  | intAny
  | boolTy
  | strTy
  | bytesTy
  | atom (tag : TagId)
  | tagged (tag : TagId) (payload : CType)
  | array (elem : CType)
  | tuple (elems : List CType)
  | map (key : CType) (val : CType)
  | record (fields : List (FieldId × CType))
  | structTy (sid : StructId) (fields : List (FieldId × CType))
  | union (members : List CType)
  | fnTy (params : List CType) (ret : CType)
  deriving Repr

/-- Runtime value universe matching `CType`. -/
inductive CVal where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (len : Nat)
  | vBytes (bs : List Nat)
  | vAtom (tag : TagId)
  | vTagged (tag : TagId) (payload : CVal)
  | vArray (elems : List CVal)
  | vTuple (elems : List CVal)
  | vMap (entries : List (CVal × CVal))
  | vRecord (fields : List (FieldId × CVal))
  | vStruct (sid : StructId) (fields : List (FieldId × CVal))
  | vClosure (fid : FnId) (params : List CType) (ret : CType)
  deriving Repr

/-- Lookup a field type by `FieldId` (first matching binding wins). -/
def lookupFieldType : List (FieldId × CType) → FieldId → Option CType
  | [], _ => none
  | (f, t) :: rest, fid => if f == fid then some t else lookupFieldType rest fid

/-- Lookup a field value by `FieldId` (first matching binding wins). -/
def lookupFieldVal : List (FieldId × CVal) → FieldId → Option CVal
  | [], _ => none
  | (f, v) :: rest, fid => if f == fid then some v else lookupFieldVal rest fid

/- Structural size of a `CType` (used for well-founded induction in `subType_trans`). -/
mutual
  def CType.size : CType → Nat
    | .intRange _ => 1
    | .intAny => 1
    | .boolTy => 1
    | .strTy => 1
    | .bytesTy => 1
    | .atom _ => 1
    | .tagged _ p => 1 + p.size
    | .array e => 1 + e.size
    | .tuple ts => 1 + CType.listSize ts
    | .map k v => 1 + k.size + v.size
    | .record fs => 1 + CType.fieldsSize fs
    | .structTy _ fs => 1 + CType.fieldsSize fs
    | .union ms => 1 + CType.listSize ms
    | .fnTy ps r => 1 + CType.listSize ps + r.size

  def CType.listSize : List CType → Nat
    | [] => 0
    | t :: ts => 1 + t.size + CType.listSize ts

  def CType.fieldsSize : List (FieldId × CType) → Nat
    | [] => 0
    | (_, t) :: fs => 1 + t.size + CType.fieldsSize fs
end

theorem CType.size_pos (t : CType) : 0 < t.size := by
  cases t <;> simp [CType.size] <;> omega

theorem CType.mem_listSize {m : CType} {ms : List CType} (hm : m ∈ ms) :
    m.size < CType.listSize ms := by
  induction ms with
  | nil => cases hm
  | cons h t ih =>
    simp only [CType.listSize]
    cases hm with
    | head => omega
    | tail _ hmem =>
      have h1 := ih hmem
      omega

theorem CType.lookupFieldType_size {fs : List (FieldId × CType)} {fid : FieldId} {t : CType}
    (hl : lookupFieldType fs fid = some t) :
    t.size < CType.fieldsSize fs := by
  induction fs with
  | nil => simp [lookupFieldType] at hl
  | cons hd tl ih =>
    rcases hd with ⟨f, ft⟩
    simp only [lookupFieldType] at hl
    simp only [CType.fieldsSize]
    split at hl
    · cases hl; omega
    · have h1 := ih hl; omega

theorem CType.mem_fieldsSize {fid : FieldId} {t : CType} {fs : List (FieldId × CType)}
    (hm : (fid, t) ∈ fs) :
    t.size < CType.fieldsSize fs := by
  induction fs with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨f, ft⟩
    simp only [CType.fieldsSize]
    cases hm with
    | head => omega
    | tail _ hmem =>
      have h1 := ih hmem
      omega

/-- Check that all bytes in a `vBytes` list fit in `0..=255`. -/
def allBytesValid : List Nat → Bool
  | [] => true
  | b :: bs => decide (b ≤ 255) && allBytesValid bs

theorem allBytesValid_mem {bs : List Nat} {b : Nat}
    (hall : allBytesValid bs = true) (hm : b ∈ bs) :
    b ≤ 255 := by
  induction bs with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [allBytesValid, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases hm with
    | head => exact hall.1
    | tail _ htl => exact ih hall.2 htl

/- Semantic subtyping relation `SubType s t` (`s <: t`), including:
   - signed integer interval subtyping (`r1 ⊆ r2` and `r <: intAny`)
   - covariant containers (`array`, `tuple`, `map`, `tagged`)
   - width & depth subtyping on structural `record`
   - nominal-ID-preserving depth subtyping on `structTy`
   - contravariant parameter / covariant return subtyping on multi-arg `fnTy`
   - union elimination on the left and union introduction on the right. -/
mutual
  inductive SubType : CType → CType → Prop where
    | intRange {r1 r2 : IntRange} :
        r1.subrange r2 = true → SubType (.intRange r1) (.intRange r2)
    | intRangeAny {r : IntRange} :
        SubType (.intRange r) .intAny
    | intAny : SubType .intAny .intAny
    | boolTy : SubType .boolTy .boolTy
    | strTy : SubType .strTy .strTy
    | bytesTy : SubType .bytesTy .bytesTy
    | atom {tg : TagId} : SubType (.atom tg) (.atom tg)
    | tagged {tg : TagId} {p1 p2 : CType} :
        SubType p1 p2 → SubType (.tagged tg p1) (.tagged tg p2)
    | array {e1 e2 : CType} :
        SubType e1 e2 → SubType (.array e1) (.array e2)
    | tuple {ts1 ts2 : List CType} :
        SubTypeList ts1 ts2 → SubType (.tuple ts1) (.tuple ts2)
    | map {k1 k2 v1 v2 : CType} :
        SubType k1 k2 → SubType v1 v2 → SubType (.map k1 v1) (.map k2 v2)
    | record {fs1 fs2 : List (FieldId × CType)} :
        SubTypeFields fs1 fs2 → SubType (.record fs1) (.record fs2)
    | structTy {sid : StructId} {fs1 fs2 : List (FieldId × CType)} :
        SubTypeFields fs1 fs2 → SubType (.structTy sid fs1) (.structTy sid fs2)
    | fnTy {ps1 ps2 : List CType} {r1 r2 : CType} :
        SubTypeList ps2 ps1 → SubType r1 r2 → SubType (.fnTy ps1 r1) (.fnTy ps2 r2)
    | unionLeft {ms : List CType} {t : CType} :
        SubTypeAllLeft ms t → SubType (.union ms) t
    | unionRight {s : CType} {ms : List CType} :
        SubTypeAnyRight s ms → SubType s (.union ms)

  inductive SubTypeList : List CType → List CType → Prop where
    | nil : SubTypeList [] []
    | cons {t1 t2 : CType} {ts1 ts2 : List CType} :
        SubType t1 t2 → SubTypeList ts1 ts2 → SubTypeList (t1 :: ts1) (t2 :: ts2)

  inductive SubTypeFields : List (FieldId × CType) → List (FieldId × CType) → Prop where
    | nil {fs1 : List (FieldId × CType)} : SubTypeFields fs1 []
    | cons {fs1 : List (FieldId × CType)} {fid : FieldId} {t1 t2 : CType}
        {rest : List (FieldId × CType)} :
        lookupFieldType fs1 fid = some t1 →
        SubType t1 t2 →
        SubTypeFields fs1 rest →
        SubTypeFields fs1 ((fid, t2) :: rest)

  inductive SubTypeAllLeft : List CType → CType → Prop where
    | nil {t : CType} : SubTypeAllLeft [] t
    | cons {m : CType} {ms : List CType} {t : CType} :
        SubType m t → SubTypeAllLeft ms t → SubTypeAllLeft (m :: ms) t

  inductive SubTypeAnyRight : CType → List CType → Prop where
    | head {s m : CType} {ms : List CType} :
        SubType s m → SubTypeAnyRight s (m :: ms)
    | tail {s m : CType} {ms : List CType} :
        SubTypeAnyRight s ms → SubTypeAnyRight s (m :: ms)
end

/- Semantic value typing relation `ValFits v t` (canonical S68 `value_fits_type` spec). -/
mutual
  inductive ValFits : CVal → CType → Prop where
    | intRange {n : Int} {r : IntRange} :
        r.contains n = true → ValFits (.vInt n) (.intRange r)
    | intAny {n : Int} : ValFits (.vInt n) .intAny
    | boolTy {b : Bool} : ValFits (.vBool b) .boolTy
    | strTy {len : Nat} : ValFits (.vStr len) .strTy
    | bytesTy {bs : List Nat} :
        allBytesValid bs = true → ValFits (.vBytes bs) .bytesTy
    | atom {tg : TagId} : ValFits (.vAtom tg) (.atom tg)
    | tagged {tg : TagId} {pv : CVal} {pt : CType} :
        ValFits pv pt → ValFits (.vTagged tg pv) (.tagged tg pt)
    | array {vs : List CVal} {et : CType} :
        AllValFits vs et → ValFits (.vArray vs) (.array et)
    | tuple {vs : List CVal} {ts : List CType} :
        TupleValFits vs ts → ValFits (.vTuple vs) (.tuple ts)
    | map {kvs : List (CVal × CVal)} {kt vt : CType} :
        MapValFits kvs kt vt → ValFits (.vMap kvs) (.map kt vt)
    | record {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)} :
        RecordValFits fvs fts → ValFits (.vRecord fvs) (.record fts)
    | structTy {sid : StructId} {fvs : List (FieldId × CVal)}
        {fts : List (FieldId × CType)} :
        RecordValFits fvs fts → ValFits (.vStruct sid fvs) (.structTy sid fts)
    | fnTy {fid : FnId} {ps ps_tgt : List CType} {r r_tgt : CType} :
        SubTypeList ps_tgt ps → SubType r r_tgt →
        ValFits (.vClosure fid ps r) (.fnTy ps_tgt r_tgt)
    | union {v : CVal} {ms : List CType} :
        UnionValFits v ms → ValFits v (.union ms)

  inductive AllValFits : List CVal → CType → Prop where
    | nil {et : CType} : AllValFits [] et
    | cons {v : CVal} {vs : List CVal} {et : CType} :
        ValFits v et → AllValFits vs et → AllValFits (v :: vs) et

  inductive TupleValFits : List CVal → List CType → Prop where
    | nil : TupleValFits [] []
    | cons {v : CVal} {t : CType} {vs : List CVal} {ts : List CType} :
        ValFits v t → TupleValFits vs ts → TupleValFits (v :: vs) (t :: ts)

  inductive MapValFits : List (CVal × CVal) → CType → CType → Prop where
    | nil {kt vt : CType} : MapValFits [] kt vt
    | cons {k v : CVal} {kvs : List (CVal × CVal)} {kt vt : CType} :
        ValFits k kt → ValFits v vt → MapValFits kvs kt vt →
        MapValFits ((k, v) :: kvs) kt vt

  inductive RecordValFits : List (FieldId × CVal) → List (FieldId × CType) → Prop where
    | nil {fvs : List (FieldId × CVal)} : RecordValFits fvs []
    | cons {fvs : List (FieldId × CVal)} {fid : FieldId} {fv : CVal} {ft : CType}
        {rest : List (FieldId × CType)} :
        lookupFieldVal fvs fid = some fv →
        ValFits fv ft →
        RecordValFits fvs rest →
        RecordValFits fvs ((fid, ft) :: rest)

  inductive UnionValFits : CVal → List CType → Prop where
    | head {v : CVal} {m : CType} {ms : List CType} :
        ValFits v m → UnionValFits v (m :: ms)
    | tail {v : CVal} {m : CType} {ms : List CType} :
        UnionValFits v ms → UnionValFits v (m :: ms)
end

/-! ### Executable Fail-Closed Depth-Bounded Checkers (`subTypeFuel`, `valueFitsTypeFuel`) -/

/-- Exact-arity pointwise Boolean check across two lists. -/
def zipAll {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && zipAll p as bs
  | _, _ => false

/-- Executable fail-closed depth-bounded subtyping checker (structurally recursive on `fuel`).
    Returns `false` immediately when `fuel = 0` (fail-closed!). -/
def subTypeFuel : Nat → CType → CType → Bool
  | 0, _, _ => false
  | fuel + 1, s, t =>
    match s, t with
    | .union ms, tgt =>
        ms.all (fun m => subTypeFuel fuel m tgt)
    | src, .union ms =>
        ms.any (fun m => subTypeFuel fuel src m)
    | .intRange r1, .intRange r2 => r1.subrange r2
    | .intRange _, .intAny => true
    | .intAny, .intAny => true
    | .boolTy, .boolTy => true
    | .strTy, .strTy => true
    | .bytesTy, .bytesTy => true
    | .atom tg1, .atom tg2 => tg1 == tg2
    | .tagged tg1 p1, .tagged tg2 p2 => (tg1 == tg2) && subTypeFuel fuel p1 p2
    | .array e1, .array e2 => subTypeFuel fuel e1 e2
    | .tuple ts1, .tuple ts2 => zipAll (subTypeFuel fuel) ts1 ts2
    | .map k1 v1, .map k2 v2 => subTypeFuel fuel k1 k2 && subTypeFuel fuel v1 v2
    | .record fs1, .record fs2 =>
        fs2.all (fun kv =>
          match lookupFieldType fs1 kv.1 with
          | none => false
          | some t1 => subTypeFuel fuel t1 kv.2)
    | .structTy sid1 fs1, .structTy sid2 fs2 =>
        (sid1 == sid2) &&
        fs2.all (fun kv =>
          match lookupFieldType fs1 kv.1 with
          | none => false
          | some t1 => subTypeFuel fuel t1 kv.2)
    | .fnTy ps1 r1, .fnTy ps2 r2 =>
        zipAll (subTypeFuel fuel) ps2 ps1 && subTypeFuel fuel r1 r2
    | _, _ => false

/-- Executable fail-closed depth-bounded `value_fits_type` checker (structurally recursive on `fuel`).
    Returns `false` immediately when `fuel = 0` (fail-closed!). -/
def valueFitsTypeFuel : Nat → CVal → CType → Bool
  | 0, _, _ => false
  | fuel + 1, v, t =>
    match t with
    | .union ms => ms.any (fun m => valueFitsTypeFuel fuel v m)
    | .intRange r =>
        match v with
        | .vInt n => r.contains n
        | _ => false
    | .intAny =>
        match v with
        | .vInt _ => true
        | _ => false
    | .boolTy =>
        match v with
        | .vBool _ => true
        | _ => false
    | .strTy =>
        match v with
        | .vStr _ => true
        | _ => false
    | .bytesTy =>
        match v with
        | .vBytes bs => allBytesValid bs
        | _ => false
    | .atom tg =>
        match v with
        | .vAtom tg' => tg' == tg
        | _ => false
    | .tagged tg pt =>
        match v with
        | .vTagged tg' pv => (tg' == tg) && valueFitsTypeFuel fuel pv pt
        | _ => false
    | .array et =>
        match v with
        | .vArray vs => vs.all (fun x => valueFitsTypeFuel fuel x et)
        | _ => false
    | .tuple ts =>
        match v with
        | .vTuple vs => zipAll (valueFitsTypeFuel fuel) vs ts
        | _ => false
    | .map kt vt =>
        match v with
        | .vMap kvs => kvs.all (fun kv => valueFitsTypeFuel fuel kv.1 kt && valueFitsTypeFuel fuel kv.2 vt)
        | _ => false
    | .record fts =>
        match v with
        | .vRecord fvs =>
            fts.all (fun kv =>
              match lookupFieldVal fvs kv.1 with
              | none => false
              | some fv => valueFitsTypeFuel fuel fv kv.2)
        | _ => false
    | .structTy sid fts =>
        match v with
        | .vStruct sid' fvs =>
            (sid' == sid) &&
            fts.all (fun kv =>
              match lookupFieldVal fvs kv.1 with
              | none => false
              | some fv => valueFitsTypeFuel fuel fv kv.2)
        | _ => false
    | .fnTy ps_tgt r_tgt =>
        match v with
        | .vClosure _ ps r =>
            zipAll (subTypeFuel fuel) ps_tgt ps && subTypeFuel fuel r r_tgt
        | _ => false

/-! ### Fail-Closed Depth-Budget Soundness & Monotonicity Theorems -/

theorem subTypeFuel_zero_false (s t : CType) : subTypeFuel 0 s t = false := rfl

theorem valueFitsTypeFuel_zero_false (v : CVal) (t : CType) :
    valueFitsTypeFuel 0 v t = false := rfl

theorem subTypeAllLeft_of_listAll {fuel : Nat} {ms : List CType} {t : CType}
    (ih : ∀ a b, subTypeFuel fuel a b = true → SubType a b)
    (hall : ms.all (fun m => subTypeFuel fuel m t) = true) :
    SubTypeAllLeft ms t := by
  induction ms with
  | nil => exact .nil
  | cons m rest ihr =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact .cons (ih m t hall.1) (ihr hall.2)

theorem subTypeAnyRight_of_listAny {fuel : Nat} {s : CType} {ms : List CType}
    (ih : ∀ a b, subTypeFuel fuel a b = true → SubType a b)
    (hany : ms.any (fun m => subTypeFuel fuel s m) = true) :
    SubTypeAnyRight s ms := by
  induction ms with
  | nil => simp at hany
  | cons m rest ihr =>
    simp only [List.any_cons, Bool.or_eq_true] at hany
    rcases hany with h | h
    · exact .head (ih s m h)
    · exact .tail (ihr h)

theorem subTypeList_of_zipAll {fuel : Nat} {ts1 ts2 : List CType}
    (ih : ∀ a b, subTypeFuel fuel a b = true → SubType a b)
    (h : zipAll (subTypeFuel fuel) ts1 ts2 = true) :
    SubTypeList ts1 ts2 := by
  induction ts1 generalizing ts2 with
  | nil =>
    cases ts2 with
    | nil => exact .nil
    | cons _ _ => simp [zipAll] at h
  | cons t1 rest1 ihr =>
    cases ts2 with
    | nil => simp [zipAll] at h
    | cons t2 rest2 =>
      simp only [zipAll, Bool.and_eq_true] at h
      exact .cons (ih t1 t2 h.1) (ihr h.2)

theorem subTypeFields_of_listAll {fuel : Nat} {fs1 fs2 : List (FieldId × CType)}
    (ih : ∀ a b, subTypeFuel fuel a b = true → SubType a b)
    (h : fs2.all (fun kv =>
      match lookupFieldType fs1 kv.1 with
      | none => false
      | some t1 => subTypeFuel fuel t1 kv.2) = true) :
    SubTypeFields fs1 fs2 := by
  induction fs2 with
  | nil => exact .nil
  | cons hd rest ihr =>
    rcases hd with ⟨fid, t2⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨hhd, htl⟩
    cases hl : lookupFieldType fs1 fid with
    | none => rw [hl] at hhd; cases hhd
    | some t1 =>
      rw [hl] at hhd
      exact .cons hl (ih t1 t2 hhd) (ihr htl)

/-- Fail-closed soundness of `subTypeFuel`: for ANY fuel budget, `true` implies `SubType`. -/
theorem subTypeFuel_sound : ∀ (fuel : Nat) (s t : CType),
    subTypeFuel fuel s t = true → SubType s t
  | 0, _, _, h => by cases h
  | fuel + 1, s, t, h => by
    have ih := subTypeFuel_sound fuel
    cases s with
    | union ms =>
      simp only [subTypeFuel] at h
      exact .unionLeft (subTypeAllLeft_of_listAll ih h)
    | intRange r1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | intRange r2 =>
        simp only [subTypeFuel] at h
        exact .intRange h
      | intAny => exact .intRangeAny
      | _ => simp [subTypeFuel] at h
    | intAny =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | intAny => exact .intAny
      | _ => simp [subTypeFuel] at h
    | boolTy =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | boolTy => exact .boolTy
      | _ => simp [subTypeFuel] at h
    | strTy =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | strTy => exact .strTy
      | _ => simp [subTypeFuel] at h
    | bytesTy =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | bytesTy => exact .bytesTy
      | _ => simp [subTypeFuel] at h
    | atom tg1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | atom tg2 =>
        simp only [subTypeFuel, beq_iff_eq] at h
        subst h; exact .atom
      | _ => simp [subTypeFuel] at h
    | tagged tg1 p1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | tagged tg2 p2 =>
        simp only [subTypeFuel, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨htg, hp⟩
        subst htg
        exact .tagged (ih p1 p2 hp)
      | _ => simp [subTypeFuel] at h
    | array e1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | array e2 =>
        simp only [subTypeFuel] at h
        exact .array (ih e1 e2 h)
      | _ => simp [subTypeFuel] at h
    | tuple ts1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | tuple ts2 =>
        simp only [subTypeFuel] at h
        exact .tuple (subTypeList_of_zipAll ih h)
      | _ => simp [subTypeFuel] at h
    | map k1 v1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | map k2 v2 =>
        simp only [subTypeFuel, Bool.and_eq_true] at h
        exact .map (ih k1 k2 h.1) (ih v1 v2 h.2)
      | _ => simp [subTypeFuel] at h
    | record fs1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | record fs2 =>
        simp only [subTypeFuel] at h
        exact .record (subTypeFields_of_listAll ih h)
      | _ => simp [subTypeFuel] at h
    | structTy sid1 fs1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | structTy sid2 fs2 =>
        simp only [subTypeFuel, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hsid, hfs⟩
        subst hsid
        exact .structTy (subTypeFields_of_listAll ih hfs)
      | _ => simp [subTypeFuel] at h
    | fnTy ps1 r1 =>
      cases t with
      | union ms =>
        simp only [subTypeFuel] at h
        exact .unionRight (subTypeAnyRight_of_listAny ih h)
      | fnTy ps2 r2 =>
        simp only [subTypeFuel, Bool.and_eq_true] at h
        exact .fnTy (subTypeList_of_zipAll ih h.1) (ih r1 r2 h.2)
      | _ => simp [subTypeFuel] at h

theorem allValFits_of_listAll {fuel : Nat} {vs : List CVal} {et : CType}
    (ih : ∀ v t, valueFitsTypeFuel fuel v t = true → ValFits v t)
    (hall : vs.all (fun x => valueFitsTypeFuel fuel x et) = true) :
    AllValFits vs et := by
  induction vs with
  | nil => exact .nil
  | cons v rest ihr =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact .cons (ih v et hall.1) (ihr hall.2)

theorem tupleValFits_of_zipAll {fuel : Nat} {vs : List CVal} {ts : List CType}
    (ih : ∀ v t, valueFitsTypeFuel fuel v t = true → ValFits v t)
    (h : zipAll (valueFitsTypeFuel fuel) vs ts = true) :
    TupleValFits vs ts := by
  induction vs generalizing ts with
  | nil =>
    cases ts with
    | nil => exact .nil
    | cons _ _ => simp [zipAll] at h
  | cons v rest ihr =>
    cases ts with
    | nil => simp [zipAll] at h
    | cons t ts' =>
      simp only [zipAll, Bool.and_eq_true] at h
      exact .cons (ih v t h.1) (ihr h.2)

theorem mapValFits_of_listAll {fuel : Nat} {kvs : List (CVal × CVal)} {kt vt : CType}
    (ih : ∀ v t, valueFitsTypeFuel fuel v t = true → ValFits v t)
    (hall : kvs.all (fun kv => valueFitsTypeFuel fuel kv.1 kt && valueFitsTypeFuel fuel kv.2 vt) = true) :
    MapValFits kvs kt vt := by
  induction kvs with
  | nil => exact .nil
  | cons kv rest ihr =>
    rcases kv with ⟨k, v⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact .cons (ih k kt hall.1.1) (ih v vt hall.1.2) (ihr hall.2)

theorem recordValFits_of_listAll {fuel : Nat} {fvs : List (FieldId × CVal)}
    {fts : List (FieldId × CType)}
    (ih : ∀ v t, valueFitsTypeFuel fuel v t = true → ValFits v t)
    (h : fts.all (fun kv =>
      match lookupFieldVal fvs kv.1 with
      | none => false
      | some fv => valueFitsTypeFuel fuel fv kv.2) = true) :
    RecordValFits fvs fts := by
  induction fts with
  | nil => exact .nil
  | cons hd rest ihr =>
    rcases hd with ⟨fid, ft⟩
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨hhd, htl⟩
    cases hl : lookupFieldVal fvs fid with
    | none => rw [hl] at hhd; cases hhd
    | some fv =>
      rw [hl] at hhd
      exact .cons hl (ih fv ft hhd) (ihr htl)

theorem unionValFits_of_listAny {fuel : Nat} {v : CVal} {ms : List CType}
    (ih : ∀ v t, valueFitsTypeFuel fuel v t = true → ValFits v t)
    (hany : ms.any (fun m => valueFitsTypeFuel fuel v m) = true) :
    UnionValFits v ms := by
  induction ms with
  | nil => simp at hany
  | cons m rest ihr =>
    simp only [List.any_cons, Bool.or_eq_true] at hany
    rcases hany with h | h
    · exact .head (ih v m h)
    · exact .tail (ihr h)

/-- Fail-closed soundness of `valueFitsTypeFuel`: for ANY fuel budget, `true` implies `ValFits`. -/
theorem valueFitsTypeFuel_sound : ∀ (fuel : Nat) (v : CVal) (t : CType),
    valueFitsTypeFuel fuel v t = true → ValFits v t
  | 0, _, _, h => by cases h
  | fuel + 1, v, t, h => by
    have ih := valueFitsTypeFuel_sound fuel
    cases t with
    | union ms =>
      simp only [valueFitsTypeFuel] at h
      exact .union (unionValFits_of_listAny ih h)
    | intRange r =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .intRange h
    | intAny =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .intAny
    | boolTy =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .boolTy
    | strTy =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .strTy
    | bytesTy =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .bytesTy h
    | atom tg =>
      cases v <;> simp [valueFitsTypeFuel] at h
      subst h; exact .atom
    | tagged tg pt =>
      cases v <;> simp [valueFitsTypeFuel] at h
      rcases h with ⟨htg, hp⟩
      subst htg
      exact .tagged (ih _ _ hp)
    | array et =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .array (allValFits_of_listAll ih (by simpa [List.all_eq_true] using h))
    | tuple ts =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .tuple (tupleValFits_of_zipAll ih h)
    | map kt vt =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .map (mapValFits_of_listAll ih (by simpa [List.all_eq_true] using h))
    | record fts =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .record (recordValFits_of_listAll ih (by simpa [List.all_eq_true] using h))
    | structTy sid fts =>
      cases v <;> simp [valueFitsTypeFuel] at h
      rcases h with ⟨hsid, hfs⟩
      subst hsid
      exact .structTy (recordValFits_of_listAll ih (by simpa [List.all_eq_true] using hfs))
    | fnTy ps_tgt r_tgt =>
      cases v <;> simp [valueFitsTypeFuel] at h
      exact .fnTy (subTypeList_of_zipAll (subTypeFuel_sound fuel) h.1)
        (subTypeFuel_sound fuel _ _ h.2)

/-! ### Depth-Budget Monotonicity (`fuel1 ≤ fuel2`) -/

private theorem list_all_mono {α : Type} {f g : α → Bool} {xs : List α}
    (himp : ∀ x, f x = true → g x = true) (h : xs.all f = true) :
    xs.all g = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨himp hd h.1, ih h.2⟩

private theorem list_any_mono {α : Type} {f g : α → Bool} {xs : List α}
    (himp : ∀ x, f x = true → g x = true) (h : xs.any f = true) :
    xs.any g = true := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (himp hd h1)
    · exact Or.inr (ih h2)

private theorem zipAll_mono {α β : Type} {p q : α → β → Bool} {xs : List α} {ys : List β}
    (himp : ∀ a b, p a b = true → q a b = true) (h : zipAll p xs ys = true) :
    zipAll q xs ys = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [zipAll] at h
  | cons a r1 ihr =>
    cases ys with
    | nil => simp [zipAll] at h
    | cons b r2 =>
      simp only [zipAll, Bool.and_eq_true] at h ⊢
      exact ⟨himp a b h.1, ihr h.2⟩

theorem subTypeFuel_mono : ∀ (f1 f2 : Nat), f1 ≤ f2 →
    ∀ s t, subTypeFuel f1 s t = true → subTypeFuel f2 s t = true
  | 0, _, _, _, _, h => by cases h
  | f1 + 1, 0, hle, _, _, _ => by omega
  | f1 + 1, f2 + 1, hle, s, t, h => by
    have ih := subTypeFuel_mono f1 f2 (by omega)
    cases s with
    | union ms =>
      simp only [subTypeFuel] at h ⊢
      exact list_all_mono (fun m hm => ih m t hm) h
    | intRange r1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih (.intRange r1) m hm) h
    | intAny =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih .intAny m hm) h
    | boolTy =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih .boolTy m hm) h
    | strTy =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih .strTy m hm) h
    | bytesTy =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih .bytesTy m hm) h
    | atom tg1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      exact list_any_mono (fun m hm => ih (.atom tg1) m hm) h
    | tagged tg1 p1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, ih p1 _ h.2⟩
      · exact list_any_mono (fun m hm => ih (.tagged tg1 p1) m hm) h
    | array e1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · exact ih e1 _ h
      · exact list_any_mono (fun m hm => ih (.array e1) m hm) h
    | tuple ts1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · exact zipAll_mono ih h
      · exact list_any_mono (fun m hm => ih (.tuple ts1) m hm) h
    | map k1 v1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨ih k1 _ h.1, ih v1 _ h.2⟩
      · exact list_any_mono (fun m hm => ih (.map k1 v1) m hm) h
    | record fs1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · exact list_all_mono (fun kv hkv => by
          cases hl : lookupFieldType fs1 kv.1 with
          | none => simp [hl] at hkv
          | some t1 => simp only [hl] at hkv ⊢; exact ih t1 kv.2 hkv) h
      · exact list_any_mono (fun m hm => ih (.record fs1) m hm) h
    | structTy sid1 fs1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, list_all_mono (fun kv hkv => by
          cases hl : lookupFieldType fs1 kv.1 with
          | none => simp [hl] at hkv
          | some t1 => simp only [hl] at hkv ⊢; exact ih t1 kv.2 hkv) h.2⟩
      · exact list_any_mono (fun m hm => ih (.structTy sid1 fs1) m hm) h
    | fnTy ps1 r1 =>
      cases t <;> simp only [subTypeFuel] at h ⊢ <;> try exact h
      · exact list_any_mono (fun m hm => ih (.fnTy ps1 r1) m hm) h
      · simp only [Bool.and_eq_true] at h ⊢
        exact ⟨zipAll_mono ih h.1, ih r1 _ h.2⟩

theorem valueFitsTypeFuel_mono : ∀ (f1 f2 : Nat), f1 ≤ f2 →
    ∀ v t, valueFitsTypeFuel f1 v t = true → valueFitsTypeFuel f2 v t = true
  | 0, _, _, _, _, h => by cases h
  | f1 + 1, 0, hle, _, _, _ => by omega
  | f1 + 1, f2 + 1, hle, v, t, h => by
    have ih := valueFitsTypeFuel_mono f1 f2 (by omega)
    have ihS := subTypeFuel_mono f1 f2 (by omega)
    cases t with
    | union ms =>
      simp only [valueFitsTypeFuel] at h ⊢
      exact list_any_mono (fun m hm => ih v m hm) h
    | intRange r =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | intAny =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | boolTy =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | strTy =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | bytesTy =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | atom tg =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> exact h
    | tagged tg pt =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih _ pt h.2⟩
    | array et =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      exact list_all_mono (fun x hx => ih x et hx) h
    | tuple ts =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      exact zipAll_mono ih h
    | map kt vt =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      exact list_all_mono (fun kv hkv => by
        simp only [Bool.and_eq_true] at hkv ⊢
        exact ⟨ih kv.1 kt hkv.1, ih kv.2 vt hkv.2⟩) h
    | record fts =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      exact list_all_mono (fun kv hkv => by
        cases hl : lookupFieldVal _ kv.1 with
        | none => simp [hl] at hkv
        | some fv => simp only [hl] at hkv ⊢; exact ih fv kv.2 hkv) h
    | structTy sid fts =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, list_all_mono (fun kv hkv => by
        cases hl : lookupFieldVal _ kv.1 with
        | none => simp [hl] at hkv
        | some fv => simp only [hl] at hkv ⊢; exact ih fv kv.2 hkv) h.2⟩
    | fnTy ps_tgt r_tgt =>
      cases v <;> simp only [valueFitsTypeFuel] at h ⊢ <;> try exact h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨zipAll_mono ihS h.1, ihS _ r_tgt h.2⟩

/-! ============================================================================
    SECTION 3: DEEP CONTAINER EXTRACTION, NOMINAL STRUCT ISOLATION,
               SUBTYPING TRANSITIVITY, & FUNDAMENTAL SUBSUMPTION
    ============================================================================ -/

/-- Any element of a `ValFits`-checked array satisfies the element type. -/
theorem allValFits_mem : ∀ {vs : List CVal} {et : CType} {v : CVal},
    AllValFits vs et → v ∈ vs → ValFits v et
  | _, _, _, .cons hv _, .head _ => hv
  | _, _, _, .cons _ htl, .tail _ hm => allValFits_mem htl hm

/-- Indexed array lookup (`arr[i]`) preserves `ValFits`. -/
theorem array_get_fits {vs : List CVal} {et : CType} {i : Nat} {v : CVal}
    (harr : ValFits (.vArray vs) (.array et)) (hget : vs[i]? = some v) :
    ValFits v et := by
  cases harr with
  | array hall => exact allValFits_mem hall (List.mem_of_getElem? hget)

/-- 2D nested array lookup (`matrix[i][j]`) preserves `ValFits`. -/
theorem nested_array_2d_get_fits {xss : List CVal} {et : CType} {i j : Nat}
    {row : List CVal} {v : CVal}
    (hmat : ValFits (.vArray xss) (.array (.array et)))
    (hi : xss[i]? = some (.vArray row)) (hj : row[j]? = some v) :
    ValFits v et :=
  array_get_fits (array_get_fits hmat hi) hj

/-- 3D nested array lookup (`tensor[i][j][k]`) preserves `ValFits`. -/
theorem nested_array_3d_get_fits {t3 : List CVal} {et : CType} {i j k : Nat}
    {mat row : List CVal} {v : CVal}
    (ht : ValFits (.vArray t3) (.array (.array (.array et))))
    (hi : t3[i]? = some (.vArray mat))
    (hj : mat[j]? = some (.vArray row))
    (hk : row[k]? = some v) :
    ValFits v et :=
  array_get_fits (nested_array_2d_get_fits ht hi hj) hk

/-- Appending a `ValFits`-checked element to an array preserves `ValFits`. -/
theorem allValFits_append : ∀ {xs ys : List CVal} {et : CType},
    AllValFits xs et → AllValFits ys et → AllValFits (xs ++ ys) et
  | _, _, _, .nil, hy => hy
  | _, _, _, .cons hv htl, hy => .cons hv (allValFits_append htl hy)

theorem array_push_fits {vs : List CVal} {et : CType} {v : CVal}
    (harr : ValFits (.vArray vs) (.array et)) (hv : ValFits v et) :
    ValFits (.vArray (vs ++ [v])) (.array et) := by
  cases harr with
  | array hall => exact .array (allValFits_append hall (.cons hv .nil))

theorem array_concat_fits {xs ys : List CVal} {et : CType}
    (hx : ValFits (.vArray xs) (.array et)) (hy : ValFits (.vArray ys) (.array et)) :
    ValFits (.vArray (xs ++ ys)) (.array et) := by
  cases hx with
  | array hax =>
    cases hy with
    | array hay => exact .array (allValFits_append hax hay)

/-- Tuple arity preservation. -/
theorem tupleValFits_length : ∀ {vs : List CVal} {ts : List CType},
    TupleValFits vs ts → vs.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ htl => by simp [tupleValFits_length htl]

/-- Indexed tuple projection (`tup.i`) preserves `ValFits`. -/
theorem tupleValFits_get : ∀ {vs : List CVal} {ts : List CType} {i : Nat} {v : CVal} {t : CType},
    TupleValFits vs ts → vs[i]? = some v → ts[i]? = some t → ValFits v t
  | _, _, _, _, _, .nil, hv, _ => by simp at hv
  | _, _, 0, _, _, .cons hhead _, hv, ht' => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv ht'
    subst hv; subst ht'; exact hhead
  | _, _, _ + 1, _, _, .cons _ htl, hv, ht' => by
    simp only [List.getElem?_cons_succ] at hv ht'
    exact tupleValFits_get htl hv ht'

theorem tuple_proj_fits {vs : List CVal} {ts : List CType} {i : Nat} {v : CVal} {t : CType}
    (htup : ValFits (.vTuple vs) (.tuple ts))
    (hv : vs[i]? = some v) (ht' : ts[i]? = some t) :
    ValFits v t := by
  cases htup with
  | tuple ht => exact tupleValFits_get ht hv ht'

/-- Map entry membership: BOTH key AND value satisfy their declared types. -/
theorem mapValFits_mem : ∀ {kvs : List (CVal × CVal)} {kt vt : CType} {k v : CVal},
    MapValFits kvs kt vt → (k, v) ∈ kvs → ValFits k kt ∧ ValFits v vt
  | _, _, _, _, _, .cons hk hv _, .head _ => ⟨hk, hv⟩
  | _, _, _, _, _, .cons _ _ htl, .tail _ hm => mapValFits_mem htl hm

theorem map_entry_fits {kvs : List (CVal × CVal)} {kt vt : CType} {k v : CVal}
    (hmap : ValFits (.vMap kvs) (.map kt vt)) (hmem : (k, v) ∈ kvs) :
    ValFits k kt ∧ ValFits v vt := by
  cases hmap with
  | map hm => exact mapValFits_mem hm hmem

theorem map_insert_fits {kvs : List (CVal × CVal)} {kt vt : CType} {k v : CVal}
    (hmap : ValFits (.vMap kvs) (.map kt vt))
    (hk : ValFits k kt) (hv : ValFits v vt) :
    ValFits (.vMap ((k, v) :: kvs)) (.map kt vt) := by
  cases hmap with
  | map hm => exact .map (.cons hk hv hm)

/-- Record/struct field lookup preserves `ValFits`. -/
theorem recordValFits_lookup : ∀ {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    {fid : FieldId} {ft : CType},
    RecordValFits fvs fts → lookupFieldType fts fid = some ft →
    ∃ fv, lookupFieldVal fvs fid = some fv ∧ ValFits fv ft
  | _, _, _, _, .nil, hl => by simp [lookupFieldType] at hl
  | _, _, fid, ft, .cons hlv hfv hrest, hl => by
    simp only [lookupFieldType] at hl
    split at hl
    · rename_i heq
      rw [beq_iff_eq] at heq
      subst heq
      cases hl
      exact ⟨_, hlv, hfv⟩
    · exact recordValFits_lookup hrest hl

theorem record_field_get_fits {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    {fid : FieldId} {ft : CType}
    (hrec : ValFits (.vRecord fvs) (.record fts))
    (hl : lookupFieldType fts fid = some ft) :
    ∃ fv, lookupFieldVal fvs fid = some fv ∧ ValFits fv ft := by
  cases hrec with
  | record hr => exact recordValFits_lookup hr hl

theorem struct_field_get_fits {sid : StructId} {fvs : List (FieldId × CVal)}
    {fts : List (FieldId × CType)} {fid : FieldId} {ft : CType}
    (hst : ValFits (.vStruct sid fvs) (.structTy sid fts))
    (hl : lookupFieldType fts fid = some ft) :
    ∃ fv, lookupFieldVal fvs fid = some fv ∧ ValFits fv ft := by
  cases hst with
  | structTy hr => exact recordValFits_lookup hr hl

/-- Nominal struct isolation: a struct value with `sid1` NEVER fits `structTy sid2`
    when `sid1 ≠ sid2`, even if their field lists are identical. -/
theorem struct_nominal_isolation {sid1 sid2 : StructId}
    {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    (hne : sid1 ≠ sid2) :
    ¬ ValFits (.vStruct sid1 fvs) (.structTy sid2 fts) := by
  intro h
  cases h
  exact hne rfl

/-- Tagged atom payload extraction preserves `ValFits`. -/
theorem tagged_payload_fits {tg1 tg2 : TagId} {pv : CVal} {pt : CType}
    (h : ValFits (.vTagged tg1 pv) (.tagged tg2 pt)) :
    tg1 = tg2 ∧ ValFits pv pt := by
  cases h with
  | tagged hp => exact ⟨rfl, hp⟩

/-- `Bytes` element invariant: every byte in a `bytesTy`-checked value is in `0..=255`. -/
theorem bytes_elem_u8_bound {bs : List Nat} {b : Nat}
    (hb : ValFits (.vBytes bs) .bytesTy) (hm : b ∈ bs) :
    IntRange.u8Range.contains (Int.ofNat b) = true := by
  cases hb with
  | bytesTy hall =>
    have hle := allBytesValid_mem hall hm
    rw [IntRange.contains_iff]
    simp only [IntRange.u8Range, Int.ofNat_eq_natCast]
    omega

/-- Union membership equivalence. -/
theorem unionValFits_to_exists : ∀ {v : CVal} {ms : List CType},
    UnionValFits v ms → ∃ m, m ∈ ms ∧ ValFits v m
  | _, _, .head hv => ⟨_, List.Mem.head _, hv⟩
  | _, _, .tail htl =>
    let ⟨m, hm, hv⟩ := unionValFits_to_exists htl
    ⟨m, List.Mem.tail _ hm, hv⟩

theorem unionValFits_of_exists {v : CVal} {ms : List CType}
    (h : ∃ m, m ∈ ms ∧ ValFits v m) : UnionValFits v ms := by
  rcases h with ⟨m, hm, hv⟩
  induction ms with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact .head hv
    | tail _ htl => exact .tail (ih htl)

theorem unionValFits_iff {v : CVal} {ms : List CType} :
    UnionValFits v ms ↔ ∃ m, m ∈ ms ∧ ValFits v m :=
  ⟨unionValFits_to_exists, unionValFits_of_exists⟩

/-! ### Subtyping Helpers, Transitivity, & Fundamental Subsumption -/

theorem subTypeAllLeft_to_forall : ∀ {ms : List CType} {t : CType},
    SubTypeAllLeft ms t → ∀ m, m ∈ ms → SubType m t
  | _, _, .cons hhd _, _, .head _ => hhd
  | _, _, .cons _ htl, m, .tail _ hm => subTypeAllLeft_to_forall htl m hm

theorem subTypeAllLeft_of_forall {ms : List CType} {t : CType}
    (h : ∀ m, m ∈ ms → SubType m t) : SubTypeAllLeft ms t := by
  induction ms with
  | nil => exact .nil
  | cons hd tl ih =>
    exact .cons (h hd (List.Mem.head _)) (ih (fun m hm => h m (List.Mem.tail _ hm)))

theorem subTypeAllLeft_iff {ms : List CType} {t : CType} :
    SubTypeAllLeft ms t ↔ ∀ m, m ∈ ms → SubType m t :=
  ⟨subTypeAllLeft_to_forall, subTypeAllLeft_of_forall⟩

theorem subTypeAnyRight_to_exists : ∀ {s : CType} {ms : List CType},
    SubTypeAnyRight s ms → ∃ m, m ∈ ms ∧ SubType s m
  | _, _, .head hs => ⟨_, List.Mem.head _, hs⟩
  | _, _, .tail htl =>
    let ⟨m, hm, hs⟩ := subTypeAnyRight_to_exists htl
    ⟨m, List.Mem.tail _ hm, hs⟩

theorem subTypeAnyRight_of_exists {s : CType} {ms : List CType}
    (h : ∃ m, m ∈ ms ∧ SubType s m) : SubTypeAnyRight s ms := by
  rcases h with ⟨m, hm, hs⟩
  induction ms with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => exact .head hs
    | tail _ htl => exact .tail (ih htl)

theorem subTypeAnyRight_iff {s : CType} {ms : List CType} :
    SubTypeAnyRight s ms ↔ ∃ m, m ∈ ms ∧ SubType s m :=
  ⟨subTypeAnyRight_to_exists, subTypeAnyRight_of_exists⟩

theorem subTypeFields_lookup : ∀ {fs1 fs2 : List (FieldId × CType)} {fid : FieldId} {t2 : CType},
    SubTypeFields fs1 fs2 → lookupFieldType fs2 fid = some t2 →
    ∃ t1, lookupFieldType fs1 fid = some t1 ∧ SubType t1 t2
  | _, _, _, _, .nil, hl => by simp [lookupFieldType] at hl
  | _, _, fid, t2, .cons hl1 hsub hrest, hl => by
    simp only [lookupFieldType] at hl
    split at hl
    · rename_i heq
      rw [beq_iff_eq] at heq
      subst heq
      cases hl
      exact ⟨_, hl1, hsub⟩
    · exact subTypeFields_lookup hrest hl

private theorem subTypeList_trans_step {n : Nat}
    (ih : ∀ a b c : CType, a.size + b.size + c.size ≤ n → SubType a b → SubType b c → SubType a c) :
    ∀ {l1 l2 l3 : List CType},
      CType.listSize l1 + CType.listSize l2 + CType.listSize l3 ≤ n →
      SubTypeList l1 l2 → SubTypeList l2 l3 → SubTypeList l1 l3
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, hll, .cons h12 r12, .cons h23 r23 => by
    simp only [CType.listSize] at hll
    exact .cons (ih _ _ _ (by omega) h12 h23) (subTypeList_trans_step ih (by omega) r12 r23)

private theorem subTypeFields_trans_step {n : Nat}
    (ih : ∀ a b c : CType, a.size + b.size + c.size ≤ n → SubType a b → SubType b c → SubType a c) :
    ∀ {f1 f2 f3 : List (FieldId × CType)},
      CType.fieldsSize f1 + CType.fieldsSize f2 + CType.fieldsSize f3 ≤ n →
      SubTypeFields f1 f2 → SubTypeFields f2 f3 → SubTypeFields f1 f3
  | _, _, _, _, _, .nil => .nil
  | _, _, _, hff, hf12, .cons hl2 h23 r23 => by
    rcases subTypeFields_lookup hf12 hl2 with ⟨t1, hl1, h12⟩
    have hs1 := CType.lookupFieldType_size hl1
    have hs2 := CType.lookupFieldType_size hl2
    simp only [CType.fieldsSize] at hff
    exact .cons hl1 (ih t1 _ _ (by omega) h12 h23) (subTypeFields_trans_step ih (by omega) hf12 r23)

/-- Strong-induction subtyping transitivity (`subType_trans_aux`).
    Handles union-left / union-right elimination cleanly via `CType.size` measure. -/
theorem subType_trans_aux : ∀ (n : Nat) (a b c : CType),
    a.size + b.size + c.size ≤ n →
    SubType a b → SubType b c → SubType a c := by
  intro n
  induction n with
  | zero =>
    intro a _ _ hle _ _
    have hpos := CType.size_pos a
    omega
  | succ n ih =>
    intro a b c hle hab hbc
    cases hab with
    | unionLeft hall =>
      apply SubType.unionLeft
      rw [subTypeAllLeft_iff] at hall ⊢
      intro m hm
      have hms : m.size < CType.listSize _ := CType.mem_listSize hm
      simp only [CType.size] at hle
      exact ih m b c (by omega) (hall m hm) hbc
    | @unionRight _ ms1 hany =>
      rw [subTypeAnyRight_iff] at hany
      rcases hany with ⟨m, hm, ham⟩
      have hms : m.size < CType.listSize ms1 := CType.mem_listSize hm
      cases hbc with
      | unionLeft hall =>
        rw [subTypeAllLeft_iff] at hall
        simp only [CType.size] at hle
        exact ih a m c (by omega) ham (hall m hm)
      | unionRight hany2 =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany2 ⊢
        rcases hany2 with ⟨c0, hc0, hbc0⟩
        have hc0s : c0.size < CType.listSize _ := CType.mem_listSize hc0
        have hle' : a.size + (CType.union ms1).size + c0.size ≤ n := by
          simp only [CType.size] at hle ⊢; omega
        exact ⟨c0, hc0, ih a (CType.union ms1) c0 hle' (.unionRight (subTypeAnyRight_iff.mpr ⟨m, hm, ham⟩)) hbc0⟩
    | intRange hr1 =>
      cases hbc with
      | intRange hr2 => exact .intRange (IntRange.subrange_trans _ _ _ hr1 hr2)
      | intRangeAny => exact .intRangeAny
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.intRange hr1) hbc0⟩
    | intRangeAny =>
      cases hbc with
      | intAny => exact .intRangeAny
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .intRangeAny hbc0⟩
    | intAny =>
      cases hbc with
      | intAny => exact .intAny
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .intAny hbc0⟩
    | boolTy =>
      cases hbc with
      | boolTy => exact .boolTy
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .boolTy hbc0⟩
    | strTy =>
      cases hbc with
      | strTy => exact .strTy
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .strTy hbc0⟩
    | bytesTy =>
      cases hbc with
      | bytesTy => exact .bytesTy
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .bytesTy hbc0⟩
    | atom =>
      cases hbc with
      | atom => exact .atom
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) .atom hbc0⟩
    | tagged hp1 =>
      cases hbc with
      | tagged hp2 =>
        exact .tagged (ih _ _ _ (by simp only [CType.size] at hle; omega) hp1 hp2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.tagged hp1) hbc0⟩
    | array he1 =>
      cases hbc with
      | array he2 =>
        exact .array (ih _ _ _ (by simp only [CType.size] at hle; omega) he1 he2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.array he1) hbc0⟩
    | tuple hts1 =>
      cases hbc with
      | tuple hts2 =>
        exact .tuple (subTypeList_trans_step ih (by simp only [CType.size] at hle; omega) hts1 hts2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.tuple hts1) hbc0⟩
    | map hk1 hv1 =>
      cases hbc with
      | map hk2 hv2 =>
        exact .map (ih _ _ _ (by simp only [CType.size] at hle; omega) hk1 hk2)
          (ih _ _ _ (by simp only [CType.size] at hle; omega) hv1 hv2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.map hk1 hv1) hbc0⟩
    | record hfs1 =>
      cases hbc with
      | record hfs2 =>
        exact .record (subTypeFields_trans_step ih (by simp only [CType.size] at hle; omega) hfs1 hfs2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.record hfs1) hbc0⟩
    | structTy hfs1 =>
      cases hbc with
      | structTy hfs2 =>
        exact .structTy (subTypeFields_trans_step ih (by simp only [CType.size] at hle; omega) hfs1 hfs2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.structTy hfs1) hbc0⟩
    | fnTy hps1 hr1 =>
      cases hbc with
      | fnTy hps2 hr2 =>
        exact .fnTy (subTypeList_trans_step ih (by simp only [CType.size] at hle; omega) hps2 hps1)
          (ih _ _ _ (by simp only [CType.size] at hle; omega) hr1 hr2)
      | unionRight hany =>
        apply SubType.unionRight
        rw [subTypeAnyRight_iff] at hany ⊢
        rcases hany with ⟨c0, hc0, hbc0⟩
        have hc0s := CType.mem_listSize hc0
        exact ⟨c0, hc0, ih _ _ c0 (by simp only [CType.size] at hle ⊢; omega) (.fnTy hps1 hr1) hbc0⟩

/-- Subtyping transitivity: `a <: b` and `b <: c` implies `a <: c`. -/
theorem subType_trans (a b c : CType) (hab : SubType a b) (hbc : SubType b c) :
    SubType a c :=
  subType_trans_aux (a.size + b.size + c.size) a b c (Nat.le_refl _) hab hbc

theorem subTypeList_trans : ∀ {l1 l2 l3 : List CType},
    SubTypeList l1 l2 → SubTypeList l2 l3 → SubTypeList l1 l3
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons a b, .cons c d => .cons (subType_trans _ _ _ a c) (subTypeList_trans b d)

private theorem allValFits_map_sub {e1 e2 : CType}
    (ih : ∀ v, ValFits v e1 → ValFits v e2) :
    ∀ {vs : List CVal}, AllValFits vs e1 → AllValFits vs e2
  | _, .nil => .nil
  | _, .cons hv htl => .cons (ih _ hv) (allValFits_map_sub ih htl)

private theorem mapValFits_map_sub {k1 k2 v1 v2 : CType}
    (ihk : ∀ k, ValFits k k1 → ValFits k k2)
    (ihv : ∀ v, ValFits v v1 → ValFits v v2) :
    ∀ {kvs : List (CVal × CVal)}, MapValFits kvs k1 v1 → MapValFits kvs k2 v2
  | _, .nil => .nil
  | _, .cons hk hv htl => .cons (ihk _ hk) (ihv _ hv) (mapValFits_map_sub ihk ihv htl)

/- Fundamental Subsumption Theorem (`subType_sound`):
   If `s <: t` and `ValFits v s`, then `ValFits v t`. -/
mutual
  theorem subType_sound : ∀ {s t : CType} {v : CVal},
      SubType s t → ValFits v s → ValFits v t
    | _, _, _, .intRange hsub, .intRange hx => .intRange (IntRange.subrange_sound _ _ _ hsub hx)
    | _, _, _, .intRangeAny, .intRange _ => .intAny
    | _, _, _, .intAny, hvs => hvs
    | _, _, _, .boolTy, hvs => hvs
    | _, _, _, .strTy, hvs => hvs
    | _, _, _, .bytesTy, hvs => hvs
    | _, _, _, .atom, hvs => hvs
    | _, _, _, .tagged hp, .tagged hv => .tagged (subType_sound hp hv)
    | _, _, _, .array he, .array hall =>
      .array (allValFits_map_sub (fun _ hv => subType_sound he hv) hall)
    | _, _, _, .tuple hts, .tuple ht => .tuple (subTypeList_sound hts ht)
    | _, _, _, .map hk hv, .map hm =>
      .map (mapValFits_map_sub (fun _ h => subType_sound hk h) (fun _ h => subType_sound hv h) hm)
    | _, _, _, .record hfs, .record hr => .record (subTypeFields_sound hfs hr)
    | _, _, _, .structTy hfs, .structTy hr => .structTy (subTypeFields_sound hfs hr)
    | _, _, _, .fnTy hps hr, .fnTy hps0 hr0 =>
      .fnTy (subTypeList_trans hps hps0) (subType_trans _ _ _ hr0 hr)
    | _, _, _, .unionLeft hall, .union hu => subTypeAllLeft_sound hall hu
    | _, _, _, .unionRight hany, hvs => .union (subTypeAnyRight_sound hany hvs)

  theorem subTypeList_sound : ∀ {vs : List CVal} {ts1 ts2 : List CType},
      SubTypeList ts1 ts2 → TupleValFits vs ts1 → TupleValFits vs ts2
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons h1 hrest, .cons hv hvs =>
      .cons (subType_sound h1 hv) (subTypeList_sound hrest hvs)

  theorem subTypeFields_sound : ∀ {fvs : List (FieldId × CVal)}
      {fs1 fs2 : List (FieldId × CType)},
      SubTypeFields fs1 fs2 → RecordValFits fvs fs1 → RecordValFits fvs fs2
    | _, _, _, .nil, _ => .nil
    | _, _, _, .cons hl1 h12 hrest, hrv =>
      let ⟨_, hlv, hfv⟩ := recordValFits_lookup hrv hl1
      .cons hlv (subType_sound h12 hfv) (subTypeFields_sound hrest hrv)

  theorem subTypeAllLeft_sound : ∀ {ms : List CType} {t : CType} {v : CVal},
      SubTypeAllLeft ms t → UnionValFits v ms → ValFits v t
    | _, _, _, .cons hhd _, .head hv => subType_sound hhd hv
    | _, _, _, .cons _ htl, .tail hu => subTypeAllLeft_sound htl hu

  theorem subTypeAnyRight_sound : ∀ {s : CType} {ms : List CType} {v : CVal},
      SubTypeAnyRight s ms → ValFits v s → UnionValFits v ms
    | _, _, _, .head hsm, hvs => .head (subType_sound hsm hvs)
    | _, _, _, .tail htl, hvs => .tail (subTypeAnyRight_sound htl hvs)
end

/-- Fuel-checked subsumption corollary. -/
theorem valueFitsTypeFuel_subsumption {f1 f2 : Nat} {v : CVal} {s t : CType}
    (hv : valueFitsTypeFuel f1 v s = true) (hsub : subTypeFuel f2 s t = true) :
    ValFits v t :=
  subType_sound (subTypeFuel_sound f2 s t hsub) (valueFitsTypeFuel_sound f1 v s hv)

/-! ============================================================================
    SECTION 4: MULTI-PARAMETER FUNCTION VALUES & HIGHER-ORDER SOUNDNESS
    ============================================================================ -/

/-- Runtime function environment mapping closure `FnId` to multi-argument evaluation. -/
abbrev FnEnv := FnId → List CVal → CVal

/-- A runtime function implementation `fid` is sound for its declared signature `(ps -> r)`
    iff for every well-typed argument tuple `args : ps`, `fenv fid args : r`. -/
def FnImplSound (fenv : FnEnv) (fid : FnId) (ps : List CType) (r : CType) : Prop :=
  ∀ args, TupleValFits args ps → ValFits (fenv fid args) r

/-- Multi-parameter function value invocation soundness:
    If closure `vClosure fid ps r` fits `fn(ps_tgt) -> r_tgt`, `fid` satisfies `(ps -> r)`,
    and `args` fit `ps_tgt`, then:
      (1) `args` fit `ps` (by contravariant parameter subtyping), and
      (2) `fenv fid args` fits `r_tgt` (by covariant return subtyping). -/
theorem fn_value_multi_arg_call_sound {fenv : FnEnv} {fid : FnId}
    {ps ps_tgt : List CType} {r r_tgt : CType} {args : List CVal}
    (hfn : ValFits (.vClosure fid ps r) (.fnTy ps_tgt r_tgt))
    (himpl : FnImplSound fenv fid ps r)
    (hargs : TupleValFits args ps_tgt) :
    ValFits (fenv fid args) r_tgt := by
  cases hfn with
  | fnTy hps hr =>
    have hargs_ps : TupleValFits args ps := subTypeList_sound hps hargs
    exact subType_sound hr (himpl args hargs_ps)

/-- Function value stored inside an array `[fn(ps_tgt) -> r_tgt]`: extracting and
    calling it on well-typed arguments yields a value fitting `r_tgt`. -/
theorem fn_value_in_array_call_sound {fenv : FnEnv} {vs : List CVal} {i : Nat}
    {fid : FnId} {ps ps_tgt : List CType} {r r_tgt : CType} {args : List CVal}
    (harr : ValFits (.vArray vs) (.array (.fnTy ps_tgt r_tgt)))
    (hget : vs[i]? = some (.vClosure fid ps r))
    (himpl : FnImplSound fenv fid ps r)
    (hargs : TupleValFits args ps_tgt) :
    ValFits (fenv fid args) r_tgt :=
  fn_value_multi_arg_call_sound (array_get_fits harr hget) himpl hargs

/-- Function value stored inside a struct field: extracting and calling it yields `r_tgt`. -/
theorem fn_value_in_struct_call_sound {fenv : FnEnv} {sid : StructId}
    {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)} {field : FieldId}
    {fid : FnId} {ps ps_tgt : List CType} {r r_tgt : CType} {args : List CVal}
    (hst : ValFits (.vStruct sid fvs) (.structTy sid fts))
    (hft : lookupFieldType fts field = some (.fnTy ps_tgt r_tgt))
    (hfv : lookupFieldVal fvs field = some (.vClosure fid ps r))
    (himpl : FnImplSound fenv fid ps r)
    (hargs : TupleValFits args ps_tgt) :
    ValFits (fenv fid args) r_tgt := by
  rcases struct_field_get_fits hst hft with ⟨fv, hlv, hfit⟩
  rw [hfv] at hlv
  cases hlv
  exact fn_value_multi_arg_call_sound hfit himpl hargs

/-- Higher-order callback soundness (double contravariance = covariance on callback params):
    A higher-order function expecting `cb : fn(P) -> R` can safely receive a closure
    implementing `fn(P') -> R'` whenever `P <: P'` and `R' <: R`. -/
theorem higher_order_callback_sound {fenv : FnEnv} {hoFid cbFid : FnId}
    {cbPs cbPsActual : List CType} {cbR cbRActual hoRet : CType}
    (hho : FnImplSound fenv hoFid [.fnTy cbPs cbR] hoRet)
    (hcb_ps : SubTypeList cbPs cbPsActual)
    (hcb_r : SubType cbRActual cbR) :
    ValFits (fenv hoFid [.vClosure cbFid cbPsActual cbRActual]) hoRet :=
  hho [.vClosure cbFid cbPsActual cbRActual] (.cons (.fnTy hcb_ps hcb_r) .nil)

/-! ============================================================================
    SECTION 5: `with` RECORD/STRUCT UPDATES & STALE-FIELD-RANGE CLEARING
               (`static_range_check_env.zed:325-347`)
    ============================================================================ -/

/-- Update/prepend a single field in a record/struct field list. -/
def updateFieldVal (fvs : List (FieldId × CVal)) (fid : FieldId) (nv : CVal) :
    List (FieldId × CVal) :=
  (fid, nv) :: fvs

theorem lookupFieldVal_update_eq (fvs : List (FieldId × CVal)) (fid : FieldId) (nv : CVal) :
    lookupFieldVal (updateFieldVal fvs fid nv) fid = some nv := by
  simp [updateFieldVal, lookupFieldVal]

theorem lookupFieldVal_update_ne (fvs : List (FieldId × CVal)) (fid f2 : FieldId) (nv : CVal)
    (hne : fid ≠ f2) :
    lookupFieldVal (updateFieldVal fvs fid nv) f2 = lookupFieldVal fvs f2 := by
  simp only [updateFieldVal, lookupFieldVal]
  have hbeq : (fid == f2) = false := by
    cases h : (fid == f2)
    · rfl
    · exfalso; exact hne (beq_iff_eq.mp h)
  rw [hbeq]
  rfl

/-- Updating a single field with a value fitting that field's declared type preserves
    `RecordValFits` for all fields. -/
theorem updateFieldVal_preserves_RecordValFits :
    ∀ {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
      {fid : FieldId} {nv : CVal},
      RecordValFits fvs fts →
      (∀ ft, (fid, ft) ∈ fts → ValFits nv ft) →
      RecordValFits (updateFieldVal fvs fid nv) fts
  | _, _, _, _, .nil, _ => .nil
  | fvs, _, fid, nv, .cons (fid := f0) (ft := ft0) hlv hfv hrest, hupd => by
    by_cases heq : fid = f0
    · subst heq
      have hfit : ValFits nv ft0 := hupd ft0 (List.Mem.head _)
      refine .cons (lookupFieldVal_update_eq fvs fid nv) hfit ?_
      exact updateFieldVal_preserves_RecordValFits hrest (fun ft hm => hupd ft (List.Mem.tail _ hm))
    · refine .cons (by rw [lookupFieldVal_update_ne fvs fid f0 nv heq]; exact hlv) hfv ?_
      exact updateFieldVal_preserves_RecordValFits hrest (fun ft hm => hupd ft (List.Mem.tail _ hm))

/-- Apply a list of single-field `with` updates to a record or nominal struct. -/
def applyWithUpdates (base : CVal) (updates : List (FieldId × CVal)) : CVal :=
  match base with
  | .vRecord fvs =>
      .vRecord (updates.foldl (fun acc kv => updateFieldVal acc kv.1 kv.2) fvs)
  | .vStruct sid fvs =>
      .vStruct sid (updates.foldl (fun acc kv => updateFieldVal acc kv.1 kv.2) fvs)
  | other => other

/-- Chained `with` updates preserve `RecordValFits` whenever each updated value fits
    its target field type. -/
theorem foldl_updateFieldVal_preserves_RecordValFits
    {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    {updates : List (FieldId × CVal)}
    (hr : RecordValFits fvs fts)
    (hupds : ∀ fid nv ft, (fid, nv) ∈ updates → (fid, ft) ∈ fts → ValFits nv ft) :
    RecordValFits (updates.foldl (fun acc kv => updateFieldVal acc kv.1 kv.2) fvs) fts := by
  induction updates generalizing fvs with
  | nil => exact hr
  | cons hd tl ih =>
    rcases hd with ⟨fid, nv⟩
    simp only [List.foldl_cons]
    apply ih
    · exact updateFieldVal_preserves_RecordValFits hr (fun ft hm => hupds fid nv ft (List.Mem.head _) hm)
    · intro f2 v2 ft hm hft
      exact hupds f2 v2 ft (List.Mem.tail _ hm) hft

theorem applyWithUpdates_record_preserves_ValFits
    {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    {updates : List (FieldId × CVal)}
    (hrec : ValFits (.vRecord fvs) (.record fts))
    (hupds : ∀ fid nv ft, (fid, nv) ∈ updates → (fid, ft) ∈ fts → ValFits nv ft) :
    ValFits (applyWithUpdates (.vRecord fvs) updates) (.record fts) := by
  cases hrec with
  | record hr => exact .record (foldl_updateFieldVal_preserves_RecordValFits hr hupds)

theorem applyWithUpdates_struct_preserves_ValFits
    {sid : StructId} {fvs : List (FieldId × CVal)} {fts : List (FieldId × CType)}
    {updates : List (FieldId × CVal)}
    (hst : ValFits (.vStruct sid fvs) (.structTy sid fts))
    (hupds : ∀ fid nv ft, (fid, nv) ∈ updates → (fid, ft) ∈ fts → ValFits nv ft) :
    ValFits (applyWithUpdates (.vStruct sid fvs) updates) (.structTy sid fts) := by
  cases hst with
  | structTy hr => exact .structTy (foldl_updateFieldVal_preserves_RecordValFits hr hupds)

/-! ### Static Path-Range Environment & S68 Sound `bindValWithSound` -/

/-- Resolve a dotted field path `[f1, f2, ...]` through nested records/structs. -/
def lookupPathVal : CVal → List FieldId → Option CVal
  | v, [] => some v
  | .vRecord fvs, fid :: rest =>
      match lookupFieldVal fvs fid with
      | none => none
      | some fv => lookupPathVal fv rest
  | .vStruct _ fvs, fid :: rest =>
      match lookupFieldVal fvs fid with
      | none => none
      | some fv => lookupPathVal fv rest
  | _, _ :: _ => none

/-- Decidable list prefix test (`p1` is a prefix of `p2`). -/
def isPathPrefix : List FieldId → List FieldId → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPathPrefix xs ys

/-- Static path-range environment mapping dotted field paths to `Option IntRange`. -/
abbrev PathRangeEnv := List (List FieldId × Option IntRange)

/-- Lookup a path in `PathRangeEnv` (first matching path wins). -/
def lookupPathRange : PathRangeEnv → List FieldId → Option IntRange
  | [], _ => none
  | (p, r) :: rest, q => if p == q then r else lookupPathRange rest q

/-- Soundness invariant of `PathRangeEnv` relative to a runtime container value `v`:
    every path `q` with a recorded `some r` resolves in `v` to `vInt n` with `r.contains n = true`. -/
def PathRangeEnvSound (env : PathRangeEnv) (v : CVal) : Prop :=
  ∀ q r, lookupPathRange env q = some r →
    ∃ n, lookupPathVal v q = some (.vInt n) ∧ r.contains n = true

/-- Clear all entries in `env` whose path shares a prefix with `target` (either `target`
    is a prefix of `p` or `p` is a prefix of `target`), preventing stale nested ranges! -/
def clearOverlappingPaths (env : PathRangeEnv) (target : List FieldId) : PathRangeEnv :=
  env.filter (fun kv => !(isPathPrefix target kv.1 || isPathPrefix kv.1 target))

/-- Pre-S68 buggy `bind_val_with` (exact mirror of `static_range_check_env.zed:344`):
    only writes `(fid, some r)` when `newRange` is `some r`, and leaves stale ranges
    untouched when `newRange = none`! -/
def bindValWithBuggy (env : PathRangeEnv) (fid : FieldId) (newRange : Option IntRange) :
    PathRangeEnv :=
  match newRange with
  | some r => ([fid], some r) :: env
  | none => env

/-- S68 sound `bind_val_with`: clears ALL overlapping/descendant paths under `[fid]`
    and unconditionally writes `([fid], newRange)` (clearing stale range when `none`). -/
def bindValWithSound (env : PathRangeEnv) (fid : FieldId) (newRange : Option IntRange) :
    PathRangeEnv :=
  ([fid], newRange) :: clearOverlappingPaths env [fid]

theorem lookupPathRange_clearOverlapping_ne_head
    {env : PathRangeEnv} {fid f2 : FieldId} {rest : List FieldId}
    (hne : fid ≠ f2) :
    lookupPathRange (clearOverlappingPaths env [fid]) (f2 :: rest) =
    lookupPathRange env (f2 :: rest) := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    simp only [clearOverlappingPaths, List.filter_cons]
    by_cases hp : p = f2 :: rest
    · subst hp
      have hbeq : (fid == f2) = false := by
        cases h : (fid == f2)
        · rfl
        · exfalso; exact hne (beq_iff_eq.mp h)
      have hbeq2 : (f2 == fid) = false := by
        cases h : (f2 == fid)
        · rfl
        · exfalso; exact hne (beq_iff_eq.mp h).symm
      simp [isPathPrefix, hbeq, hbeq2, lookupPathRange]
    · have hbeqP : (p == f2 :: rest) = false := by
        cases h : (p == f2 :: rest)
        · rfl
        · exfalso; exact hp (beq_iff_eq.mp h)
      split
      · simp only [lookupPathRange, hbeqP, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [lookupPathRange, hbeqP, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem lookupPathRange_clearOverlapping_same_head
    {env : PathRangeEnv} {fid : FieldId} {rest : List FieldId} :
    lookupPathRange (clearOverlappingPaths env [fid]) (fid :: rest) = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    unfold clearOverlappingPaths at ih ⊢
    simp only [List.filter_cons]
    by_cases hp : p = fid :: rest
    · subst hp
      have hpref : isPathPrefix [fid] (fid :: rest) = true := by
        simp [isPathPrefix]
      simp only [hpref, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hbeqP : (p == fid :: rest) = false := by
        cases h : (p == fid :: rest)
        · rfl
        · exfalso; exact hp (beq_iff_eq.mp h)
      split
      · simp only [lookupPathRange, hbeqP, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · exact ih

theorem lookupPathRange_clearOverlapping_nil
    {env : PathRangeEnv} {fid : FieldId} :
    lookupPathRange (clearOverlappingPaths env [fid]) [] = none := by
  induction env with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, r⟩
    unfold clearOverlappingPaths at ih ⊢
    simp only [List.filter_cons]
    cases p with
    | nil =>
      have hpref : isPathPrefix [] [fid] = true := rfl
      simp only [hpref, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | cons h t =>
      split
      · simp only [lookupPathRange, beq_iff_eq, List.cons_ne_nil, ↓reduceIte]
        exact ih
      · exact ih

/-- Soundness of S68 `bindValWithSound` on structural records:
    updating field `fid` to `nv` (whose static range `newRange` is sound for `nv`)
    preserves `PathRangeEnvSound`, clearing stale ranges on `[fid]` and all `fid :: rest`! -/
theorem bindValWithSound_record_preserves_sound
    {env : PathRangeEnv} {fvs : List (FieldId × CVal)} {fid : FieldId}
    {nv : CVal} {newRange : Option IntRange}
    (hsound : PathRangeEnvSound env (.vRecord fvs))
    (hnv : ∀ r, newRange = some r → ∃ n, nv = .vInt n ∧ r.contains n = true) :
    PathRangeEnvSound (bindValWithSound env fid newRange)
      (.vRecord (updateFieldVal fvs fid nv)) := by
  intro q r hq
  simp only [bindValWithSound, lookupPathRange] at hq
  cases q with
  | nil =>
    simp only [beq_iff_eq, List.cons_ne_nil, ↓reduceIte] at hq
    rw [lookupPathRange_clearOverlapping_nil] at hq
    cases hq
  | cons f2 rest =>
    by_cases hf : fid = f2
    · subst hf
      cases rest with
      | nil =>
        simp only [beq_self_eq_true, ↓reduceIte] at hq
        rcases hnv r hq with ⟨n, rfl, hmem⟩
        exact ⟨n, by simp [lookupPathVal, lookupFieldVal_update_eq], hmem⟩
      | cons f3 rest3 =>
        have hne : ([fid] == fid :: f3 :: rest3) = false := by
          cases h : ([fid] == fid :: f3 :: rest3)
          · rfl
          · exfalso; have := beq_iff_eq.mp h; cases this
        rw [hne] at hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [lookupPathRange_clearOverlapping_same_head] at hq
        cases hq
    · have hbeq : ([fid] == f2 :: rest) = false := by
        cases h : ([fid] == f2 :: rest)
        · rfl
        · exfalso
          have heq := beq_iff_eq.mp h
          injection heq with h1 _
          exact hf h1
      rw [hbeq] at hq
      simp only [Bool.false_eq_true, ↓reduceIte] at hq
      rw [lookupPathRange_clearOverlapping_ne_head hf] at hq
      rcases hsound (f2 :: rest) r hq with ⟨n, hlv, hmem⟩
      refine ⟨n, ?_, hmem⟩
      simp only [lookupPathVal] at hlv ⊢
      rw [lookupFieldVal_update_ne fvs fid f2 nv hf]
      exact hlv

/-- Soundness of S68 `bindValWithSound` on nominal structs. -/
theorem bindValWithSound_struct_preserves_sound
    {env : PathRangeEnv} {sid : StructId} {fvs : List (FieldId × CVal)} {fid : FieldId}
    {nv : CVal} {newRange : Option IntRange}
    (hsound : PathRangeEnvSound env (.vStruct sid fvs))
    (hnv : ∀ r, newRange = some r → ∃ n, nv = .vInt n ∧ r.contains n = true) :
    PathRangeEnvSound (bindValWithSound env fid newRange)
      (.vStruct sid (updateFieldVal fvs fid nv)) := by
  intro q r hq
  simp only [bindValWithSound, lookupPathRange] at hq
  cases q with
  | nil =>
    simp only [beq_iff_eq, List.cons_ne_nil, ↓reduceIte] at hq
    rw [lookupPathRange_clearOverlapping_nil] at hq
    cases hq
  | cons f2 rest =>
    by_cases hf : fid = f2
    · subst hf
      cases rest with
      | nil =>
        simp only [beq_self_eq_true, ↓reduceIte] at hq
        rcases hnv r hq with ⟨n, rfl, hmem⟩
        exact ⟨n, by simp [lookupPathVal, lookupFieldVal_update_eq], hmem⟩
      | cons f3 rest3 =>
        have hne : ([fid] == fid :: f3 :: rest3) = false := by
          cases h : ([fid] == fid :: f3 :: rest3)
          · rfl
          · exfalso; have := beq_iff_eq.mp h; cases this
        rw [hne] at hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hq
        rw [lookupPathRange_clearOverlapping_same_head] at hq
        cases hq
    · have hbeq : ([fid] == f2 :: rest) = false := by
        cases h : ([fid] == f2 :: rest)
        · rfl
        · exfalso
          have heq := beq_iff_eq.mp h
          injection heq with h1 _
          exact hf h1
      rw [hbeq] at hq
      simp only [Bool.false_eq_true, ↓reduceIte] at hq
      rw [lookupPathRange_clearOverlapping_ne_head hf] at hq
      rcases hsound (f2 :: rest) r hq with ⟨n, hlv, hmem⟩
      refine ⟨n, ?_, hmem⟩
      simp only [lookupPathVal] at hlv ⊢
      rw [lookupFieldVal_update_ne fvs fid f2 nv hf]
      exact hlv

/-!
================================================================================
SECTION 6: RECEIVER-CHECKED `.len` / `.byte_len` / `.count` SOUNDNESS
================================================================================
Models `zed/selfhost/stage1_driver/static_range_types.zed:255-279`
(`eval_field_or_idx_meta`).

Before S68, `eval_field_or_idx_meta` checked only the property name:
  if prop == "len" || prop == "byte_len" || prop == "count" => iv_m(0, MAX_LEN_BND)
ignoring the receiver's static type! On a user-defined struct/record with a
field named `len`, `byte_len`, or `count` of unconstrained `Int` (possibly
negative, e.g., `s.count = -1`), this fabricated `[0, MAX_LEN_BND]` and
unsoundly proved `1 / (s.count + 1)` safe!

S68 fixes this by checking the receiver type (and access form):
- `.len` is a builtin length ONLY on `array`, `map`, `bytesTy`, `strTy`, or
  a `union` whose members are all builtin length-bearing containers.
- `.byte_len` is a builtin byte-length ONLY on `strTy` or `bytesTy` (or a
  `union` of those).
- `.count` is a builtin element-count ONLY on `array`, `map`, `bytesTy` (or
  a `union` of those), NOT on `record` or `structTy`.
- On `record` or `structTy`, `.len`/`.byte_len`/`.count` is a normal user
  field access whose range comes solely from `lookupFieldType` — never the
  builtin `[0, MAX_LEN_BND]`!
-/

/-- Builtin container length property names. -/
inductive LenProp where
  | len
  | byteLen
  | count
  deriving DecidableEq, Repr

/-- Syntax form of the access (field projection vs method call). -/
inductive AccessForm where
  | fieldAccess
  | methodCall
  deriving DecidableEq, Repr

/-- Runtime length bound invariant for valid containers/strings. -/
def runtimeLenValid (v : CVal) : Prop :=
  match v with
  | .vStr n => n ≤ MAX_LEN_BND.toNat
  | .vBytes bs => bs.length ≤ MAX_LEN_BND.toNat
  | .vArray vs => vs.length ≤ MAX_LEN_BND.toNat
  | .vMap kvs => kvs.length ≤ MAX_LEN_BND.toNat
  | _ => True

/-- Runtime evaluation of a builtin length property on a container/string. -/
def evalBuiltinLenVal (p : LenProp) (v : CVal) : Option Int :=
  match p, v with
  | .len, .vStr n => some (Int.ofNat n)
  | .len, .vBytes bs => some (Int.ofNat bs.length)
  | .len, .vArray vs => some (Int.ofNat vs.length)
  | .len, .vMap kvs => some (Int.ofNat kvs.length)
  | .byteLen, .vStr n => some (Int.ofNat n)
  | .byteLen, .vBytes bs => some (Int.ofNat bs.length)
  | .count, .vArray vs => some (Int.ofNat vs.length)
  | .count, .vMap kvs => some (Int.ofNat kvs.length)
  | .count, .vBytes bs => some (Int.ofNat bs.length)
  | _, _ => none

/-- Pre-S68 buggy length range inference: ignores receiver type completely. -/
def evalLenRangeBuggy (_p : LenProp) (_recvTy : CType) : Option IntRange :=
  some IntRange.lenRange

/- S68 receiver-type predicate (structurally recursive so kernel `decide` reduces):
   does `recvTy` support builtin property `p`? -/
mutual
  def isBuiltinLenReceiver : LenProp → CType → Bool
    | .len, .strTy => true
    | .len, .bytesTy => true
    | .len, .array _ => true
    | .len, .map _ _ => true
    | .byteLen, .strTy => true
    | .byteLen, .bytesTy => true
    | .count, .array _ => true
    | .count, .map _ _ => true
    | .count, .bytesTy => true
    | p, .union ms => !ms.isEmpty && isBuiltinLenReceiverAll p ms
    | _, _ => false

  def isBuiltinLenReceiverAll : LenProp → List CType → Bool
    | _, [] => true
    | p, m :: ms => isBuiltinLenReceiver p m && isBuiltinLenReceiverAll p ms
end

/-- S68 sound length-property range inference:
    - If `isBuiltinLenReceiver p recvTy`, returns `some IntRange.lenRange`.
    - Otherwise, on a user `record` or `structTy` with field `fid`, projects
      the declared field's `IntRange` (if any); returns `none` if unconstrained. -/
def evalLenRangeSound (p : LenProp) (fid : FieldId) (recvTy : CType) : Option IntRange :=
  if isBuiltinLenReceiver p recvTy then
    some IntRange.lenRange
  else
    match recvTy with
    | .record fs =>
      match lookupFieldType fs fid with
      | some (.intRange r) => some r
      | _ => none
    | .structTy _ fs =>
      match lookupFieldType fs fid with
      | some (.intRange r) => some r
      | _ => none
    | _ => none

/-- Witness of the pre-S68 receiver-blind bug: a struct with field `count : Int`
    holding `-1` is falsely assigned `[0, MAX_LEN_BND]` by `evalLenRangeBuggy`,
    even though `lenRange.contains (-1) = false` and `(-1) + 1 = 0` traps! -/
theorem evalLenRangeBuggy_unsound_witness :
    let structT : CType := .structTy 7 [(10, .intAny)]
    let structV : CVal := .vStruct 7 [(10, .vInt (-1))]
    ValFits structV structT ∧
    evalLenRangeBuggy .count structT = some IntRange.lenRange ∧
    IntRange.lenRange.contains (-1) = false ∧
    checkedDiv 100 ((-1) + 1) = .divByZeroTrap := by
  refine ⟨?_, rfl, by decide, by decide⟩
  apply ValFits.structTy
  apply RecordValFits.cons
  · exact rfl
  · exact ValFits.intAny
  · exact RecordValFits.nil

/-- Helper: `0 ≤ Int.ofNat n ≤ MAX_LEN_BND` whenever `n ≤ MAX_LEN_BND.toNat`. -/
theorem lenRange_contains_ofNat (n : Nat) (h : n ≤ MAX_LEN_BND.toNat) :
    IntRange.lenRange.contains (Int.ofNat n) = true := by
  rw [IntRange.contains_iff]
  simp only [IntRange.lenRange, MAX_LEN_BND] at h ⊢
  rw [Int.ofNat_eq_natCast]
  omega

/- Soundness of `isBuiltinLenReceiver` (mutual structural recursion over `CType`
   and `List CType`). -/
mutual
  theorem isBuiltinLenReceiver_sound :
      ∀ (recvTy : CType) (p : LenProp) (v : CVal),
        ValFits v recvTy →
        runtimeLenValid v →
        isBuiltinLenReceiver p recvTy = true →
        ∃ n : Int, evalBuiltinLenVal p v = some n ∧ IntRange.lenRange.contains n = true
    | .intRange _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .intAny, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .boolTy, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .strTy, p, v, hv, hlen, hrec => by
      cases hv with
      | strTy =>
        cases p with
        | len => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | byteLen => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | count => simp [isBuiltinLenReceiver] at hrec
    | .bytesTy, p, v, hv, hlen, hrec => by
      cases hv with
      | bytesTy _ =>
        cases p with
        | len => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | byteLen => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | count => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
    | .atom _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .tagged _ _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .array _, p, v, hv, hlen, hrec => by
      cases hv with
      | array _ =>
        cases p with
        | len => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | byteLen => simp [isBuiltinLenReceiver] at hrec
        | count => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
    | .tuple _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .map _ _, p, v, hv, hlen, hrec => by
      cases hv with
      | map _ =>
        cases p with
        | len => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
        | byteLen => simp [isBuiltinLenReceiver] at hrec
        | count => exact ⟨Int.ofNat _, rfl, lenRange_contains_ofNat _ hlen⟩
    | .record _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .structTy _ _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .fnTy _ _, p, _, _, _, h => by cases p <;> simp [isBuiltinLenReceiver] at h
    | .union ms, p, v, hv, hlen, hrec => by
      cases p <;> (
        simp only [isBuiltinLenReceiver, Bool.and_eq_true] at hrec
        cases hv with
        | union hu => exact isBuiltinLenReceiverAll_sound ms _ v hu hlen hrec.2)

  theorem isBuiltinLenReceiverAll_sound :
      ∀ (ms : List CType) (p : LenProp) (v : CVal),
        UnionValFits v ms →
        runtimeLenValid v →
        isBuiltinLenReceiverAll p ms = true →
        ∃ n : Int, evalBuiltinLenVal p v = some n ∧ IntRange.lenRange.contains n = true
    | [], _, _, hu, _, _ => by cases hu
    | m :: ms, p, v, hu, hlen, hall => by
      simp only [isBuiltinLenReceiverAll, Bool.and_eq_true] at hall
      cases hu with
      | head hvm => exact isBuiltinLenReceiver_sound m p v hvm hlen hall.1
      | tail hu' => exact isBuiltinLenReceiverAll_sound ms p v hu' hlen hall.2
end

/-- User structs and records are NEVER builtin length receivers for any `LenProp`. -/
theorem struct_never_builtin_len_receiver (p : LenProp) (sid : StructId)
    (fs : List (FieldId × CType)) :
    isBuiltinLenReceiver p (.structTy sid fs) = false := by
  cases p <;> rfl

theorem record_never_builtin_len_receiver (p : LenProp) (fs : List (FieldId × CType)) :
    isBuiltinLenReceiver p (.record fs) = false := by
  cases p <;> rfl

/-- Soundness of `evalLenRangeSound` on builtin receivers. -/
theorem evalLenRangeSound_builtin {p : LenProp} {fid : FieldId} {recvTy : CType} {v : CVal}
    (hv : ValFits v recvTy) (hlen : runtimeLenValid v)
    (hrec : isBuiltinLenReceiver p recvTy = true) :
    evalLenRangeSound p fid recvTy = some IntRange.lenRange ∧
    ∃ n : Int, evalBuiltinLenVal p v = some n ∧ IntRange.lenRange.contains n = true := by
  refine ⟨by simp [evalLenRangeSound, hrec], isBuiltinLenReceiver_sound recvTy p v hv hlen hrec⟩

/-- Soundness of `evalLenRangeSound` on user records: if it returns `some r`,
    then looking up field `fid` on `v` yields an integer in `r`. -/
theorem evalLenRangeSound_record {p : LenProp} {fid : FieldId}
    {fs : List (FieldId × CType)} {fvs : List (FieldId × CVal)} {r : IntRange}
    (hv : ValFits (.vRecord fvs) (.record fs))
    (hr : evalLenRangeSound p fid (.record fs) = some r) :
    ∃ n : Int, lookupFieldVal fvs fid = some (.vInt n) ∧ r.contains n = true := by
  simp only [evalLenRangeSound, record_never_builtin_len_receiver, Bool.false_eq_true,
    ↓reduceIte] at hr
  cases hl : lookupFieldType fs fid with
  | none => rw [hl] at hr; cases hr
  | some ft =>
    rw [hl] at hr
    cases ft with
    | intRange r0 =>
      injection hr with heq; subst heq
      rcases record_field_get_fits hv hl with ⟨fv, hlv, hfv⟩
      cases hfv with
      | intRange hmem => exact ⟨_, hlv, hmem⟩
    | _ => cases hr

/-- Soundness of `evalLenRangeSound` on user structs: if it returns `some r`,
    then looking up field `fid` on `v` yields an integer in `r`. -/
theorem evalLenRangeSound_struct {p : LenProp} {fid : FieldId} {sid : StructId}
    {fs : List (FieldId × CType)} {fvs : List (FieldId × CVal)} {r : IntRange}
    (hv : ValFits (.vStruct sid fvs) (.structTy sid fs))
    (hr : evalLenRangeSound p fid (.structTy sid fs) = some r) :
    ∃ n : Int, lookupFieldVal fvs fid = some (.vInt n) ∧ r.contains n = true := by
  simp only [evalLenRangeSound, struct_never_builtin_len_receiver, Bool.false_eq_true,
    ↓reduceIte] at hr
  cases hl : lookupFieldType fs fid with
  | none => rw [hl] at hr; cases hr
  | some ft =>
    rw [hl] at hr
    cases ft with
    | intRange r0 =>
      injection hr with heq; subst heq
      rcases struct_field_get_fits hv hl with ⟨fv, hlv, hfv⟩
      cases hfv with
      | intRange hmem => exact ⟨_, hlv, hmem⟩
    | _ => cases hr

/-- On a user struct with unconstrained `Int` field `count`, `evalLenRangeSound`
    returns `none` (refusing to fabricate `[0, MAX_LEN_BND]`). -/
theorem evalLenRangeSound_struct_unconstrained_none (p : LenProp) (sid : StructId)
    (fid : FieldId) :
    evalLenRangeSound p fid (.structTy sid [(fid, .intAny)]) = none := by
  simp [evalLenRangeSound, struct_never_builtin_len_receiver, lookupFieldType]

/-!
================================================================================
SECTION 7: UNION PAYLOAD PATTERN BINDING & `else` NON-ATOM RANGE SOUNDNESS
================================================================================
Models:
- `zed/selfhost/stage1_driver/static_range_eval_ext.zed:360-376` (`bind_pat_meta_raw`)
- `zed/selfhost/stage1_driver/static_range_types.zed:298-343` (`eval_else_ret_meta`)

Covers:
1. Flattening nested unions (`flattenUnion`) while preserving `ValFits`.
2. Projecting tagged payload types (`projectTagPayloads`) across a union so
   `match u | Tag(x) => ...` binds `x` to the exact union of matching payload
   types for `Tag`.
3. Joining integer ranges across a list of types (`joinIntRangesOfTypes`),
   returning `none` (fail-closed!) if ANY member is not an `.intRange`.
4. `evalElseNonAtomRange` for `x = expr else return` on union `Int[1..10] | :none`:
   filters out atom members (`isNonAtomType`), joins the remaining integer
   ranges, and proves the bound value lies in the joined range.
5. Full recursive pattern syntax `Pat` (`pWild`, `pVar`, `pIntLit`, `pAtom`,
   `pTagged`, `pTuple`, `pRecord`, `pStruct`, `pOr`), runtime matching
   `MatchPat`, static pattern binding `bindPatTypes`, and full soundness
   `bindPatTypes_sound` proving EVERY bound variable's runtime value fits its
   statically assigned `CType` (including nested tagged payloads, tuple/record/
   struct destructuring, and `pOr` unions).
-/

/- Flatten nested `.union` constructors into a flat list of non-union members
   (structurally recursive so kernel `decide` reduces cleanly). -/
mutual
  def flattenUnion : CType → List CType
    | .union ms => flattenUnionList ms
    | t => [t]

  def flattenUnionList : List CType → List CType
    | [] => []
    | m :: ms => flattenUnion m ++ flattenUnionList ms
end

/- Soundness of `flattenUnion`: if `ValFits v t`, there is a member `m ∈ flattenUnion t`
   such that `ValFits v m` and `m` is NOT a `.union`! -/
mutual
  theorem flattenUnion_sound :
      ∀ (t : CType) (v : CVal),
        ValFits v t → ∃ m ∈ flattenUnion t, ValFits v m ∧ ∀ ms, m ≠ .union ms
    | .union ms, v, hv => by
      cases hv with
      | union hu => exact flattenUnionList_sound ms v hu
    | .intRange r, v, hv => ⟨.intRange r, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .intAny, v, hv => ⟨.intAny, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .boolTy, v, hv => ⟨.boolTy, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .strTy, v, hv => ⟨.strTy, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .bytesTy, v, hv => ⟨.bytesTy, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .atom tg, v, hv => ⟨.atom tg, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .tagged tg p, v, hv => ⟨.tagged tg p, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .array e, v, hv => ⟨.array e, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .tuple es, v, hv => ⟨.tuple es, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .map k val, v, hv => ⟨.map k val, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .record fs, v, hv => ⟨.record fs, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .structTy sid fs, v, hv => ⟨.structTy sid fs, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩
    | .fnTy ps r, v, hv => ⟨.fnTy ps r, List.mem_singleton.mpr rfl, hv, by intro _ h; cases h⟩

  theorem flattenUnionList_sound :
      ∀ (ms : List CType) (v : CVal),
        UnionValFits v ms → ∃ m ∈ flattenUnionList ms, ValFits v m ∧ ∀ ms', m ≠ .union ms'
    | [], _, hu => by cases hu
    | m0 :: ms, v, hu => by
      cases hu with
      | head hvm =>
        rcases flattenUnion_sound m0 v hvm with ⟨m, hm, hfit, hnu⟩
        exact ⟨m, List.mem_append_left _ hm, hfit, hnu⟩
      | tail hu' =>
        rcases flattenUnionList_sound ms v hu' with ⟨m, hm, hfit, hnu⟩
        exact ⟨m, List.mem_append_right _ hm, hfit, hnu⟩
end

/-- Project all payload types of `.tagged tag p` members from a flattened type. -/
def projectTagPayloads (tag : TagId) (t : CType) : List CType :=
  (flattenUnion t).filterMap fun m =>
    match m with
    | .tagged tg p => if tg == tag then some p else none
    | _ => none

/-- Soundness of `projectTagPayloads`: if `ValFits (.vTagged tag pv) t`, then
    `ValFits pv (.union (projectTagPayloads tag t))`. -/
theorem projectTagPayloads_sound {tag : TagId} {pv : CVal} {t : CType}
    (hv : ValFits (.vTagged tag pv) t) :
    ValFits pv (.union (projectTagPayloads tag t)) := by
  rcases flattenUnion_sound t (.vTagged tag pv) hv with ⟨m, hm, hvm, hnu⟩
  cases hvm with
  | tagged hpv =>
    apply ValFits.union
    apply unionValFits_of_exists
    refine ⟨_, ?_, hpv⟩
    simp only [projectTagPayloads, List.mem_filterMap]
    exact ⟨.tagged tag _, hm, by simp⟩
  | union _ => exact False.elim (hnu _ rfl)

/-- Join all `.intRange` members of a type list; fail-closed (`none`) if the
    list is empty or ANY member is not an `.intRange`. -/
def joinIntRangesOfTypes : List CType → Option IntRange
  | [] => none
  | [.intRange r] => some r
  | .intRange r :: rest =>
    match joinIntRangesOfTypes rest with
    | some r2 => some (r.join r2)
    | none => none
  | _ :: _ => none

/-- Soundness of `joinIntRangesOfTypes`: if `joinIntRangesOfTypes ts = some r`,
    then for every `m ∈ ts` and `v` with `ValFits v m`, `v = .vInt n` with
    `r.contains n = true`. -/
theorem joinIntRangesOfTypes_sound :
    ∀ (ts : List CType) (r : IntRange) (m : CType) (v : CVal),
      joinIntRangesOfTypes ts = some r →
      m ∈ ts →
      ValFits v m →
      ∃ n : Int, v = .vInt n ∧ r.contains n = true := by
  intro ts
  induction ts with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
    intro r m v hj hm hv
    cases hd with
    | intRange r1 =>
      cases tl with
      | nil =>
        simp only [joinIntRangesOfTypes] at hj
        injection hj with heq; subst heq
        simp only [List.mem_singleton] at hm; subst hm
        cases hv with
        | intRange hmem => exact ⟨_, rfl, hmem⟩
      | cons hd2 tl2 =>
        simp only [joinIntRangesOfTypes] at hj
        cases hrest : joinIntRangesOfTypes (hd2 :: tl2) with
        | none => rw [hrest] at hj; cases hj
        | some r2 =>
          rw [hrest] at hj
          injection hj with heq; subst heq
          rcases List.mem_cons.mp hm with rfl | hmtl
          · cases hv with
            | intRange hmem => exact ⟨_, rfl, IntRange.join_left r1 r2 _ hmem⟩
          · rcases ih r2 m v hrest hmtl hv with ⟨n, rfl, hmem⟩
            exact ⟨n, rfl, IntRange.join_right r1 r2 n hmem⟩
    | _ => simp [joinIntRangesOfTypes] at hj

/-- Named predicate: is a `CType` non-atom (used in `evalElseNonAtomRange`
    so `List.filter` lemmas rewrite cleanly without dependent match issues). -/
def isNonAtomType : CType → Bool
  | .atom _ => false
  | _ => true

/-- S68 `else`-return non-atom range extraction:
    Filters out `.atom _` sentinel members (e.g., `:none`, `:err`) from
    `flattenUnion t`, then joins the remaining integer ranges fail-closed. -/
def evalElseNonAtomRange (t : CType) : Option IntRange :=
  joinIntRangesOfTypes ((flattenUnion t).filter isNonAtomType)

/-- Soundness of `evalElseNonAtomRange`: if `ValFits v t`, `v` is NOT a `.vAtom _`,
    and `evalElseNonAtomRange t = some r`, then `v = .vInt n` with `r.contains n = true`. -/
theorem evalElseNonAtomRange_sound {t : CType} {v : CVal} {r : IntRange}
    (hv : ValFits v t)
    (hnotAtom : ∀ tg, v ≠ .vAtom tg)
    (hr : evalElseNonAtomRange t = some r) :
    ∃ n : Int, v = .vInt n ∧ r.contains n = true := by
  rcases flattenUnion_sound t v hv with ⟨m, hm, hvm, _⟩
  have hnonAtom : isNonAtomType m = true := by
    cases m with
    | atom tg =>
      cases hvm with
      | atom => exact False.elim (hnotAtom tg rfl)
    | _ => rfl
  have hmFilt : m ∈ (flattenUnion t).filter isNonAtomType :=
    List.mem_filter.mpr ⟨hm, hnonAtom⟩
  exact joinIntRangesOfTypes_sound _ r m v hr hmFilt hvm

/-- Pattern syntax for `match` / destructuring bindings. -/
inductive Pat where
  | pWild
  | pVar (vid : VarId)
  | pIntLit (k : Int)
  | pAtom (tag : TagId)
  | pTagged (tag : TagId) (sub : Pat)
  | pTuple (subs : List Pat)
  | pRecord (fields : List (FieldId × Pat))
  | pStruct (sid : StructId) (fields : List (FieldId × Pat))
  | pOr (p1 p2 : Pat)
  deriving Repr

/-- Runtime variable-binding environment produced by pattern matching. -/
abbrev ValBindEnv := List (VarId × CVal)

/-- Static variable-type environment produced by `bindPatTypes`. -/
abbrev TyBindEnv := List (VarId × CType)

/-- Lookup a variable's runtime value in `ValBindEnv`. -/
def lookupValBind : ValBindEnv → VarId → Option CVal
  | [], _ => none
  | (v, val) :: rest, vid => if v == vid then some val else lookupValBind rest vid

/-- Lookup a variable's static type in `TyBindEnv`. -/
def lookupTyBind : TyBindEnv → VarId → Option CType
  | [], _ => none
  | (v, ty) :: rest, vid => if v == vid then some ty else lookupTyBind rest vid

/- Runtime pattern matching relation `MatchPat p v binds` (with mutual helpers
   for tuple and field-list pattern matching). -/
mutual
  inductive MatchPat : Pat → CVal → ValBindEnv → Prop where
    | wild (v : CVal) :
        MatchPat .pWild v []
    | var (vid : VarId) (v : CVal) :
        MatchPat (.pVar vid) v [(vid, v)]
    | intLit (k : Int) :
        MatchPat (.pIntLit k) (.vInt k) []
    | atom (tag : TagId) :
        MatchPat (.pAtom tag) (.vAtom tag) []
    | tagged {tag : TagId} {sub : Pat} {pv : CVal} {binds : ValBindEnv} :
        MatchPat sub pv binds →
        MatchPat (.pTagged tag sub) (.vTagged tag pv) binds
    | tuple {ps : List Pat} {vs : List CVal} {binds : ValBindEnv} :
        MatchPatList ps vs binds →
        MatchPat (.pTuple ps) (.vTuple vs) binds
    | record {fps : List (FieldId × Pat)} {fvs : List (FieldId × CVal)} {binds : ValBindEnv} :
        MatchPatFields fps fvs binds →
        MatchPat (.pRecord fps) (.vRecord fvs) binds
    | structPat {sid : StructId} {fps : List (FieldId × Pat)}
        {fvs : List (FieldId × CVal)} {binds : ValBindEnv} :
        MatchPatFields fps fvs binds →
        MatchPat (.pStruct sid fps) (.vStruct sid fvs) binds
    | orLeft {p1 p2 : Pat} {v : CVal} {binds : ValBindEnv} :
        MatchPat p1 v binds →
        MatchPat (.pOr p1 p2) v binds
    | orRight {p1 p2 : Pat} {v : CVal} {binds : ValBindEnv} :
        MatchPat p2 v binds →
        MatchPat (.pOr p1 p2) v binds

  inductive MatchPatList : List Pat → List CVal → ValBindEnv → Prop where
    | nil : MatchPatList [] [] []
    | cons {p : Pat} {ps : List Pat} {v : CVal} {vs : List CVal}
        {b1 b2 : ValBindEnv} :
        MatchPat p v b1 →
        MatchPatList ps vs b2 →
        MatchPatList (p :: ps) (v :: vs) (b1 ++ b2)

  inductive MatchPatFields :
      List (FieldId × Pat) → List (FieldId × CVal) → ValBindEnv → Prop where
    | nil {fvs : List (FieldId × CVal)} :
        MatchPatFields [] fvs []
    | cons {fid : FieldId} {p : Pat} {fps : List (FieldId × Pat)}
        {fvs : List (FieldId × CVal)} {fv : CVal} {b1 b2 : ValBindEnv} :
        lookupFieldVal fvs fid = some fv →
        MatchPat p fv b1 →
        MatchPatFields fps fvs b2 →
        MatchPatFields ((fid, p) :: fps) fvs (b1 ++ b2)
end

/-- Project tuple element types at each position across a (possibly union) scrutinee type. -/
def projectTupleElems (arity : Nat) (t : CType) : List CType :=
  let tuples := (flattenUnion t).filterMap fun m =>
    match m with
    | .tuple ts => if ts.length == arity then some ts else none
    | _ => none
  (List.range arity).map fun i =>
    .union (tuples.filterMap fun ts => ts[i]?)

/-- Project a record field's type across a (possibly union) scrutinee type. -/
def projectRecordFieldType (fid : FieldId) (t : CType) : CType :=
  .union ((flattenUnion t).filterMap fun m =>
    match m with
    | .record fs => lookupFieldType fs fid
    | _ => none)

/-- Project a nominal struct field's type (matching `sid`) across a (possibly union) type. -/
def projectStructFieldType (sid : StructId) (fid : FieldId) (t : CType) : CType :=
  .union ((flattenUnion t).filterMap fun m =>
    match m with
    | .structTy sid0 fs => if sid0 == sid then lookupFieldType fs fid else none
    | _ => none)

/-- Merge two `TyBindEnv`s for an `or`-pattern by unioning types for matching `VarId`s. -/
def mergeOrTyBinds (b1 b2 : TyBindEnv) : TyBindEnv :=
  b1.filterMap fun (vid, t1) =>
    match lookupTyBind b2 vid with
    | some t2 => some (vid, .union [t1, t2])
    | none => none

/- Static pattern type-binding pass (models S68 `bind_pat_meta_raw`),
   written via mutual structural recursion over `Pat` and its child lists. -/
mutual
  def bindPatTypes : Pat → CType → TyBindEnv
    | .pWild, _ => []
    | .pVar vid, t => [(vid, t)]
    | .pIntLit _, _ => []
    | .pAtom _, _ => []
    | .pTagged tag sub, t => bindPatTypes sub (.union (projectTagPayloads tag t))
    | .pTuple ps, t => bindPatListTypes ps (projectTupleElems ps.length t)
    | .pRecord fps, t => bindPatRecordFields fps t
    | .pStruct sid fps, t => bindPatStructFields sid fps t
    | .pOr p1 p2, t => mergeOrTyBinds (bindPatTypes p1 t) (bindPatTypes p2 t)

  def bindPatListTypes : List Pat → List CType → TyBindEnv
    | [], _ => []
    | _, [] => []
    | p :: ps, et :: ets => bindPatTypes p et ++ bindPatListTypes ps ets

  def bindPatRecordFields : List (FieldId × Pat) → CType → TyBindEnv
    | [], _ => []
    | (fid, p) :: rest, t =>
      bindPatTypes p (projectRecordFieldType fid t) ++ bindPatRecordFields rest t

  def bindPatStructFields : StructId → List (FieldId × Pat) → CType → TyBindEnv
    | _, [], _ => []
    | sid, (fid, p) :: rest, t =>
      bindPatTypes p (projectStructFieldType sid fid t) ++ bindPatStructFields sid rest t
end

/-- Soundness of `projectRecordFieldType`: if `ValFits (.vRecord fvs) t` and
    `lookupFieldVal fvs fid = some fv` and `lookupFieldType` exists on the matching
    record member, then `ValFits fv (projectRecordFieldType fid t)`.
    Wait: if a record type `fts0` omits `fid`, `lookupFieldType fts0 fid = none`, so
    we require that `RecordValFits fvs fts0` covers `fid` (i.e., `lookupFieldType fts0 fid ≠ none`
    when `fid` is in the pattern — modeled by `projectRecordFieldType_sound_of_hasField`). -/
theorem projectRecordFieldType_sound_of_hasField {fid : FieldId} {fvs : List (FieldId × CVal)}
    {fv : CVal} {t : CType}
    (hv : ValFits (.vRecord fvs) t)
    (hlv : lookupFieldVal fvs fid = some fv)
    (hcover : ∀ fts, .record fts ∈ flattenUnion t → ∃ ft, lookupFieldType fts fid = some ft) :
    ValFits fv (projectRecordFieldType fid t) := by
  rcases flattenUnion_sound t (.vRecord fvs) hv with ⟨m, hm, hvm, hnu⟩
  cases hvm with
  | @record _ fts0 hr =>
    rcases hcover fts0 hm with ⟨ft, hlft⟩
    rcases recordValFits_lookup hr hlft with ⟨fv0, hlv0, hfv0⟩
    rw [hlv] at hlv0
    injection hlv0 with hveq; subst hveq
    apply ValFits.union
    apply unionValFits_of_exists
    refine ⟨ft, ?_, hfv0⟩
    simp only [List.mem_filterMap]
    refine ⟨.record fts0, hm, ?_⟩
    simp only [hlft]
  | union _ => exact False.elim (hnu _ rfl)

/-- Soundness of `projectStructFieldType`: if `ValFits (.vStruct sid fvs) t`,
    `lookupFieldVal fvs fid = some fv`, and every matching struct member in
    `flattenUnion t` declares `fid`, then `ValFits fv (projectStructFieldType sid fid t)`. -/
theorem projectStructFieldType_sound_of_hasField {sid : StructId} {fid : FieldId}
    {fvs : List (FieldId × CVal)} {fv : CVal} {t : CType}
    (hv : ValFits (.vStruct sid fvs) t)
    (hlv : lookupFieldVal fvs fid = some fv)
    (hcover : ∀ fts, .structTy sid fts ∈ flattenUnion t → ∃ ft, lookupFieldType fts fid = some ft) :
    ValFits fv (projectStructFieldType sid fid t) := by
  rcases flattenUnion_sound t (.vStruct sid fvs) hv with ⟨m, hm, hvm, hnu⟩
  cases hvm with
  | @structTy _ _ fts0 hr =>
    rcases hcover fts0 hm with ⟨ft, hlft⟩
    rcases recordValFits_lookup hr hlft with ⟨fv0, hlv0, hfv0⟩
    rw [hlv] at hlv0
    injection hlv0 with hveq; subst hveq
    apply ValFits.union
    apply unionValFits_of_exists
    refine ⟨ft, ?_, hfv0⟩
    simp only [List.mem_filterMap]
    refine ⟨.structTy sid fts0, hm, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte, hlft]
  | union _ => exact False.elim (hnu _ rfl)

/-- Helper: constructing `TupleValFits` from pointwise `getElem?` proofs. -/
theorem tupleValFits_of_getElem :
    ∀ (vs : List CVal) (ts : List CType),
      vs.length = ts.length →
      (∀ (i : Nat) v t, vs[i]? = some v → ts[i]? = some t → ValFits v t) →
      TupleValFits vs ts
  | [], [], _, _ => TupleValFits.nil
  | v :: vs, t :: ts, hlen, hget => by
    apply TupleValFits.cons
    · exact hget 0 v t rfl rfl
    · apply tupleValFits_of_getElem vs ts (by simpa using hlen)
      intro i v' t' hv' ht'
      exact hget (i + 1) v' t' hv' ht'
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- Soundness of `projectTupleElems`: if `ValFits (.vTuple vs) t`, then
    `TupleValFits vs (projectTupleElems vs.length t)`. -/
theorem projectTupleElems_sound {vs : List CVal} {t : CType}
    (hv : ValFits (.vTuple vs) t) :
    TupleValFits vs (projectTupleElems vs.length t) := by
  rcases flattenUnion_sound t (.vTuple vs) hv with ⟨m, hm, hvm, hnu⟩
  cases hvm with
  | @tuple _ ts0 htup =>
    have hlen : vs.length = ts0.length := tupleValFits_length htup
    apply tupleValFits_of_getElem
    · simp [projectTupleElems]
    · intro i vi ti hvi hti
      have hilt : i < vs.length := (List.getElem?_eq_some_iff.mp hvi).1
      have hiltTs : i < ts0.length := hlen ▸ hilt
      have hts0i : ts0[i]? = some ts0[i] := List.getElem?_eq_getElem hiltTs
      have hfiti : ValFits vi ts0[i] := tupleValFits_get htup hvi hts0i
      simp only [projectTupleElems, List.getElem?_map, List.getElem?_range hilt,
        Option.map_some] at hti
      injection hti with htiEq; subst htiEq
      apply ValFits.union
      apply unionValFits_of_exists
      refine ⟨ts0[i], ?_, hfiti⟩
      simp only [List.mem_filterMap]
      refine ⟨ts0, ?_, hts0i⟩
      refine ⟨.tuple ts0, hm, ?_⟩
      simp [← hlen]
  | union _ => exact False.elim (hnu _ rfl)

/- Predicate: every record/struct field pattern in `p` refers to a declared field
   on any matching record/struct member in `t` (enforced by Stage 1 typechecker). -/
mutual
  def PatWellScoped : Pat → CType → Prop
    | .pWild, _ => True
    | .pVar _, _ => True
    | .pIntLit _, _ => True
    | .pAtom _, _ => True
    | .pTagged tag sub, t => PatWellScoped sub (.union (projectTagPayloads tag t))
    | .pTuple ps, t => PatListWellScoped ps (projectTupleElems ps.length t)
    | .pRecord fps, t => PatRecordWellScoped fps t
    | .pStruct sid fps, t => PatStructWellScoped sid fps t
    | .pOr p1 p2, t => PatWellScoped p1 t ∧ PatWellScoped p2 t

  def PatListWellScoped : List Pat → List CType → Prop
    | [], _ => True
    | _, [] => True
    | p :: ps, et :: ets => PatWellScoped p et ∧ PatListWellScoped ps ets

  def PatRecordWellScoped : List (FieldId × Pat) → CType → Prop
    | [], _ => True
    | (fid, p) :: rest, t =>
      (∀ fts, .record fts ∈ flattenUnion t → ∃ ft, lookupFieldType fts fid = some ft) ∧
      PatWellScoped p (projectRecordFieldType fid t) ∧
      PatRecordWellScoped rest t

  def PatStructWellScoped : StructId → List (FieldId × Pat) → CType → Prop
    | _, [], _ => True
    | sid, (fid, p) :: rest, t =>
      (∀ fts, .structTy sid fts ∈ flattenUnion t → ∃ ft, lookupFieldType fts fid = some ft) ∧
      PatWellScoped p (projectStructFieldType sid fid t) ∧
      PatStructWellScoped sid rest t
end

/-- Predicate: every variable binding in `tbinds` is soundly satisfied by `vbinds`. -/
def PatBindsSound (tbinds : TyBindEnv) (vbinds : ValBindEnv) : Prop :=
  ∀ vid t, (vid, t) ∈ tbinds →
    ∃ v, (vid, v) ∈ vbinds ∧ ValFits v t

theorem patBindsSound_append {tb1 tb2 : TyBindEnv} {vb1 vb2 : ValBindEnv}
    (h1 : PatBindsSound tb1 vb1) (h2 : PatBindsSound tb2 vb2) :
    PatBindsSound (tb1 ++ tb2) (vb1 ++ vb2) := by
  intro vid t hmem
  rcases List.mem_append.mp hmem with hm1 | hm2
  · rcases h1 vid t hm1 with ⟨v, hv, hfit⟩
    exact ⟨v, List.mem_append_left vb2 hv, hfit⟩
  · rcases h2 vid t hm2 with ⟨v, hv, hfit⟩
    exact ⟨v, List.mem_append_right vb1 hv, hfit⟩

theorem lookupTyBind_mem {env : TyBindEnv} {vid : VarId} {t : CType}
    (h : lookupTyBind env vid = some t) :
    (vid, t) ∈ env := by
  induction env with
  | nil => simp [lookupTyBind] at h
  | cons hd tl ih =>
    rcases hd with ⟨v0, t0⟩
    simp only [lookupTyBind] at h
    by_cases heq : v0 == vid
    · rw [heq] at h
      injection h with ht; subst ht
      have hv : v0 = vid := beq_iff_eq.mp heq
      subst hv
      exact List.mem_cons_self
    · rw [Bool.eq_false_iff.mpr heq] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Helper: `or`-pattern binding soundness. -/
theorem bindPatTypes_or_sound {p1 p2 : Pat} {t : CType} {v : CVal} {vbinds : ValBindEnv}
    (hmatch : MatchPat (.pOr p1 p2) v vbinds)
    (hs1 : ∀ b1, MatchPat p1 v b1 → PatBindsSound (bindPatTypes p1 t) b1)
    (hs2 : ∀ b2, MatchPat p2 v b2 → PatBindsSound (bindPatTypes p2 t) b2) :
    PatBindsSound (mergeOrTyBinds (bindPatTypes p1 t) (bindPatTypes p2 t)) vbinds := by
  intro vid ty hmem
  simp only [mergeOrTyBinds, List.mem_filterMap] at hmem
  rcases hmem with ⟨⟨vid0, t1⟩, hm1, hlook⟩
  cases hl2 : lookupTyBind (bindPatTypes p2 t) vid0 with
  | none => rw [hl2] at hlook; cases hlook
  | some t2 =>
    rw [hl2] at hlook
    injection hlook with hpair
    injection hpair with hvidEq htyEq
    subst hvidEq; subst htyEq
    cases hmatch with
    | orLeft hm =>
      rcases hs1 vbinds hm vid0 t1 hm1 with ⟨vv, hvv, hfit⟩
      refine ⟨vv, hvv, ValFits.union (UnionValFits.head hfit)⟩
    | orRight hm =>
      have hm2 : (vid0, t2) ∈ bindPatTypes p2 t := lookupTyBind_mem hl2
      rcases hs2 vbinds hm vid0 t2 hm2 with ⟨vv, hvv, hfit⟩
      refine ⟨vv, hvv, ValFits.union (UnionValFits.tail (UnionValFits.head hfit))⟩

theorem matchPatList_length : ∀ {ps : List Pat} {vs : List CVal} {bs : ValBindEnv},
    MatchPatList ps vs bs → ps.length = vs.length
  | [], [], _, .nil => rfl
  | _ :: _, _ :: _, _, .cons _ hrest => by simp [matchPatList_length hrest]

/- Main soundness theorem for S68 `bindPatTypes` (models `bind_pat_meta_raw`),
   proved via mutual structural recursion over `Pat` and its child lists:
   Whenever `ValFits v t`, `PatWellScoped p t`, and `MatchPat p v vbinds`,
   EVERY variable `(vid, ty)` bound by `bindPatTypes p t` has a corresponding
   runtime binding `(vid, vv) ∈ vbinds` with `ValFits vv ty`. -/
mutual
  theorem bindPatTypes_sound :
      ∀ (p : Pat) (t : CType) (v : CVal) (vbinds : ValBindEnv),
        ValFits v t →
        PatWellScoped p t →
        MatchPat p v vbinds →
        PatBindsSound (bindPatTypes p t) vbinds
    | .pWild, _, _, _, _, _, _ => fun _ _ h => by simp [bindPatTypes] at h
    | .pVar vid0, t, v, vbinds, hv, _, hm => by
      intro vid ty hmem
      simp only [bindPatTypes, List.mem_singleton] at hmem
      injection hmem with h1 h2; subst h1; subst h2
      cases hm with
      | var => exact ⟨v, List.mem_cons_self, hv⟩
    | .pIntLit _, _, _, _, _, _, _ => fun _ _ h => by simp [bindPatTypes] at h
    | .pAtom _, _, _, _, _, _, _ => fun _ _ h => by simp [bindPatTypes] at h
    | .pTagged tag sub, t, v, vbinds, hv, hws, hm => by
      cases hm with
      | tagged hsub =>
        exact bindPatTypes_sound sub (.union (projectTagPayloads tag t)) _ vbinds
          (projectTagPayloads_sound hv) hws hsub
    | .pTuple ps, t, v, vbinds, hv, hws, hm => by
      cases hm with
      | tuple hml =>
        have htup := projectTupleElems_sound hv
        have hlen := matchPatList_length hml
        rw [← hlen] at htup
        exact bindPatListTypes_sound ps (projectTupleElems ps.length t) _ vbinds htup hws hml
    | .pRecord fps, t, v, vbinds, hv, hws, hm => by
      cases hm with
      | record hmf =>
        exact bindPatRecordFields_sound fps t _ vbinds hv hws hmf
    | .pStruct sid fps, t, v, vbinds, hv, hws, hm => by
      cases hm with
      | structPat hmf =>
        exact bindPatStructFields_sound sid fps t _ vbinds hv hws hmf
    | .pOr p1 p2, t, v, vbinds, hv, hws, hm => by
      exact bindPatTypes_or_sound hm
        (fun b1 hm1 => bindPatTypes_sound p1 t v b1 hv hws.1 hm1)
        (fun b2 hm2 => bindPatTypes_sound p2 t v b2 hv hws.2 hm2)

  theorem bindPatListTypes_sound :
      ∀ (ps : List Pat) (ts : List CType) (vs : List CVal) (vbinds : ValBindEnv),
        TupleValFits vs ts →
        PatListWellScoped ps ts →
        MatchPatList ps vs vbinds →
        PatBindsSound (bindPatListTypes ps ts) vbinds
    | [], _, _, _, _, _, .nil => fun _ _ h => by simp [bindPatListTypes] at h
    | p :: ps, [], _, _, htf, _, .cons _ _ => by cases htf
    | p :: ps, et :: ets, v :: vs, _, htf, hws, .cons hp hrest => by
      cases htf with
      | cons hfit htf' =>
        simp only [bindPatListTypes]
        exact patBindsSound_append
          (bindPatTypes_sound p et v _ hfit hws.1 hp)
          (bindPatListTypes_sound ps ets vs _ htf' hws.2 hrest)

  theorem bindPatRecordFields_sound :
      ∀ (fps : List (FieldId × Pat)) (t : CType) (fvs : List (FieldId × CVal)) (vbinds : ValBindEnv),
        ValFits (.vRecord fvs) t →
        PatRecordWellScoped fps t →
        MatchPatFields fps fvs vbinds →
        PatBindsSound (bindPatRecordFields fps t) vbinds
    | [], _, _, _, _, _, .nil => fun _ _ h => by simp [bindPatRecordFields] at h
    | (fid, p) :: rest, t, fvs, _, hv, hws, .cons hlv hp hrest => by
      simp only [bindPatRecordFields]
      exact patBindsSound_append
        (bindPatTypes_sound p (projectRecordFieldType fid t) _ _
          (projectRecordFieldType_sound_of_hasField hv hlv hws.1) hws.2.1 hp)
        (bindPatRecordFields_sound rest t fvs _ hv hws.2.2 hrest)

  theorem bindPatStructFields_sound :
      ∀ (sid : StructId) (fps : List (FieldId × Pat)) (t : CType)
        (fvs : List (FieldId × CVal)) (vbinds : ValBindEnv),
        ValFits (.vStruct sid fvs) t →
        PatStructWellScoped sid fps t →
        MatchPatFields fps fvs vbinds →
        PatBindsSound (bindPatStructFields sid fps t) vbinds
    | _, [], _, _, _, _, _, .nil => fun _ _ h => by simp [bindPatStructFields] at h
    | sid, (fid, p) :: rest, t, fvs, _, hv, hws, .cons hlv hp hrest => by
      simp only [bindPatStructFields]
      exact patBindsSound_append
        (bindPatTypes_sound p (projectStructFieldType sid fid t) _ _
          (projectStructFieldType_sound_of_hasField hv hlv hws.1) hws.2.1 hp)
        (bindPatStructFields_sound sid rest t fvs _ hv hws.2.2 hrest)
end

/-!
================================================================================
SECTION 8: END-TO-END S68 DIVISION-BY-ZERO SAFETY THEOREMS
================================================================================
Composes Sections 1–7 into end-to-end static-to-runtime division-by-zero safety
theorems for all nine S68 container & control-flow scenarios:
1. 2D nested array `[[Int[1..100]]]` element division safety.
2. Tuple `(Str, Int[1..50], Bool)` projection division safety.
3. Map `{Str: Int[1..100]}` value lookup division safety.
4. Nominal struct field division safety (via `valueFitsTypeFuel`).
5. Function-value call return division safety (including fn stored in array).
6. Struct `with` update preserving untouched safe field (`bindValWithSound`).
7. Receiver-checked `.len + 1` division safety on `array` / `strTy` / `bytesTy`.
8. Union tagged payload `match` binding (`Ok(x)`) division safety.
9. `else return` non-atom unwrapping (`Int[1..10] | :none`) division safety.
-/

/-- E2E 1: Passing `valueFitsTypeFuel` for `[[Int[lo..hi]]]` with `excludesZero`
    guarantees `checkedDiv num elem ≠ .divByZeroTrap` for every in-bounds `a[i][j]`. -/
theorem s68_div_safe_nested_array_2d
    {fuel : Nat} {xss : List CVal} {r : IntRange} {i j : Nat}
    {row : List CVal} {den num : Int}
    (hcheck : valueFitsTypeFuel fuel (.vArray xss) (.array (.array (.intRange r))) = true)
    (hnz : r.excludesZero = true)
    (hi : xss[i]? = some (.vArray row))
    (hj : row[j]? = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit := valueFitsTypeFuel_sound fuel (.vArray xss) (.array (.array (.intRange r))) hcheck
  have helem := nested_array_2d_get_fits hfit hi hj
  cases helem with
  | intRange hmem => exact checkedDiv_safe_of_range r num den hnz hmem

/-- E2E 2: Passing `valueFitsTypeFuel` for a tuple containing `Int[lo..hi]` at
    index `i` with `excludesZero` guarantees division safety on projection `i`. -/
theorem s68_div_safe_tuple_proj
    {fuel : Nat} {vs : List CVal} {ts : List CType} {i : Nat} {r : IntRange}
    {den num : Int}
    (hcheck : valueFitsTypeFuel fuel (.vTuple vs) (.tuple ts) = true)
    (hts : ts[i]? = some (.intRange r))
    (hnz : r.excludesZero = true)
    (hvs : vs[i]? = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit := valueFitsTypeFuel_sound fuel (.vTuple vs) (.tuple ts) hcheck
  have helem := tuple_proj_fits hfit hvs hts
  cases helem with
  | intRange hmem => exact checkedDiv_safe_of_range r num den hnz hmem

/-- E2E 3: Passing `valueFitsTypeFuel` for `Map<K, Int[lo..hi]>` with `excludesZero`
    guarantees division safety on any retrieved map entry value. -/
theorem s68_div_safe_map_val
    {fuel : Nat} {kvs : List (CVal × CVal)} {kt : CType} {r : IntRange}
    {k : CVal} {den num : Int}
    (hcheck : valueFitsTypeFuel fuel (.vMap kvs) (.map kt (.intRange r)) = true)
    (hnz : r.excludesZero = true)
    (hmem : (k, .vInt den) ∈ kvs) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit := valueFitsTypeFuel_sound fuel (.vMap kvs) (.map kt (.intRange r)) hcheck
  have hval := (map_entry_fits hfit hmem).2
  cases hval with
  | intRange hcontains => exact checkedDiv_safe_of_range r num den hnz hcontains

/-- E2E 4: Passing `valueFitsTypeFuel` for a nominal struct with field `fid : Int[lo..hi]`
    guarantees division safety on that field. -/
theorem s68_div_safe_struct_field
    {fuel : Nat} {sid : StructId} {fvs : List (FieldId × CVal)}
    {fts : List (FieldId × CType)} {fid : FieldId} {r : IntRange} {den num : Int}
    (hcheck : valueFitsTypeFuel fuel (.vStruct sid fvs) (.structTy sid fts) = true)
    (hft : lookupFieldType fts fid = some (.intRange r))
    (hnz : r.excludesZero = true)
    (hfv : lookupFieldVal fvs fid = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit := valueFitsTypeFuel_sound fuel (.vStruct sid fvs) (.structTy sid fts) hcheck
  rcases struct_field_get_fits hfit hft with ⟨v, hlv, hvfit⟩
  rw [hfv] at hlv
  injection hlv with hveq; subst hveq
  cases hvfit with
  | intRange hmem => exact checkedDiv_safe_of_range r num den hnz hmem

/-- E2E 5: Calling a function value stored inside an array `[fn(P) -> Int[lo..hi]]`
    with `excludesZero` guarantees division safety on its return value. -/
theorem s68_div_safe_fn_in_array_call
    {fenv : FnEnv} {fuel : Nat} {vs : List CVal} {pts : List CType} {r : IntRange}
    {i : Nat} {fnId : FnId} {cPts : List CType} {cRet : CType}
    {args : List CVal} {den num : Int}
    (hcheck : valueFitsTypeFuel fuel (.vArray vs) (.array (.fnTy pts (.intRange r))) = true)
    (hnz : r.excludesZero = true)
    (hi : vs[i]? = some (.vClosure fnId cPts cRet))
    (himpl : FnImplSound fenv fnId cPts cRet)
    (hargs : TupleValFits args pts)
    (hcall : fenv fnId args = .vInt den) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hfit := valueFitsTypeFuel_sound fuel (.vArray vs) (.array (.fnTy pts (.intRange r))) hcheck
  have hret := fn_value_in_array_call_sound hfit hi himpl hargs
  rw [hcall] at hret
  cases hret with
  | intRange hmem => exact checkedDiv_safe_of_range r num den hnz hmem

/-- E2E 6: After a sound `with` update on field `updFid` of a struct, reading an
    untouched field `safeFid ≠ updFid` with an `excludesZero` range in `env`
    remains division-safe. -/
theorem s68_div_safe_after_with
    {env : PathRangeEnv} {sid : StructId} {fvs : List (FieldId × CVal)}
    {updFid safeFid : FieldId} {nv : CVal} {newRange : Option IntRange}
    {r : IntRange} {den num : Int}
    (hsound : PathRangeEnvSound env (.vStruct sid fvs))
    (hnv : ∀ r0, newRange = some r0 → ∃ n, nv = .vInt n ∧ r0.contains n = true)
    (hne : updFid ≠ safeFid)
    (hlook : lookupPathRange env [safeFid] = some r)
    (hnz : r.excludesZero = true)
    (hfv : lookupFieldVal (updateFieldVal fvs updFid nv) safeFid = some (.vInt den)) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hpost := bindValWithSound_struct_preserves_sound (fid := updFid) hsound hnv
  have hlookPost : lookupPathRange (bindValWithSound env updFid newRange) [safeFid] = some r := by
    simp only [bindValWithSound, lookupPathRange]
    have hbeq : ([updFid] == [safeFid]) = false := by
      cases h : ([updFid] == [safeFid])
      · rfl
      · exfalso
        have heq := beq_iff_eq.mp h
        injection heq with h1 _
        exact hne h1
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lookupPathRange_clearOverlapping_ne_head hne]
    exact hlook
  rcases hpost [safeFid] r hlookPost with ⟨n, hpath, hmem⟩
  simp only [lookupPathVal] at hpath
  rw [hfv] at hpath
  injection hpath with heq
  injection heq with hden; subst hden
  exact checkedDiv_safe_of_range r num den hnz hmem

/-- E2E 7: On any receiver passing `isBuiltinLenReceiver`, `num / (x.len + 1)`
    is guaranteed division-safe. -/
theorem s68_div_safe_receiver_checked_len_plus_one
    {p : LenProp} {recvTy : CType} {v : CVal} {len num : Int}
    (hv : ValFits v recvTy)
    (hlen : runtimeLenValid v)
    (hrec : isBuiltinLenReceiver p recvTy = true)
    (heval : evalBuiltinLenVal p v = some len) :
    checkedDiv num (len + 1) ≠ .divByZeroTrap := by
  rcases isBuiltinLenReceiver_sound recvTy p v hv hlen hrec with ⟨n, h1, hmem⟩
  rw [heval] at h1
  injection h1 with heq; subst heq
  have hpos : ({ lo := 1, hi := MAX_LEN_BND + 1 } : IntRange).contains (len + 1) = true := by
    rw [IntRange.contains_iff] at hmem ⊢
    simp only [IntRange.lenRange] at hmem
    dsimp only
    omega
  exact checkedDiv_safe_of_range { lo := 1, hi := MAX_LEN_BND + 1 } num (len + 1)
    IntRange.lenRange_add_one_excludesZero hpos

/-- E2E 8: Matching a union value `u : Ok(Int[1..100]) | Err(Str)` against
    `Ok(x)` binds `x` to a nonzero range and guarantees `checkedDiv num x ≠ .divByZeroTrap`. -/
theorem s68_div_safe_union_pat_bind
    {okTag : TagId} {vid : VarId} {t : CType} {v : CVal} {vbinds : ValBindEnv}
    {r : IntRange} {den num : Int}
    (hv : ValFits v t)
    (hm : MatchPat (.pTagged okTag (.pVar vid)) v vbinds)
    (hjoin : joinIntRangesOfTypes (projectTagPayloads okTag t) = some r)
    (hnz : r.excludesZero = true)
    (hbind : (vid, .vInt den) ∈ vbinds) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hbs := bindPatTypes_sound (.pTagged okTag (.pVar vid)) t v vbinds hv trivial hm
  have hmemTy : (vid, .union (projectTagPayloads okTag t)) ∈
      bindPatTypes (.pTagged okTag (.pVar vid)) t := by
    simp [bindPatTypes]
  rcases hbs vid (.union (projectTagPayloads okTag t)) hmemTy with ⟨vv, hvv, hfit⟩
  cases hm with
  | tagged hsub =>
    cases hsub with
    | var =>
      simp only [List.mem_singleton] at hbind hvv
      injection hbind with _ h1
      injection hvv with _ h2
      have hveq : vv = .vInt den := h2.trans h1.symm
      subst hveq
      cases hfit with
      | union hu =>
        rcases unionValFits_to_exists hu with ⟨m, hm', hvm⟩
        rcases joinIntRangesOfTypes_sound _ r m (.vInt den) hjoin hm' hvm with ⟨n, heq, hcontains⟩
        injection heq with hn; subst hn
        exact checkedDiv_safe_of_range r num den hnz hcontains

/-- E2E 9: Unwrapping `u : Int[1..10] | :none` via `else return` guarantees
    division safety whenever `evalElseNonAtomRange t = some r` with `excludesZero`. -/
theorem s68_div_safe_else_non_atom
    {t : CType} {r : IntRange} {den num : Int}
    (hv : ValFits (.vInt den) t)
    (hr : evalElseNonAtomRange t = some r)
    (hnz : r.excludesZero = true) :
    checkedDiv num den ≠ .divByZeroTrap := by
  have hnotAtom : ∀ tg, CVal.vInt den ≠ CVal.vAtom tg := by intro tg h; cases h
  rcases evalElseNonAtomRange_sound hv hnotAtom hr with ⟨n, heq, hcontains⟩
  injection heq with hn; subst hn
  exact checkedDiv_safe_of_range r num den hnz hcontains

/-!
================================================================================
SECTION 9: EXECUTABLE POSITIVE & NEGATIVE REGRESSION TESTS (KERNEL `decide`)
================================================================================
All 23 concrete positive and negative test cases are proved directly by the
Lean kernel via `decide` (ZERO `native_decide`!).
-/

section RegressionTests

private def rPos10 : IntRange := { lo := 1, hi := 10 }
private def rPos100 : IntRange := { lo := 1, hi := 100 }
private def rNeg10 : IntRange := { lo := -10, hi := -1 }
private def rZero10 : IntRange := { lo := 0, hi := 10 }
private def rNeg5To5 : IntRange := { lo := -5, hi := 5 }

-- Positive Test 1: 1D array of `Int[1..10]` fits `array (intRange rPos10)`.
theorem test_pos_01_array_1d :
    valueFitsTypeFuel 8 (.vArray [.vInt 1, .vInt 5, .vInt 10]) (.array (.intRange rPos10)) = true := by
  decide

-- Positive Test 2: 2D nested array fits `array (array (intRange rPos10))`.
theorem test_pos_02_array_2d :
    valueFitsTypeFuel 10
      (.vArray [.vArray [.vInt 2, .vInt 3], .vArray [.vInt 9]])
      (.array (.array (.intRange rPos10))) = true := by
  decide

-- Positive Test 3: Tuple `(Str, Int[1..10], Bool)` fits.
theorem test_pos_03_tuple :
    valueFitsTypeFuel 8
      (.vTuple [.vStr 4, .vInt 7, .vBool true])
      (.tuple [.strTy, .intRange rPos10, .boolTy]) = true := by
  decide

-- Positive Test 4: Map `{Str: Int[1..100]}` fits.
theorem test_pos_04_map :
    valueFitsTypeFuel 8
      (.vMap [(.vStr 2, .vInt 42), (.vStr 3, .vInt 100)])
      (.map .strTy (.intRange rPos100)) = true := by
  decide

-- Positive Test 5: Nominal struct with nested array field fits.
theorem test_pos_05_struct_nested_array :
    valueFitsTypeFuel 10
      (.vStruct 1 [(0, .vArray [.vInt 3, .vInt 8]), (1, .vBool false)])
      (.structTy 1 [(0, .array (.intRange rPos10)), (1, .boolTy)]) = true := by
  decide

-- Positive Test 6: Tagged union `Ok(Int[1..10]) | Err(Str)` accepts `Ok(5)`.
theorem test_pos_06_tagged_union :
    valueFitsTypeFuel 10
      (.vTagged 1 (.vInt 5))
      (.union [.tagged 1 (.intRange rPos10), .tagged 2 .strTy]) = true := by
  decide

-- Positive Test 7: Function value subtyping (contravariant params, covariant return).
theorem test_pos_07_fn_subtyping :
    subTypeFuel 10
      (.fnTy [.intRange rPos100] (.intRange rPos10))
      (.fnTy [.intRange rPos10] (.intRange rPos100)) = true := by
  decide

-- Positive Test 8: `Bytes` value with valid byte elements `[0, 127, 255]` fits `bytesTy`.
theorem test_pos_08_bytes_valid :
    valueFitsTypeFuel 8 (.vBytes [0, 127, 255]) .bytesTy = true := by
  decide

-- Positive Test 9: `evalElseNonAtomRange` on `Int[1..10] | :none` returns `some rPos10`.
theorem test_pos_09_else_non_atom :
    evalElseNonAtomRange (.union [.intRange rPos10, .atom 99]) = some rPos10 := by
  decide

-- Positive Test 10: `evalLenRangeSound` on `array` returns `some lenRange`.
theorem test_pos_10_builtin_len_array :
    evalLenRangeSound .count 0 (.array .intAny) = some IntRange.lenRange := by
  decide

-- Negative Test 1: Out-of-range element `0` inside 2D array is REJECTED.
theorem test_neg_01_array_2d_zero_rejected :
    valueFitsTypeFuel 10
      (.vArray [.vArray [.vInt 2, .vInt 0]])
      (.array (.array (.intRange rPos10))) = false := by
  decide

-- Negative Test 2: Tuple with wrong arity is REJECTED.
theorem test_neg_02_tuple_arity_rejected :
    valueFitsTypeFuel 8
      (.vTuple [.vInt 5])
      (.tuple [.intRange rPos10, .boolTy]) = false := by
  decide

-- Negative Test 3: Map with out-of-range value `0` is REJECTED.
theorem test_neg_03_map_val_zero_rejected :
    valueFitsTypeFuel 8
      (.vMap [(.vStr 1, .vInt 0)])
      (.map .strTy (.intRange rPos10)) = false := by
  decide

-- Negative Test 4: Nominal struct ID mismatch (`sid 1` vs `sid 2`) is REJECTED.
theorem test_neg_04_struct_nominal_mismatch :
    valueFitsTypeFuel 8
      (.vStruct 1 [(0, .vInt 5)])
      (.structTy 2 [(0, .intRange rPos10)]) = false := by
  decide

-- Negative Test 5: Record value cannot fit a nominal struct type.
theorem test_neg_05_record_not_struct :
    valueFitsTypeFuel 8
      (.vRecord [(0, .vInt 5)])
      (.structTy 1 [(0, .intRange rPos10)]) = false := by
  decide

-- Negative Test 6: Tagged union rejects wrong tag (`tag 2` vs `tag 1`).
theorem test_neg_06_tagged_wrong_tag :
    valueFitsTypeFuel 8
      (.vTagged 2 (.vInt 5))
      (.tagged 1 (.intRange rPos10)) = false := by
  decide

-- Negative Test 7: Function value with covariant (wrong!) parameter narrowing is REJECTED.
theorem test_neg_07_fn_param_covariant_rejected :
    subTypeFuel 10
      (.fnTy [.intRange rPos10] (.intRange rPos10))
      (.fnTy [.intRange rPos100] (.intRange rPos10)) = false := by
  decide

-- Negative Test 8: Function value with wider return range is REJECTED.
theorem test_neg_08_fn_ret_wider_rejected :
    subTypeFuel 10
      (.fnTy [.intRange rPos10] (.intRange rPos100))
      (.fnTy [.intRange rPos10] (.intRange rPos10)) = false := by
  decide

-- Negative Test 9: `Bytes` with out-of-range byte `256` is REJECTED.
theorem test_neg_09_bytes_overflow_rejected :
    valueFitsTypeFuel 8 (.vBytes [0, 256]) .bytesTy = false := by
  decide

-- Negative Test 10: Fuel exhaustion (`fuel = 0`) fails CLOSED (`false`).
theorem test_neg_10_fuel_zero_fail_closed :
    valueFitsTypeFuel 0 (.vInt 5) (.intRange rPos10) = false := by
  decide

-- Negative Test 11: User struct with unconstrained `count : Int` does NOT get `lenRange`.
theorem test_neg_11_struct_count_unconstrained :
    evalLenRangeSound .count 10 (.structTy 7 [(10, .intAny)]) = none := by
  decide

-- Negative Test 12: `evalElseNonAtomRange` on `Int[1..10] | Str | :none` fails CLOSED (`none`).
theorem test_neg_12_else_non_atom_mixed_fail_closed :
    evalElseNonAtomRange (.union [.intRange rPos10, .strTy, .atom 99]) = none := by
  decide

-- Negative Test 13: `bindValWithSound` clears stale nested path `[1, 2]` when updating `[1]`.
theorem test_neg_13_with_clears_nested_path :
    lookupPathRange (bindValWithSound [([1, 2], rPos10)] 1 none) [1, 2] = none := by
  decide

end RegressionTests

end ZedVerify.Stage1S68NestedRangeContainerSound
