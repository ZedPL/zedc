/-!
# Nested Failure-Atom Argument Type Compatibility Soundness (`CLAUDE_AUDIT S86`)

Zero-trust Lean 4.36 formal proof suite (`Init` only — no Mathlib imports) for
**CLAUDE_AUDIT S86**: compound-argument boundary failure-atom preservation in
`zed/selfhost/stage1_driver/lower_call_typecheck.zed` (`types_compat_d`) and
`zed/selfhost/stage1_driver/lower_call_typecheck_ext.zed` (`is_boundary_atom`,
`strip_boundary_members_ext`).

## Summary of Formal Results
1. **Boundary Failure Atom Algebra**: Exact characterization of the five Zed
   boundary failure atoms (`#outOfBounds`, `#notFound`, `#empty`, `#divByZero`,
   `#none`), separation from user atoms (`#user(id)`), and idempotence/filtering
   properties of `stripBoundaryMembers`.
2. **Sound Recursive Non-Stripping Compatibility (`typesCompatFuel` / `typesCompat`)**:
   - Directly mirrors the bounded-depth `types_compat_d` checker in
     `zed/selfhost/stage1_driver/lower_call_typecheck.zed`.
   - At the outermost call boundary (`allowStrip = true`), `typesCompat` permits
     stripping boundary failure atoms from a top-level union because the call-site
     boundary coercion (`coerceBoundary`) intercepts and short-circuits top-level
     failure atoms before entering the unboxed callee body.
   - Inside every compound constructor (**tuple**, **array**, **map**, **struct**,
     and **lambda** in both contravariant parameter and covariant return positions),
     `typesCompat` strictly resets `allowStrip := false`.
3. **Type Safety & NULL/0 Misinterpretation Prevention**:
   - Models Zed's unboxed/tagged callee slot consumption (`unboxInt`, `unboxHeapPtr`)
     where a residual failure atom inside an unboxed `int` or heap-pointer `str`
     slot causes **NULL/0 misinterpretation** (`misinterpretedZero` / `misinterpretedNull`).
   - Proves strict soundness (`allowStrip = false`), outermost boundary-coercion
     soundness (`allowStrip = true`), transitive subtyping soundness (`SubTy`),
     monotonicity, and end-to-end NULL/0 misinterpretation immunity
     (`NoNullZeroMisinterp`) at arbitrary nesting depth.
   - Proves explicit rejection theorems for nested failure atoms inside tuples,
     arrays, maps (keys & values), structs, lambdas (returns & contravariant
     parameters), deeply nested containers, and double-layer outer+inner unions.
4. **Buggy Pre-S86 Recursive-Stripping Negative Controls (`buggyTypesCompat`)**:
   - Models the pre-S86 bug where `allowStrip` is propagated recursively into
     compound arguments.
   - Proves **6 concrete negative-control refutation theorems** (`¬ ...`) showing
     that recursive stripping breaks type safety and induces concrete NULL/0
     misinterpretation across tuple, array, map, struct, and lambda arguments.
5. **Executable `rfl` / `decide` Witnesses**:
   - Provides 12 executable `rfl` / `decide` witnesses verifying concrete positive
     acceptance, nested compound rejections, buggy recursive-stripping counterexamples,
     and unboxed NULL/0 misinterpretation outcomes.
-/

namespace NestedFailureArgRejectSound

/-! ## 1. Boundary Failure Atoms & Type Syntax -/

/-- Atom tags in Zed: the 5 residual boundary failure atoms plus arbitrary user atoms. -/
inductive AtomName where
  | outOfBounds
  | notFound
  | empty
  | divByZero
  | none
  | user (id : Nat)
  deriving DecidableEq, Repr

/-- Exact match to `is_boundary_atom` in `lower_call_typecheck_ext.zed`:
    only `#outOfBounds`, `#notFound`, `#empty`, `#divByZero`, `#none` are boundary failure atoms. -/
def isBoundaryAtom : AtomName → Bool
  | .outOfBounds => true
  | .notFound    => true
  | .empty       => true
  | .divByZero   => true
  | .none        => true
  | .user _      => false

/-- Core Zed type language covering primitives, atoms, unions, and all 5 compound
    argument constructors: tuple, array, map, struct, and lambda. -/
inductive Ty where
  | tInt
  | tF64
  | tBool
  | tStr
  | tUnit
  | tAtom (a : AtomName)
  | tTuple (elems : List Ty)
  | tArray (elem : Ty)
  | tMap (key val : Ty)
  | tStruct (name : Nat) (fields : List (Nat × Ty))
  | tLambda (params : List Ty) (ret : Ty)
  | tUnion (members : List Ty)
  deriving Repr

/-- Returns `true` iff a type is one of the 5 boundary failure atom types. -/
def isBoundaryAtomTy : Ty → Bool
  | .tAtom a => isBoundaryAtom a
  | _        => false

/-- Exact match to `strip_boundary_members_ext` in `lower_call_typecheck_ext.zed`:
    drops all residual boundary failure atoms from a union member list. -/
def stripBoundaryMembers (ms : List Ty) : List Ty :=
  ms.filter (fun m => !isBoundaryAtomTy m)

/- Structural AST size of `Ty`, used to supply sufficient recursion fuel
   matching `TYPECHECK_MAX_DEPTH` in `lower_call_typecheck.zed`. -/
mutual
  def tySize : Ty → Nat
    | .tInt          => 1
    | .tF64          => 1
    | .tBool         => 1
    | .tStr          => 1
    | .tUnit         => 1
    | .tAtom _       => 1
    | .tTuple elems  => 1 + tyListSize elems
    | .tArray elem   => 1 + tySize elem
    | .tMap k v      => 1 + tySize k + tySize v
    | .tStruct _ fs  => 1 + tyFieldsSize fs
    | .tLambda ps r  => 1 + tyListSize ps + tySize r
    | .tUnion ms     => 1 + tyListSize ms

  def tyListSize : List Ty → Nat
    | []      => 0
    | t :: ts => tySize t + tyListSize ts

  def tyFieldsSize : List (Nat × Ty) → Nat
    | []           => 0
    | (_, t) :: fs => tySize t + tyFieldsSize fs
end

/-! ## 2. Basic Properties of Boundary Atoms and Stripping -/

theorem isBoundaryAtom_outOfBounds : isBoundaryAtom .outOfBounds = true := rfl
theorem isBoundaryAtom_notFound : isBoundaryAtom .notFound = true := rfl
theorem isBoundaryAtom_empty : isBoundaryAtom .empty = true := rfl
theorem isBoundaryAtom_divByZero : isBoundaryAtom .divByZero = true := rfl
theorem isBoundaryAtom_none : isBoundaryAtom .none = true := rfl
theorem isBoundaryAtom_user_false (id : Nat) : isBoundaryAtom (.user id) = false := rfl

theorem mem_stripBoundaryMembers_iff {ms : List Ty} {m : Ty} :
    m ∈ stripBoundaryMembers ms ↔ m ∈ ms ∧ isBoundaryAtomTy m = false := by
  simp [stripBoundaryMembers, List.mem_filter]

theorem stripBoundaryMembers_sublist (ms : List Ty) :
    ∀ m, m ∈ stripBoundaryMembers ms → m ∈ ms := by
  intro m hm
  exact (mem_stripBoundaryMembers_iff.mp hm).1

theorem stripBoundaryMembers_no_boundary {ms : List Ty} {m : Ty}
    (hm : m ∈ stripBoundaryMembers ms) : isBoundaryAtomTy m = false :=
  (mem_stripBoundaryMembers_iff.mp hm).2

theorem stripBoundaryMembers_idempotent (ms : List Ty) :
    stripBoundaryMembers (stripBoundaryMembers ms) = stripBoundaryMembers ms := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    simp only [stripBoundaryMembers, List.filter]
    cases hb : isBoundaryAtomTy x
    · simp only [Bool.not_false, List.filter, hb]
      exact congrArg (List.cons x) ih
    · simp only [Bool.not_true]
      exact ih

theorem stripBoundaryMembers_all_boundary_empty (ms : List Ty)
    (hall : ∀ m, m ∈ ms → isBoundaryAtomTy m = true) :
    stripBoundaryMembers ms = [] := by
  induction ms with
  | nil => rfl
  | cons x xs ih =>
    have hx : isBoundaryAtomTy x = true := hall x (List.mem_cons_self ..)
    have hxs : ∀ m, m ∈ xs → isBoundaryAtomTy m = true :=
      fun m hm => hall m (List.mem_cons_of_mem x hm)
    simp only [stripBoundaryMembers, List.filter, hx, Bool.not_true]
    exact ih hxs

/-! ## 3. Helper Combinators for Pointwise List / Field Compatibility -/

/-- Pointwise compatibility of equal-length type lists using predicate `f`. -/
def listCompat (f : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | g :: gs, w :: ws => f g w && listCompat f gs ws
  | _, _ => false

/-- Pointwise compatibility of equal-length struct field lists using predicate `f`. -/
def fieldsCompat (f : Ty → Ty → Bool) : List (Nat × Ty) → List (Nat × Ty) → Bool
  | [], [] => true
  | (gn, gt) :: gs, (wn, wt) :: ws => (gn == wn) && f gt wt && fieldsCompat f gs ws
  | _, _ => false

theorem listCompat_length_eq {f : Ty → Ty → Bool} {gs ws : List Ty}
    (h : listCompat f gs ws = true) : gs.length = ws.length := by
  induction gs generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp [listCompat] at h
  | cons g gs ih =>
    cases ws with
    | nil => simp [listCompat] at h
    | cons w ws =>
      simp only [listCompat, Bool.and_eq_true] at h
      simp [ih h.2]

theorem listCompat_getElem {f : Ty → Ty → Bool} {gs ws : List Ty}
    (h : listCompat f gs ws = true) {i : Nat} (h1 : i < gs.length) (h2 : i < ws.length) :
    f gs[i] ws[i] = true := by
  induction gs generalizing ws i with
  | nil => cases h1
  | cons g gs ih =>
    cases ws with
    | nil => cases h2
    | cons w ws =>
      simp only [listCompat, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem fieldsCompat_length_eq {f : Ty → Ty → Bool} {gfs wfs : List (Nat × Ty)}
    (h : fieldsCompat f gfs wfs = true) : gfs.length = wfs.length := by
  induction gfs generalizing wfs with
  | nil =>
    cases wfs with
    | nil => rfl
    | cons _ _ => simp [fieldsCompat] at h
  | cons gf gfs ih =>
    cases wfs with
    | nil => simp [fieldsCompat] at h
    | cons wf wfs =>
      simp only [fieldsCompat, Bool.and_eq_true] at h
      simp [ih h.2]

theorem fieldsCompat_getElem {f : Ty → Ty → Bool} {gfs wfs : List (Nat × Ty)}
    (h : fieldsCompat f gfs wfs = true) {i : Nat} (h1 : i < gfs.length) (h2 : i < wfs.length) :
    gfs[i].1 = wfs[i].1 ∧ f gfs[i].2 wfs[i].2 = true := by
  induction gfs generalizing wfs i with
  | nil => cases h1
  | cons gf gfs ih =>
    cases wfs with
    | nil => cases h2
    | cons wf wfs =>
      simp only [fieldsCompat, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => exact ⟨h.1.1, h.1.2⟩
      | succ j => exact ih h.2 (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-! ## 4. Sound S86 Type Compatibility (`typesCompatFuel` & `typesCompat`) -/

/-- Bounded-depth sound S86 type-compatibility checker mirroring `types_compat_d` in
    `zed/selfhost/stage1_driver/lower_call_typecheck.zed`.
    - `allowStrip = true` is honored ONLY at the outermost union elimination step.
    - Every recursive call into `tTuple`, `tArray`, `tMap`, `tStruct`, `tLambda`
      (both contravariant parameters and covariant return), and union members
      strictly forces `allowStrip = false`. -/
def typesCompatFuel : Nat → Bool → Ty → Ty → Bool
  | 0, _, _, _ => false
  | fuel + 1, allowStrip, got, want =>
      match got, want with
      | .tUnion gms, w =>
          if !gms.isEmpty && gms.all (fun m => typesCompatFuel fuel false m w) then
            true
          else if allowStrip then
            let rem := stripBoundaryMembers gms
            !rem.isEmpty && rem.all (fun m => typesCompatFuel fuel false m w)
          else
            false
      | g, .tUnion wms =>
          wms.any (fun w => typesCompatFuel fuel false g w)
      | .tInt, .tInt => true
      | .tF64, .tF64 => true
      | .tBool, .tBool => true
      | .tStr, .tStr => true
      | .tUnit, .tUnit => true
      | .tAtom a, .tAtom b => a == b
      | .tTuple gs, .tTuple ws =>
          listCompat (fun g w => typesCompatFuel fuel false g w) gs ws
      | .tArray ge, .tArray we =>
          typesCompatFuel fuel false ge we
      | .tMap gk gv, .tMap wk wv =>
          typesCompatFuel fuel false gk wk && typesCompatFuel fuel false gv wv
      | .tStruct gnm gfs, .tStruct wnm wfs =>
          (gnm == wnm) && fieldsCompat (fun gt wt => typesCompatFuel fuel false gt wt) gfs wfs
      | .tLambda gps gr, .tLambda wps wr =>
          listCompat (fun wp gp => typesCompatFuel fuel false wp gp) wps gps &&
          typesCompatFuel fuel false gr wr
      | _, _ => false

/-- Top-level S86 compatibility entry point with canonical fuel `tySize got + tySize want + 1`. -/
def typesCompat (allowStrip : Bool) (got want : Ty) : Bool :=
  typesCompatFuel (tySize got + tySize want + 1) allowStrip got want

/-- Strict sound compatibility (`s1_types_sound_compat`): never strips boundary atoms. -/
def soundCompat (got want : Ty) : Bool := typesCompat false got want

/-- Outermost boundary-coercion compatibility (`s1_types_coerce_compat`):
    allows stripping boundary failure atoms at the outermost argument boundary only. -/
def coerceCompat (got want : Ty) : Bool := typesCompat true got want

/-- Reflexive-transitive closure of strict compatibility, used to express
    contravariant lambda parameter subtyping with strict positivity in `HasType`. -/
inductive SubTy : Ty → Ty → Prop where
  | refl (t : Ty) : SubTy t t
  | step {fuel : Nat} {g w : Ty} (h : typesCompatFuel fuel false g w = true) : SubTy g w
  | trans {a b c : Ty} (h1 : SubTy a b) (h2 : SubTy b c) : SubTy a c

/-! ## 5. Pre-S86 Buggy Recursive-Stripping Relation (`buggyTypesCompat`) -/

/-- Pre-S86 BUGGY type-compatibility checker that propagates `allowStrip` recursively
    into tuple, array, map, struct, and lambda constructors. -/
def buggyTypesCompatFuel : Nat → Bool → Ty → Ty → Bool
  | 0, _, _, _ => false
  | fuel + 1, allowStrip, got, want =>
      match got, want with
      | .tUnion gms, w =>
          if !gms.isEmpty && gms.all (fun m => buggyTypesCompatFuel fuel allowStrip m w) then
            true
          else if allowStrip then
            let rem := stripBoundaryMembers gms
            !rem.isEmpty && rem.all (fun m => buggyTypesCompatFuel fuel allowStrip m w)
          else
            false
      | g, .tUnion wms =>
          wms.any (fun w => buggyTypesCompatFuel fuel allowStrip g w)
      | .tInt, .tInt => true
      | .tF64, .tF64 => true
      | .tBool, .tBool => true
      | .tStr, .tStr => true
      | .tUnit, .tUnit => true
      | .tAtom a, .tAtom b => a == b
      | .tTuple gs, .tTuple ws =>
          listCompat (fun g w => buggyTypesCompatFuel fuel allowStrip g w) gs ws
      | .tArray ge, .tArray we =>
          buggyTypesCompatFuel fuel allowStrip ge we
      | .tMap gk gv, .tMap wk wv =>
          buggyTypesCompatFuel fuel allowStrip gk wk && buggyTypesCompatFuel fuel allowStrip gv wv
      | .tStruct gnm gfs, .tStruct wnm wfs =>
          (gnm == wnm) &&
          fieldsCompat (fun gt wt => buggyTypesCompatFuel fuel allowStrip gt wt) gfs wfs
      | .tLambda gps gr, .tLambda wps wr =>
          listCompat (fun wp gp => buggyTypesCompatFuel fuel allowStrip wp gp) wps gps &&
          buggyTypesCompatFuel fuel allowStrip gr wr
      | _, _ => false

/-- Top-level buggy pre-S86 compatibility checker. -/
def buggyTypesCompat (allowStrip : Bool) (got want : Ty) : Bool :=
  buggyTypesCompatFuel (tySize got + tySize want + 1) allowStrip got want

/-! ## 6. Runtime Values, Boundary Coercion, and NULL/0 Misinterpretation ABI -/

/-- Runtime values in Zed's call-boundary semantics.
    Lambdas are modeled first-order by their declared parameter types and a
    representative output value returned on valid invocation. -/
inductive Val where
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vBool (b : Bool)
  | vStr (s : String)
  | vUnit
  | vAtom (a : AtomName)
  | vTuple (elems : List Val)
  | vArray (elems : List Val)
  | vMap (entries : List (Val × Val))
  | vStruct (name : Nat) (fields : List (Nat × Val))
  | vLambda (paramTys : List Ty) (retVal : Val)
  deriving Repr

/-- Outermost call-site boundary coercion (`coerceBoundary`):
    - If the outermost value is a boundary failure atom (`#outOfBounds`, `#notFound`,
      `#empty`, `#divByZero`, `#none`), the call-site guard intercepts it and returns
      `none` (propagating the failure without invoking the unboxed callee body).
    - Otherwise (including for compound values like tuples, arrays, maps, structs,
      and lambdas), the value is passed directly to the callee (`some v`) WITHOUT
      recursively inspecting or stripping inner elements. -/
def coerceBoundary : Val → Option Val
  | .vAtom a => if isBoundaryAtom a then none else some (.vAtom a)
  | v        => some v

/-- Outcome of an unboxed `int` slot read inside a callee expecting `tInt`.
    A residual boundary failure atom has a zeroed payload word in the tagged union
    layout, which an unboxed `int` consumer misinterprets as integer `0`. -/
inductive UnboxIntOutcome where
  | okInt (n : Int)
  | misinterpretedZero (a : AtomName)
  | typeTrap
  deriving DecidableEq, Repr

def unboxInt : Val → UnboxIntOutcome
  | .vInt n  => .okInt n
  | .vAtom a => if isBoundaryAtom a then .misinterpretedZero a else .typeTrap
  | _        => .typeTrap

/-- Outcome of an unboxed heap-pointer `str` slot read inside a callee expecting `tStr`.
    A residual boundary failure atom has a zeroed pointer word (`NULL`), which an
    unboxed heap-pointer consumer misinterprets as a `NULL` dereference. -/
inductive UnboxPtrOutcome where
  | okPtr (s : String)
  | misinterpretedNull (a : AtomName)
  | typeTrap
  deriving DecidableEq, Repr

def unboxHeapPtr : Val → UnboxPtrOutcome
  | .vStr s  => .okPtr s
  | .vAtom a => if isBoundaryAtom a then .misinterpretedNull a else .typeTrap
  | _        => .typeTrap

/-- Strictly positive typing judgment `HasType v T`: runtime value `v` inhabits type `T`. -/
inductive HasType : Val → Ty → Prop where
  | tInt (n : Int) : HasType (.vInt n) .tInt
  | tF64 (bits : Nat) : HasType (.vF64 bits) .tF64
  | tBool (b : Bool) : HasType (.vBool b) .tBool
  | tStr (s : String) : HasType (.vStr s) .tStr
  | tUnit : HasType .vUnit .tUnit
  | tAtom (a : AtomName) : HasType (.vAtom a) (.tAtom a)
  | tTuple {vs : List Val} {ts : List Ty}
      (hlen : vs.length = ts.length)
      (hall : ∀ i (h1 : i < vs.length) (h2 : i < ts.length), HasType vs[i] ts[i]) :
      HasType (.vTuple vs) (.tTuple ts)
  | tArray {vs : List Val} {t : Ty}
      (hall : ∀ v, v ∈ vs → HasType v t) :
      HasType (.vArray vs) (.tArray t)
  | tMap {es : List (Val × Val)} {tk tv : Ty}
      (hkeys : ∀ p, p ∈ es → HasType p.1 tk)
      (hvals : ∀ p, p ∈ es → HasType p.2 tv) :
      HasType (.vMap es) (.tMap tk tv)
  | tStruct {nm : Nat} {fs : List (Nat × Val)} {fts : List (Nat × Ty)}
      (hlen : fs.length = fts.length)
      (hnames : ∀ i (h1 : i < fs.length) (h2 : i < fts.length), fs[i].1 = fts[i].1)
      (htys : ∀ i (h1 : i < fs.length) (h2 : i < fts.length), HasType fs[i].2 fts[i].2) :
      HasType (.vStruct nm fs) (.tStruct nm fts)
  | tLambda {pTys wTys : List Ty} {retVal : Val} {rTy : Ty}
      (hlen : pTys.length = wTys.length)
      (hcontra : ∀ i (h1 : i < pTys.length) (h2 : i < wTys.length), SubTy wTys[i] pTys[i])
      (hret : HasType retVal rTy) :
      HasType (.vLambda pTys retVal) (.tLambda wTys rTy)
  | tUnion {v : Val} {ms : List Ty} {m : Ty}
      (hmem : m ∈ ms)
      (ht : HasType v m) :
      HasType v (.tUnion ms)

/-- Recursive safety predicate `NoNullZeroMisinterp v T`:
    asserts that consuming `v` according to expected type `T` (unboxing any nested
    `tInt` or `tStr` slots, indexing arrays/tuples/maps/structs, or invoking lambdas)
    can NEVER trigger `misinterpretedZero`, `misinterpretedNull`, or `typeTrap`. -/
inductive NoNullZeroMisinterp : Val → Ty → Prop where
  | sInt {v : Val} {n : Int} (h : unboxInt v = .okInt n) :
      NoNullZeroMisinterp v .tInt
  | sF64 (bits : Nat) :
      NoNullZeroMisinterp (.vF64 bits) .tF64
  | sBool (b : Bool) :
      NoNullZeroMisinterp (.vBool b) .tBool
  | sStr {v : Val} {s : String} (h : unboxHeapPtr v = .okPtr s) :
      NoNullZeroMisinterp v .tStr
  | sUnit :
      NoNullZeroMisinterp .vUnit .tUnit
  | sAtom (a : AtomName) :
      NoNullZeroMisinterp (.vAtom a) (.tAtom a)
  | sTuple {vs : List Val} {ts : List Ty}
      (hlen : vs.length = ts.length)
      (hall : ∀ i (h1 : i < vs.length) (h2 : i < ts.length), NoNullZeroMisinterp vs[i] ts[i]) :
      NoNullZeroMisinterp (.vTuple vs) (.tTuple ts)
  | sArray {vs : List Val} {t : Ty}
      (hall : ∀ v, v ∈ vs → NoNullZeroMisinterp v t) :
      NoNullZeroMisinterp (.vArray vs) (.tArray t)
  | sMap {es : List (Val × Val)} {tk tv : Ty}
      (hkeys : ∀ p, p ∈ es → NoNullZeroMisinterp p.1 tk)
      (hvals : ∀ p, p ∈ es → NoNullZeroMisinterp p.2 tv) :
      NoNullZeroMisinterp (.vMap es) (.tMap tk tv)
  | sStruct {nm : Nat} {fs : List (Nat × Val)} {fts : List (Nat × Ty)}
      (hlen : fs.length = fts.length)
      (hnames : ∀ i (h1 : i < fs.length) (h2 : i < fts.length), fs[i].1 = fts[i].1)
      (htys : ∀ i (h1 : i < fs.length) (h2 : i < fts.length), NoNullZeroMisinterp fs[i].2 fts[i].2) :
      NoNullZeroMisinterp (.vStruct nm fs) (.tStruct nm fts)
  | sLambda {pTys wTys : List Ty} {retVal : Val} {rTy : Ty}
      (hret : NoNullZeroMisinterp retVal rTy) :
      NoNullZeroMisinterp (.vLambda pTys retVal) (.tLambda wTys rTy)
  | sUnion {v : Val} {ms : List Ty} {m : Ty}
      (hmem : m ∈ ms)
      (hs : NoNullZeroMisinterp v m) :
      NoNullZeroMisinterp v (.tUnion ms)

/-! ## 7. Boundary Coercion & NULL/0 Safety Lemmas -/

/-- **Theorem 1 (Well-Typed Values Prevent NULL/0 Misinterpretation)**:
    Every value inhabiting `T` satisfies `NoNullZeroMisinterp v T` at all nesting depths. -/
theorem hasType_implies_noNullZeroMisinterp {v : Val} {T : Ty} (ht : HasType v T) :
    NoNullZeroMisinterp v T := by
  induction ht with
  | tInt _ => exact NoNullZeroMisinterp.sInt rfl
  | tF64 bits => exact NoNullZeroMisinterp.sF64 bits
  | tBool b => exact NoNullZeroMisinterp.sBool b
  | tStr _ => exact NoNullZeroMisinterp.sStr rfl
  | tUnit => exact NoNullZeroMisinterp.sUnit
  | tAtom a => exact NoNullZeroMisinterp.sAtom a
  | tTuple hlen _ ih => exact NoNullZeroMisinterp.sTuple hlen (fun i h1 h2 => ih i h1 h2)
  | tArray _ ih => exact NoNullZeroMisinterp.sArray (fun v hv => ih v hv)
  | tMap _ _ ihK ihV =>
    exact NoNullZeroMisinterp.sMap (fun p hp => ihK p hp) (fun p hp => ihV p hp)
  | tStruct hlen hnames _ ih =>
    exact NoNullZeroMisinterp.sStruct hlen hnames (fun i h1 h2 => ih i h1 h2)
  | tLambda _ _ _ ihRet =>
    exact NoNullZeroMisinterp.sLambda ihRet
  | tUnion hmem _ ih =>
    exact NoNullZeroMisinterp.sUnion hmem ih

/-- **Theorem 2 (`coerceBoundary` Identity on Passing Values)**:
    Whenever `coerceBoundary v = some v'`, the value is passed unchanged (`v' = v`). -/
theorem coerceBoundary_some_eq {v v' : Val} (h : coerceBoundary v = some v') : v' = v := by
  cases v with
  | vAtom a =>
    simp only [coerceBoundary] at h
    cases hb : isBoundaryAtom a <;> simp [hb] at h
    exact h.symm
  | _ =>
    simp only [coerceBoundary] at h
    exact (Option.some.inj h).symm

/-- **Theorem 3 (`coerceBoundary` Intercepts All Boundary Failure Atoms)**:
    If `HasType v m` and `coerceBoundary v = some v'`, then `m` cannot be a boundary atom type. -/
theorem coerceBoundary_some_not_boundaryTy {v v' : Val} {m : Ty}
    (ht : HasType v m) (hc : coerceBoundary v = some v') :
    isBoundaryAtomTy m = false := by
  cases m with
  | tAtom a =>
    cases ht with
    | tAtom _ =>
      simp only [coerceBoundary] at hc
      cases hb : isBoundaryAtom a
      · simp [isBoundaryAtomTy, hb]
      · simp [hb] at hc
  | _ => rfl

/-- **Theorem 4 (Boundary Atoms Trigger Concrete Zero/NULL Misinterpretation)**:
    Unboxing any boundary failure atom as `int` or `str` produces `misinterpretedZero`
    or `misinterpretedNull` respectively. -/
theorem boundaryAtom_unbox_misinterp {a : AtomName} (hb : isBoundaryAtom a = true) :
    unboxInt (.vAtom a) = .misinterpretedZero a ∧
    unboxHeapPtr (.vAtom a) = .misinterpretedNull a := by
  simp [unboxInt, unboxHeapPtr, hb]

/-- **Theorem 5 (Boundary Atoms Violate `NoNullZeroMisinterp` for `tInt` and `tStr`)**. -/
theorem boundaryAtom_not_safe_int_str {a : AtomName} (hb : isBoundaryAtom a = true) :
    ¬ NoNullZeroMisinterp (.vAtom a) .tInt ∧ ¬ NoNullZeroMisinterp (.vAtom a) .tStr := by
  constructor
  · intro h
    cases h with
    | sInt hunbox => simp [unboxInt, hb] at hunbox
  · intro h
    cases h with
    | sStr hunbox => simp [unboxHeapPtr, hb] at hunbox

/-! ## 8. Core Soundness Theorems for S86 `typesCompatFuel` / `typesCompat` -/

/-- **Theorem 6 (Strict Soundness of `typesCompatFuel` at Any Fuel)**:
    Whenever `typesCompatFuel fuel false got want = true`, every value of type `got`
    strictly inhabits `want` without any boundary coercion. -/
theorem typesCompatFuel_strict_sound :
    ∀ (fuel : Nat) (got want : Ty),
      typesCompatFuel fuel false got want = true →
      ∀ (v : Val), HasType v got → HasType v want := by
  intro fuel
  induction fuel with
  | zero =>
    intro got want h
    simp [typesCompatFuel] at h
  | succ fuel ih =>
    intro got want h v hv
    cases got with
    | tUnion gms =>
      simp only [typesCompatFuel, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        cases hv with
        | tUnion hmem hvm =>
          exact ih _ want (hcond.2 _ hmem) v hvm
      · cases h
    | tInt =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih .tInt w hgw v hv)
      | tInt => exact hv
      | _ => simp [typesCompatFuel] at h
    | tF64 =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih .tF64 w hgw v hv)
      | tF64 => exact hv
      | _ => simp [typesCompatFuel] at h
    | tBool =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih .tBool w hgw v hv)
      | tBool => exact hv
      | _ => simp [typesCompatFuel] at h
    | tStr =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih .tStr w hgw v hv)
      | tStr => exact hv
      | _ => simp [typesCompatFuel] at h
    | tUnit =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih .tUnit w hgw v hv)
      | tUnit => exact hv
      | _ => simp [typesCompatFuel] at h
    | tAtom a =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tAtom a) w hgw v hv)
      | tAtom b =>
        simp only [typesCompatFuel] at h
        have hab : a = b := eq_of_beq h
        subst hab
        exact hv
      | _ => simp [typesCompatFuel] at h
    | tTuple gs =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tTuple gs) w hgw v hv)
      | tTuple ws =>
        simp only [typesCompatFuel] at h
        have hlenGW := listCompat_length_eq h
        cases hv with
        | tTuple hlenV hallV =>
          refine HasType.tTuple (hlenV.trans hlenGW) ?_
          intro i h1 h2
          have h1g : i < gs.length := by omega
          have hi := listCompat_getElem h h1g h2
          exact ih gs[i] ws[i] hi _ (hallV i h1 h1g)
      | _ => simp [typesCompatFuel] at h
    | tArray ge =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tArray ge) w hgw v hv)
      | tArray we =>
        simp only [typesCompatFuel] at h
        cases hv with
        | tArray hallV =>
          exact HasType.tArray (fun elem helem => ih ge we h elem (hallV elem helem))
      | _ => simp [typesCompatFuel] at h
    | tMap gk gv =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tMap gk gv) w hgw v hv)
      | tMap wk wv =>
        simp only [typesCompatFuel, Bool.and_eq_true] at h
        cases hv with
        | tMap hkeys hvals =>
          exact HasType.tMap
            (fun p hp => ih gk wk h.1 p.1 (hkeys p hp))
            (fun p hp => ih gv wv h.2 p.2 (hvals p hp))
      | _ => simp [typesCompatFuel] at h
    | tStruct gnm gfs =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tStruct gnm gfs) w hgw v hv)
      | tStruct wnm wfs =>
        simp only [typesCompatFuel, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hnm, hfs⟩ := h
        subst hnm
        have hlenGW := fieldsCompat_length_eq hfs
        cases hv with
        | tStruct hlenV hnamesV htysV =>
          refine HasType.tStruct (hlenV.trans hlenGW) ?_ ?_
          · intro i h1 h2
            have h1g : i < gfs.length := by omega
            exact (hnamesV i h1 h1g).trans (fieldsCompat_getElem hfs h1g h2).1
          · intro i h1 h2
            have h1g : i < gfs.length := by omega
            exact ih gfs[i].2 wfs[i].2 (fieldsCompat_getElem hfs h1g h2).2 _ (htysV i h1 h1g)
      | _ => simp [typesCompatFuel] at h
    | tLambda gps gr =>
      cases want with
      | tUnion wms =>
        simp only [typesCompatFuel, List.any_eq_true] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact HasType.tUnion hw (ih (.tLambda gps gr) w hgw v hv)
      | tLambda wps wr =>
        simp only [typesCompatFuel, Bool.and_eq_true] at h
        obtain ⟨hParams, hRet⟩ := h
        have hlenWG := listCompat_length_eq hParams
        cases hv with
        | tLambda hlenP hContraP hRetP =>
          refine HasType.tLambda (hlenP.trans hlenWG.symm) ?_ ?_
          · intro i h1 h2
            have h1g : i < gps.length := by omega
            have hi := listCompat_getElem hParams h2 h1g
            exact SubTy.trans (SubTy.step hi) (hContraP i h1 h1g)
          · exact ih gr wr hRet _ hRetP
      | _ => simp [typesCompatFuel] at h

/-- **Theorem 7 (Semantic Soundness of `SubTy` Contravariant Closure)**:
    Every `SubTy g w` derivation preserves value typing (`HasType v g → HasType v w`),
    confirming semantic soundness of contravariant lambda parameter passing. -/
theorem subTy_sound {g w : Ty} (hs : SubTy g w) :
    ∀ (v : Val), HasType v g → HasType v w := by
  induction hs with
  | refl _ => intro v hv; exact hv
  | step h => exact typesCompatFuel_strict_sound _ _ _ h
  | trans _ _ ih1 ih2 => intro v hv; exact ih2 v (ih1 v hv)

/-- Helper: for any non-union `got`, `allowStrip` has no effect on `typesCompatFuel`. -/
theorem typesCompatFuel_not_union_strip_eq (fuel : Nat) (got want : Ty)
    (hnu : ∀ ms, got ≠ .tUnion ms) :
    typesCompatFuel fuel true got want = typesCompatFuel fuel false got want := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    cases got with
    | tUnion ms => exact False.elim (hnu ms rfl)
    | _ => cases want <;> rfl

/-- **Theorem 8 (Outermost Boundary-Coercion Soundness of `typesCompatFuel`)**:
    Whenever `typesCompatFuel fuel true got want = true`, every value `v` of type `got`
    that passes `coerceBoundary v = some v'` strictly inhabits `want`. -/
theorem typesCompatFuel_coerce_sound {fuel : Nat} {got want : Ty} {v v' : Val}
    (h : typesCompatFuel fuel true got want = true)
    (hv : HasType v got) (hc : coerceBoundary v = some v') :
    HasType v' want := by
  have heq : v' = v := coerceBoundary_some_eq hc
  subst heq
  cases fuel with
  | zero => simp [typesCompatFuel] at h
  | succ fuel =>
    cases got with
    | tUnion gms =>
      simp only [typesCompatFuel, ↓reduceIte] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.all_eq_true] at hcond
        cases hv with
        | tUnion hmem hvm =>
          exact typesCompatFuel_strict_sound fuel _ want (hcond.2 _ hmem) v' hvm
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        cases hv with
        | tUnion hmem hvm =>
          have hnb : isBoundaryAtomTy _ = false := coerceBoundary_some_not_boundaryTy hvm hc
          have hmemRem : _ ∈ stripBoundaryMembers gms :=
            mem_stripBoundaryMembers_iff.mpr ⟨hmem, hnb⟩
          exact typesCompatFuel_strict_sound fuel _ want (h.2 _ hmemRem) v' hvm
    | _ =>
      rw [typesCompatFuel_not_union_strip_eq (fuel + 1) _ want (by intro ms hne; cases hne)] at h
      exact typesCompatFuel_strict_sound (fuel + 1) _ want h v' hv

/-- **Theorem 9 (Top-Level Strict Soundness of `soundCompat`)**. -/
theorem soundCompat_sound {got want : Ty} {v : Val}
    (hc : soundCompat got want = true) (hv : HasType v got) :
    HasType v want :=
  typesCompatFuel_strict_sound _ got want hc v hv

/-- **Theorem 10 (Top-Level Outermost Boundary-Coercion Soundness of `coerceCompat`)**. -/
theorem coerceCompat_sound {got want : Ty} {v v' : Val}
    (hc : coerceCompat got want = true) (hv : HasType v got)
    (hb : coerceBoundary v = some v') :
    HasType v' want :=
  typesCompatFuel_coerce_sound hc hv hb

/-- **Theorem 11 (End-to-End NULL/0 Misinterpretation Prevention Under Coercion)**:
    Passing any argument approved by S86 `coerceCompat` through the outermost
    boundary guard `coerceBoundary` guarantees `NoNullZeroMisinterp v' want` at
    every nested tuple, array, map, struct, and lambda slot. -/
theorem coerceCompat_prevents_null_zero_misinterp {got want : Ty} {v v' : Val}
    (hc : coerceCompat got want = true) (hv : HasType v got)
    (hb : coerceBoundary v = some v') :
    NoNullZeroMisinterp v' want :=
  hasType_implies_noNullZeroMisinterp (coerceCompat_sound hc hv hb)

/-- **Theorem 12 (Strict Mode Prevents NULL/0 Misinterpretation Directly)**. -/
theorem soundCompat_prevents_null_zero_misinterp {got want : Ty} {v : Val}
    (hc : soundCompat got want = true) (hv : HasType v got) :
    NoNullZeroMisinterp v want :=
  hasType_implies_noNullZeroMisinterp (soundCompat_sound hc hv)

/-- **Theorem 13 (Monotonicity: Strict Compatibility Implies Coercion Compatibility)**:
    If `soundCompat got want = true`, then `coerceCompat got want = true`. -/
theorem soundCompat_implies_coerceCompat {got want : Ty}
    (h : soundCompat got want = true) : coerceCompat got want = true := by
  unfold soundCompat typesCompat at h
  unfold coerceCompat typesCompat
  cases got with
  | tUnion gms =>
    simp only [typesCompatFuel, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · rename_i hcond
      simp [hcond]
    · cases h
  | _ =>
    rw [typesCompatFuel_not_union_strip_eq _ _ want (by intro ms hne; cases hne)]
    exact h

/-- **Theorem 14 (Non-Union Coercion Collapse)**:
    Whenever `got` is not a top-level `tUnion`, `coerceCompat` and `soundCompat`
    are definitionally identical (`allowStrip` has zero effect on compound heads). -/
theorem coerceCompat_eq_soundCompat_of_not_union {got want : Ty}
    (hnu : ∀ ms, got ≠ .tUnion ms) :
    coerceCompat got want = soundCompat got want :=
  typesCompatFuel_not_union_strip_eq _ got want hnu

/-! ## 9. Compound-Argument Nested-Failure Rejection Theorems (S86) -/

/-- **Theorem 15 (Positive Outermost Boundary Stripping)**:
    For any of the 5 boundary failure atoms `a`, `int | #a` IS accepted as `int`
    under outermost `coerceCompat`, while REJECTED under strict `soundCompat`. -/
theorem outermost_boundary_strip_accepts_int {a : AtomName} (hb : isBoundaryAtom a = true) :
    coerceCompat (.tUnion [.tInt, .tAtom a]) .tInt = true ∧
    soundCompat (.tUnion [.tInt, .tAtom a]) .tInt = false := by
  constructor
  · simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel,
      stripBoundaryMembers, isBoundaryAtomTy, hb]
  · simp [soundCompat, typesCompat, tySize, tyListSize, typesCompatFuel]

/-- **Theorem 16 (Non-Boundary User Atoms Are Never Stripped)**:
    Even at the outermost boundary, `int | #user(id)` is REJECTED as `int` by `coerceCompat`. -/
theorem outermost_user_atom_never_stripped (id : Nat) :
    coerceCompat (.tUnion [.tInt, .tAtom (.user id)]) .tInt = false := by
  simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel,
    stripBoundaryMembers, isBoundaryAtomTy, isBoundaryAtom]

/-- **Theorem 17 (All-Boundary Union Rejected at Outermost Boundary)**:
    A union containing ONLY boundary failure atoms (`#outOfBounds | #notFound`)
    strips to `[]` and is REJECTED as `int` even under `coerceCompat`. -/
theorem all_boundary_union_rejected :
    coerceCompat (.tUnion [.tAtom .outOfBounds, .tAtom .notFound]) .tInt = false := by
  rfl

/-- **Theorem 18 (Tuple Nested Failure-Atom Rejection)**:
    For every atom `a` (including all 5 boundary failure atoms), `(int | #a, int)`
    is REJECTED as `(int, int)` even under outermost `coerceCompat`. -/
theorem tuple_nested_failure_rejected (a : AtomName) :
    coerceCompat (.tTuple [.tUnion [.tInt, .tAtom a], .tInt]) (.tTuple [.tInt, .tInt]) = false := by
  simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel, listCompat]

/-- **Theorem 19 (Array Nested Failure-Atom Rejection)**:
    For every atom `a`, `[int | #a]` is REJECTED as `[int]` even under `coerceCompat`. -/
theorem array_nested_failure_rejected (a : AtomName) :
    coerceCompat (.tArray (.tUnion [.tInt, .tAtom a])) (.tArray .tInt) = false := by
  simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel]

/-- **Theorem 20 (Map Value & Key Nested Failure-Atom Rejection)**:
    For every atom `a`, both `Map<str, int | #a>` vs `Map<str, int>`
    and `Map<int | #a, str>` vs `Map<int, str>` are REJECTED under `coerceCompat`. -/
theorem map_nested_failure_rejected (a : AtomName) :
    coerceCompat (.tMap .tStr (.tUnion [.tInt, .tAtom a])) (.tMap .tStr .tInt) = false ∧
    coerceCompat (.tMap (.tUnion [.tInt, .tAtom a]) .tStr) (.tMap .tInt .tStr) = false := by
  constructor <;> simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel]

/-- **Theorem 21 (Struct Field Nested Failure-Atom Rejection)**:
    For every struct ID `nm`, field ID `fid`, and atom `a`,
    `Struct nm { fid: int | #a }` is REJECTED as `Struct nm { fid: int }`. -/
theorem struct_nested_failure_rejected (nm fid : Nat) (a : AtomName) :
    coerceCompat
      (.tStruct nm [(fid, .tUnion [.tInt, .tAtom a])])
      (.tStruct nm [(fid, .tInt)]) = false := by
  simp [coerceCompat, typesCompat, tySize, tyListSize, tyFieldsSize, typesCompatFuel, fieldsCompat]

/-- **Theorem 22 (Lambda Return & Contravariant Parameter Nested Failure-Atom Rejection)**:
    For every atom `a`:
    1. Covariant return: `fn(int) -> (int | #a)` is REJECTED as `fn(int) -> int`.
    2. Contravariant param: `fn(int) -> int` is REJECTED as `fn(int | #a) -> int`. -/
theorem lambda_nested_failure_rejected (a : AtomName) :
    coerceCompat (.tLambda [.tInt] (.tUnion [.tInt, .tAtom a])) (.tLambda [.tInt] .tInt) = false ∧
    coerceCompat (.tLambda [.tInt] .tInt) (.tLambda [.tUnion [.tInt, .tAtom a]] .tInt) = false := by
  constructor <;> simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel, listCompat]

/-- **Theorem 23 (Double-Layer Outer + Inner Failure Rejection)**:
    Even when a compound argument is wrapped in an OUTER boundary failure union
    `([int | #aInner]) | #aOuter` passed where `[int]` is expected, stripping
    the outer `#aOuter` still resets `allowStrip := false` before checking `[int | #aInner]`
    against `[int]`, so the nested `#aInner` is REJECTED! -/
theorem double_layer_outer_and_inner_failure_rejected (aOuter aInner : AtomName) :
    coerceCompat
      (.tUnion [.tArray (.tUnion [.tInt, .tAtom aInner]), .tAtom aOuter])
      (.tArray .tInt) = false := by
  cases hb : isBoundaryAtom aOuter <;>
    simp [coerceCompat, typesCompat, tySize, tyListSize, typesCompatFuel,
      stripBoundaryMembers, isBoundaryAtomTy, hb]

/-- **Theorem 24 (Deeply Nested Compound Rejection: Struct of Array of Tuple)**:
    `Struct 1 { 0: [(str, int | #outOfBounds)] }` is REJECTED as
    `Struct 1 { 0: [(str, int)] }` under `coerceCompat`. -/
theorem deeply_nested_struct_array_tuple_rejected :
    coerceCompat
      (.tStruct 1 [(0, .tArray (.tTuple [.tStr, .tUnion [.tInt, .tAtom .outOfBounds]]))])
      (.tStruct 1 [(0, .tArray (.tTuple [.tStr, .tInt]))]) = false := by
  rfl

/-! ## 10. Negative-Control Refutation Theorems (`¬ ...`) Against Buggy Recursive Stripping -/

/-- **Negative Control 1 (Tuple Recursive Stripping Is Unsound)**:
    Proves `buggyTypesCompat true` erroneously accepts `(int | #outOfBounds, int)` as `(int, int)`,
    passes `(vAtom .outOfBounds, vInt 7)` unchanged through `coerceBoundary`, violates `HasType`,
    and triggers `unboxInt = .misinterpretedZero .outOfBounds`. -/
theorem refute_buggy_tuple_soundness :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        HasType v' want) := by
  intro hSound
  let got := Ty.tTuple [.tUnion [.tInt, .tAtom .outOfBounds], .tInt]
  let want := Ty.tTuple [.tInt, .tInt]
  let v := Val.vTuple [.vAtom .outOfBounds, .vInt 7]
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tTuple rfl ?_
    intro i h1 h2
    match i with
    | 0 => exact HasType.tUnion (by simp) (HasType.tAtom .outOfBounds)
    | 1 => exact HasType.tInt 7
  have hc : coerceBoundary v = some v := rfl
  have hBad : HasType (.vTuple [.vAtom .outOfBounds, .vInt 7]) (.tTuple [.tInt, .tInt]) :=
    hSound got want v v hBug hv hc
  cases hBad with
  | tTuple _ hall =>
    have h0 := hall 0 (by simp) (by simp)
    cases h0

/-- **Negative Control 2 (Array Recursive Stripping Is Unsound)**:
    Proves `buggyTypesCompat true` erroneously accepts `[int | #notFound]` as `[int]`,
    passing `[vAtom .notFound]` unchanged through `coerceBoundary` and breaking type safety. -/
theorem refute_buggy_array_soundness :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        HasType v' want) := by
  intro hSound
  let got := Ty.tArray (.tUnion [.tInt, .tAtom .notFound])
  let want := Ty.tArray .tInt
  let v := Val.vArray [.vAtom .notFound]
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tArray ?_
    intro elem helem
    simp at helem
    subst helem
    exact HasType.tUnion (by simp) (HasType.tAtom .notFound)
  have hc : coerceBoundary v = some v := rfl
  have hBad : HasType (.vArray [.vAtom .notFound]) (.tArray .tInt) :=
    hSound got want v v hBug hv hc
  cases hBad with
  | tArray hall =>
    have h0 := hall (.vAtom .notFound) (by simp)
    cases h0

/-- **Negative Control 3 (Map Recursive Stripping Is Unsound — NULL Pointer Misinterpretation)**:
    Proves `buggyTypesCompat true` erroneously accepts `Map<str, str | #empty>` as `Map<str, str>`,
    passing `[("k", vAtom .empty)]` unchanged through `coerceBoundary` and causing
    `unboxHeapPtr (.vAtom .empty) = .misinterpretedNull .empty`. -/
theorem refute_buggy_map_soundness :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        HasType v' want) := by
  intro hSound
  let got := Ty.tMap .tStr (.tUnion [.tStr, .tAtom .empty])
  let want := Ty.tMap .tStr .tStr
  let v := Val.vMap [(.vStr "k", .vAtom .empty)]
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tMap ?_ ?_
    · intro p hp
      simp at hp
      subst hp
      exact HasType.tStr "k"
    · intro p hp
      simp at hp
      subst hp
      exact HasType.tUnion (by simp) (HasType.tAtom .empty)
  have hc : coerceBoundary v = some v := rfl
  have hBad : HasType (.vMap [(.vStr "k", .vAtom .empty)]) (.tMap .tStr .tStr) :=
    hSound got want v v hBug hv hc
  cases hBad with
  | tMap _ hvals =>
    have h0 := hvals (.vStr "k", .vAtom .empty) (by simp)
    cases h0

/-- **Negative Control 4 (Struct Recursive Stripping Is Unsound)**:
    Proves `buggyTypesCompat true` erroneously accepts `Struct 42 { 0: int | #divByZero }`
    as `Struct 42 { 0: int }`, passing `{ 0 := vAtom .divByZero }` unchanged through
    `coerceBoundary` and breaking type safety. -/
theorem refute_buggy_struct_soundness :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        HasType v' want) := by
  intro hSound
  let got := Ty.tStruct 42 [(0, .tUnion [.tInt, .tAtom .divByZero])]
  let want := Ty.tStruct 42 [(0, .tInt)]
  let v := Val.vStruct 42 [(0, .vAtom .divByZero)]
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tStruct rfl ?_ ?_
    · intro i h1 h2
      match i with
      | 0 => rfl
    · intro i h1 h2
      match i with
      | 0 => exact HasType.tUnion (by simp) (HasType.tAtom .divByZero)
  have hc : coerceBoundary v = some v := rfl
  have hBad : HasType (.vStruct 42 [(0, .vAtom .divByZero)]) (.tStruct 42 [(0, .tInt)]) :=
    hSound got want v v hBug hv hc
  cases hBad with
  | tStruct _ _ htys =>
    have h0 := htys 0 (by simp) (by simp)
    cases h0

/-- **Negative Control 5 (Lambda Return Recursive Stripping Is Unsound)**:
    Proves `buggyTypesCompat true` erroneously accepts `fn(int) -> (int | #none)`
    as `fn(int) -> int`, passing a closure returning `vAtom .none` unchanged through
    `coerceBoundary` and breaking return-type soundness. -/
theorem refute_buggy_lambda_soundness :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        HasType v' want) := by
  intro hSound
  let got := Ty.tLambda [.tInt] (.tUnion [.tInt, .tAtom .none])
  let want := Ty.tLambda [.tInt] .tInt
  let v := Val.vLambda [.tInt] (.vAtom .none)
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tLambda rfl ?_ (HasType.tUnion (by simp) (HasType.tAtom .none))
    intro i h1 h2
    match i with
    | 0 => exact SubTy.refl .tInt
  have hc : coerceBoundary v = some v := rfl
  have hBad : HasType (.vLambda [.tInt] (.vAtom .none)) (.tLambda [.tInt] .tInt) :=
    hSound got want v v hBug hv hc
  cases hBad with
  | tLambda _ _ hRet =>
    cases hRet

/-- **Negative Control 6 (Buggy Recursive Stripping Causes Concrete NULL/0 Misinterpretation)**:
    Directly refutes `NoNullZeroMisinterp` preservation for `buggyTypesCompat true`. -/
theorem refute_buggy_prevents_null_zero_misinterp :
    ¬ (∀ got want v v',
        buggyTypesCompat true got want = true →
        HasType v got →
        coerceBoundary v = some v' →
        NoNullZeroMisinterp v' want) := by
  intro hSafe
  let got := Ty.tTuple [.tUnion [.tInt, .tAtom .outOfBounds], .tStr]
  let want := Ty.tTuple [.tInt, .tStr]
  let v := Val.vTuple [.vAtom .outOfBounds, .vStr "ok"]
  have hBug : buggyTypesCompat true got want = true := rfl
  have hv : HasType v got := by
    refine HasType.tTuple rfl ?_
    intro i h1 h2
    match i with
    | 0 => exact HasType.tUnion (by simp) (HasType.tAtom .outOfBounds)
    | 1 => exact HasType.tStr "ok"
  have hc : coerceBoundary v = some v := rfl
  have hBad : NoNullZeroMisinterp (.vTuple [.vAtom .outOfBounds, .vStr "ok"]) (.tTuple [.tInt, .tStr]) :=
    hSafe got want v v hBug hv hc
  cases hBad with
  | sTuple _ hall =>
    have h0 := hall 0 (by simp) (by simp)
    exact (boundaryAtom_not_safe_int_str isBoundaryAtom_outOfBounds).1 h0

/-! ## 11. Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: Outermost `int | #outOfBounds` IS accepted as `int` under `coerceCompat`. -/
theorem witness_outermost_int_oob_accepted :
    coerceCompat (.tUnion [.tInt, .tAtom .outOfBounds]) .tInt = true := by
  rfl

/-- Witness 2: Strict `soundCompat` rejects `int | #outOfBounds` as `int`. -/
theorem witness_strict_int_oob_rejected :
    soundCompat (.tUnion [.tInt, .tAtom .outOfBounds]) .tInt = false := by
  rfl

/-- Witness 3: Fixed `coerceCompat` rejects nested tuple `(int | #outOfBounds, int)` as `(int, int)`. -/
theorem witness_fixed_rejects_tuple_oob :
    coerceCompat
      (.tTuple [.tUnion [.tInt, .tAtom .outOfBounds], .tInt])
      (.tTuple [.tInt, .tInt]) = false := by
  rfl

/-- Witness 4: Buggy `buggyTypesCompat` erroneously accepts `(int | #outOfBounds, int)` as `(int, int)`. -/
theorem witness_buggy_accepts_tuple_oob :
    buggyTypesCompat true
      (.tTuple [.tUnion [.tInt, .tAtom .outOfBounds], .tInt])
      (.tTuple [.tInt, .tInt]) = true := by
  rfl

/-- Witness 5: Fixed `coerceCompat` rejects `[int | #notFound]` as `[int]`. -/
theorem witness_fixed_rejects_array_notFound :
    coerceCompat (.tArray (.tUnion [.tInt, .tAtom .notFound])) (.tArray .tInt) = false := by
  rfl

/-- Witness 6: Fixed `coerceCompat` rejects `Map<str, str | #empty>` as `Map<str, str>`. -/
theorem witness_fixed_rejects_map_empty :
    coerceCompat
      (.tMap .tStr (.tUnion [.tStr, .tAtom .empty]))
      (.tMap .tStr .tStr) = false := by
  rfl

/-- Witness 7: Fixed `coerceCompat` rejects `Struct 7 { 0: int | #divByZero }` as `Struct 7 { 0: int }`. -/
theorem witness_fixed_rejects_struct_divByZero :
    coerceCompat
      (.tStruct 7 [(0, .tUnion [.tInt, .tAtom .divByZero])])
      (.tStruct 7 [(0, .tInt)]) = false := by
  rfl

/-- Witness 8: Fixed `coerceCompat` rejects `fn(int) -> (int | #none)` as `fn(int) -> int`. -/
theorem witness_fixed_rejects_lambda_none :
    coerceCompat
      (.tLambda [.tInt] (.tUnion [.tInt, .tAtom .none]))
      (.tLambda [.tInt] .tInt) = false := by
  rfl

/-- Witness 9: Unboxing `#outOfBounds` as `int` produces concrete `.misinterpretedZero`. -/
theorem witness_unbox_int_oob_zero :
    unboxInt (.vAtom .outOfBounds) = .misinterpretedZero .outOfBounds := by
  rfl

/-- Witness 10: Unboxing `#empty` as heap `str` pointer produces concrete `.misinterpretedNull`. -/
theorem witness_unbox_ptr_empty_null :
    unboxHeapPtr (.vAtom .empty) = .misinterpretedNull .empty := by
  rfl

/-- Witness 11: Non-boundary user atom `#user(99)` is NEVER stripped at outermost boundary. -/
theorem witness_user_atom_not_stripped :
    coerceCompat (.tUnion [.tInt, .tAtom (.user 99)]) .tInt = false := by
  rfl

/-- Witness 12: Coercing a tuple carrying `#outOfBounds` passes it straight through (`some`),
    explaining why outer boundary coercion cannot rescue inner failure atoms. -/
theorem witness_coerceBoundary_passes_compound_unchanged :
    coerceBoundary (.vTuple [.vAtom .outOfBounds, .vInt 7]) =
      some (.vTuple [.vAtom .outOfBounds, .vInt 7]) := by
  rfl

/-! ## 12. Master Soundness Theorem (CLAUDE_AUDIT S86) -/

/-- **Master Theorem (`master_nested_failure_arg_reject_soundness`)**:
    Bundles the complete CLAUDE_AUDIT S86 soundness proof suite:
    1. Strict `soundCompat` preserves typing and prevents NULL/0 misinterpretation.
    2. Outermost `coerceCompat` preserves typing and prevents NULL/0 misinterpretation
       for every argument passing `coerceBoundary`.
    3. All 5 compound argument constructors (tuple, array, map, struct, lambda)
       strictly reject nested boundary failure atoms even under `coerceCompat`.
    4. Buggy pre-S86 recursive stripping (`buggyTypesCompat`) is refuted for all 5
       compound constructors and violates NULL/0 misinterpretation immunity. -/
theorem master_nested_failure_arg_reject_soundness :
    (∀ got want v,
      soundCompat got want = true → HasType v got →
        HasType v want ∧ NoNullZeroMisinterp v want) ∧
    (∀ got want v v',
      coerceCompat got want = true → HasType v got → coerceBoundary v = some v' →
        HasType v' want ∧ NoNullZeroMisinterp v' want) ∧
    (∀ a,
      coerceCompat (.tTuple [.tUnion [.tInt, .tAtom a], .tInt]) (.tTuple [.tInt, .tInt]) = false ∧
      coerceCompat (.tArray (.tUnion [.tInt, .tAtom a])) (.tArray .tInt) = false ∧
      coerceCompat (.tMap .tStr (.tUnion [.tInt, .tAtom a])) (.tMap .tStr .tInt) = false ∧
      coerceCompat (.tStruct 1 [(0, .tUnion [.tInt, .tAtom a])]) (.tStruct 1 [(0, .tInt)]) = false ∧
      coerceCompat (.tLambda [.tInt] (.tUnion [.tInt, .tAtom a])) (.tLambda [.tInt] .tInt) = false) ∧
    (¬ ∀ got want v v',
      buggyTypesCompat true got want = true → HasType v got → coerceBoundary v = some v' →
        HasType v' want) ∧
    (¬ ∀ got want v v',
      buggyTypesCompat true got want = true → HasType v got → coerceBoundary v = some v' →
        NoNullZeroMisinterp v' want) := by
  refine ⟨?_, ?_, ?_, refute_buggy_tuple_soundness, refute_buggy_prevents_null_zero_misinterp⟩
  · intro got want v hc hv
    have ht := soundCompat_sound hc hv
    exact ⟨ht, hasType_implies_noNullZeroMisinterp ht⟩
  · intro got want v v' hc hv hb
    have ht := coerceCompat_sound hc hv hb
    exact ⟨ht, hasType_implies_noNullZeroMisinterp ht⟩
  · intro a
    exact ⟨tuple_nested_failure_rejected a,
           array_nested_failure_rejected a,
           (map_nested_failure_rejected a).1,
           struct_nested_failure_rejected 1 0 a,
           (lambda_nested_failure_rejected a).1⟩

end NestedFailureArgRejectSound
