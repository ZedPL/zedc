/-
  Wave 80 — Audit S86 & S90: Soundness of Compound-Argument Failure-Atom Preservation (`S86`)
  and Canonical Recursive Union-Tag Key Injectivity (`S90`)
  (`verify/lean/AuditS86S90UnionTagSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero escape hatches):
  - Mirrors `zed/selfhost/stage1_driver/lower_call_typecheck.zed` (`types_compat_d`,
    `atom_compat_d`, `type_list_compat_d`, `struct_compat_d`, `record_to_record_compat_d`),
    `zed/selfhost/stage1_driver/lower_union.zed` (`s1_non_atom_tag_key_env`,
    `s1_non_atom_tag_id_env`, `s1_union_multi_non_atom`; former helper s1_canon_ty_d was removed), `zed/selfhost/stage1_driver/s1_types.zed`
    (`atom_tag_id` 31-bit FNV-1a), and `zed/selfhost/stage1_driver/lower_is.zed` (`emit_type_test`).
  - Proves `S86`:
    * `typesCompat_false_sound`: strict compatibility (`allowStripBnd = false`) preserves runtime
      inhabitance `HasType env v got → HasType env v want` for all values by structural induction.
    * `typesCompat_true_boundary_sound`: outermost boundary-stripping (`allowStripBnd = true`)
      is sound with respect to call-boundary unwrapping `unwrapBoundary` because every recursive
      descent into compound types (`array`, `set`, `map`, `tuple`, `record`, `struct`, `atomVal`)
      strictly resets `allowStripBnd := false`.
    * `s86_*_forbids_nested_strip` & `s86_double_layer_outer_and_inner_rejected`: proves nested
      boundary failure atoms inside tuples, arrays, maps, sets, records, structs, and atom
      payloads are never stripped, even when an outermost union also carries a boundary failure.
    * Negative controls `CE_S86_1`..`CE_S86_4`: proves the pre-S86 recursive-stripping bug violates
      type safety with concrete runtime counterexample values that bypass `unwrapBoundary`.
  - Proves `S90`:
    * `canonToks_prefix_free` & `canonToks_injective`: proves canonical recursive tag-key
      serialization is prefix-free and globally injective across ALL `S1Type` trees of arbitrary
      depth by mutual structural induction.
    * `s1CanonToksD_eq_canonToks`, `s1CanonToksD_injective_of_depth`, `s1NonAtomTagKeyToks_injective`,
      `s1UnionMultiNonAtom_sound`: proves depth-bounded canonicalization is exact when
      `typeDepth t ≤ d`, preserves alias equivalence, and forces multi-non-atom tagged unions.
    * `atomTagId_pos_and_bounded`: proves Zed's 31-bit FNV-1a `atom_tag_id` always lies in
      `[1, 2147483647]` for every non-empty key (never colliding with the untagged sentinel `0`).
    * Concrete S90 distinctness theorems: `[int]` vs `[f64]`, `[int]` vs `[Utf8String]`,
      `(int, int)` vs `(Utf8String, int)`, `Map(int, Utf8String)` vs `Map(Utf8String, int)`,
      `Set(int)` vs `Set(f64)`, `{x: int}` vs `{x: Utf8String}`, `(int) -> int` vs
      `(Utf8String) -> int`, and alias-expanded `[Num]` vs `[Txt]` all receive distinct canonical
      keys and distinct positive 31-bit FNV-1a runtime tags.
    * `lowerIsDispatch_sound`: proves runtime `is`-test dispatch is sound and complete whenever
      runtime tags are injective on the union's non-atom keys.
    * Negative controls `CE_S90_1`..`CE_S90_5`: proves soundness breaks under the pre-S90
      type-erasing keys (`"__na_array"`, `"__na_tuple:2"`, `"__na_map"`), under an insufficient
      depth budget (`d < typeDepth t`), or under a colliding runtime hash function.
-/
namespace AuditS86S90UnionTagSound

/-! ## 1. `S1Type` AST, Boundary Atoms, Structural Depth & Alias Expansion -/

inductive S1Type where
  | tInt
  | tF64
  | tFloatW (w : String)
  | tRat
  | tBool
  | tStr
  | tBytes
  | tUnit
  | tMainArgs
  | tStruct (name : String)
  | tRecord (fields : List (String × S1Type))
  | tTuple (elems : List S1Type)
  | tArray (elem : S1Type)
  | tMap (key : S1Type) (val : S1Type)
  | tSet (elem : S1Type)
  | tISet
  | tZSet
  | tFn (params : List S1Type) (ret : S1Type)
  | tAtom (name : String)
  | tAtomVal (name : String) (payload : S1Type)
  | tUnion (members : List S1Type)
  | tAlias (name : String)
  | tVoid
  | tAny

/-- Standard total-lookup / boundary failure atom names stripped only at outermost call boundaries. -/
def isBoundaryAtomName (a : String) : Bool :=
  a == "outOfBounds" || a == "notFound" || a == "empty" || a == "divByZero" || a == "none"

def isBoundaryAtom : S1Type → Bool
  | .tAtom a => isBoundaryAtomName a
  | _ => false

def isAtomVariant : S1Type → Bool
  | .tAtom _ => true
  | .tAtomVal _ _ => true
  | _ => false

/-- Returns `true` iff `t` is a concrete non-atom type eligible for a non-atom union tag key. -/
def isNonAtomTagTarget : S1Type → Bool
  | .tAtom _ | .tAtomVal _ _ | .tUnion _ | .tAlias _ | .tVoid | .tAny => false
  | _ => true

/- Structural nesting depth of an `S1Type` tree (used to state exact depth-budget preconditions). -/
mutual
  def typeDepth : S1Type → Nat
    | .tInt | .tF64 | .tFloatW _ | .tRat | .tBool | .tStr | .tBytes
    | .tUnit | .tMainArgs | .tStruct _ | .tISet | .tZSet | .tAtom _
    | .tAlias _ | .tVoid | .tAny => 1
    | .tArray e => typeDepth e + 1
    | .tSet e => typeDepth e + 1
    | .tAtomVal _ p => typeDepth p + 1
    | .tMap k v => Nat.max (typeDepth k) (typeDepth v) + 1
    | .tTuple ts => typeDepthList ts + 1
    | .tUnion ms => typeDepthList ms + 1
    | .tRecord fs => typeDepthFields fs + 1
    | .tFn ps r => Nat.max (typeDepthList ps) (typeDepth r) + 1

  def typeDepthList : List S1Type → Nat
    | [] => 0
    | t :: ts => Nat.max (typeDepth t) (typeDepthList ts)

  def typeDepthFields : List (String × S1Type) → Nat
    | [] => 0
    | (_, t) :: fs => Nat.max (typeDepth t) (typeDepthFields fs)
end

abbrev AliasEnv := String → Option S1Type

/-- Iterative fuel-bounded outer alias expansion, mirroring `s1_expand_alias`. -/
def expandAliasFuel (al : AliasEnv) : Nat → S1Type → S1Type
  | 0, t => t
  | fuel + 1, .tAlias nm =>
      match al nm with
      | some next => expandAliasFuel al fuel next
      | none => .tAlias nm
  | _ + 1, t => t

def expandAlias (al : AliasEnv) (t : S1Type) : S1Type :=
  expandAliasFuel al 8 t

theorem expandAlias_non_alias (al : AliasEnv) (t : S1Type) (h : ∀ nm, t ≠ .tAlias nm) :
    expandAlias al t = t := by
  cases t <;> simp [expandAlias, expandAliasFuel]
  exact absurd rfl (h _)

/-! ## 2. Runtime Values, Typed Inhabitance (`HasType`) & Call-Boundary Unwrapping -/

abbrev StructEnv := String → Option (List (String × S1Type))

inductive Val where
  | vInt (n : Int)
  | vF64 (bits : Nat)
  | vFloatW (w : String) (bits : Nat)
  | vRat (num : Int) (den : Nat)
  | vBool (b : Bool)
  | vStr (s : String)
  | vBytes (bs : List Nat)
  | vUnit
  | vMainArgs
  | vISet (elems : List Int)
  | vZSet (entries : List (Int × Int))
  | vAtom (name : String)
  | vAtomVal (name : String) (payload : Val)
  | vArray (elems : List Val)
  | vSet (elems : List Val)
  | vMap (entries : List (Val × Val))
  | vTuple (elems : List Val)
  | vRecord (fields : List (String × Val))
  | vStruct (name : String) (fields : List (String × Val))
  | vFn (id : Nat)

/-- Lookup a field value by name in a runtime record/struct field list. -/
def lookupFieldVal (nm : String) : List (String × Val) → Option Val
  | [] => none
  | (k, v) :: rest => if k == nm then some v else lookupFieldVal nm rest

/-- Lookup a field type by name in a record/struct type field list. -/
def lookupFieldTy (nm : String) : List (String × S1Type) → Option S1Type
  | [] => none
  | (k, t) :: rest => if k == nm then some t else lookupFieldTy nm rest

theorem lookupFieldTy_mem {nm : String} {t : S1Type} {fts : List (String × S1Type)}
    (h : lookupFieldTy nm fts = some t) : (nm, t) ∈ fts := by
  induction fts with
  | nil => simp [lookupFieldTy] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, kt⟩
      simp only [lookupFieldTy] at h
      by_cases hk : (k == nm) = true
      · simp only [hk, ↓reduceIte, Option.some.injEq] at h
        have hknm : k = nm := by simpa [beq_iff_eq] using hk
        subst hknm; subst h
        exact List.mem_cons_self
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

/-- Runtime value typing relation `HasType env v t` (strictly positive; zero nested inductives). -/
inductive HasType (env : StructEnv) : Val → S1Type → Prop where
  | any (v : Val) : HasType env v .tAny
  | int (n : Int) : HasType env (.vInt n) .tInt
  | f64 (bits : Nat) : HasType env (.vF64 bits) .tF64
  | floatW (w : String) (bits : Nat) : HasType env (.vFloatW w bits) (.tFloatW w)
  | rat (num : Int) (den : Nat) : HasType env (.vRat num den) .tRat
  | bool (b : Bool) : HasType env (.vBool b) .tBool
  | str (s : String) : HasType env (.vStr s) .tStr
  | bytes (bs : List Nat) : HasType env (.vBytes bs) .tBytes
  | unit : HasType env .vUnit .tUnit
  | mainArgs : HasType env .vMainArgs .tMainArgs
  | iset (xs : List Int) : HasType env (.vISet xs) .tISet
  | zset (xs : List (Int × Int)) : HasType env (.vZSet xs) .tZSet
  | atom (a : String) : HasType env (.vAtom a) (.tAtom a)
  | atomVal (a : String) (v : Val) (t : S1Type) :
      HasType env v t → HasType env (.vAtomVal a v) (.tAtomVal a t)
  | array (vs : List Val) (e : S1Type) :
      (∀ v, v ∈ vs → HasType env v e) → HasType env (.vArray vs) (.tArray e)
  | set (vs : List Val) (e : S1Type) :
      (∀ v, v ∈ vs → HasType env v e) → HasType env (.vSet vs) (.tSet e)
  | map (kvs : List (Val × Val)) (kt vt : S1Type) :
      (∀ kv, kv ∈ kvs → HasType env kv.1 kt) →
      (∀ kv, kv ∈ kvs → HasType env kv.2 vt) →
      HasType env (.vMap kvs) (.tMap kt vt)
  | tuple (vs : List Val) (ts : List S1Type) :
      vs.length = ts.length →
      (∀ (i : Nat) (hv : i < vs.length) (ht : i < ts.length), HasType env vs[i] ts[i]) →
      HasType env (.vTuple vs) (.tTuple ts)
  | record (fvs : List (String × Val)) (fts : List (String × S1Type)) :
      (∀ nm ft, (nm, ft) ∈ fts → ∃ fv, lookupFieldVal nm fvs = some fv) →
      (∀ nm ft fv, (nm, ft) ∈ fts → lookupFieldVal nm fvs = some fv → HasType env fv ft) →
      HasType env (.vRecord fvs) (.tRecord fts)
  | structAsRecord (sn : String) (fvs : List (String × Val)) (fts : List (String × S1Type)) :
      (∀ nm ft, (nm, ft) ∈ fts → ∃ fv, lookupFieldVal nm fvs = some fv) →
      (∀ nm ft fv, (nm, ft) ∈ fts → lookupFieldVal nm fvs = some fv → HasType env fv ft) →
      HasType env (.vStruct sn fvs) (.tRecord fts)
  | structVal (sn : String) (fvs : List (String × Val)) (sfts : List (String × S1Type)) :
      env sn = some sfts →
      (∀ nm ft, (nm, ft) ∈ sfts → ∃ fv, lookupFieldVal nm fvs = some fv) →
      (∀ nm ft fv, (nm, ft) ∈ sfts → lookupFieldVal nm fvs = some fv → HasType env fv ft) →
      HasType env (.vStruct sn fvs) (.tStruct sn)
  | fnVal (id : Nat) (ps : List S1Type) (r : S1Type) :
      HasType env (.vFn id) (.tFn ps r)
  | unionMem (v : Val) (m : S1Type) (ms : List S1Type) :
      m ∈ ms → HasType env v m → HasType env v (.tUnion ms)

/--
  Call-boundary runtime failure-atom unwrapping (`unwrapBoundary`):
  intercepts ONLY an outermost boundary failure atom (`#outOfBounds`, `#notFound`, `#empty`,
  `#divByZero`, `#none`) for early-return propagation; passes every non-boundary or compound
  value untouched to the callee.
-/
def unwrapBoundary : Val → Option Val
  | .vAtom a => if isBoundaryAtomName a then none else some (.vAtom a)
  | v => some v

theorem unwrapBoundary_some_eq {v v' : Val} (h : unwrapBoundary v = some v') : v' = v := by
  cases v with
  | vAtom a =>
      simp [unwrapBoundary] at h
      exact h.2.symm
  | _ => simp [unwrapBoundary] at h; exact h.symm

theorem unwrapBoundary_tuple_some (vs : List Val) :
    unwrapBoundary (.vTuple vs) = some (.vTuple vs) := rfl

theorem unwrapBoundary_array_some (vs : List Val) :
    unwrapBoundary (.vArray vs) = some (.vArray vs) := rfl

theorem unwrapBoundary_map_some (kvs : List (Val × Val)) :
    unwrapBoundary (.vMap kvs) = some (.vMap kvs) := rfl

theorem unwrapBoundary_set_some (vs : List Val) :
    unwrapBoundary (.vSet vs) = some (.vSet vs) := rfl

theorem unwrapBoundary_record_some (fvs : List (String × Val)) :
    unwrapBoundary (.vRecord fvs) = some (.vRecord fvs) := rfl

theorem unwrapBoundary_struct_some (sn : String) (fvs : List (String × Val)) :
    unwrapBoundary (.vStruct sn fvs) = some (.vStruct sn fvs) := rfl

theorem unwrapBoundary_atomVal_some (a : String) (v : Val) :
    unwrapBoundary (.vAtomVal a v) = some (.vAtomVal a v) := rfl

theorem unwrapBoundary_boundary_atom_none (a : String) (h : isBoundaryAtomName a = true) :
    unwrapBoundary (.vAtom a) = none := by
  simp [unwrapBoundary, h]

/-! ## 3. S86 Compound-Argument Failure-Atom Preservation (`TypesCompat`) -/

/-- Removes boundary failure atoms from an outermost union member list. -/
def stripBoundaryMembers (ms : List S1Type) : List S1Type :=
  ms.filter (fun m => !isBoundaryAtom m)

theorem mem_stripBoundaryMembers {m : S1Type} {ms : List S1Type} :
    m ∈ stripBoundaryMembers ms ↔ m ∈ ms ∧ isBoundaryAtom m = false := by
  simp [stripBoundaryMembers]

/--
  Fixed S86 type-compatibility relation `TypesCompat env allowStripBnd got want`:
  - Mirrors `types_compat_d` in `zed/selfhost/stage1_driver/lower_call_typecheck.zed` after S86.
  - `allowStripBnd = true` may ONLY strip boundary failure atoms at the outermost `unionStrip`
    rule, and every recursive step into ANY compound constructor (`array`, `set`, `map`, `tuple`,
    `record`, `structToRecord`, `atomVal`, `unionLeft`, `unionRight`) strictly passes `false`.
-/
inductive TypesCompat (env : StructEnv) : Bool → S1Type → S1Type → Prop where
  | refl (b : Bool) (t : S1Type) : TypesCompat env b t t
  | toAny (b : Bool) (g : S1Type) : TypesCompat env b g .tAny
  | array (b : Bool) (ge we : S1Type) :
      TypesCompat env false ge we →
      TypesCompat env b (.tArray ge) (.tArray we)
  | set (b : Bool) (ge we : S1Type) :
      TypesCompat env false ge we →
      TypesCompat env b (.tSet ge) (.tSet we)
  | map (b : Bool) (gk gv wk wv : S1Type) :
      TypesCompat env false gk wk →
      TypesCompat env false gv wv →
      TypesCompat env b (.tMap gk gv) (.tMap wk wv)
  | tuple (b : Bool) (gs ws : List S1Type) :
      gs.length = ws.length →
      (∀ (i : Nat) (hg : i < gs.length) (hw : i < ws.length), TypesCompat env false gs[i] ws[i]) →
      TypesCompat env b (.tTuple gs) (.tTuple ws)
  | record (b : Bool) (gfs wfs : List (String × S1Type)) :
      (∀ nm wt, (nm, wt) ∈ wfs → ∃ gt, lookupFieldTy nm gfs = some gt) →
      (∀ nm wt gt, (nm, wt) ∈ wfs → lookupFieldTy nm gfs = some gt → TypesCompat env false gt wt) →
      TypesCompat env b (.tRecord gfs) (.tRecord wfs)
  | structToRecord (b : Bool) (sn : String) (sfts wfs : List (String × S1Type)) :
      env sn = some sfts →
      (∀ nm wt, (nm, wt) ∈ wfs → ∃ gt, lookupFieldTy nm sfts = some gt) →
      (∀ nm wt gt, (nm, wt) ∈ wfs → lookupFieldTy nm sfts = some gt → TypesCompat env false gt wt) →
      TypesCompat env b (.tStruct sn) (.tRecord wfs)
  | atomVal (b : Bool) (a : String) (gp wp : S1Type) :
      TypesCompat env false gp wp →
      TypesCompat env b (.tAtomVal a gp) (.tAtomVal a wp)
  | unionRight (b : Bool) (g m : S1Type) (wms : List S1Type) :
      m ∈ wms →
      TypesCompat env false g m →
      TypesCompat env b g (.tUnion wms)
  | unionLeft (b : Bool) (gms : List S1Type) (w : S1Type) :
      (∀ gm, gm ∈ gms → TypesCompat env false gm w) →
      TypesCompat env b (.tUnion gms) w
  | unionStrip (gms : List S1Type) (w : S1Type) :
      stripBoundaryMembers gms ≠ [] →
      (∀ gm, gm ∈ stripBoundaryMembers gms → TypesCompat env false gm w) →
      TypesCompat env true (.tUnion gms) w

/-- Helper: lift `HasType env v w` into the boundary-unwrapping disjunction. -/
private theorem unwrap_or_hasType {env : StructEnv} {v : Val} {w : S1Type}
    (hvw : HasType env v w) :
    unwrapBoundary v = none ∨ (unwrapBoundary v = some v ∧ HasType env v w) := by
  cases h : unwrapBoundary v with
  | none => exact Or.inl rfl
  | some v' =>
      have hv' : v' = v := unwrapBoundary_some_eq h
      subst hv'
      exact Or.inr ⟨rfl, hvw⟩

/-- Mutual induction proving both strict subtyping soundness and outermost boundary soundness. -/
private theorem typesCompat_sound_aux {env : StructEnv} {b : Bool} {g w : S1Type}
    (hc : TypesCompat env b g w) :
    (b = false → ∀ v, HasType env v g → HasType env v w) ∧
    (b = true → ∀ v, HasType env v g →
      unwrapBoundary v = none ∨ (unwrapBoundary v = some v ∧ HasType env v w)) := by
  induction hc with
  | refl _ _ =>
      exact ⟨fun _ _ hv => hv, fun _ _ hv => unwrap_or_hasType hv⟩
  | toAny _ _ =>
      exact ⟨fun _ v _ => HasType.any v, fun _ v _ => unwrap_or_hasType (HasType.any v)⟩
  | array _ ge we _ ih =>
      have hElem : ∀ v, HasType env v ge → HasType env v we := ih.1 rfl
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | array vs _ hvs => exact HasType.array vs we (fun x hx => hElem x (hvs x hx))
      · cases hv with
        | array vs _ hvs =>
            exact Or.inr ⟨rfl, HasType.array vs we (fun x hx => hElem x (hvs x hx))⟩
  | set _ ge we _ ih =>
      have hElem : ∀ v, HasType env v ge → HasType env v we := ih.1 rfl
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | set vs _ hvs => exact HasType.set vs we (fun x hx => hElem x (hvs x hx))
      · cases hv with
        | set vs _ hvs =>
            exact Or.inr ⟨rfl, HasType.set vs we (fun x hx => hElem x (hvs x hx))⟩
  | map _ gk gv wk wv _ _ ihk ihv =>
      have hK : ∀ v, HasType env v gk → HasType env v wk := ihk.1 rfl
      have hV : ∀ v, HasType env v gv → HasType env v wv := ihv.1 rfl
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | map kvs _ _ hk hv =>
            exact HasType.map kvs wk wv (fun kv hkv => hK kv.1 (hk kv hkv))
              (fun kv hkv => hV kv.2 (hv kv hkv))
      · cases hv with
        | map kvs _ _ hk hv =>
            exact Or.inr ⟨rfl, HasType.map kvs wk wv (fun kv hkv => hK kv.1 (hk kv hkv))
              (fun kv hkv => hV kv.2 (hv kv hkv))⟩
  | tuple _ gs ws hlen _ ih =>
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | tuple vs _ hvlen hvt =>
            refine HasType.tuple vs ws (hvlen.trans hlen) (fun i hvi hwi => ?_)
            have hgi : i < gs.length := hvlen ▸ hvi
            exact (ih i hgi hwi).1 rfl vs[i] (hvt i hvi hgi)
      · cases hv with
        | tuple vs _ hvlen hvt =>
            refine Or.inr ⟨rfl, HasType.tuple vs ws (hvlen.trans hlen) (fun i hvi hwi => ?_)⟩
            have hgi : i < gs.length := hvlen ▸ hvi
            exact (ih i hgi hwi).1 rfl vs[i] (hvt i hvi hgi)
  | record _ gfs wfs hex _ ih =>
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | record fvs _ hfvex hfvt =>
            refine HasType.record fvs wfs (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
        | structAsRecord sn fvs _ hfvex hfvt =>
            refine HasType.structAsRecord sn fvs wfs
              (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
      · cases hv with
        | record fvs _ hfvex hfvt =>
            refine Or.inr ⟨rfl, HasType.record fvs wfs
              (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)⟩
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
        | structAsRecord sn fvs _ hfvex hfvt =>
            refine Or.inr ⟨rfl, HasType.structAsRecord sn fvs wfs
              (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)⟩
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
  | structToRecord _ sn sfts wfs henv hex _ ih =>
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | structVal _ fvs sfts' henv' hfvex hfvt =>
            have heq : sfts' = sfts := by rw [henv'] at henv; cases henv; rfl
            subst heq
            refine HasType.structAsRecord sn fvs wfs
              (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
      · cases hv with
        | structVal _ fvs sfts' henv' hfvex hfvt =>
            have heq : sfts' = sfts := by rw [henv'] at henv; cases henv; rfl
            subst heq
            refine Or.inr ⟨rfl, HasType.structAsRecord sn fvs wfs
              (fun nm wt hwt => ?_) (fun nm wt fv hwt hlook => ?_)⟩
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact hfvex nm gt (lookupFieldTy_mem hgt)
            · obtain ⟨gt, hgt⟩ := hex nm wt hwt
              exact (ih nm wt gt hwt hgt).1 rfl fv (hfvt nm gt fv (lookupFieldTy_mem hgt) hlook)
  | atomVal _ a gp wp _ ih =>
      have hP : ∀ v, HasType env v gp → HasType env v wp := ih.1 rfl
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | atomVal _ pv _ hpv => exact HasType.atomVal a pv wp (hP pv hpv)
      · cases hv with
        | atomVal _ pv _ hpv => exact Or.inr ⟨rfl, HasType.atomVal a pv wp (hP pv hpv)⟩
  | unionRight _ g m wms hm _ ih =>
      have hM : ∀ v, HasType env v g → HasType env v m := ih.1 rfl
      exact ⟨fun _ v hv => HasType.unionMem v m wms hm (hM v hv),
             fun _ v hv => unwrap_or_hasType (HasType.unionMem v m wms hm (hM v hv))⟩
  | unionLeft _ gms w _ ih =>
      refine ⟨fun _ v hv => ?_, fun _ v hv => ?_⟩
      · cases hv with
        | unionMem _ m _ hm hvm => exact (ih m hm).1 rfl v hvm
      · cases hv with
        | unionMem _ m _ hm hvm => exact unwrap_or_hasType ((ih m hm).1 rfl v hvm)
  | unionStrip gms w _ _ ih =>
      refine ⟨(fun h => by cases h), fun _ v hv => ?_⟩
      cases hv with
      | unionMem _ m _ hm hvm =>
          cases hb : isBoundaryAtom m with
          | true =>
              cases m with
              | tAtom a =>
                  simp [isBoundaryAtom] at hb
                  cases hvm with
                  | atom => exact Or.inl (unwrapBoundary_boundary_atom_none a hb)
              | _ => simp [isBoundaryAtom] at hb
          | false =>
              have hmem : m ∈ stripBoundaryMembers gms :=
                mem_stripBoundaryMembers.mpr ⟨hm, hb⟩
              exact unwrap_or_hasType ((ih m hmem).1 rfl v hvm)

/-- **S86 Theorem 1 (Strict Subtyping Soundness)**:
    Under `allowStripBnd = false`, every runtime value inhabiting `got` inhabits `want`. -/
theorem typesCompat_false_sound {env : StructEnv} {got want : S1Type}
    (hc : TypesCompat env false got want) :
    ∀ v, HasType env v got → HasType env v want :=
  (typesCompat_sound_aux hc).1 rfl

/-- **S86 Theorem 2 (Outermost Boundary-Coercion Soundness)**:
    Under `allowStripBnd = true`, every runtime value inhabiting `got` is EITHER safely
    intercepted as a top-level boundary failure atom (`unwrapBoundary v = none`) OR passes
    through `unwrapBoundary` unchanged and inhabits `want`. -/
theorem typesCompat_true_boundary_sound {env : StructEnv} {got want : S1Type}
    (hc : TypesCompat env true got want) :
    ∀ v, HasType env v got →
      unwrapBoundary v = none ∨ (unwrapBoundary v = some v ∧ HasType env v want) :=
  (typesCompat_sound_aux hc).2 rfl

/-- **S86 Positive Theorem**: Outermost `int | #outOfBounds` IS compatible with `int` when
    `allowStripBnd = true`, because the call site wraps/propagates the top-level `#outOfBounds`. -/
theorem s86_outermost_boundary_allowed (env : StructEnv) :
    TypesCompat env true (.tUnion [.tInt, .tAtom "outOfBounds"]) .tInt := by
  apply TypesCompat.unionStrip
  · simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName]
  · intro gm hgm
    simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName] at hgm
    subst hgm
    exact TypesCompat.refl false .tInt

/-- **S86 Theorem 3 (Tuple Compound Failure-Atom Preservation)**:
    For ANY atom `a`, `(int, int | #a)` is NEVER compatible with `(int, int)` even with
    `allowStripBnd = true`. -/
theorem s86_tuple_forbids_nested_strip (env : StructEnv) (a : String) :
    ¬ TypesCompat env true (.tTuple [.tInt, .tUnion [.tInt, .tAtom a]]) (.tTuple [.tInt, .tInt]) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vTuple [.vInt 0, .vAtom a])
  have hgot : HasType env (.vTuple [.vInt 0, .vAtom a])
      (.tTuple [.tInt, .tUnion [.tInt, .tAtom a]]) := by
    apply HasType.tuple _ _ rfl
    intro i hv ht
    match i with
    | 0 => exact HasType.int 0
    | 1 => exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
    | n + 2 => exfalso; simp at hv; omega
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | tuple _ _ _ hvt =>
        have hatom := hvt 1 (by simp) (by simp)
        cases hatom

/-- **S86 Theorem 4 (Array Compound Failure-Atom Preservation)**:
    For ANY atom `a`, `[int | #a]` is NEVER compatible with `[int]` even with `allowStripBnd = true`. -/
theorem s86_array_forbids_nested_strip (env : StructEnv) (a : String) :
    ¬ TypesCompat env true (.tArray (.tUnion [.tInt, .tAtom a])) (.tArray .tInt) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vArray [.vAtom a])
  have hgot : HasType env (.vArray [.vAtom a]) (.tArray (.tUnion [.tInt, .tAtom a])) := by
    apply HasType.array
    intro v hv
    simp at hv
    subst hv
    exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | array _ _ hvs =>
        have hatom := hvs (.vAtom a) (by simp)
        cases hatom

/-- **S86 Theorem 5 (Map Value & Key Compound Failure-Atom Preservation)**:
    `Map(int, int | #a)` is NEVER compatible with `Map(int, int)`, and
    `Map(int | #a, int)` is NEVER compatible with `Map(int, int)`. -/
theorem s86_map_val_forbids_nested_strip (env : StructEnv) (a : String) :
    ¬ TypesCompat env true (.tMap .tInt (.tUnion [.tInt, .tAtom a])) (.tMap .tInt .tInt) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vMap [(.vInt 0, .vAtom a)])
  have hgot : HasType env (.vMap [(.vInt 0, .vAtom a)]) (.tMap .tInt (.tUnion [.tInt, .tAtom a])) := by
    apply HasType.map
    · intro kv hkv; simp at hkv; subst hkv; exact HasType.int 0
    · intro kv hkv; simp at hkv; subst hkv
      exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | map _ _ _ _ hv =>
        have hatom := hv (.vInt 0, .vAtom a) (by simp)
        cases hatom

theorem s86_map_key_forbids_nested_strip (env : StructEnv) (a : String) :
    ¬ TypesCompat env true (.tMap (.tUnion [.tInt, .tAtom a]) .tInt) (.tMap .tInt .tInt) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vMap [(.vAtom a, .vInt 0)])
  have hgot : HasType env (.vMap [(.vAtom a, .vInt 0)]) (.tMap (.tUnion [.tInt, .tAtom a]) .tInt) := by
    apply HasType.map
    · intro kv hkv; simp at hkv; subst hkv
      exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
    · intro kv hkv; simp at hkv; subst hkv; exact HasType.int 0
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | map _ _ _ hk _ =>
        have hatom := hk (.vAtom a, .vInt 0) (by simp)
        cases hatom

/-- **S86 Theorem 6 (Set Compound Failure-Atom Preservation)**. -/
theorem s86_set_forbids_nested_strip (env : StructEnv) (a : String) :
    ¬ TypesCompat env true (.tSet (.tUnion [.tInt, .tAtom a])) (.tSet .tInt) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vSet [.vAtom a])
  have hgot : HasType env (.vSet [.vAtom a]) (.tSet (.tUnion [.tInt, .tAtom a])) := by
    apply HasType.set
    intro v hv
    simp at hv
    subst hv
    exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | set _ _ hvs =>
        have hatom := hvs (.vAtom a) (by simp)
        cases hatom

/-- **S86 Theorem 7 (Record & Struct Compound Failure-Atom Preservation)**. -/
theorem s86_record_forbids_nested_strip (env : StructEnv) (fnm a : String) :
    ¬ TypesCompat env true (.tRecord [(fnm, .tUnion [.tInt, .tAtom a])]) (.tRecord [(fnm, .tInt)]) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vRecord [(fnm, .vAtom a)])
  have hgot : HasType env (.vRecord [(fnm, .vAtom a)])
      (.tRecord [(fnm, .tUnion [.tInt, .tAtom a])]) := by
    apply HasType.record
    · intro nm ft hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.vAtom a, by simp [lookupFieldVal]⟩
    · intro nm ft fv hmem hlook; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      simp [lookupFieldVal] at hlook; subst hlook
      exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | record _ _ _ hfvt =>
        have hatom := hfvt fnm .tInt (.vAtom a) (by simp) (by simp [lookupFieldVal])
        cases hatom

theorem s86_struct_to_record_forbids_nested_strip (env : StructEnv) (sn fnm a : String)
    (henv : env sn = some [(fnm, .tUnion [.tInt, .tAtom a])]) :
    ¬ TypesCompat env true (.tStruct sn) (.tRecord [(fnm, .tInt)]) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vStruct sn [(fnm, .vAtom a)])
  have hgot : HasType env (.vStruct sn [(fnm, .vAtom a)]) (.tStruct sn) := by
    apply HasType.structVal sn [(fnm, .vAtom a)] [(fnm, .tUnion [.tInt, .tAtom a])] henv
    · intro nm ft hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.vAtom a, by simp [lookupFieldVal]⟩
    · intro nm ft fv hmem hlook; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      simp [lookupFieldVal] at hlook; subst hlook
      exact HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a)
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | structAsRecord _ _ _ _ hfvt =>
        have hatom := hfvt fnm .tInt (.vAtom a) (by simp) (by simp [lookupFieldVal])
        cases hatom

/-- **S86 Theorem 8 (Payload-Atom Compound Failure-Atom Preservation)**. -/
theorem s86_atomVal_forbids_nested_strip (env : StructEnv) (tag a : String) :
    ¬ TypesCompat env true (.tAtomVal tag (.tUnion [.tInt, .tAtom a])) (.tAtomVal tag .tInt) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vAtomVal tag (.vAtom a))
  have hgot : HasType env (.vAtomVal tag (.vAtom a)) (.tAtomVal tag (.tUnion [.tInt, .tAtom a])) :=
    HasType.atomVal tag (.vAtom a) _ (HasType.unionMem (.vAtom a) (.tAtom a) _ (by simp) (HasType.atom a))
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | atomVal _ _ _ hpv => cases hpv

/-- **S86 Theorem 9 (Double-Layer Outer + Inner Failure Rejected)**:
    Even when the outermost union carries `#notFound` (which IS strippable at the boundary),
    a nested `#outOfBounds` inside the surviving tuple `(int, int | #outOfBounds)` is STILL
    rejected! -/
theorem s86_double_layer_outer_and_inner_rejected (env : StructEnv) :
    ¬ TypesCompat env true
        (.tUnion [.tTuple [.tInt, .tUnion [.tInt, .tAtom "outOfBounds"]], .tAtom "notFound"])
        (.tTuple [.tInt, .tInt]) := by
  intro hc
  have hsound := typesCompat_true_boundary_sound hc (.vTuple [.vInt 7, .vAtom "outOfBounds"])
  have hgot : HasType env (.vTuple [.vInt 7, .vAtom "outOfBounds"])
      (.tUnion [.tTuple [.tInt, .tUnion [.tInt, .tAtom "outOfBounds"]], .tAtom "notFound"]) := by
    apply HasType.unionMem (.vTuple [.vInt 7, .vAtom "outOfBounds"])
      (.tTuple [.tInt, .tUnion [.tInt, .tAtom "outOfBounds"]]) _ (by simp)
    apply HasType.tuple _ _ rfl
    intro i hv ht
    match i with
    | 0 => exact HasType.int 7
    | 1 => exact HasType.unionMem (.vAtom "outOfBounds") (.tAtom "outOfBounds") _ (by simp) (HasType.atom _)
    | n + 2 => exfalso; simp at hv; omega
  rcases hsound hgot with hnone | ⟨_, hwant⟩
  · cases hnone
  · cases hwant with
    | tuple _ _ _ hvt =>
        have hatom := hvt 1 (by simp) (by simp)
        cases hatom

/-! ### S86 Negative Controls: Pre-S86 Recursive Stripping Breaks Type Safety -/

/-- Pre-S86 buggy compatibility relation that propagates `b` (`allowStripBnd`) recursively into
    compound constructors (`array`, `map`, `tuple`, `record`). -/
inductive BuggyTypesCompat (env : StructEnv) : Bool → S1Type → S1Type → Prop where
  | refl (b : Bool) (t : S1Type) : BuggyTypesCompat env b t t
  | array (b : Bool) (ge we : S1Type) :
      BuggyTypesCompat env b ge we →
      BuggyTypesCompat env b (.tArray ge) (.tArray we)
  | map (b : Bool) (gk gv wk wv : S1Type) :
      BuggyTypesCompat env b gk wk →
      BuggyTypesCompat env b gv wv →
      BuggyTypesCompat env b (.tMap gk gv) (.tMap wk wv)
  | tuple (b : Bool) (gs ws : List S1Type) :
      gs.length = ws.length →
      (∀ (i : Nat) (hg : i < gs.length) (hw : i < ws.length), BuggyTypesCompat env b gs[i] ws[i]) →
      BuggyTypesCompat env b (.tTuple gs) (.tTuple ws)
  | record (b : Bool) (gfs wfs : List (String × S1Type)) :
      (∀ nm wt, (nm, wt) ∈ wfs → ∃ gt, lookupFieldTy nm gfs = some gt) →
      (∀ nm wt gt, (nm, wt) ∈ wfs → lookupFieldTy nm gfs = some gt → BuggyTypesCompat env b gt wt) →
      BuggyTypesCompat env b (.tRecord gfs) (.tRecord wfs)
  | unionStrip (gms : List S1Type) (w : S1Type) :
      stripBoundaryMembers gms ≠ [] →
      (∀ gm, gm ∈ stripBoundaryMembers gms → BuggyTypesCompat env true gm w) →
      BuggyTypesCompat env true (.tUnion gms) w

/-- **CE_S86_1 (Tuple Negative Control)**:
    Buggy recursive stripping accepts `(int, int | #outOfBounds)` as `(int, int)`, yet the
    concrete runtime value `(1, #outOfBounds)` bypasses `unwrapBoundary` and violates `(int, int)`! -/
theorem ce_s86_1_buggy_tuple_unsound (env : StructEnv) :
    let got := S1Type.tTuple [.tInt, .tUnion [.tInt, .tAtom "outOfBounds"]]
    let want := S1Type.tTuple [.tInt, .tInt]
    let v := Val.vTuple [.vInt 1, .vAtom "outOfBounds"]
    BuggyTypesCompat env true got want ∧
    HasType env v got ∧
    unwrapBoundary v = some v ∧
    ¬ HasType env v want := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine BuggyTypesCompat.tuple true _ _ rfl (fun i hg hw => ?_)
    match i with
    | 0 => exact BuggyTypesCompat.refl true .tInt
    | 1 =>
        apply BuggyTypesCompat.unionStrip
        · simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName]
        · intro gm hgm
          simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName] at hgm
          subst hgm
          exact BuggyTypesCompat.refl true .tInt
    | n + 2 => exfalso; simp at hg; omega
  · apply HasType.tuple _ _ rfl
    intro i hv ht
    match i with
    | 0 => exact HasType.int 1
    | 1 => exact HasType.unionMem (.vAtom "outOfBounds") (.tAtom "outOfBounds") _ (by simp) (HasType.atom _)
    | n + 2 => exfalso; simp at hv; omega
  · intro hwant
    cases hwant with
    | tuple _ _ _ hvt =>
        have hatom := hvt 1 (by simp) (by simp)
        cases hatom

/-- **CE_S86_2 (Array Negative Control)**:
    Buggy recursive stripping accepts `[int | #outOfBounds]` as `[int]`, yet `[#outOfBounds]`
    bypasses `unwrapBoundary` and violates `[int]`! -/
theorem ce_s86_2_buggy_array_unsound (env : StructEnv) :
    let got := S1Type.tArray (.tUnion [.tInt, .tAtom "outOfBounds"])
    let want := S1Type.tArray .tInt
    let v := Val.vArray [.vAtom "outOfBounds"]
    BuggyTypesCompat env true got want ∧
    HasType env v got ∧
    unwrapBoundary v = some v ∧
    ¬ HasType env v want := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply BuggyTypesCompat.array
    apply BuggyTypesCompat.unionStrip
    · simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName]
    · intro gm hgm
      simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName] at hgm
      subst hgm
      exact BuggyTypesCompat.refl true .tInt
  · apply HasType.array
    intro x hx
    simp at hx
    subst hx
    exact HasType.unionMem (.vAtom "outOfBounds") (.tAtom "outOfBounds") _ (by simp) (HasType.atom _)
  · intro hwant
    cases hwant with
    | array _ _ hvs =>
        have hatom := hvs (.vAtom "outOfBounds") (by simp)
        cases hatom

/-- **CE_S86_3 (Map Negative Control)**:
    Buggy recursive stripping accepts `Map(int, int | #notFound)` as `Map(int, int)`, yet
    `[(0, #notFound)]` bypasses `unwrapBoundary` and violates `Map(int, int)`! -/
theorem ce_s86_3_buggy_map_unsound (env : StructEnv) :
    let got := S1Type.tMap .tInt (.tUnion [.tInt, .tAtom "notFound"])
    let want := S1Type.tMap .tInt .tInt
    let v := Val.vMap [(.vInt 0, .vAtom "notFound")]
    BuggyTypesCompat env true got want ∧
    HasType env v got ∧
    unwrapBoundary v = some v ∧
    ¬ HasType env v want := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply BuggyTypesCompat.map true _ _ _ _ (BuggyTypesCompat.refl true .tInt)
    apply BuggyTypesCompat.unionStrip
    · simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName]
    · intro gm hgm
      simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName] at hgm
      subst hgm
      exact BuggyTypesCompat.refl true .tInt
  · apply HasType.map
    · intro kv hkv; simp at hkv; subst hkv; exact HasType.int 0
    · intro kv hkv; simp at hkv; subst hkv
      exact HasType.unionMem (.vAtom "notFound") (.tAtom "notFound") _ (by simp) (HasType.atom _)
  · intro hwant
    cases hwant with
    | map _ _ _ _ hv =>
        have hatom := hv (.vInt 0, .vAtom "notFound") (by simp)
        cases hatom

/-- **CE_S86_4 (Record Negative Control)**:
    Buggy recursive stripping accepts `{x: int | #none}` as `{x: int}`, yet `{x: #none}`
    bypasses `unwrapBoundary` and violates `{x: int}`! -/
theorem ce_s86_4_buggy_record_unsound (env : StructEnv) :
    let got := S1Type.tRecord [("x", .tUnion [.tInt, .tAtom "none"])]
    let want := S1Type.tRecord [("x", .tInt)]
    let v := Val.vRecord [("x", .vAtom "none")]
    BuggyTypesCompat env true got want ∧
    HasType env v got ∧
    unwrapBoundary v = some v ∧
    ¬ HasType env v want := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · apply BuggyTypesCompat.record
    · intro nm wt hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.tUnion [.tInt, .tAtom "none"], by simp [lookupFieldTy]⟩
    · intro nm wt gt hmem hlook; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      simp [lookupFieldTy] at hlook; subst hlook
      apply BuggyTypesCompat.unionStrip
      · simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName]
      · intro gm hgm
        simp [stripBoundaryMembers, isBoundaryAtom, isBoundaryAtomName] at hgm
        subst hgm
        exact BuggyTypesCompat.refl true .tInt
  · apply HasType.record
    · intro nm ft hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.vAtom "none", by simp [lookupFieldVal]⟩
    · intro nm ft fv hmem hlook; simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      simp [lookupFieldVal] at hlook; subst hlook
      exact HasType.unionMem (.vAtom "none") (.tAtom "none") _ (by simp) (HasType.atom _)
  · intro hwant
    cases hwant with
    | record _ _ _ hfvt =>
        have hatom := hfvt "x" .tInt (.vAtom "none") (by simp) (by simp [lookupFieldVal])
        cases hatom

/-! ## 4. S90 Canonical Recursive Union-Tag Key Injectivity & Runtime Dispatch Soundness -/

/-- Structured canonical token alphabet mirroring `s1_canon_ty_d` in `lower_union.zed` 1-to-1. -/
inductive TagTok where
  | tInt | tF64 | tFloatW (w : String) | tRat | tBool | tStr | tBytes
  | tUnit | tMainArgs | tISet | tZSet | tVoid | tAny
  | tStruct (name : String)
  | tAtom (name : String)
  | tAtomValOpen (name : String)
  | tAlias (name : String)
  | tArrOpen | tArrClose
  | tSetOpen
  | tMapOpen
  | tTupOpen
  | tRecOpen | tField (name : String)
  | tFnOpen | tArrow
  | tUnionOpen
  | tComma | tClose
  | tTrunc
  deriving DecidableEq

/- Unbounded canonical recursive token serialization of an `S1Type` tree. -/
mutual
  def canonToks : S1Type → List TagTok
    | .tInt => [.tInt]
    | .tF64 => [.tF64]
    | .tFloatW w => [.tFloatW w]
    | .tRat => [.tRat]
    | .tBool => [.tBool]
    | .tStr => [.tStr]
    | .tBytes => [.tBytes]
    | .tUnit => [.tUnit]
    | .tMainArgs => [.tMainArgs]
    | .tISet => [.tISet]
    | .tZSet => [.tZSet]
    | .tVoid => [.tVoid]
    | .tAny => [.tAny]
    | .tStruct sn => [.tStruct sn]
    | .tAtom anm => [.tAtom anm]
    | .tAlias nm => [.tAlias nm]
    | .tAtomVal anm p => [.tAtomValOpen anm] ++ canonToks p ++ [.tClose]
    | .tArray e => [.tArrOpen] ++ canonToks e ++ [.tArrClose]
    | .tSet e => [.tSetOpen] ++ canonToks e ++ [.tClose]
    | .tMap k v => [.tMapOpen] ++ canonToks k ++ [.tComma] ++ canonToks v ++ [.tClose]
    | .tTuple ts => [.tTupOpen] ++ canonToksList ts ++ [.tClose]
    | .tRecord fs => [.tRecOpen] ++ canonToksFields fs ++ [.tClose]
    | .tFn ps r => [.tFnOpen] ++ canonToksList ps ++ [.tArrow] ++ canonToks r ++ [.tClose]
    | .tUnion ms => [.tUnionOpen] ++ canonToksList ms ++ [.tClose]

  def canonToksList : List S1Type → List TagTok
    | [] => []
    | [t] => canonToks t
    | t :: t' :: ts => canonToks t ++ [.tComma] ++ canonToksList (t' :: ts)

  def canonToksFields : List (String × S1Type) → List TagTok
    | [] => []
    | [(nm, t)] => [.tField nm] ++ canonToks t
    | (nm, t) :: f' :: fs => [.tField nm] ++ canonToks t ++ [.tComma] ++ canonToksFields (f' :: fs)
end

/-- `canonToks` always begins with a head token that is never `.tClose`, `.tArrow`, or `.tComma`. -/
theorem canonToks_head_ne_delim (t : S1Type) :
    ∃ hd tl, canonToks t = hd :: tl ∧ hd ≠ .tClose ∧ hd ≠ .tArrow ∧ hd ≠ .tComma := by
  cases t <;> simp [canonToks]

/-
  **S90 Theorem 1 (Global Mutual Structural Prefix-Freeness of Canonical Tag Serialization)**:
  For ALL `S1Type` trees of arbitrary depth, `canonToks` is prefix-free (and similarly for
  comma-delimited type lists terminated by `.tClose`/`.tArrow` and field lists terminated by
  `.tClose`).
-/
mutual
  theorem canonToks_prefix_free (t₁ t₂ : S1Type) (r₁ r₂ : List TagTok)
      (h : canonToks t₁ ++ r₁ = canonToks t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
    cases t₁ <;> cases t₂ <;> simp [canonToks, List.append_assoc] at h
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · rcases h with ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · rcases h with ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
    · obtain ⟨hfs, hr⟩ := canonToksFields_prefix_free _ _ r₁ r₂ h
      cases hfs; exact ⟨rfl, hr⟩
    · obtain ⟨hts, hr⟩ := canonToksList_prefix_free .tClose (by simp) _ _ r₁ r₂ h
      cases hts; exact ⟨rfl, hr⟩
    · obtain ⟨he, hr⟩ := canonToks_prefix_free _ _ (.tArrClose :: r₁) (.tArrClose :: r₂) h
      cases he; cases hr; exact ⟨rfl, rfl⟩
    · obtain ⟨hk, hmid⟩ := canonToks_prefix_free _ _
        (.tComma :: (canonToks _ ++ .tClose :: r₁))
        (.tComma :: (canonToks _ ++ .tClose :: r₂)) h
      cases hk
      injection hmid with _ hmid'
      obtain ⟨hv, hr⟩ := canonToks_prefix_free _ _ (.tClose :: r₁) (.tClose :: r₂) hmid'
      cases hv; cases hr; exact ⟨rfl, rfl⟩
    · obtain ⟨he, hr⟩ := canonToks_prefix_free _ _ (.tClose :: r₁) (.tClose :: r₂) h
      cases he; cases hr; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · obtain ⟨hps, hmid⟩ := canonToksList_prefix_free .tArrow (by simp) _ _
        (canonToks _ ++ .tClose :: r₁) (canonToks _ ++ .tClose :: r₂) h
      cases hps
      obtain ⟨hret, hr⟩ := canonToks_prefix_free _ _ (.tClose :: r₁) (.tClose :: r₂) hmid
      cases hret; cases hr; exact ⟨rfl, rfl⟩
    · rcases h with ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
    · rcases h with ⟨rfl, htail⟩
      obtain ⟨hp, hr⟩ := canonToks_prefix_free _ _ (.tClose :: r₁) (.tClose :: r₂) htail
      cases hp; cases hr; exact ⟨rfl, rfl⟩
    · obtain ⟨hms, hr⟩ := canonToksList_prefix_free .tClose (by simp) _ _ r₁ r₂ h
      cases hms; exact ⟨rfl, hr⟩
    · rcases h with ⟨rfl, hr⟩; exact ⟨rfl, hr⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩

  theorem canonToksList_prefix_free (stop : TagTok) (hstop : stop = .tClose ∨ stop = .tArrow) :
      ∀ (ts₁ ts₂ : List S1Type) (r₁ r₂ : List TagTok),
        canonToksList ts₁ ++ stop :: r₁ = canonToksList ts₂ ++ stop :: r₂ → ts₁ = ts₂ ∧ r₁ = r₂
    | [], [], r₁, r₂, h => by simp [canonToksList] at h; exact ⟨rfl, h⟩
    | [], t₂ :: ts₂, r₁, r₂, h => by
        exfalso
        obtain ⟨hd, tl, hhd, hnc, hna, _⟩ := canonToks_head_ne_delim t₂
        cases ts₂ with
        | nil =>
            simp [canonToksList, hhd] at h
            rcases hstop with rfl | rfl
            · exact hnc h.1.symm
            · exact hna h.1.symm
        | cons t₂' ts₂' =>
            simp [canonToksList, hhd] at h
            rcases hstop with rfl | rfl
            · exact hnc h.1.symm
            · exact hna h.1.symm
    | t₁ :: ts₁, [], r₁, r₂, h => by
        exfalso
        obtain ⟨hd, tl, hhd, hnc, hna, _⟩ := canonToks_head_ne_delim t₁
        cases ts₁ with
        | nil =>
            simp [canonToksList, hhd] at h
            rcases hstop with rfl | rfl
            · exact hnc h.1
            · exact hna h.1
        | cons t₁' ts₁' =>
            simp [canonToksList, hhd] at h
            rcases hstop with rfl | rfl
            · exact hnc h.1
            · exact hna h.1
    | [t₁], [t₂], r₁, r₂, h => by
        simp [canonToksList] at h
        obtain ⟨ht, hr⟩ := canonToks_prefix_free t₁ t₂ (stop :: r₁) (stop :: r₂) h
        cases ht; cases hr; exact ⟨rfl, rfl⟩
    | [t₁], t₂ :: t₂' :: ts₂, r₁, r₂, h => by
        simp [canonToksList, List.append_assoc] at h
        obtain ⟨ht, hr⟩ := canonToks_prefix_free t₁ t₂ (stop :: r₁)
          (.tComma :: (canonToksList (t₂' :: ts₂) ++ stop :: r₂)) h
        cases ht
        rcases hstop with rfl | rfl <;> cases hr
    | t₁ :: t₁' :: ts₁, [t₂], r₁, r₂, h => by
        simp [canonToksList, List.append_assoc] at h
        obtain ⟨ht, hr⟩ := canonToks_prefix_free t₁ t₂
          (.tComma :: (canonToksList (t₁' :: ts₁) ++ stop :: r₁)) (stop :: r₂) h
        cases ht
        rcases hstop with rfl | rfl <;> cases hr
    | t₁ :: t₁' :: ts₁, t₂ :: t₂' :: ts₂, r₁, r₂, h => by
        simp [canonToksList, List.append_assoc] at h
        obtain ⟨ht, hmid⟩ := canonToks_prefix_free t₁ t₂
          (.tComma :: (canonToksList (t₁' :: ts₁) ++ stop :: r₁))
          (.tComma :: (canonToksList (t₂' :: ts₂) ++ stop :: r₂)) h
        cases ht
        injection hmid with _ hmid'
        obtain ⟨hrest, hr⟩ := canonToksList_prefix_free stop hstop (t₁' :: ts₁) (t₂' :: ts₂) r₁ r₂ hmid'
        cases hrest; exact ⟨rfl, hr⟩

  theorem canonToksFields_prefix_free :
      ∀ (fs₁ fs₂ : List (String × S1Type)) (r₁ r₂ : List TagTok),
        canonToksFields fs₁ ++ .tClose :: r₁ = canonToksFields fs₂ ++ .tClose :: r₂ →
        fs₁ = fs₂ ∧ r₁ = r₂
    | [], [], r₁, r₂, h => by simp [canonToksFields] at h; exact ⟨rfl, h⟩
    | [], (_, _) :: [], _, _, h => by simp [canonToksFields] at h
    | [], (_, _) :: _ :: _, _, _, h => by simp [canonToksFields] at h
    | (_, _) :: [], [], _, _, h => by simp [canonToksFields] at h
    | (_, _) :: _ :: _, [], _, _, h => by simp [canonToksFields] at h
    | [(n₁, t₁)], [(n₂, t₂)], r₁, r₂, h => by
        simp [canonToksFields] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨ht, hr⟩ := canonToks_prefix_free t₁ t₂ (.tClose :: r₁) (.tClose :: r₂) htail
        cases ht; cases hr; exact ⟨rfl, rfl⟩
    | [(n₁, t₁)], (n₂, t₂) :: f₂' :: fs₂, r₁, r₂, h => by
        simp [canonToksFields, List.append_assoc] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨_, hr⟩ := canonToks_prefix_free t₁ t₂ (.tClose :: r₁)
          (.tComma :: (canonToksFields (f₂' :: fs₂) ++ .tClose :: r₂)) htail
        cases hr
    | (n₁, t₁) :: f₁' :: fs₁, [(n₂, t₂)], r₁, r₂, h => by
        simp [canonToksFields, List.append_assoc] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨_, hr⟩ := canonToks_prefix_free t₁ t₂
          (.tComma :: (canonToksFields (f₁' :: fs₁) ++ .tClose :: r₁)) (.tClose :: r₂) htail
        cases hr
    | (n₁, t₁) :: f₁' :: fs₁, (n₂, t₂) :: f₂' :: fs₂, r₁, r₂, h => by
        simp [canonToksFields, List.append_assoc] at h
        rcases h with ⟨rfl, htail⟩
        obtain ⟨ht, hmid⟩ := canonToks_prefix_free t₁ t₂
          (.tComma :: (canonToksFields (f₁' :: fs₁) ++ .tClose :: r₁))
          (.tComma :: (canonToksFields (f₂' :: fs₂) ++ .tClose :: r₂)) htail
        cases ht
        injection hmid with _ hmid'
        obtain ⟨hrest, hr⟩ := canonToksFields_prefix_free (f₁' :: fs₁) (f₂' :: fs₂) r₁ r₂ hmid'
        cases hrest; exact ⟨rfl, hr⟩
end

/-- **S90 Theorem 2 (Global Canonical Tag-Key Injectivity)**:
    Any two `S1Type`s with identical canonical token streams are structurally equal. -/
theorem canonToks_injective {t₁ t₂ : S1Type} (h : canonToks t₁ = canonToks t₂) : t₁ = t₂ := by
  have h' : canonToks t₁ ++ [] = canonToks t₂ ++ [] := by simpa using h
  exact (canonToks_prefix_free t₁ t₂ [] [] h').1

/-- Contrapositive form: distinct `S1Type`s ALWAYS produce distinct canonical token streams. -/
theorem canonToks_distinct {t₁ t₂ : S1Type} (hne : t₁ ≠ t₂) : canonToks t₁ ≠ canonToks t₂ :=
  fun heq => hne (canonToks_injective heq)

/-! ### Depth-Bounded Canonicalization & Multi-Non-Atom Union Detection -/

/- Fuel-bounded canonical tokenizer mirroring `s1_canon_ty_d` (`d = 0` emits `.tTrunc` = `"?"`). -/
mutual
  def s1CanonToksD : Nat → S1Type → List TagTok
    | 0, _ => [.tTrunc]
    | _ + 1, .tInt => [.tInt]
    | _ + 1, .tF64 => [.tF64]
    | _ + 1, .tFloatW w => [.tFloatW w]
    | _ + 1, .tRat => [.tRat]
    | _ + 1, .tBool => [.tBool]
    | _ + 1, .tStr => [.tStr]
    | _ + 1, .tBytes => [.tBytes]
    | _ + 1, .tUnit => [.tUnit]
    | _ + 1, .tMainArgs => [.tMainArgs]
    | _ + 1, .tISet => [.tISet]
    | _ + 1, .tZSet => [.tZSet]
    | _ + 1, .tVoid => [.tVoid]
    | _ + 1, .tAny => [.tAny]
    | _ + 1, .tStruct sn => [.tStruct sn]
    | _ + 1, .tAtom anm => [.tAtom anm]
    | _ + 1, .tAlias nm => [.tAlias nm]
    | d + 1, .tAtomVal anm p => [.tAtomValOpen anm] ++ s1CanonToksD d p ++ [.tClose]
    | d + 1, .tArray e => [.tArrOpen] ++ s1CanonToksD d e ++ [.tArrClose]
    | d + 1, .tSet e => [.tSetOpen] ++ s1CanonToksD d e ++ [.tClose]
    | d + 1, .tMap k v => [.tMapOpen] ++ s1CanonToksD d k ++ [.tComma] ++ s1CanonToksD d v ++ [.tClose]
    | d + 1, .tTuple ts => [.tTupOpen] ++ s1CanonToksListD d ts ++ [.tClose]
    | d + 1, .tRecord fs => [.tRecOpen] ++ s1CanonToksFieldsD d fs ++ [.tClose]
    | d + 1, .tFn ps r =>
        [.tFnOpen] ++ s1CanonToksListD d ps ++ [.tArrow] ++ s1CanonToksD d r ++ [.tClose]
    | d + 1, .tUnion ms => [.tUnionOpen] ++ s1CanonToksListD d ms ++ [.tClose]

  def s1CanonToksListD (d : Nat) : List S1Type → List TagTok
    | [] => []
    | [t] => s1CanonToksD d t
    | t :: t' :: ts => s1CanonToksD d t ++ [.tComma] ++ s1CanonToksListD d (t' :: ts)

  def s1CanonToksFieldsD (d : Nat) : List (String × S1Type) → List TagTok
    | [] => []
    | [(nm, t)] => [.tField nm] ++ s1CanonToksD d t
    | (nm, t) :: f' :: fs =>
        [.tField nm] ++ s1CanonToksD d t ++ [.tComma] ++ s1CanonToksFieldsD d (f' :: fs)
end

/-
  **S90 Theorem 3 (Depth-Budget Exactness)**:
  Whenever `typeDepth t ≤ d`, depth-bounded `s1CanonToksD d t` is identically equal to the
  unbounded canonical token stream `canonToks t`.
-/
mutual
  theorem s1CanonToksD_eq_canonToks :
      ∀ (t : S1Type) (d : Nat), typeDepth t ≤ d → s1CanonToksD d t = canonToks t
    | .tInt, _ + 1, _ => rfl
    | .tF64, _ + 1, _ => rfl
    | .tFloatW _, _ + 1, _ => rfl
    | .tRat, _ + 1, _ => rfl
    | .tBool, _ + 1, _ => rfl
    | .tStr, _ + 1, _ => rfl
    | .tBytes, _ + 1, _ => rfl
    | .tUnit, _ + 1, _ => rfl
    | .tMainArgs, _ + 1, _ => rfl
    | .tISet, _ + 1, _ => rfl
    | .tZSet, _ + 1, _ => rfl
    | .tVoid, _ + 1, _ => rfl
    | .tAny, _ + 1, _ => rfl
    | .tStruct _, _ + 1, _ => rfl
    | .tAtom _, _ + 1, _ => rfl
    | .tAlias _, _ + 1, _ => rfl
    | .tAtomVal _ p, d + 1, h => by
        have hp : typeDepth p ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksD_eq_canonToks p d hp]
    | .tArray e, d + 1, h => by
        have he : typeDepth e ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksD_eq_canonToks e d he]
    | .tSet e, d + 1, h => by
        have he : typeDepth e ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksD_eq_canonToks e d he]
    | .tMap k v, d + 1, h => by
        have hkv : Nat.max (typeDepth k) (typeDepth v) ≤ d := Nat.le_of_succ_le_succ h
        have hk : typeDepth k ≤ d := Nat.le_trans (Nat.le_max_left _ _) hkv
        have hv : typeDepth v ≤ d := Nat.le_trans (Nat.le_max_right _ _) hkv
        simp [s1CanonToksD, canonToks, s1CanonToksD_eq_canonToks k d hk,
              s1CanonToksD_eq_canonToks v d hv]
    | .tTuple ts, d + 1, h => by
        have hts : typeDepthList ts ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksListD_eq_canonToksList ts d hts]
    | .tRecord fs, d + 1, h => by
        have hfs : typeDepthFields fs ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksFieldsD_eq_canonToksFields fs d hfs]
    | .tFn ps r, d + 1, h => by
        have hpr : Nat.max (typeDepthList ps) (typeDepth r) ≤ d := Nat.le_of_succ_le_succ h
        have hps : typeDepthList ps ≤ d := Nat.le_trans (Nat.le_max_left _ _) hpr
        have hr : typeDepth r ≤ d := Nat.le_trans (Nat.le_max_right _ _) hpr
        simp [s1CanonToksD, canonToks, s1CanonToksListD_eq_canonToksList ps d hps,
              s1CanonToksD_eq_canonToks r d hr]
    | .tUnion ms, d + 1, h => by
        have hms : typeDepthList ms ≤ d := Nat.le_of_succ_le_succ h
        simp [s1CanonToksD, canonToks, s1CanonToksListD_eq_canonToksList ms d hms]
    | t, 0, h => by
        cases t <;> simp [typeDepth] at h

  theorem s1CanonToksListD_eq_canonToksList :
      ∀ (ts : List S1Type) (d : Nat), typeDepthList ts ≤ d →
        s1CanonToksListD d ts = canonToksList ts
    | [], _, _ => rfl
    | [t], d, h => by
        have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
        exact s1CanonToksD_eq_canonToks t d ht
    | t :: t' :: ts, d, h => by
        have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
        have hrest : typeDepthList (t' :: ts) ≤ d := Nat.le_trans (Nat.le_max_right _ _) h
        simp [s1CanonToksListD, canonToksList, s1CanonToksD_eq_canonToks t d ht,
              s1CanonToksListD_eq_canonToksList (t' :: ts) d hrest]

  theorem s1CanonToksFieldsD_eq_canonToksFields :
      ∀ (fs : List (String × S1Type)) (d : Nat), typeDepthFields fs ≤ d →
        s1CanonToksFieldsD d fs = canonToksFields fs
    | [], _, _ => rfl
    | [(_, t)], d, h => by
        have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
        simp [s1CanonToksFieldsD, canonToksFields, s1CanonToksD_eq_canonToks t d ht]
    | (_, t) :: f' :: fs, d, h => by
        have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
        have hrest : typeDepthFields (f' :: fs) ≤ d := Nat.le_trans (Nat.le_max_right _ _) h
        simp [s1CanonToksFieldsD, canonToksFields, s1CanonToksD_eq_canonToks t d ht,
              s1CanonToksFieldsD_eq_canonToksFields (f' :: fs) d hrest]
end

/-- **S90 Theorem 4 (Depth-Bounded Injectivity)**:
    Within the depth budget `d`, `s1CanonToksD d` is injective. -/
theorem s1CanonToksD_injective_of_depth {d : Nat} {t₁ t₂ : S1Type}
    (h₁ : typeDepth t₁ ≤ d) (h₂ : typeDepth t₂ ≤ d)
    (heq : s1CanonToksD d t₁ = s1CanonToksD d t₂) : t₁ = t₂ := by
  rw [s1CanonToksD_eq_canonToks t₁ d h₁, s1CanonToksD_eq_canonToks t₂ d h₂] at heq
  exact canonToks_injective heq

/-- Non-atom tag key (as token list) expanding outer aliases, mirroring `s1_non_atom_tag_key_env`. -/
def s1NonAtomTagKeyToks (al : AliasEnv) (d : Nat) (t : S1Type) : List TagTok :=
  let te := expandAlias al t
  if isNonAtomTagTarget te then s1CanonToksD d te else []

/-- **S90 Theorem 5 (Non-Atom Tag Key Injectivity & Non-Emptiness)**:
    Any two distinct alias-expanded non-atom types within depth budget `d` receive non-empty,
    distinct canonical non-atom tag keys. -/
theorem s1NonAtomTagKeyToks_injective {al : AliasEnv} {d : Nat} {t₁ t₂ : S1Type}
    (hna₁ : isNonAtomTagTarget (expandAlias al t₁) = true)
    (hna₂ : isNonAtomTagTarget (expandAlias al t₂) = true)
    (hd₁ : typeDepth (expandAlias al t₁) ≤ d)
    (hd₂ : typeDepth (expandAlias al t₂) ≤ d)
    (hne : expandAlias al t₁ ≠ expandAlias al t₂) :
    s1NonAtomTagKeyToks al d t₁ ≠ [] ∧
    s1NonAtomTagKeyToks al d t₂ ≠ [] ∧
    s1NonAtomTagKeyToks al d t₁ ≠ s1NonAtomTagKeyToks al d t₂ := by
  simp only [s1NonAtomTagKeyToks, hna₁, hna₂, ↓reduceIte]
  rw [s1CanonToksD_eq_canonToks _ d hd₁, s1CanonToksD_eq_canonToks _ d hd₂]
  obtain ⟨hd1, tl1, h1, _⟩ := canonToks_head_ne_delim (expandAlias al t₁)
  obtain ⟨hd2, tl2, h2, _⟩ := canonToks_head_ne_delim (expandAlias al t₂)
  refine ⟨?_, ?_, canonToks_distinct hne⟩
  · rw [h1]; simp
  · rw [h2]; simp

/-- Multi-non-atom union detector mirroring `s1_union_multi_non_atom`. -/
def hasDistinctNonAtomKeys (al : AliasEnv) (d : Nat) (ms : List S1Type) : Prop :=
  ∃ m₁ m₂, m₁ ∈ ms ∧ m₂ ∈ ms ∧
    s1NonAtomTagKeyToks al d m₁ ≠ [] ∧
    s1NonAtomTagKeyToks al d m₂ ≠ [] ∧
    s1NonAtomTagKeyToks al d m₁ ≠ s1NonAtomTagKeyToks al d m₂

/-- **S90 Theorem 6 (Multi-Non-Atom Union Detection Soundness)**:
    Any union containing two distinct alias-expanded non-atom members within depth budget `d`
    is guaranteed to trigger multi-non-atom tagged representation. -/
theorem s1UnionMultiNonAtom_sound {al : AliasEnv} {d : Nat} {ms : List S1Type}
    {m₁ m₂ : S1Type} (hm₁ : m₁ ∈ ms) (hm₂ : m₂ ∈ ms)
    (hna₁ : isNonAtomTagTarget (expandAlias al m₁) = true)
    (hna₂ : isNonAtomTagTarget (expandAlias al m₂) = true)
    (hd₁ : typeDepth (expandAlias al m₁) ≤ d)
    (hd₂ : typeDepth (expandAlias al m₂) ≤ d)
    (hne : expandAlias al m₁ ≠ expandAlias al m₂) :
    hasDistinctNonAtomKeys al d ms := by
  obtain ⟨hne1, hne2, hdiff⟩ := s1NonAtomTagKeyToks_injective hna₁ hna₂ hd₁ hd₂ hne
  exact ⟨m₁, m₂, hm₁, hm₂, hne1, hne2, hdiff⟩

/-! ### Exact Zed String Serializer (`s1_canon_ty_d`) & 31-Bit FNV-1a (`atom_tag_id`) -/

/-- Comma-joins a list of strings (pure structural recursion, kernel-reducible). -/
def joinComma : List String → String
  | [] => ""
  | [s] => s
  | s :: s' :: rest => s ++ "," ++ joinComma (s' :: rest)

/-- Exact string serializer matching former helper s1_canon_ty_d (refactored/removed from `zed/selfhost/stage1_driver/lower_union.zed`)
    (structurally recursive on `d : Nat` so it reduces directly in the Lean 4 kernel). -/
def s1CanonTyStrD (al : AliasEnv) : Nat → S1Type → String
  | 0, _ => "?"
  | d + 1, .tAlias nm =>
      match expandAlias al (.tAlias nm) with
      | .tAlias nm2 => "$" ++ nm2
      | ex => s1CanonTyStrD al d ex
  | _ + 1, .tInt => "int"
  | _ + 1, .tBool => "bool"
  | _ + 1, .tStr => "str"
  | _ + 1, .tBytes => "bytes"
  | _ + 1, .tF64 => "f64"
  | _ + 1, .tFloatW w => "fw:" ++ w
  | _ + 1, .tRat => "rat"
  | _ + 1, .tUnit => "unit"
  | _ + 1, .tISet => "iset"
  | _ + 1, .tZSet => "zset"
  | _ + 1, .tMainArgs => "mainArgs"
  | _ + 1, .tVoid => "void"
  | _ + 1, .tAny => "any"
  | _ + 1, .tStruct sn => "S(" ++ sn ++ ")"
  | _ + 1, .tAtom anm => "#" ++ anm
  | d + 1, .tAtomVal anm p => "#" ++ anm ++ "(" ++ s1CanonTyStrD al d p ++ ")"
  | d + 1, .tArray e => "[" ++ s1CanonTyStrD al d e ++ "]"
  | d + 1, .tSet e => "Set(" ++ s1CanonTyStrD al d e ++ ")"
  | d + 1, .tMap k v => "Map(" ++ s1CanonTyStrD al d k ++ "," ++ s1CanonTyStrD al d v ++ ")"
  | d + 1, .tTuple ts => "(" ++ joinComma (ts.map (s1CanonTyStrD al d)) ++ ")"
  | d + 1, .tRecord fs =>
      "R(" ++ joinComma (fs.map (fun p => p.1 ++ ":" ++ s1CanonTyStrD al d p.2)) ++ ")"
  | d + 1, .tFn ps r =>
      "Fn(" ++ joinComma (ps.map (s1CanonTyStrD al d)) ++ "->" ++ s1CanonTyStrD al d r ++ ")"
  | d + 1, .tUnion ms => "U(" ++ joinComma (ms.map (s1CanonTyStrD al d)) ++ ")"

/-- Exact `s1_non_atom_tag_key_env` from `zed/selfhost/stage1_driver/lower_union.zed`. -/
def s1NonAtomTagKeyEnv (al : AliasEnv) (t : S1Type) : String :=
  match expandAlias al t with
  | .tStruct sn => "__na_struct:" ++ sn
  | .tAtom _ | .tAtomVal _ _ | .tUnion _ | .tAlias _ | .tVoid | .tAny => ""
  | other => "__na_" ++ s1CanonTyStrD al 8 other

def s1NonAtomTagKey (t : S1Type) : String :=
  s1NonAtomTagKeyEnv (fun _ => none) t

/-- Exact 31-bit FNV-1a `atom_tag_id` from `zed/selfhost/stage1_driver/s1_types.zed`
    (for ASCII canonical keys, `c.toNat` equals the UTF-8 byte and reduces purely in the kernel). -/
def fnvBasis : Nat := 2166136261
def fnvPrime : Nat := 16777619
def fnvMask31 : Nat := 2147483647

def fnvStep (acc : Nat) (b : Nat) : Nat :=
  ((acc ^^^ b) * fnvPrime) &&& fnvMask31

def fnvLoop (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: bs => fnvLoop (fnvStep acc b) bs

def atomTagId (name : String) : Nat :=
  let h := fnvLoop fnvBasis (name.toList.map Char.toNat)
  if h == 0 then 1 else h

def s1NonAtomTagIdEnv (al : AliasEnv) (t : S1Type) : Nat :=
  let k := s1NonAtomTagKeyEnv al t
  if k == "" then 0 else atomTagId k

def s1NonAtomTagId (t : S1Type) : Nat :=
  s1NonAtomTagIdEnv (fun _ => none) t

private theorem fnvStep_le_mask31 (acc : Nat) (b : Nat) : fnvStep acc b ≤ fnvMask31 := by
  unfold fnvStep
  exact Nat.and_le_right

private theorem fnvLoop_le_mask31 (acc : Nat) (bs : List Nat) (hacc : acc ≤ fnvMask31) :
    fnvLoop acc bs ≤ fnvMask31 := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons b rest ih => exact ih (fnvStep acc b) (fnvStep_le_mask31 acc b)

/-- **S90 Theorem 7 (31-Bit FNV-1a Positive Range Invariant)**:
    For EVERY non-empty key string `name` (`name.toList ≠ []`, guaranteed by
    `s1NonAtomTagIdEnv`), `atomTagId name` is strictly positive (`≥ 1`, never colliding with the
    untagged sentinel `0`) and bounded by `2147483647` (`2^31 - 1`). -/
theorem atomTagId_pos_and_bounded (name : String) (hne : name.toList ≠ []) :
    1 ≤ atomTagId name ∧ atomTagId name ≤ fnvMask31 := by
  unfold atomTagId
  cases h : name.toList with
  | nil => exact absurd h hne
  | cons c cs =>
      have hle : fnvLoop (fnvStep fnvBasis c.toNat) (cs.map Char.toNat) ≤ fnvMask31 :=
        fnvLoop_le_mask31 (fnvStep fnvBasis c.toNat) (cs.map Char.toNat)
          (fnvStep_le_mask31 fnvBasis c.toNat)
      simp only [List.map, fnvLoop]
      by_cases h0 : (fnvLoop (fnvStep fnvBasis c.toNat) (cs.map Char.toNat) == 0) = true
      · simp [h0, fnvMask31]
      · simp only [h0]
        have hpos : 1 ≤ fnvLoop (fnvStep fnvBasis c.toNat) (cs.map Char.toNat) := by
          cases hv : fnvLoop (fnvStep fnvBasis c.toNat) (cs.map Char.toNat) with
          | zero => simp [hv] at h0
          | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
        exact ⟨hpos, hle⟩

/-- **S90 Theorem 8 (Concrete S90 Canonical Keys & Runtime 31-Bit FNV-1a Tag Distinctness)**:
    Verifies exact distinct keys and positive, distinct runtime tags for every compound pair in
    the S90 specification and RTG suite. -/
theorem s90_array_int_vs_f64_distinct :
    s1NonAtomTagKey (.tArray .tInt) = "__na_[int]" ∧
    s1NonAtomTagKey (.tArray .tF64) = "__na_[f64]" ∧
    s1NonAtomTagKey (.tArray .tInt) ≠ s1NonAtomTagKey (.tArray .tF64) ∧
    s1NonAtomTagId (.tArray .tInt) > 0 ∧
    s1NonAtomTagId (.tArray .tF64) > 0 ∧
    s1NonAtomTagId (.tArray .tInt) ≠ s1NonAtomTagId (.tArray .tF64) := by
  decide

theorem s90_array_int_vs_str_distinct :
    s1NonAtomTagKey (.tArray .tInt) = "__na_[int]" ∧
    s1NonAtomTagKey (.tArray .tStr) = "__na_[str]" ∧
    s1NonAtomTagId (.tArray .tInt) ≠ s1NonAtomTagId (.tArray .tStr) := by
  decide

theorem s90_tuple_int_int_vs_str_int_distinct :
    s1NonAtomTagKey (.tTuple [.tInt, .tInt]) = "__na_(int,int)" ∧
    s1NonAtomTagKey (.tTuple [.tStr, .tInt]) = "__na_(str,int)" ∧
    s1NonAtomTagKey (.tTuple [.tInt, .tInt]) ≠ s1NonAtomTagKey (.tTuple [.tStr, .tInt]) ∧
    s1NonAtomTagId (.tTuple [.tInt, .tInt]) > 0 ∧
    s1NonAtomTagId (.tTuple [.tStr, .tInt]) > 0 ∧
    s1NonAtomTagId (.tTuple [.tInt, .tInt]) ≠ s1NonAtomTagId (.tTuple [.tStr, .tInt]) := by
  decide

theorem s90_map_int_str_vs_str_int_distinct :
    s1NonAtomTagKey (.tMap .tInt .tStr) = "__na_Map(int,str)" ∧
    s1NonAtomTagKey (.tMap .tStr .tInt) = "__na_Map(str,int)" ∧
    s1NonAtomTagId (.tMap .tInt .tStr) ≠ s1NonAtomTagId (.tMap .tStr .tInt) := by
  decide

theorem s90_set_int_vs_f64_distinct :
    s1NonAtomTagKey (.tSet .tInt) = "__na_Set(int)" ∧
    s1NonAtomTagKey (.tSet .tF64) = "__na_Set(f64)" ∧
    s1NonAtomTagId (.tSet .tInt) ≠ s1NonAtomTagId (.tSet .tF64) := by
  decide

theorem s90_record_x_int_vs_x_str_distinct :
    s1NonAtomTagKey (.tRecord [("x", .tInt)]) = "__na_R(x:int)" ∧
    s1NonAtomTagKey (.tRecord [("x", .tStr)]) = "__na_R(x:str)" ∧
    s1NonAtomTagId (.tRecord [("x", .tInt)]) ≠ s1NonAtomTagId (.tRecord [("x", .tStr)]) := by
  decide

theorem s90_fn_int_vs_str_distinct :
    s1NonAtomTagKey (.tFn [.tInt] .tInt) = "__na_Fn(int->int)" ∧
    s1NonAtomTagKey (.tFn [.tStr] .tInt) = "__na_Fn(str->int)" ∧
    s1NonAtomTagId (.tFn [.tInt] .tInt) ≠ s1NonAtomTagId (.tFn [.tStr] .tInt) := by
  decide

theorem s90_alias_expanded_array_distinct :
    let al : AliasEnv := fun nm =>
      if nm == "Num" then some .tInt else if nm == "Txt" then some .tStr else none
    s1NonAtomTagKeyEnv al (.tArray (.tAlias "Num")) = s1NonAtomTagKey (.tArray .tInt) ∧
    s1NonAtomTagKeyEnv al (.tArray (.tAlias "Txt")) = s1NonAtomTagKey (.tArray .tStr) ∧
    s1NonAtomTagIdEnv al (.tArray (.tAlias "Num")) ≠
      s1NonAtomTagIdEnv al (.tArray (.tAlias "Txt")) := by
  decide

/-! ### Runtime `is`-Test Dispatch Soundness (`lower_is.zed`) -/

/-- Models runtime tag equality check emitted by `emit_s1_type_member_test` in `lower_is.zed`. -/
def evalIsTest (actualTag wantTag : Nat) : Bool :=
  actualTag == wantTag

/-- **S90 Theorem 9 (Runtime `is`-Test Dispatch Soundness & Completeness)**:
    Whenever `tagOf` is injective on a union's non-atom canonical keys and every member in `ms`
    is a depth-bounded resolved non-atom type, runtime `is`-dispatch matches `want` if and only
    if the runtime value's actual type equals `want`. -/
theorem lowerIsDispatch_sound {al : AliasEnv} {d : Nat} {ms : List S1Type}
    (tagOf : List TagTok → Nat)
    (hinj : ∀ k₁ k₂, k₁ ≠ [] → k₂ ≠ [] → tagOf k₁ = tagOf k₂ → k₁ = k₂)
    {actual want : S1Type}
    (_ha : actual ∈ ms) (_hw : want ∈ ms)
    (hnaA : isNonAtomTagTarget (expandAlias al actual) = true)
    (hnaW : isNonAtomTagTarget (expandAlias al want) = true)
    (hdA : typeDepth (expandAlias al actual) ≤ d)
    (hdW : typeDepth (expandAlias al want) ≤ d) :
    evalIsTest (tagOf (s1NonAtomTagKeyToks al d actual))
               (tagOf (s1NonAtomTagKeyToks al d want)) = true ↔
    expandAlias al actual = expandAlias al want := by
  unfold evalIsTest
  simp only [beq_iff_eq]
  constructor
  · intro heq
    have hneA : s1NonAtomTagKeyToks al d actual ≠ [] := by
      simp only [s1NonAtomTagKeyToks, hnaA, ↓reduceIte]
      rw [s1CanonToksD_eq_canonToks _ d hdA]
      obtain ⟨hd, tl, h, _⟩ := canonToks_head_ne_delim (expandAlias al actual)
      rw [h]; simp
    have hneW : s1NonAtomTagKeyToks al d want ≠ [] := by
      simp only [s1NonAtomTagKeyToks, hnaW, ↓reduceIte]
      rw [s1CanonToksD_eq_canonToks _ d hdW]
      obtain ⟨hd, tl, h, _⟩ := canonToks_head_ne_delim (expandAlias al want)
      rw [h]; simp
    have hkeq := hinj _ _ hneA hneW heq
    simp only [s1NonAtomTagKeyToks, hnaA, hnaW, ↓reduceIte] at hkeq
    exact s1CanonToksD_injective_of_depth hdA hdW hkeq
  · intro heq
    simp only [s1NonAtomTagKeyToks, heq]

/-! ### S90 Negative Controls: Pre-S90 Type-Erasing Keys, Depth Truncation & Hash Collisions -/

/-- Pre-S90 buggy tag key function that erased element/slot/key-val/record/fn parameter types. -/
def buggyNonAtomTagKey : S1Type → String
  | .tStruct sn => "__na_struct:" ++ sn
  | .tTuple ts => "__na_tuple:" ++ toString ts.length
  | .tArray _ => "__na_array"
  | .tRecord _ => "__na_record"
  | .tMap _ _ => "__na_map"
  | .tSet _ => "__na_set"
  | .tISet => "__na_iset"
  | .tZSet => "__na_zset"
  | .tInt => "__na_int"
  | .tBool => "__na_bool"
  | .tStr => "__na_str"
  | .tBytes => "__na_bytes"
  | .tF64 => "__na_f64"
  | .tFloatW w => "__na_fw_" ++ w
  | .tRat => "__na_rat"
  | .tUnit => "__na_unit"
  | .tFn _ _ => "__na_fn"
  | .tMainArgs => "__na_mainArgs"
  | _ => ""

/-- **CE_S90_1 (Array Tag-Collision Negative Control)**:
    Pre-S90 `buggyNonAtomTagKey` maps both `[int]` and `[f64]` to `"__na_array"`, causing
    runtime `is`-dispatch to falsely report `[f64] is [int] = true`! -/
theorem ce_s90_1_buggy_array_collision :
    S1Type.tArray .tInt ≠ S1Type.tArray .tF64 ∧
    buggyNonAtomTagKey (.tArray .tInt) = buggyNonAtomTagKey (.tArray .tF64) ∧
    evalIsTest (atomTagId (buggyNonAtomTagKey (.tArray .tF64)))
               (atomTagId (buggyNonAtomTagKey (.tArray .tInt))) = true := by
  refine ⟨(by intro h; cases h), rfl, by decide⟩

/-- **CE_S90_2 (Same-Arity Tuple Tag-Collision Negative Control)**:
    Pre-S90 `buggyNonAtomTagKey` maps both `(int, int)` and `(Utf8String, int)` to
    `"__na_tuple:2"`, causing runtime `is`-dispatch to falsely report
    `(Utf8String, int) is (int, int) = true`! -/
theorem ce_s90_2_buggy_tuple_collision :
    S1Type.tTuple [.tInt, .tInt] ≠ S1Type.tTuple [.tStr, .tInt] ∧
    buggyNonAtomTagKey (.tTuple [.tInt, .tInt]) = buggyNonAtomTagKey (.tTuple [.tStr, .tInt]) ∧
    evalIsTest (atomTagId (buggyNonAtomTagKey (.tTuple [.tStr, .tInt])))
               (atomTagId (buggyNonAtomTagKey (.tTuple [.tInt, .tInt]))) = true := by
  refine ⟨(by intro h; cases h), rfl, by decide⟩

/-- **CE_S90_3 (Map Tag-Collision Negative Control)**:
    Pre-S90 `buggyNonAtomTagKey` maps both `Map(int, str)` and `Map(str, int)` to `"__na_map"`. -/
theorem ce_s90_3_buggy_map_collision :
    S1Type.tMap .tInt .tStr ≠ S1Type.tMap .tStr .tInt ∧
    buggyNonAtomTagKey (.tMap .tInt .tStr) = buggyNonAtomTagKey (.tMap .tStr .tInt) := by
  exact ⟨(by intro h; cases h), rfl⟩

/-- **CE_S90_4 (Depth-Budget Violation Negative Control)**:
    When the depth-budget precondition `typeDepth t ≤ d` is violated (`d = 1 < typeDepth [int] = 2`),
    even the fixed `s1CanonToksD` truncates both `[int]` and `[f64]` to `[.tArrOpen, .tTrunc, .tArrClose]`,
    proving the depth precondition in `s1CanonToksD_injective_of_depth` is necessary! -/
theorem ce_s90_4_depth_truncation_collision :
    typeDepth (.tArray .tInt) = 2 ∧
    S1Type.tArray .tInt ≠ S1Type.tArray .tF64 ∧
    s1CanonToksD 1 (.tArray .tInt) = s1CanonToksD 1 (.tArray .tF64) := by
  exact ⟨rfl, (by intro h; cases h), rfl⟩

/-- **CE_S90_5 (Non-Injective Hash Negative Control)**:
    If the runtime tag hash function collides on distinct canonical keys (`badTagOf _ = 42`),
    runtime `is`-dispatch breaks even when `s1NonAtomTagKeyToks` is injective, proving the
    `hinj` precondition in `lowerIsDispatch_sound` is necessary! -/
theorem ce_s90_5_colliding_hash_breaks_dispatch :
    let al : AliasEnv := fun _ => none
    let badTagOf : List TagTok → Nat := fun _ => 42
    s1NonAtomTagKeyToks al 8 (.tArray .tInt) ≠ s1NonAtomTagKeyToks al 8 (.tArray .tF64) ∧
    evalIsTest (badTagOf (s1NonAtomTagKeyToks al 8 (.tArray .tF64)))
               (badTagOf (s1NonAtomTagKeyToks al 8 (.tArray .tInt))) = true := by
  refine ⟨by decide, rfl⟩

end AuditS86S90UnionTagSound
