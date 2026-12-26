/-
  Wave 64 — Stage 1 CLAUDE_AUDIT S39 & S27:
  Uniform Builtin-vs-User `E_AMBIGUOUS_CALL` Across All Builtins & Overloads (S39)
  Plus Function-Value Named-Argument Permutation & Completeness Soundness (S27)
  (`verify/lean/Stage1S39S27BuiltinAmbiguityFnValNamedArgsSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36.0 formal soundness, completeness, and
  fail-closed verification proof of the Stage 1 call-dispatch ambiguity checker
  and function-value named-argument planner, aligned constructor-for-constructor
  with the self-hosted Zed compiler implementation:

    1. Stage 1 Type Algebra, Guarded-Union Payload Unwrapping (`eff_arg_ty`),
       and Coercion Compatibility (`s1_types_coerce_compat`), with idempotence,
       single-payload extraction, multi-payload fail-closed preservation, and
       `#any` universality theorems.
    2. Complete Core Builtin Catalog (all 60 core builtins across arities 0..3)
       & `builtin_fits_call` Specification (`readLine`/`clockNow`/`now`/`wallTime`,
       `abs`, `INT1_BUILTINS`, `F64_1_BUILTINS`, `len`, `f64`/`int`,
       `str_from_bytes`, `readFile`/`fileExists`, `min`/`max`, `INT2_BUILTINS`,
       `F64_2_BUILTINS`, `writeFile`, `clamp`, `fma`/`fmadd`), including
       arity-disjointness, cross-family non-overlap, `#any` absorption, and
       guarded-union transparency.
    3. Named-Argument Slot Planner (`plan_call_arg_slots`,
       `plan_method_call_arg_slots`, `reorder_arg_words`) with full inductive
       loop invariant (`PlanLoopInv`):
         - Exact left/right inverse bijection between `arg_to_slot` and
           `slot_from_arg` (total permutation on `Fin n` when no defaults apply).
         - General partial bijection + default completeness (`argc + defaultCount = nparams`,
           every omitted slot has `hasDefault = true`).
         - Fail-closed rejection of positional-after-named, arity overflow,
           unknown labels, anonymous-callee labels, duplicate labels (named+named
           and positional+named), and missing required parameters.
         - Written-order evaluation preservation and provable unreachability of
           `E_CALL_ARG_OOB` and `E_CALL_DEFAULT_OOB`.
    4. Uniform S39 Call Dispatch (`finish_call_emit`, `fn_sig_fits_call`):
         - Uniform `E_AMBIGUOUS_CALL` whenever BOTH a resolved user/foreign
           overload AND any core builtin fit the call site.
         - Zero silent builtin shadowing and zero silent user shadowing.
         - Non-overlapping user overload acceptance and same-module coexistence
           of non-overlapping user overloads alongside builtin calls.
         - Complete 2x2 dispatch partition, determinism, and universal 60-builtin
           ambiguity theorem.
    5. Function-Value Parameter Name Resolution (`arrow_pns_from_ty`,
       `find_field_arrow_pns`, `fnval_pns_from_expr`) and
       `reorder_fnval_call_args`:
         - Priority chain (lifted closures -> known fn refs -> AST exprs ->
           anonymous fallback).
         - Type-alias and guarded-union arrow-parameter extraction.
         - `if`-join branch agreement soundness and mismatch fail-closedness.
         - Struct-field ambiguity fail-closedness.
         - Positional passthrough, anonymous-callee named-arg rejection,
           end-to-end permutation soundness, OOB unreachability, and direct-vs-fnval
           semantic equivalence.
    6. Complete Kernel-Verified RTG Witness & Adversarial Counterexample Suite
       mirroring `audit_claude_s39_s27_ambig_fnval_rtg_tests.zed`, plus the
       master capstone soundness theorem.

  Aligned with:
    - `zed/selfhost/stage1_driver/lower_call_ambig.zed`
    - `zed/selfhost/stage1_driver/lower_call.zed` (`finish_call_emit`)
    - `zed/selfhost/stage1_driver/call_arg_reorder.zed`
    - `zed/selfhost/stage1_driver/tests/audit_claude_s39_s27_ambig_fnval_rtg_tests.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `partial`, zero `native_decide`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1S39S27BuiltinAmbiguityFnValNamedArgsSound

/-! ============================================================================
    SECTION 1: STAGE 1 TYPE ALGEBRA, GUARDED-UNION UNWRAPPING & COERCION
    ============================================================================ -/

/-- Stage 1 static types modeled from `stage1_driver/s1_types.zed` and
    `stage1_driver/lower_call_ambig.zed`. -/
inductive S1Type where
  | int
  | f64
  | rat
  | str
  | bytes
  | bool
  | any
  | array    (elem : S1Type)
  | map      (keyTy valTy : S1Type)
  | set      (elem : S1Type)
  | structTy (name : String)
  | atom     (tag : String)
  | atomVal  (tag : String) (payload : S1Type)
  | fnTy     (arity : Nat)
  | alias    (name : String)
  | union    (members : List S1Type)
  deriving Repr

mutual
  /-- Structural boolean equality for `S1Type` (handles nested `List S1Type`). -/
  def S1Type.beq : S1Type → S1Type → Bool
    | .int, .int => true
    | .f64, .f64 => true
    | .rat, .rat => true
    | .str, .str => true
    | .bytes, .bytes => true
    | .bool, .bool => true
    | .any, .any => true
    | .array e1, .array e2 => S1Type.beq e1 e2
    | .map k1 v1, .map k2 v2 => S1Type.beq k1 k2 && S1Type.beq v1 v2
    | .set e1, .set e2 => S1Type.beq e1 e2
    | .structTy n1, .structTy n2 => n1 == n2
    | .atom t1, .atom t2 => t1 == t2
    | .atomVal t1 p1, .atomVal t2 p2 => t1 == t2 && S1Type.beq p1 p2
    | .fnTy a1, .fnTy a2 => a1 == a2
    | .alias n1, .alias n2 => n1 == n2
    | .union ms1, .union ms2 => S1Type.beqList ms1 ms2
    | _, _ => false

  /-- Elementwise boolean equality for `List S1Type`. -/
  def S1Type.beqList : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => S1Type.beq x y && S1Type.beqList xs ys
    | _, _ => false
end

instance : BEq S1Type := ⟨S1Type.beq⟩

mutual
  theorem S1Type.beq_refl : ∀ t : S1Type, S1Type.beq t t = true
    | .int => rfl
    | .f64 => rfl
    | .rat => rfl
    | .str => rfl
    | .bytes => rfl
    | .bool => rfl
    | .any => rfl
    | .array e => S1Type.beq_refl e
    | .map k v => by simp [S1Type.beq, S1Type.beq_refl k, S1Type.beq_refl v]
    | .set e => S1Type.beq_refl e
    | .structTy n => by simp [S1Type.beq]
    | .atom t => by simp [S1Type.beq]
    | .atomVal t p => by simp [S1Type.beq, S1Type.beq_refl p]
    | .fnTy a => by simp [S1Type.beq]
    | .alias n => by simp [S1Type.beq]
    | .union ms => S1Type.beqList_refl ms

  theorem S1Type.beqList_refl : ∀ ms : List S1Type, S1Type.beqList ms ms = true
    | [] => rfl
    | x :: xs => by simp [S1Type.beqList, S1Type.beq_refl x, S1Type.beqList_refl xs]
end

mutual
  theorem S1Type.eq_of_beq : ∀ {t1 t2 : S1Type}, S1Type.beq t1 t2 = true → t1 = t2
    | .int, .int, _ => rfl
    | .f64, .f64, _ => rfl
    | .rat, .rat, _ => rfl
    | .str, .str, _ => rfl
    | .bytes, .bytes, _ => rfl
    | .bool, .bool, _ => rfl
    | .any, .any, _ => rfl
    | .array e1, .array e2, h => congrArg S1Type.array (S1Type.eq_of_beq h)
    | .map k1 v1, .map k2 v2, h => by
        simp only [S1Type.beq, Bool.and_eq_true] at h
        rw [S1Type.eq_of_beq h.1, S1Type.eq_of_beq h.2]
    | .set e1, .set e2, h => congrArg S1Type.set (S1Type.eq_of_beq h)
    | .structTy n1, .structTy n2, h => by
        simp only [S1Type.beq, beq_iff_eq] at h; exact congrArg S1Type.structTy h
    | .atom t1, .atom t2, h => by
        simp only [S1Type.beq, beq_iff_eq] at h; exact congrArg S1Type.atom h
    | .atomVal t1 p1, .atomVal t2 p2, h => by
        simp only [S1Type.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, S1Type.eq_of_beq h.2]
    | .fnTy a1, .fnTy a2, h => by
        simp only [S1Type.beq, beq_iff_eq] at h; exact congrArg S1Type.fnTy h
    | .alias n1, .alias n2, h => by
        simp only [S1Type.beq, beq_iff_eq] at h; exact congrArg S1Type.alias h
    | .union ms1, .union ms2, h => congrArg S1Type.union (S1Type.eq_of_beqList h)

  theorem S1Type.eq_of_beqList : ∀ {ms1 ms2 : List S1Type}, S1Type.beqList ms1 ms2 = true → ms1 = ms2
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
        simp only [S1Type.beqList, Bool.and_eq_true] at h
        rw [S1Type.eq_of_beq h.1, S1Type.eq_of_beqList h.2]
end

instance : LawfulBEq S1Type where
  eq_of_beq := S1Type.eq_of_beq
  rfl := S1Type.beq_refl _

instance : DecidableEq S1Type := fun a b =>
  if h : (a == b) = true then isTrue (S1Type.eq_of_beq h)
  else isFalse (fun heq => h (heq ▸ S1Type.beq_refl a))

/-- Lowered value representation with explicit `#arr` tag (matching `LowerVal`
    in `lower_call_ambig.zed:74` where `lv is #arr(_, _, _)` is checked directly
    in `is_len_arg`). -/
inductive LowerVal where
  | scalar (ty : S1Type) (tag : Int)
  | arr    (elemTy : S1Type) (len : Nat) (id : Nat)
  deriving Repr, DecidableEq

/-- Static type of a `LowerVal`, modeling `val_type_of`. -/
def valTypeOf : LowerVal → S1Type
  | .scalar ty _     => ty
  | .arr elemTy _ _  => .array elemTy

/-- Alias table mapping type-alias names to their expanded `S1Type`. -/
abbrev AliasEnv := List (String × S1Type)

/-- Lookup a type alias by name in `AliasEnv`. -/
def lookupAlias : AliasEnv → String → Option S1Type
  | [], _              => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupAlias rest nm

/-- Fuel-bounded alias expansion, modeling `s1_expand_alias`. -/
def expandAlias (env : AliasEnv) : Nat → S1Type → S1Type
  | 0, t => t
  | fuel + 1, t =>
      match t with
      | .alias nm =>
          match lookupAlias env nm with
          | some t' => expandAlias env fuel t'
          | none    => .alias nm
      | other => other

/-- Default fuel for alias expansion in `ModuleEnv`. -/
def defaultAliasFuel : Nat := 8

/-- Predicate matching `#atom(_)` or `#atomVal(_, _)` in `eff_arg_ty`
    (`lower_call_ambig.zed:58`). -/
def isAtomType : S1Type → Bool
  | .atom _      => true
  | .atomVal _ _ => true
  | _            => false

/-- Loop body of `eff_arg_ty` (`lower_call_ambig.zed:53-62`), counting
    non-atom union members and tracking the last seen non-atom member. -/
def countNonAtomMembers (env : AliasEnv) : List S1Type → S1Type → Nat → S1Type × Nat
  | [], hit, cnt => (hit, cnt)
  | m :: ms, hit, cnt =>
      let m' := expandAlias env defaultAliasFuel m
      if !isAtomType m' then
        countNonAtomMembers env ms m' (cnt + 1)
      else
        countNonAtomMembers env ms hit cnt

/-- Unwraps outer `#alias` and single non-atom guarded-union payload from `lv`'s
    type. Exact structural mirror of `eff_arg_ty` (`lower_call_ambig.zed:48-66`). -/
def effArgTy (env : AliasEnv) (lv : LowerVal) : S1Type :=
  let t0 := expandAlias env defaultAliasFuel (valTypeOf lv)
  match t0 with
  | .union ms =>
      let st := countNonAtomMembers env ms t0 0
      if st.2 == 1 then st.1 else t0
  | _ => t0

/-- Models `is_int_ty` (`lower_call_ambig.zed:68`). -/
def isIntTy : S1Type → Bool
  | .int => true
  | .any => true
  | _    => false

/-- Models `is_f64_ty` (`lower_call_ambig.zed:70`). -/
def isF64Ty : S1Type → Bool
  | .f64 => true
  | .rat => true
  | .any => true
  | _    => false

/-- Models `is_str_ty` (`lower_call_ambig.zed:72`). -/
def isStrTy : S1Type → Bool
  | .str => true
  | .any => true
  | _    => false

/-- Models `is_len_arg` (`lower_call_ambig.zed:74-80`). -/
def isLenArg (lv : LowerVal) (t : S1Type) : Bool :=
  match lv with
  | .arr _ _ _ => true
  | .scalar _ _ =>
      match t with
      | .array _ => true
      | .str     => true
      | .bytes   => true
      | .map _ _ => true
      | .set _   => true
      | .any     => true
      | _        => false

/-- Models `s1_types_coerce_compat` (`lower_call_typecheck.zed`):
    exact match after alias expansion, `#any` top compatibility, `rat` -> `f64`
    coercion, or guarded-union single-payload compatibility. -/
def typesCoerceCompat (env : AliasEnv) (actual expected : S1Type) : Bool :=
  let a := expandAlias env defaultAliasFuel actual
  let e := expandAlias env defaultAliasFuel expected
  if a == S1Type.any || e == S1Type.any then true
  else if a == e then true
  else
    match a, e with
    | .rat, .f64 => true
    | .union ms, _ =>
        let st := countNonAtomMembers env ms a 0
        if st.2 == 1 then st.1 == e || st.1 == S1Type.any else false
    | _, _ => false

/-! ### Section 1 Theorems: Type Predicates, Guarded-Union Unwrapping & Coercion -/

theorem expandAlias_nonAlias (env : AliasEnv) (fuel : Nat) (t : S1Type)
    (h : ∀ nm, t ≠ .alias nm) : expandAlias env fuel t = t := by
  cases fuel with
  | zero => rfl
  | succ f =>
      cases t with
      | alias nm => exact absurd rfl (h nm)
      | _ => rfl

theorem expandAlias_int (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .int = .int :=
  expandAlias_nonAlias env fuel .int (by intro _ h; cases h)

theorem expandAlias_f64 (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .f64 = .f64 :=
  expandAlias_nonAlias env fuel .f64 (by intro _ h; cases h)

theorem expandAlias_str (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .str = .str :=
  expandAlias_nonAlias env fuel .str (by intro _ h; cases h)

theorem expandAlias_any (env : AliasEnv) (fuel : Nat) :
    expandAlias env fuel .any = .any :=
  expandAlias_nonAlias env fuel .any (by intro _ h; cases h)

theorem effArgTy_scalar_int (env : AliasEnv) (n : Int) :
    effArgTy env (.scalar .int n) = .int := by
  simp [effArgTy, valTypeOf, expandAlias_int]

theorem effArgTy_scalar_f64 (env : AliasEnv) (n : Int) :
    effArgTy env (.scalar .f64 n) = .f64 := by
  simp [effArgTy, valTypeOf, expandAlias_f64]

theorem effArgTy_scalar_str (env : AliasEnv) (n : Int) :
    effArgTy env (.scalar .str n) = .str := by
  simp [effArgTy, valTypeOf, expandAlias_str]

theorem effArgTy_scalar_any (env : AliasEnv) (n : Int) :
    effArgTy env (.scalar .any n) = .any := by
  simp [effArgTy, valTypeOf, expandAlias_any]

theorem effArgTy_scalar_struct (env : AliasEnv) (sn : String) (n : Int) :
    effArgTy env (.scalar (.structTy sn) n) = .structTy sn := by
  simp [effArgTy, valTypeOf, expandAlias, defaultAliasFuel]

theorem effArgTy_arr (env : AliasEnv) (et : S1Type) (len id : Nat) :
    effArgTy env (.arr et len id) = .array et := by
  simp [effArgTy, valTypeOf, expandAlias, defaultAliasFuel]

theorem effArgTy_scalar_plain (env : AliasEnv) (t : S1Type) (n : Int)
    (hNonAlias : ∀ nm, t ≠ .alias nm) (hNonUnion : ∀ ms, t ≠ .union ms) :
    effArgTy env (.scalar t n) = t := by
  unfold effArgTy
  rw [valTypeOf, expandAlias_nonAlias env defaultAliasFuel t hNonAlias]
  cases t with
  | union ms => exact absurd rfl (hNonUnion ms)
  | _ => rfl

theorem countNonAtomMembers_cnt_ge (env : AliasEnv) (ms : List S1Type) (hit : S1Type) (cnt : Nat) :
    cnt ≤ (countNonAtomMembers env ms hit cnt).2 := by
  induction ms generalizing hit cnt with
  | nil => exact Nat.le_refl _
  | cons m rest ih =>
      simp only [countNonAtomMembers]
      split
      · exact Nat.le_trans (Nat.le_succ cnt) (ih _ (cnt + 1))
      · exact ih hit cnt

/-- Guarded union `[#atom tag, t]` unwraps to `t` when `t` is non-atom, non-alias. -/
theorem effArgTy_guarded_atom_right (env : AliasEnv) (tag : String) (t : S1Type) (n : Int)
    (hNonAlias : ∀ nm, t ≠ .alias nm) (hNonAtom : isAtomType t = false) :
    effArgTy env (.scalar (.union [.atom tag, t]) n) = t := by
  have ht := expandAlias_nonAlias env defaultAliasFuel t hNonAlias
  have ha : expandAlias env defaultAliasFuel (.atom tag) = .atom tag := rfl
  have hu : expandAlias env defaultAliasFuel (.union [.atom tag, t]) = .union [.atom tag, t] := rfl
  have haIs : isAtomType (.atom tag) = true := rfl
  unfold effArgTy
  rw [valTypeOf, hu]
  simp only [countNonAtomMembers, ha, ht, haIs, hNonAtom]
  rfl

/-- Guarded union `[t, #atomVal tag p]` unwraps to `t` when `t` is non-atom, non-alias. -/
theorem effArgTy_guarded_atomVal_left (env : AliasEnv) (tag : String) (p t : S1Type) (n : Int)
    (hNonAlias : ∀ nm, t ≠ .alias nm) (hNonAtom : isAtomType t = false) :
    effArgTy env (.scalar (.union [t, .atomVal tag p]) n) = t := by
  have ht := expandAlias_nonAlias env defaultAliasFuel t hNonAlias
  have ha : expandAlias env defaultAliasFuel (.atomVal tag p) = .atomVal tag p := rfl
  have hu : expandAlias env defaultAliasFuel (.union [t, .atomVal tag p]) = .union [t, .atomVal tag p] := rfl
  have haIs : isAtomType (.atomVal tag p) = true := rfl
  unfold effArgTy
  rw [valTypeOf, hu]
  simp only [countNonAtomMembers, ha, ht, haIs, hNonAtom]
  rfl

/-- Multi-payload union `[t1, t2]` fails closed and remains the original union type. -/
theorem effArgTy_multi_payload_preserved (env : AliasEnv) (t1 t2 : S1Type) (n : Int)
    (h1A : ∀ nm, t1 ≠ .alias nm) (h1N : isAtomType t1 = false)
    (h2A : ∀ nm, t2 ≠ .alias nm) (h2N : isAtomType t2 = false) :
    effArgTy env (.scalar (.union [t1, t2]) n) = .union [t1, t2] := by
  have ht1 := expandAlias_nonAlias env defaultAliasFuel t1 h1A
  have ht2 := expandAlias_nonAlias env defaultAliasFuel t2 h2A
  have hu : expandAlias env defaultAliasFuel (.union [t1, t2]) = .union [t1, t2] := rfl
  unfold effArgTy
  rw [valTypeOf, hu]
  simp only [countNonAtomMembers, ht1, ht2, h1N, h2N]
  rfl

/-- Atom-only union `[#atom a, #atom b]` fails closed and remains the original union type. -/
theorem effArgTy_atom_only_preserved (env : AliasEnv) (a b : String) (n : Int) :
    effArgTy env (.scalar (.union [.atom a, .atom b]) n) = .union [.atom a, .atom b] := by
  simp [effArgTy, valTypeOf, expandAlias, defaultAliasFuel, countNonAtomMembers, isAtomType]

/-- `#any` satisfies all builtin scalar/container type predicates. -/
theorem any_satisfies_all_preds (lv : LowerVal) :
    isIntTy .any = true ∧ isF64Ty .any = true ∧ isStrTy .any = true ∧ isLenArg lv .any = true := by
  cases lv <;> simp [isIntTy, isF64Ty, isStrTy, isLenArg]

/-- Concrete scalar families are pairwise disjoint. -/
theorem scalar_preds_disjoint :
    (isIntTy .f64 = false ∧ isIntTy .str = false ∧ isIntTy .bool = false) ∧
    (isF64Ty .int = false ∧ isF64Ty .str = false ∧ isF64Ty .bool = false) ∧
    (isStrTy .int = false ∧ isStrTy .f64 = false ∧ isStrTy .bool = false) := by
  decide

theorem structTy_not_scalar_or_len (sn : String) (n : Int) :
    isIntTy (.structTy sn) = false ∧
    isF64Ty (.structTy sn) = false ∧
    isStrTy (.structTy sn) = false ∧
    isLenArg (.scalar (.structTy sn) n) (.structTy sn) = false := by
  simp [isIntTy, isF64Ty, isStrTy, isLenArg]

theorem typesCoerceCompat_refl (env : AliasEnv) (t : S1Type) :
    typesCoerceCompat env t t = true := by
  simp [typesCoerceCompat]

theorem typesCoerceCompat_any_left (env : AliasEnv) (e : S1Type) :
    typesCoerceCompat env .any e = true := by
  simp [typesCoerceCompat, expandAlias_any]

theorem typesCoerceCompat_any_right (env : AliasEnv) (a : S1Type) :
    typesCoerceCompat env a .any = true := by
  simp [typesCoerceCompat, expandAlias_any]

theorem typesCoerceCompat_int_str_false (env : AliasEnv) :
    typesCoerceCompat env .int .str = false := by
  simp [typesCoerceCompat, expandAlias_int, expandAlias_str]

theorem typesCoerceCompat_str_int_false (env : AliasEnv) :
    typesCoerceCompat env .str .int = false := by
  simp [typesCoerceCompat, expandAlias_int, expandAlias_str]

theorem typesCoerceCompat_struct_int_false (env : AliasEnv) (sn : String) :
    typesCoerceCompat env (.structTy sn) .int = false := by
  simp [typesCoerceCompat, expandAlias, defaultAliasFuel]

/-! ============================================================================
    SECTION 2: COMPLETE CORE BUILTIN CATALOG & `builtinFitsCall` (S39)
    ============================================================================ -/

/-- Exact structural classification of every core builtin recognized by
    `builtin_fits_call` (`lower_call_ambig.zed:82-119`). -/
inductive BuiltinClass where
  | nullary
  | abs1
  | int1
  | f64_1
  | len1
  | conv1
  | strFromBytes1
  | str1
  | minMax2
  | int2
  | f64_2
  | writeFile2
  | clamp3
  | fma3
  deriving Repr, DecidableEq

/-- Maps a surface function name to its unique `BuiltinClass`, if it is a core
    builtin in `lower_call_ambig.zed:82-119`. -/
def classifyBuiltin : String → Option BuiltinClass
  | "readLine" | "clockNow" | "now" | "wallTime" => some .nullary
  | "abs" => some .abs1
  | "sign" | "bitNot" | "ctz" | "clz" | "popcnt" | "popcount"
  | "factorial" | "isqrt" | "ilog2" | "from_codepoint" | "char32" => some .int1
  | "fabs" | "sqrt" | "sin" | "cos" | "tan" | "exp" | "log"
  | "sinh" | "cosh" | "tanh" | "floor" | "ceil" | "trunc" | "round"
  | "expm1" | "log1p" | "floor_f64" | "ceil_f64" | "trunc_f64" => some .f64_1
  | "len" => some .len1
  | "f64" | "int" => some .conv1
  | "str_from_bytes" => some .strFromBytes1
  | "readFile" | "fileExists" => some .str1
  | "min" | "max" => some .minMax2
  | "bitAnd" | "bitOr" | "bitXor" | "shl" | "shr"
  | "lcm" | "ilog" | "midpoint" => some .int2
  | "pow" | "atan2" | "copysign" | "min_ieee" | "max_ieee" => some .f64_2
  | "writeFile" => some .writeFile2
  | "clamp" => some .clamp3
  | "fma" | "fmadd" => some .fma3
  | _ => none

/-- Required arity of each `BuiltinClass`. -/
def BuiltinClass.arity : BuiltinClass → Nat
  | .nullary       => 0
  | .abs1          => 1
  | .int1          => 1
  | .f64_1         => 1
  | .len1          => 1
  | .conv1         => 1
  | .strFromBytes1 => 1
  | .str1          => 1
  | .minMax2       => 2
  | .int2          => 2
  | .f64_2         => 2
  | .writeFile2    => 2
  | .clamp3        => 3
  | .fma3          => 3

/-- Returns `true` iff core builtin `cname` accepts the argument count and static
    types of `avs`. Exact semantic mirror of `builtin_fits_call`
    (`lower_call_ambig.zed:92-119`). -/
def builtinFitsCall (env : AliasEnv) (cname : String) (avs : List LowerVal) : Bool :=
  match classifyBuiltin cname, avs with
  | some .nullary, [] => true
  | some .abs1, [v0] =>
      let t0 := effArgTy env v0
      isIntTy t0 || isF64Ty t0
  | some .int1, [v0] =>
      isIntTy (effArgTy env v0)
  | some .f64_1, [v0] =>
      isF64Ty (effArgTy env v0)
  | some .len1, [v0] =>
      isLenArg v0 (effArgTy env v0)
  | some .conv1, [v0] =>
      let t0 := effArgTy env v0
      isIntTy t0 || isF64Ty t0 || isStrTy t0
  | some .strFromBytes1, [v0] =>
      let t0 := effArgTy env v0
      isStrTy t0 || (t0 == .bytes)
  | some .str1, [v0] =>
      isStrTy (effArgTy env v0)
  | some .minMax2, [v0, v1] =>
      let t0 := effArgTy env v0
      let t1 := effArgTy env v1
      (isIntTy t0 && isIntTy t1) || (isF64Ty t0 && isF64Ty t1)
  | some .int2, [v0, v1] =>
      isIntTy (effArgTy env v0) && isIntTy (effArgTy env v1)
  | some .f64_2, [v0, v1] =>
      isF64Ty (effArgTy env v0) && isF64Ty (effArgTy env v1)
  | some .writeFile2, [v0, v1] =>
      isStrTy (effArgTy env v0) && isStrTy (effArgTy env v1)
  | some .clamp3, [v0, v1, v2] =>
      isIntTy (effArgTy env v0) && isIntTy (effArgTy env v1) && isIntTy (effArgTy env v2)
  | some .fma3, [v0, v1, v2] =>
      isF64Ty (effArgTy env v0) && isF64Ty (effArgTy env v1) && isF64Ty (effArgTy env v2)
  | _, _ => false

/-- Complete flat list of all 60 core builtin names in `lower_call_ambig.zed`. -/
def allCoreBuiltinNames : List String :=
  [ "readLine", "clockNow", "now", "wallTime",
    "abs",
    "sign", "bitNot", "ctz", "clz", "popcnt", "popcount",
    "factorial", "isqrt", "ilog2", "from_codepoint", "char32",
    "fabs", "sqrt", "sin", "cos", "tan", "exp", "log",
    "sinh", "cosh", "tanh", "floor", "ceil", "trunc", "round",
    "expm1", "log1p", "floor_f64", "ceil_f64", "trunc_f64",
    "len",
    "f64", "int",
    "str_from_bytes",
    "readFile", "fileExists",
    "min", "max",
    "bitAnd", "bitOr", "bitXor", "shl", "shr", "lcm", "ilog", "midpoint",
    "pow", "atan2", "copysign", "min_ieee", "max_ieee",
    "writeFile",
    "clamp",
    "fma", "fmadd" ]

/-! ### Section 2 Theorems: Catalog Integrity, Arity Soundness & Non-Overlap -/

/-- All 60 core builtin names in the catalog are pairwise distinct (no name
    collides across builtin families or arities). -/
theorem allCoreBuiltinNames_nodup : allCoreBuiltinNames.Nodup := by
  decide

theorem allCoreBuiltinNames_count : allCoreBuiltinNames.length = 60 := by
  rfl

/-- Every builtin name in `allCoreBuiltinNames` is classified by `classifyBuiltin`. -/
theorem classifyBuiltin_complete :
    ∀ nm ∈ allCoreBuiltinNames, (classifyBuiltin nm).isSome = true := by
  decide

/-- Arity >= 4 never matches any core builtin. -/
theorem builtinFitsCall_arity_ge_4 (env : AliasEnv) (cname : String)
    (v0 v1 v2 v3 : LowerVal) (rest : List LowerVal) :
    builtinFitsCall env cname (v0 :: v1 :: v2 :: v3 :: rest) = false := by
  unfold builtinFitsCall
  cases classifyBuiltin cname with
  | none => rfl
  | some bc => cases bc <;> rfl

/-- If `builtinFitsCall` succeeds, `cname` is a classified builtin whose required
    arity equals `avs.length`. -/
theorem builtinFitsCall_implies_arity (env : AliasEnv) (cname : String) (avs : List LowerVal)
    (h : builtinFitsCall env cname avs = true) :
    ∃ bc, classifyBuiltin cname = some bc ∧ bc.arity = avs.length := by
  unfold builtinFitsCall at h
  cases hCls : classifyBuiltin cname with
  | none => simp [hCls] at h
  | some bc =>
      rw [hCls] at h
      cases bc <;> cases avs with
      | nil =>
          first | exact ⟨_, rfl, rfl⟩ | simp at h
      | cons v0 rest =>
          cases rest with
          | nil =>
              first | exact ⟨_, rfl, rfl⟩ | simp at h
          | cons v1 rest2 =>
              cases rest2 with
              | nil =>
                  first | exact ⟨_, rfl, rfl⟩ | simp at h
              | cons v2 rest3 =>
                  cases rest3 with
                  | nil =>
                      first | exact ⟨_, rfl, rfl⟩ | simp at h
                  | cons v3 rest4 =>
                      simp at h

/-- Non-builtin names never satisfy `builtinFitsCall` for any argument list. -/
theorem builtinFitsCall_unknown_false (env : AliasEnv) (cname : String) (avs : List LowerVal)
    (hNone : classifyBuiltin cname = none) :
    builtinFitsCall env cname avs = false := by
  simp [builtinFitsCall, hNone]

/-- Mismatched arity never satisfies `builtinFitsCall`. -/
theorem builtinFitsCall_wrong_arity_false (env : AliasEnv) (cname : String) (bc : BuiltinClass)
    (avs : List LowerVal) (hCls : classifyBuiltin cname = some bc) (hNe : avs.length ≠ bc.arity) :
    builtinFitsCall env cname avs = false := by
  cases h : builtinFitsCall env cname avs with
  | false => rfl
  | true =>
      obtain ⟨bc', hbc', hAr⟩ := builtinFitsCall_implies_arity env cname avs h
      rw [hCls] at hbc'
      injection hbc' with hEq
      subst hEq
      exact absurd hAr.symm hNe

/-- `#any` arguments always satisfy `builtinFitsCall` for any classified builtin
    at its matching arity. -/
theorem builtinFitsCall_any_universal (env : AliasEnv) (cname : String) (bc : BuiltinClass)
    (hCls : classifyBuiltin cname = some bc) :
    builtinFitsCall env cname (List.replicate bc.arity (.scalar .any 0)) = true := by
  unfold builtinFitsCall
  rw [hCls]
  cases bc <;>
    simp [BuiltinClass.arity, List.replicate, effArgTy_scalar_any,
          isIntTy, isF64Ty, isStrTy, isLenArg]

/-- Guarded-union transparency for unary builtins: wrapping a matching plain scalar
    argument in `#union [#atom tag, t]` preserves `builtinFitsCall = true`. -/
theorem builtinFitsCall_unary_guarded_union (env : AliasEnv) (cname tag : String)
    (t : S1Type) (n : Int)
    (hNonAlias : ∀ nm, t ≠ .alias nm)
    (hNonUnion : ∀ ms, t ≠ .union ms)
    (hNonAtom : isAtomType t = false)
    (hFits : builtinFitsCall env cname [.scalar t n] = true) :
    builtinFitsCall env cname [.scalar (.union [.atom tag, t]) n] = true := by
  have h1 := effArgTy_scalar_plain env t n hNonAlias hNonUnion
  have h2 := effArgTy_guarded_atom_right env tag t n hNonAlias hNonAtom
  unfold builtinFitsCall at hFits ⊢
  cases hCls : classifyBuiltin cname with
  | none =>
      rw [hCls] at hFits
      simp at hFits
  | some bc =>
      rw [hCls] at hFits
      cases bc <;> simp [h1, h2, isLenArg] at hFits ⊢ <;> exact hFits

/-- Cross-family non-overlap theorems for key S39 cases. -/
theorem builtinFitsCall_max_str_unary_false (env : AliasEnv) (n : Int) :
    builtinFitsCall env "max" [.scalar .str n] = false := rfl

theorem builtinFitsCall_max_struct_binary_false (env : AliasEnv) (sn : String) (n1 n2 : Int) :
    builtinFitsCall env "max" [.scalar (.structTy sn) n1, .scalar (.structTy sn) n2] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_struct, isIntTy, isF64Ty]

theorem builtinFitsCall_abs_str_false (env : AliasEnv) (n : Int) :
    builtinFitsCall env "abs" [.scalar .str n] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_str, isIntTy, isF64Ty]

theorem builtinFitsCall_len_struct_false (env : AliasEnv) (sn : String) (n : Int) :
    builtinFitsCall env "len" [.scalar (.structTy sn) n] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_struct, isLenArg]

theorem builtinFitsCall_pow_int_int_false (env : AliasEnv) (n1 n2 : Int) :
    builtinFitsCall env "pow" [.scalar .int n1, .scalar .int n2] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_int, isF64Ty]

theorem builtinFitsCall_bitAnd_str_str_false (env : AliasEnv) (n1 n2 : Int) :
    builtinFitsCall env "bitAnd" [.scalar .str n1, .scalar .str n2] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_str, isIntTy]

theorem builtinFitsCall_clamp_f64_false (env : AliasEnv) (n1 n2 n3 : Int) :
    builtinFitsCall env "clamp" [.scalar .f64 n1, .scalar .f64 n2, .scalar .f64 n3] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_f64, isIntTy]

theorem builtinFitsCall_sqrt_int_false (env : AliasEnv) (n : Int) :
    builtinFitsCall env "sqrt" [.scalar .int n] = false := by
  simp [builtinFitsCall, classifyBuiltin, effArgTy_scalar_int, isF64Ty]

/-! ============================================================================
    SECTION 3: NAMED-ARGUMENT SLOT PLANNER (`plan_call_arg_slots` / S27)
    BIJECTION, COMPLETENESS, FAIL-CLOSEDNESS & OOB-FREE REORDERING
    ============================================================================ -/

/-- Call-site argument label: `none` for positional (`""` in Zed), `some lbl` for
    named or punned argument. -/
abbrev ArgLabel := Option String

/-- Fail-closed slot-planning errors mirroring `call_arg_reorder.zed:85-89`. -/
inductive PlanError where
  | posAfterNamed
  | callArity
  | unknownArg   (lbl : String)
  | duplicateArg (lbl : String)
  | missingArg   (param : String)
  deriving Repr, DecidableEq

/-- Validated call-argument permutation and default-fill plan mirroring
    `struct ArgMapPlan` (`call_arg_reorder.zed:24`). -/
structure ArgMapPlan where
  slotFromArg  : List (Option Nat)
  argToSlot    : List Nat
  needsReorder : Bool
  defaultCount : Nat
  deriving Repr, DecidableEq

/-- Finds the first formal parameter index matching `label`, starting at `idx`. -/
def findParamIndexAux : List String → String → Nat → Option Nat
  | [], _, _ => none
  | p :: ps, lbl, idx => if p == lbl then some idx else findParamIndexAux ps lbl (idx + 1)

/-- Models `find_param_index` (`call_arg_reorder.zed:47-57`). Rejects `""` and `"_"`. -/
def findParamIndex (pns : List String) (lbl : String) : Option Nat :=
  if lbl == "" || lbl == "_" then none
  else findParamIndexAux pns lbl 0

/-- Counts `some _` entries in a slot vector. -/
def countSome : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => countSome rest
  | some _ :: rest => countSome rest + 1

/-- Counts `none` entries in a slot vector. -/
def countNone : List (Option Nat) → Nat
  | [] => 0
  | none :: rest => countNone rest + 1
  | some _ :: rest => countNone rest

/-- Loop state for `plan_call_arg_slots` (`call_arg_reorder.zed:97-134`). -/
structure PlanState where
  slots        : List (Option Nat)
  argMap       : List Nat
  nextPos      : Nat
  seenNamed    : Bool
  needsReorder : Bool
  deriving Repr, DecidableEq

/-- Single iteration of `plan_call_arg_slots` (`call_arg_reorder.zed:105-133`). -/
def planStep (pns : List String) (st : PlanState) (argIdx : Nat) (lbl : ArgLabel) :
    Except PlanError PlanState :=
  match lbl with
  | none =>
      if st.seenNamed then
        .error .posAfterNamed
      else if st.nextPos ≥ pns.length then
        .error .callArity
      else
        .ok {
          slots        := st.slots.set st.nextPos (some argIdx)
          argMap       := st.argMap ++ [st.nextPos]
          nextPos      := st.nextPos + 1
          seenNamed    := false
          needsReorder := st.needsReorder || (st.nextPos != argIdx)
        }
  | some name =>
      match findParamIndex pns name with
      | none => .error (.unknownArg name)
      | some p =>
          match st.slots[p]? with
          | some (some _) => .error (.duplicateArg name)
          | _ =>
              .ok {
                slots        := st.slots.set p (some argIdx)
                argMap       := st.argMap ++ [p]
                nextPos      := st.nextPos
                seenNamed    := true
                needsReorder := st.needsReorder || (p != argIdx)
              }

/-- Processes remaining argument labels starting at written index `argIdx`. -/
def planLoop (pns : List String) (st : PlanState) (argIdx : Nat) :
    List ArgLabel → Except PlanError PlanState
  | [] => .ok st
  | lbl :: rest =>
      match planStep pns st argIdx lbl with
      | .error e => .error e
      | .ok st'  => planLoop pns st' (argIdx + 1) rest

/-- Helper for `validate_missing_slots` (`call_arg_reorder.zed:61-78`), written by
    structural recursion on `pns` for instant kernel reduction. -/
def validateMissingAux :
    List String → List Bool → List (Option Nat) → Nat → Except PlanError Nat
  | [], _, _, defCnt => .ok defCnt
  | pn :: pnsRest, hasDef, slots, defCnt =>
      let hdDef := match hasDef with | b :: _ => b | [] => false
      let tlDef := match hasDef with | _ :: tl => tl | [] => []
      let hdSlot := match slots with | s :: _ => s | [] => none
      let tlSlot := match slots with | _ :: tl => tl | [] => []
      match hdSlot with
      | some _ => validateMissingAux pnsRest tlDef tlSlot defCnt
      | none =>
          if hdDef then
            validateMissingAux pnsRest tlDef tlSlot (defCnt + 1)
          else
            .error (.missingArg pn)

/-- Models `validate_missing_slots` (`call_arg_reorder.zed:61-78`). -/
def validateMissingSlots (pns : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) : Except PlanError Nat :=
  validateMissingAux pns hasDefault slots 0

/-- Models `plan_call_arg_slots` (`call_arg_reorder.zed:93-146`). -/
def planCallArgSlots (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) : Except PlanError ArgMapPlan :=
  let init : PlanState := {
    slots        := List.replicate pns.length none
    argMap       := []
    nextPos      := 0
    seenNamed    := false
    needsReorder := false
  }
  match planLoop pns init 0 lbs with
  | .error e => .error e
  | .ok st =>
      match validateMissingSlots pns hasDefault st.slots with
      | .error e => .error e
      | .ok defCnt =>
          .ok {
            slotFromArg  := st.slots
            argToSlot    := st.argMap
            needsReorder := st.needsReorder
            defaultCount := defCnt
          }

/-- Models `plan_method_call_arg_slots` (`call_arg_reorder.zed:158-169`). -/
def planMethodCallArgSlots (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) : Except PlanError ArgMapPlan :=
  planCallArgSlots pns hasDefault (none :: lbs)

/-- Reordering errors mirroring `call_arg_reorder.zed:192,201`. -/
inductive ReorderError where
  | argOob
  | defaultOob
  deriving Repr, DecidableEq

/-- Helper for `reorder_arg_words` (`call_arg_reorder.zed:183-210`). -/
def reorderArgWordsAux {α : Type} (evalVals defaultVals : List α) :
    List (Option Nat) → Nat → Except ReorderError (List α)
  | [], _ => .ok []
  | some src :: rest, p =>
      match evalVals[src]? with
      | none => .error .argOob
      | some v =>
          match reorderArgWordsAux evalVals defaultVals rest (p + 1) with
          | .error e => .error e
          | .ok tl   => .ok (v :: tl)
  | none :: rest, p =>
      match defaultVals[p]? with
      | none => .error .defaultOob
      | some d =>
          match reorderArgWordsAux evalVals defaultVals rest (p + 1) with
          | .error e => .error e
          | .ok tl   => .ok (d :: tl)

/-- Models `reorder_arg_words` (`call_arg_reorder.zed:183-210`), polymorphic over
    any value type `α` (covering both raw integer words and `LowerVal`). -/
def reorderArgWords {α : Type} (plan : ArgMapPlan) (evalVals defaultVals : List α) :
    Except ReorderError (List α) :=
  reorderArgWordsAux evalVals defaultVals plan.slotFromArg 0

/-! ### Section 3 Lemmas: `findParamIndex`, `Nodup`, `countSome`/`countNone`, & `PlanLoopInv` -/

theorem nodup_getElem_inj {α : Type} {xs : List α} (hNodup : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i] = xs[j]) :
    i = j := by
  induction xs generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x rest ih =>
      rw [List.nodup_cons] at hNodup
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exfalso
              exact hNodup.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exfalso
              exact hNodup.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
          | succ j' =>
              simp only [List.getElem_cons_succ] at heq
              exact congrArg Nat.succ (ih hNodup.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem findParamIndexAux_sound (ps : List String) (lbl : String) (base p : Nat)
    (h : findParamIndexAux ps lbl base = some p) :
    base ≤ p ∧ p - base < ps.length ∧ ps[p - base]? = some lbl := by
  induction ps generalizing base with
  | nil => simp [findParamIndexAux] at h
  | cons hd tl ih =>
      simp only [findParamIndexAux] at h
      split at h
      · rename_i heq
        injection h with hp
        subst hp
        have hStr : hd = lbl := by simpa using heq
        exact ⟨Nat.le_refl _, by simp, by simp [hStr]⟩
      · obtain ⟨hGe, hLt, hGet⟩ := ih (base + 1) h
        have hSub : p - base = (p - (base + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [hSub]
        simpa using hGet

theorem findParamIndex_sound (pns : List String) (lbl : String) (p : Nat)
    (h : findParamIndex pns lbl = some p) :
    p < pns.length ∧ pns[p]? = some lbl ∧ lbl ≠ "" ∧ lbl ≠ "_" := by
  unfold findParamIndex at h
  split at h
  · cases h
  · rename_i hNot
    obtain ⟨_, hLt, hGet⟩ := findParamIndexAux_sound pns lbl 0 p h
    simp only [Nat.sub_zero] at hLt hGet
    have hNe1 : lbl ≠ "" := by intro heq; subst heq; simp at hNot
    have hNe2 : lbl ≠ "_" := by intro heq; subst heq; simp at hNot
    exact ⟨hLt, hGet, hNe1, hNe2⟩

theorem findParamIndex_all_empty_none (pns : List String) (lbl : String)
    (hEmpty : ∀ p, p < pns.length → pns[p]? = some "") :
    findParamIndex pns lbl = none := by
  cases h : findParamIndex pns lbl with
  | none => rfl
  | some p =>
      obtain ⟨hLt, hGet, hNe, _⟩ := findParamIndex_sound pns lbl p h
      rw [hEmpty p hLt] at hGet
      injection hGet with hEq
      exact absurd hEq.symm hNe

theorem findParamIndex_replicate_empty_none (n : Nat) (lbl : String) :
    findParamIndex (List.replicate n "") lbl = none := by
  apply findParamIndex_all_empty_none
  intro p hp
  simp only [List.length_replicate] at hp
  simp [hp]

theorem countSome_add_countNone (xs : List (Option Nat)) :
    countSome xs + countNone xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases x <;> simp [countSome, countNone] <;> omega

theorem countSome_replicate_none (n : Nat) :
    countSome (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate, countSome] using ih

theorem countSome_set_from_none (xs : List (Option Nat)) (p v : Nat)
    (hNone : xs[p]? = some none) :
    countSome (xs.set p (some v)) = countSome xs + 1 := by
  induction xs generalizing p with
  | nil => simp at hNone
  | cons x rest ih =>
      cases p with
      | zero =>
          simp at hNone
          subst hNone
          simp [List.set, countSome]
      | succ k =>
          simp at hNone
          cases x with
          | none =>
              simp only [List.set, countSome]
              exact ih k hNone
          | some w =>
              simp only [List.set, countSome]
              have := ih k hNone
              omega

/-- Complete inductive invariant maintained across every step of `planLoop`. -/
structure PlanLoopInv (pns : List String) (allLbs : List ArgLabel) (idx : Nat) (st : PlanState) : Prop where
  slotsLen     : st.slots.length = pns.length
  argMapLen    : st.argMap.length = idx
  boundCount   : countSome st.slots = idx
  argMapBound  : ∀ (i p : Nat), st.argMap[i]? = some p → p < pns.length
  leftInv      : ∀ (i p : Nat), st.argMap[i]? = some p → st.slots[p]? = some (some i)
  rightInv     : ∀ (p i : Nat), st.slots[p]? = some (some i) → i < idx ∧ st.argMap[i]? = some p
  posPrefix    : st.seenNamed = false → st.nextPos = idx ∧ ∀ (i : Nat), i < idx → st.argMap[i]? = some i
  namedSetsFlg : ∀ (i : Nat) (lbl : String), i < idx → allLbs[i]? = some (some lbl) → st.seenNamed = true
  labelMatch   : ∀ (i : Nat) (lbl : String) (p : Nat), i < idx → allLbs[i]? = some (some lbl) →
                   st.argMap[i]? = some p → pns[p]? = some lbl ∧ lbl ≠ "" ∧ lbl ≠ "_"
  noReorderId  : st.needsReorder = false → ∀ (i : Nat), i < idx → st.argMap[i]? = some i

/-- Initial state satisfies `PlanLoopInv` at `idx = 0`. -/
theorem planLoopInv_init (pns : List String) (allLbs : List ArgLabel) :
    PlanLoopInv pns allLbs 0 {
      slots        := List.replicate pns.length none
      argMap       := []
      nextPos      := 0
      seenNamed    := false
      needsReorder := false
    } where
  slotsLen     := by simp
  argMapLen    := rfl
  boundCount   := countSome_replicate_none pns.length
  argMapBound  := by intro i p h; simp at h
  leftInv      := by intro i p h; simp at h
  rightInv     := by
    intro p i h
    by_cases hp : p < pns.length
    · simp [hp] at h
    · simp [hp] at h
  posPrefix    := by intro _; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  namedSetsFlg := by intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  labelMatch   := by intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
  noReorderId  := by intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)

/-- Every successful `planStep` preserves `PlanLoopInv`. -/
theorem planStep_preserves_inv (pns : List String) (allLbs : List ArgLabel)
    (idx : Nat) (st st' : PlanState) (lbl : ArgLabel)
    (hInv : PlanLoopInv pns allLbs idx st)
    (hAt  : allLbs[idx]? = some lbl)
    (hStep : planStep pns st idx lbl = .ok st') :
    PlanLoopInv pns allLbs (idx + 1) st' := by
  have hALen := hInv.argMapLen
  have hSLen := hInv.slotsLen
  cases lbl with
  | none =>
      unfold planStep at hStep
      simp only at hStep
      split at hStep; · cases hStep
      rename_i hNotSeen
      have hSeenFalse : st.seenNamed = false := by
        cases hs : st.seenNamed <;> simp_all
      split at hStep; · cases hStep
      rename_i hNotGe
      have hNextLt : st.nextPos < pns.length := Nat.lt_of_not_le hNotGe
      injection hStep with hEq
      subst hEq
      obtain ⟨hNextEq, hPrevId⟩ := hInv.posPrefix hSeenFalse
      have hSlotNone : st.slots[st.nextPos]? = some none := by
        have hLtS : st.nextPos < st.slots.length := by rw [hInv.slotsLen]; exact hNextLt
        cases hGet : st.slots[st.nextPos]? with
        | none =>
            have := List.getElem?_eq_none_iff.mp hGet
            omega
        | some opt =>
            cases opt with
            | none => rfl
            | some j =>
                obtain ⟨hjLt, hjMap⟩ := hInv.rightInv st.nextPos j hGet
                have hId := hPrevId j hjLt
                rw [hId] at hjMap
                injection hjMap with hjEq
                omega
      refine {
        slotsLen := by simp [hInv.slotsLen]
        argMapLen := by simp [hInv.argMapLen]
        boundCount := by
          rw [countSome_set_from_none st.slots st.nextPos idx hSlotNone, hInv.boundCount]
        argMapBound := by
          intro i p hi
          by_cases hlt : i < st.argMap.length
          · rw [List.getElem?_append_left hlt] at hi
            exact hInv.argMapBound i p hi
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
            have hZero : i - st.argMap.length = 0 := by
              cases hd : i - st.argMap.length with
              | zero => rfl
              | succ k => simp [hd] at hi
            simp only [hZero, List.getElem?_cons_zero] at hi
            injection hi with hp
            subst hp
            exact hNextLt
        leftInv := by
          intro i p hi
          by_cases hlt : i < st.argMap.length
          · rw [List.getElem?_append_left hlt] at hi
            have hPrev := hInv.leftInv i p hi
            have hNe : st.nextPos ≠ p := by
              intro heq; subst heq
              rw [hSlotNone] at hPrev; cases hPrev
            rw [List.getElem?_set_ne hNe]
            exact hPrev
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
            have hZero : i - st.argMap.length = 0 := by
              cases hd : i - st.argMap.length with
              | zero => rfl
              | succ k => simp [hd] at hi
            simp only [hZero, List.getElem?_cons_zero] at hi
            injection hi with hp
            subst hp
            have hiEq : i = idx := by omega
            subst hiEq
            have hLtS : st.nextPos < st.slots.length := by rw [hInv.slotsLen]; exact hNextLt
            rw [List.getElem?_set_self hLtS]
        rightInv := by
          intro p i hp
          by_cases heq : st.nextPos = p
          · subst heq
            have hLtS : st.nextPos < st.slots.length := by rw [hInv.slotsLen]; exact hNextLt
            rw [List.getElem?_set_self hLtS] at hp
            injection hp with hopt
            injection hopt with hiEq
            subst hiEq
            refine ⟨Nat.lt_succ_self idx, ?_⟩
            rw [List.getElem?_append_right (by omega), hInv.argMapLen]
            simp
          · rw [List.getElem?_set_ne heq] at hp
            obtain ⟨hiLt, hiMap⟩ := hInv.rightInv p i hp
            refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
            rw [List.getElem?_append_left (by omega)]
            exact hiMap
        posPrefix := by
          intro _
          refine ⟨by dsimp only; omega, ?_⟩
          intro i hi
          by_cases hlt : i < idx
          · rw [List.getElem?_append_left (by omega)]
            exact hPrevId i hlt
          · have hiEq : i = idx := by omega
            subst hiEq
            rw [List.getElem?_append_right (by omega), hInv.argMapLen]
            simp [hNextEq]
        namedSetsFlg := by
          intro i l hi hL
          by_cases hlt : i < idx
          · have := hInv.namedSetsFlg i l hlt hL
            rw [hSeenFalse] at this
            cases this
          · have hiEq : i = idx := by omega
            subst hiEq
            rw [hAt] at hL
            cases hL
        labelMatch := by
          intro i l p hi hL hMap
          by_cases hlt : i < idx
          · rw [List.getElem?_append_left (by omega)] at hMap
            exact hInv.labelMatch i l p hlt hL hMap
          · have hiEq : i = idx := by omega
            subst hiEq
            rw [hAt] at hL
            cases hL
        noReorderId := by
          intro hNo i hi
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNo
          by_cases hlt : i < idx
          · rw [List.getElem?_append_left (by omega)]
            exact hInv.noReorderId hNo.1 i hlt
          · have hiEq : i = idx := by omega
            subst hiEq
            rw [List.getElem?_append_right (by omega), hInv.argMapLen]
            simp [hNo.2]
      }
  | some name =>
      unfold planStep at hStep
      simp only at hStep
      cases hFind : findParamIndex pns name with
      | none => simp [hFind] at hStep
      | some p =>
          simp only [hFind] at hStep
          obtain ⟨hpLt, hpGet, hNeEmpty, hNeUnder⟩ := findParamIndex_sound pns name p hFind
          have hLtS : p < st.slots.length := by rw [hInv.slotsLen]; exact hpLt
          have hSlotNone : st.slots[p]? = some none := by
            cases hGet : st.slots[p]? with
            | none =>
                have := List.getElem?_eq_none_iff.mp hGet
                omega
            | some opt =>
                cases opt with
                | none => rfl
                | some j => simp [hGet] at hStep
          rw [hSlotNone] at hStep
          injection hStep with hEq
          subst hEq
          refine {
            slotsLen := by simp [hInv.slotsLen]
            argMapLen := by simp [hInv.argMapLen]
            boundCount := by
              rw [countSome_set_from_none st.slots p idx hSlotNone, hInv.boundCount]
            argMapBound := by
              intro i q hi
              by_cases hlt : i < st.argMap.length
              · rw [List.getElem?_append_left hlt] at hi
                exact hInv.argMapBound i q hi
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
                have hZero : i - st.argMap.length = 0 := by
                  cases hd : i - st.argMap.length with
                  | zero => rfl
                  | succ k => simp [hd] at hi
                simp only [hZero, List.getElem?_cons_zero] at hi
                injection hi with hq
                subst hq
                exact hpLt
            leftInv := by
              intro i q hi
              by_cases hlt : i < st.argMap.length
              · rw [List.getElem?_append_left hlt] at hi
                have hPrev := hInv.leftInv i q hi
                have hNe : p ≠ q := by
                  intro heq; subst heq
                  rw [hSlotNone] at hPrev; cases hPrev
                rw [List.getElem?_set_ne hNe]
                exact hPrev
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
                have hZero : i - st.argMap.length = 0 := by
                  cases hd : i - st.argMap.length with
                  | zero => rfl
                  | succ k => simp [hd] at hi
                simp only [hZero, List.getElem?_cons_zero] at hi
                injection hi with hq
                subst hq
                have hiEq : i = idx := by omega
                subst hiEq
                rw [List.getElem?_set_self hLtS]
            rightInv := by
              intro q i hq
              by_cases heq : p = q
              · subst heq
                rw [List.getElem?_set_self hLtS] at hq
                injection hq with hopt
                injection hopt with hiEq
                subst hiEq
                refine ⟨Nat.lt_succ_self idx, ?_⟩
                rw [List.getElem?_append_right (by omega), hInv.argMapLen]
                simp
              · rw [List.getElem?_set_ne heq] at hq
                obtain ⟨hiLt, hiMap⟩ := hInv.rightInv q i hq
                refine ⟨Nat.lt_succ_of_lt hiLt, ?_⟩
                rw [List.getElem?_append_left (by omega)]
                exact hiMap
            posPrefix := by intro h; cases h
            namedSetsFlg := by intro _ _ _ _; rfl
            labelMatch := by
              intro i l q hi hL hMap
              by_cases hlt : i < idx
              · rw [List.getElem?_append_left (by omega)] at hMap
                exact hInv.labelMatch i l q hlt hL hMap
              · have hiEq : i = idx := by omega
                subst hiEq
                rw [hAt] at hL
                injection hL with hOpt
                injection hOpt with hLblEq
                subst hLblEq
                rw [List.getElem?_append_right (by omega), hInv.argMapLen] at hMap
                simp only [Nat.sub_self, List.getElem?_cons_zero] at hMap
                injection hMap with hqEq
                subst hqEq
                exact ⟨hpGet, hNeEmpty, hNeUnder⟩
            noReorderId := by
              intro hNo i hi
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hNo
              by_cases hlt : i < idx
              · rw [List.getElem?_append_left (by omega)]
                exact hInv.noReorderId hNo.1 i hlt
              · have hiEq : i = idx := by omega
                subst hiEq
                rw [List.getElem?_append_right (by omega), hInv.argMapLen]
                simp [hNo.2]
          }

/-- Inductive preservation of `PlanLoopInv` across the entire `planLoop`. -/
theorem planLoop_preserves_inv (pns : List String) (allLbs : List ArgLabel)
    (rest : List ArgLabel) (idx : Nat) (st st' : PlanState)
    (hInv : PlanLoopInv pns allLbs idx st)
    (hDrop : allLbs.drop idx = rest)
    (hLoop : planLoop pns st idx rest = .ok st') :
    PlanLoopInv pns allLbs (idx + rest.length) st' := by
  induction rest generalizing idx st with
  | nil =>
      simp [planLoop] at hLoop
      subst hLoop
      simpa using hInv
  | cons lbl tl ih =>
      simp only [planLoop] at hLoop
      cases hStep : planStep pns st idx lbl with
      | error e => simp [hStep] at hLoop
      | ok st1 =>
          simp only [hStep] at hLoop
          have hAt : allLbs[idx]? = some lbl := by
            have := congrArg (fun xs => xs[0]?) hDrop
            simpa [List.getElem?_drop] using this
          have hInv1 := planStep_preserves_inv pns allLbs idx st st1 lbl hInv hAt hStep
          have hDrop1 : allLbs.drop (idx + 1) = tl := by
            rw [← List.drop_drop, hDrop]
            rfl
          have hRes := ih (idx + 1) st1 hInv1 hDrop1 hLoop
          simpa [Nat.add_assoc, Nat.add_comm 1 tl.length] using hRes

/-- Soundness of `validateMissingAux`: every unbound slot has `hasDefault = true`,
    and the returned count equals the exact number of `none` slots. -/
theorem validateMissingAux_sound (pns : List String) (hasDefault : List Bool)
    (slots : List (Option Nat)) (hLen : slots.length = pns.length)
    (acc defCnt : Nat) (hVal : validateMissingAux pns hasDefault slots acc = .ok defCnt) :
    (∀ q, q < pns.length → slots[q]? = some none → hasDefault[q]?.getD false = true) ∧
    defCnt = acc + countNone slots := by
  induction pns generalizing hasDefault slots acc with
  | nil =>
      cases slots with
      | nil =>
          simp only [validateMissingAux] at hVal
          injection hVal with hEq
          exact ⟨fun q hq => absurd hq (Nat.not_lt_zero _), by simp [countNone, hEq]⟩
      | cons _ _ => simp at hLen
  | cons pn pnsRest ih =>
      cases slots with
      | nil => simp at hLen
      | cons s slotsRest =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          cases hasDefault with
          | nil =>
              cases s with
              | some _ =>
                  simp only [validateMissingAux] at hVal
                  obtain ⟨hForall, hCnt⟩ := ih [] slotsRest hLen acc hVal
                  refine ⟨?_, by simp [countNone, hCnt]⟩
                  intro q hq hNone
                  cases q with
                  | zero => simp at hNone
                  | succ q' =>
                      have hRes := hForall q' (Nat.lt_of_succ_lt_succ hq) (by simpa using hNone)
                      simp at hRes
              | none =>
                  simp [validateMissingAux] at hVal
          | cons b tl =>
              cases s with
              | some _ =>
                  simp only [validateMissingAux] at hVal
                  obtain ⟨hForall, hCnt⟩ := ih tl slotsRest hLen acc hVal
                  refine ⟨?_, by simp [countNone, hCnt]⟩
                  intro q hq hNone
                  cases q with
                  | zero => simp at hNone
                  | succ q' =>
                      exact hForall q' (Nat.lt_of_succ_lt_succ hq) (by simpa using hNone)
              | none =>
                  simp only [validateMissingAux] at hVal
                  cases b with
                  | false => simp at hVal
                  | true =>
                      simp only [↓reduceIte] at hVal
                      obtain ⟨hForall, hCnt⟩ := ih tl slotsRest hLen (acc + 1) hVal
                      refine ⟨?_, by simp [countNone]; omega⟩
                      intro q hq hNone
                      cases q with
                      | zero => rfl
                      | succ q' =>
                          exact hForall q' (Nat.lt_of_succ_lt_succ hq) (by simpa using hNone)

/-! ### Section 3 Main Theorems: S27 Bijection, Completeness, Fail-Closedness & OOB-Freedom -/

/-- Master structural invariant of any successful `planCallArgSlots` plan:
    - `slotFromArg.length = pns.length`, `argToSlot.length = lbs.length`
    - Exact slot accounting: `lbs.length + plan.defaultCount = pns.length`
    - Partial bijection: `argToSlot` and `slotFromArg` are exact left/right inverses
    - Default completeness: every omitted slot has `hasDefault = true`
    - Label fidelity: every named argument lands at a formal parameter with matching name. -/
theorem planCallArgSlots_sound (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (plan : ArgMapPlan)
    (hOk : planCallArgSlots pns hasDefault lbs = .ok plan) :
    plan.slotFromArg.length = pns.length ∧
    plan.argToSlot.length = lbs.length ∧
    lbs.length + plan.defaultCount = pns.length ∧
    (∀ (i p : Nat), plan.argToSlot[i]? = some p → p < pns.length ∧ plan.slotFromArg[p]? = some (some i)) ∧
    (∀ (p i : Nat), plan.slotFromArg[p]? = some (some i) → i < lbs.length ∧ plan.argToSlot[i]? = some p) ∧
    (∀ (p : Nat), p < pns.length → plan.slotFromArg[p]? = some none → hasDefault[p]?.getD false = true) ∧
    (∀ (i : Nat) (lbl : String) (p : Nat), i < lbs.length → lbs[i]? = some (some lbl) →
      plan.argToSlot[i]? = some p → pns[p]? = some lbl ∧ lbl ≠ "" ∧ lbl ≠ "_") ∧
    (plan.needsReorder = false → ∀ (i : Nat), i < lbs.length → plan.argToSlot[i]? = some i) := by
  unfold planCallArgSlots at hOk
  cases hLoop : planLoop pns {
    slots := List.replicate pns.length none
    argMap := []
    nextPos := 0
    seenNamed := false
    needsReorder := false
  } 0 lbs with
  | error e => simp [hLoop] at hOk
  | ok st =>
      simp only [hLoop] at hOk
      cases hVal : validateMissingSlots pns hasDefault st.slots with
      | error e => simp [hVal] at hOk
      | ok defCnt =>
          simp only [hVal] at hOk
          injection hOk with hPlan
          subst hPlan
          have hInv0 := planLoopInv_init pns lbs
          have hInv := planLoop_preserves_inv pns lbs lbs 0 _ st hInv0 (List.drop_zero) hLoop
          simp only [Nat.zero_add] at hInv
          obtain ⟨hDefAll, hDefCnt⟩ :=
            validateMissingAux_sound pns hasDefault st.slots hInv.slotsLen 0 defCnt hVal
          simp only [Nat.zero_add] at hDefCnt
          have hSum := countSome_add_countNone st.slots
          rw [hInv.boundCount, hInv.slotsLen] at hSum
          refine ⟨hInv.slotsLen, hInv.argMapLen, by dsimp only; omega,
                  fun i p hi => ⟨hInv.argMapBound i p hi, hInv.leftInv i p hi⟩,
                  hInv.rightInv,
                  hDefAll,
                  hInv.labelMatch,
                  hInv.noReorderId⟩

/-- `argToSlot` is strictly injective: no two written arguments ever bind the same
    formal parameter slot. -/
theorem planCallArgSlots_argToSlot_injective (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (plan : ArgMapPlan)
    (hOk : planCallArgSlots pns hasDefault lbs = .ok plan)
    {i j p : Nat} (hi : plan.argToSlot[i]? = some p) (hj : plan.argToSlot[j]? = some p) :
    i = j := by
  obtain ⟨_, _, _, hLeft, _, _, _, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  have h1 := (hLeft i p hi).2
  have h2 := (hLeft j p hj).2
  rw [h1] at h2
  injection h2 with hOpt
  injection hOpt

/-- `slotFromArg` is strictly injective on bound slots: no two formal parameters
    ever read from the same written argument index. -/
theorem planCallArgSlots_slotFromArg_injective (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (plan : ArgMapPlan)
    (hOk : planCallArgSlots pns hasDefault lbs = .ok plan)
    {p1 p2 i : Nat} (h1 : plan.slotFromArg[p1]? = some (some i))
    (h2 : plan.slotFromArg[p2]? = some (some i)) :
    p1 = p2 := by
  obtain ⟨_, _, _, _, hRight, _, _, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  have ha := (hRight p1 i h1).2
  have hb := (hRight p2 i h2).2
  rw [ha] at hb
  injection hb

/-- **S27 Total Bijection (Permutation) Theorem** (no defaults, as used for all
    function-value / closure calls in `reorder_fnval_call_args`):
    When `hasDefault = List.replicate pns.length false` and `planCallArgSlots`
    succeeds:
    1. Exact arity: `lbs.length = pns.length` and `plan.defaultCount = 0`.
    2. Completeness / Surjectivity: every formal parameter `p < pns.length` is
       bound to a unique written argument `i < lbs.length`.
    3. Exact inverse permutation between `argToSlot` and `slotFromArg`. -/
theorem planCallArgSlots_noDefault_bijection (pns : List String) (lbs : List ArgLabel)
    (plan : ArgMapPlan)
    (hOk : planCallArgSlots pns (List.replicate pns.length false) lbs = .ok plan) :
    lbs.length = pns.length ∧
    plan.defaultCount = 0 ∧
    (∀ p, p < pns.length → ∃ i, i < lbs.length ∧
      plan.slotFromArg[p]? = some (some i) ∧ plan.argToSlot[i]? = some p) ∧
    (∀ i, i < lbs.length → ∃ p, p < pns.length ∧
      plan.argToSlot[i]? = some p ∧ plan.slotFromArg[p]? = some (some i)) := by
  obtain ⟨hSLen, hALen, hSum, hLeft, hRight, hDef, _, _⟩ :=
    planCallArgSlots_sound pns (List.replicate pns.length false) lbs plan hOk
  have hAllBound : ∀ p, p < pns.length → ∃ i, plan.slotFromArg[p]? = some (some i) := by
    intro p hp
    have hLtS : p < plan.slotFromArg.length := by rw [hSLen]; exact hp
    cases hGet : plan.slotFromArg[p]? with
    | none =>
        have := List.getElem?_eq_none_iff.mp hGet
        omega
    | some opt =>
        cases opt with
        | some i => exact ⟨i, rfl⟩
        | none =>
            have hD := hDef p hp hGet
            simp [hp] at hD
  have hCountNoneZero : countNone plan.slotFromArg = 0 := by
    have hNoNone : ∀ p, p < plan.slotFromArg.length → plan.slotFromArg[p]? ≠ some none := by
      intro p hp hN
      obtain ⟨i, hi⟩ := hAllBound p (by rw [← hSLen]; exact hp)
      rw [hi] at hN; cases hN
    suffices ∀ xs : List (Option Nat), (∀ p, p < xs.length → xs[p]? ≠ some none) → countNone xs = 0 from
      this plan.slotFromArg hNoNone
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
        cases x with
        | none =>
            exfalso
            exact hxs 0 (Nat.zero_lt_succ _) rfl
        | some _ =>
            simp only [countNone]
            apply ih
            intro p hp
            exact hxs (p + 1) (Nat.succ_lt_succ hp)
  have hDefZero : plan.defaultCount = 0 := by
    unfold planCallArgSlots at hOk
    cases hLoop : planLoop pns {
      slots := List.replicate pns.length none
      argMap := []
      nextPos := 0
      seenNamed := false
      needsReorder := false
    } 0 lbs with
    | error e => simp [hLoop] at hOk
    | ok st =>
        simp only [hLoop] at hOk
        cases hVal : validateMissingSlots pns (List.replicate pns.length false) st.slots with
        | error e => simp [hVal] at hOk
        | ok dc =>
            simp only [hVal] at hOk
            injection hOk with hP
            have hInv := planLoop_preserves_inv pns lbs lbs 0 _ st (planLoopInv_init pns lbs) List.drop_zero hLoop
            obtain ⟨_, hCnt⟩ := validateMissingAux_sound pns (List.replicate pns.length false) st.slots hInv.slotsLen 0 dc hVal
            simp only [Nat.zero_add] at hCnt
            subst hP
            simp only at hCountNoneZero
            rw [hCnt, hCountNoneZero]
  refine ⟨by omega, hDefZero, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := hAllBound p hp
    obtain ⟨hiLt, hiMap⟩ := hRight p i hi
    exact ⟨i, hiLt, hi, hiMap⟩
  · intro i hi
    have hLtA : i < plan.argToSlot.length := by rw [hALen]; exact hi
    cases hGet : plan.argToSlot[i]? with
    | none =>
        have := List.getElem?_eq_none_iff.mp hGet
        omega
    | some p =>
        obtain ⟨hpLt, hpSlot⟩ := hLeft i p hGet
        exact ⟨p, hpLt, rfl, hpSlot⟩

/-- **Fail-Closed Rejection 1**: Positional argument after any named argument is
    ALWAYS rejected by `planCallArgSlots`. -/
theorem planCallArgSlots_rejects_pos_after_named (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (i j : Nat) (lbl : String)
    (hij : i < j) (hj : j < lbs.length)
    (hNamed : lbs[i]? = some (some lbl)) (hPos : lbs[j]? = some none) :
    ∀ plan, planCallArgSlots pns hasDefault lbs ≠ .ok plan := by
  intro plan hOk
  unfold planCallArgSlots at hOk
  cases hLoop : planLoop pns {
    slots := List.replicate pns.length none
    argMap := []
    nextPos := 0
    seenNamed := false
    needsReorder := false
  } 0 lbs with
  | error e => simp [hLoop] at hOk
  | ok stFinal =>
      have hSplit : lbs = lbs.take j ++ lbs.drop j := (List.take_append_drop j lbs).symm
      have hPlanAppend : ∀ (a b : List ArgLabel) (idx : Nat) (s0 s2 : PlanState),
          planLoop pns s0 idx (a ++ b) = .ok s2 →
          ∃ s1, planLoop pns s0 idx a = .ok s1 ∧ planLoop pns s1 (idx + a.length) b = .ok s2 := by
        intro a
        induction a with
        | nil =>
            intro b idx s0 s2 h
            exact ⟨s0, rfl, by simpa using h⟩
        | cons x xs ih =>
            intro b idx s0 s2 h
            simp only [List.cons_append, planLoop] at h
            cases hs : planStep pns s0 idx x with
            | error e => simp [hs] at h
            | ok s1 =>
                simp only [hs] at h
                obtain ⟨sm, hm1, hm2⟩ := ih b (idx + 1) s1 s2 h
                refine ⟨sm, ?_, ?_⟩
                · simp [planLoop, hs, hm1]
                · simpa [Nat.add_assoc, Nat.add_comm 1 xs.length] using hm2
      rw [hSplit] at hLoop
      obtain ⟨stJ, hLoopJ, hLoopRest⟩ := hPlanAppend (lbs.take j) (lbs.drop j) 0 _ stFinal hLoop
      have hTakeLen : (lbs.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
      have hInvJ := planLoop_preserves_inv pns (lbs.take j) (lbs.take j) 0 _ stJ
                      (planLoopInv_init pns (lbs.take j)) List.drop_zero hLoopJ
      simp only [Nat.zero_add, hTakeLen] at hInvJ
      have hNamedTake : (lbs.take j)[i]? = some (some lbl) := by
        rw [List.getElem?_take_of_lt hij]
        exact hNamed
      have hSeenTrue : stJ.seenNamed = true := hInvJ.namedSetsFlg i lbl hij hNamedTake
      have hDropCons : lbs.drop j = none :: lbs.drop (j + 1) := by
        have hEq := List.drop_eq_getElem_cons hj
        have hVal : lbs[j] = none := by
          have := List.getElem?_eq_getElem hj
          rw [this] at hPos
          injection hPos
        rw [hEq, hVal]
      rw [hDropCons] at hLoopRest
      simp [planLoop, planStep, hSeenTrue] at hLoopRest

/-- **Fail-Closed Rejection 2**: Any unknown named argument label is ALWAYS
    rejected by `planCallArgSlots`. -/
theorem planCallArgSlots_rejects_unknown_label (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (i : Nat) (lbl : String)
    (hi : i < lbs.length) (hAt : lbs[i]? = some (some lbl))
    (hUnk : findParamIndex pns lbl = none) :
    ∀ plan, planCallArgSlots pns hasDefault lbs ≠ .ok plan := by
  intro plan hOk
  obtain ⟨_, hALen, _, _, _, _, hLbl, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  have hLtA : i < plan.argToSlot.length := by rw [hALen]; exact hi
  cases hGet : plan.argToSlot[i]? with
  | none =>
      have := List.getElem?_eq_none_iff.mp hGet
      omega
  | some p =>
      obtain ⟨hpGet, hNeE, hNeU⟩ := hLbl i lbl p hi hAt hGet
      have hFound : ∀ (ps : List String) (base q : Nat),
          ps[q]? = some lbl → (findParamIndexAux ps lbl base).isSome = true := by
        intro ps
        induction ps with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
            intro base q hq
            simp only [findParamIndexAux]
            cases q with
            | zero =>
                simp at hq
                subst hq
                simp
            | succ k =>
                split
                · rfl
                · exact ih (base + 1) k (by simpa using hq)
      have hIsSome := hFound pns 0 p hpGet
      unfold findParamIndex at hUnk
      have hCond : (lbl == "" || lbl == "_") = false := by
        simp [hNeE, hNeU]
      rw [hCond] at hUnk
      simp only [Bool.false_eq_true, ↓reduceIte] at hUnk
      rw [hUnk] at hIsSome
      cases hIsSome

/-- **Fail-Closed Rejection 3**: Any named argument on an anonymous function type
    (`pns = List.replicate n ""`) is ALWAYS rejected by `planCallArgSlots`. -/
theorem planCallArgSlots_rejects_named_on_anonymous (n : Nat) (hasDefault : List Bool)
    (lbs : List ArgLabel) (i : Nat) (lbl : String)
    (hi : i < lbs.length) (hAt : lbs[i]? = some (some lbl)) :
    ∀ plan, planCallArgSlots (List.replicate n "") hasDefault lbs ≠ .ok plan :=
  planCallArgSlots_rejects_unknown_label (List.replicate n "") hasDefault lbs i lbl hi hAt
    (findParamIndex_replicate_empty_none n lbl)

/-- **Fail-Closed Rejection 4**: Duplicate named arguments (`i ≠ j` with identical
    label `lbl`) are ALWAYS rejected when `pns.Nodup`. -/
theorem planCallArgSlots_rejects_duplicate_named (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (i j : Nat) (lbl : String)
    (hNodup : pns.Nodup) (hNe : i ≠ j)
    (hi : i < lbs.length) (hj : j < lbs.length)
    (hAtI : lbs[i]? = some (some lbl)) (hAtJ : lbs[j]? = some (some lbl)) :
    ∀ plan, planCallArgSlots pns hasDefault lbs ≠ .ok plan := by
  intro plan hOk
  obtain ⟨_, hALen, _, hLeft, _, _, hLbl, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  cases hGi : plan.argToSlot[i]? with
  | none =>
      have := List.getElem?_eq_none_iff.mp hGi; omega
  | some pi =>
      cases hGj : plan.argToSlot[j]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hGj; omega
      | some pj =>
          obtain ⟨hpiGet, _, _⟩ := hLbl i lbl pi hi hAtI hGi
          obtain ⟨hpjGet, _, _⟩ := hLbl j lbl pj hj hAtJ hGj
          have hpiLt := (hLeft i pi hGi).1
          have hpjLt := (hLeft j pj hGj).1
          have hpiEq : pns[pi] = lbl := by
            have := List.getElem?_eq_getElem hpiLt
            rw [this] at hpiGet; injection hpiGet
          have hpjEq : pns[pj] = lbl := by
            have := List.getElem?_eq_getElem hpjLt
            rw [this] at hpjGet; injection hpjGet
          have hpEq : pi = pj := nodup_getElem_inj hNodup hpiLt hpjLt (hpiEq.trans hpjEq.symm)
          subst hpEq
          exact hNe (planCallArgSlots_argToSlot_injective pns hasDefault lbs plan hOk hGi hGj)

/-- **Fail-Closed Rejection 5**: Missing required parameter (fewer arguments than
    parameters when no defaults exist) is ALWAYS rejected. -/
theorem planCallArgSlots_rejects_missing_required (pns : List String) (lbs : List ArgLabel)
    (hLt : lbs.length < pns.length) :
    ∀ plan, planCallArgSlots pns (List.replicate pns.length false) lbs ≠ .ok plan := by
  intro plan hOk
  obtain ⟨hEq, _, _, _⟩ := planCallArgSlots_noDefault_bijection pns lbs plan hOk
  omega

/-- **Fail-Closed Rejection 6**: Excess arguments (`lbs.length > pns.length`) are
    ALWAYS rejected regardless of `hasDefault`. -/
theorem planCallArgSlots_rejects_too_many_args (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (hGt : lbs.length > pns.length) :
    ∀ plan, planCallArgSlots pns hasDefault lbs ≠ .ok plan := by
  intro plan hOk
  obtain ⟨_, _, hSum, _, _, _, _, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  omega

/-- Helper lemma for `reorderArgWordsAux`: OOB-freedom and exact element routing. -/
theorem reorderArgWordsAux_sound {α : Type} (evalVals defaultVals : List α)
    (slots : List (Option Nat)) (p : Nat)
    (hBound : ∀ (k i : Nat), slots[k]? = some (some i) → i < evalVals.length)
    (hDefBound : ∀ (k : Nat), slots[k]? = some none → p + k < defaultVals.length) :
    ∃ out : List α, reorderArgWordsAux evalVals defaultVals slots p = .ok out ∧
      out.length = slots.length ∧
      (∀ (k i : Nat), slots[k]? = some (some i) → out[k]? = evalVals[i]?) ∧
      (∀ (k : Nat), slots[k]? = some none → out[k]? = defaultVals[p + k]?) := by
  induction slots generalizing p with
  | nil =>
      refine ⟨[], rfl, rfl, ?_, ?_⟩
      · intro k i hk; simp at hk
      · intro k hk; simp at hk
  | cons slot rest ih =>
      cases slot with
      | some src =>
          have hSrcLt : src < evalVals.length := hBound 0 src rfl
          have hEvalSome : ∃ v, evalVals[src]? = some v := ⟨evalVals[src], List.getElem?_eq_getElem hSrcLt⟩
          obtain ⟨v, hv⟩ := hEvalSome
          obtain ⟨tl, hTlOk, hTlLen, hTlSome, hTlNone⟩ :=
            ih (p + 1)
              (fun k i hk => hBound (k + 1) i (by simpa using hk))
              (fun k hk => by
                have := hDefBound (k + 1) (by simpa using hk)
                omega)
          refine ⟨v :: tl, by simp [reorderArgWordsAux, hv, hTlOk], by simp [hTlLen], ?_, ?_⟩
          · intro k i hk
            cases k with
            | zero =>
                simp at hk; subst hk; simpa using hv.symm
            | succ k' =>
                simpa using hTlSome k' i (by simpa using hk)
          · intro k hk
            cases k with
            | zero => simp at hk
            | succ k' =>
                have h := hTlNone k' (by simpa using hk)
                simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h
      | none =>
          have hDefLt : p < defaultVals.length := by simpa using hDefBound 0 rfl
          have hDefSome : ∃ d, defaultVals[p]? = some d := ⟨defaultVals[p], List.getElem?_eq_getElem hDefLt⟩
          obtain ⟨d, hd⟩ := hDefSome
          obtain ⟨tl, hTlOk, hTlLen, hTlSome, hTlNone⟩ :=
            ih (p + 1)
              (fun k i hk => hBound (k + 1) i (by simpa using hk))
              (fun k hk => by
                have := hDefBound (k + 1) (by simpa using hk)
                omega)
          refine ⟨d :: tl, by simp [reorderArgWordsAux, hd, hTlOk], by simp [hTlLen], ?_, ?_⟩
          · intro k i hk
            cases k with
            | zero => simp at hk
            | succ k' => simpa using hTlSome k' i (by simpa using hk)
          · intro k hk
            cases k with
            | zero => simpa using hd.symm
            | succ k' =>
                have h := hTlNone k' (by simpa using hk)
                simpa [Nat.add_assoc, Nat.add_comm 1 k'] using h

/-- **S27 Total OOB-Freedom & Written-Order Value Routing Theorem**:
    For any validated `ArgMapPlan` from `planCallArgSlots`, if `evalVals.length = lbs.length`
    and `defaultVals.length = pns.length`, then `reorderArgWords` NEVER returns
    `E_CALL_ARG_OOB` or `E_CALL_DEFAULT_OOB`, outputs a list of length `pns.length`,
    and routes every written argument `evalVals[i]` to its exact formal parameter `p`. -/
theorem reorderArgWords_total_sound {α : Type} (pns : List String) (hasDefault : List Bool)
    (lbs : List ArgLabel) (plan : ArgMapPlan) (evalVals defaultVals : List α)
    (hOk : planCallArgSlots pns hasDefault lbs = .ok plan)
    (hEvalLen : evalVals.length = lbs.length)
    (hDefLen  : defaultVals.length = pns.length) :
    ∃ out : List α, reorderArgWords plan evalVals defaultVals = .ok out ∧
      out.length = pns.length ∧
      (∀ (i p : Nat), plan.argToSlot[i]? = some p → out[p]? = evalVals[i]?) ∧
      (∀ (p : Nat), plan.slotFromArg[p]? = some none → out[p]? = defaultVals[p]?) := by
  obtain ⟨hSLen, _, _, hLeft, hRight, _, _, _⟩ := planCallArgSlots_sound pns hasDefault lbs plan hOk
  obtain ⟨out, hReOk, hOutLen, hOutSome, hOutNone⟩ :=
    reorderArgWordsAux_sound evalVals defaultVals plan.slotFromArg 0
      (fun k i hk => by rw [hEvalLen]; exact (hRight k i hk).1)
      (fun k hk => by
        rw [Nat.zero_add, hDefLen, ← hSLen]
        cases Nat.lt_or_ge k plan.slotFromArg.length with
        | inl hlt => exact hlt
        | inr hge =>
            have hN := List.getElem?_eq_none_iff.mpr hge
            rw [hN] at hk; cases hk)
  refine ⟨out, hReOk, by rw [hOutLen, hSLen], ?_, ?_⟩
  · intro i p hi
    exact hOutSome p i (hLeft i p hi).2
  · intro p hp
    simpa using hOutNone p hp

/-- **Zero-Copy Identity Theorem**: When `needsReorder = false` and no defaults
    apply, `reorderArgWords` returns `evalVals` unchanged. -/
theorem reorderArgWords_identity_when_no_reorder {α : Type} (pns : List String)
    (lbs : List ArgLabel) (plan : ArgMapPlan) (evalVals defaultVals : List α)
    (hOk : planCallArgSlots pns (List.replicate pns.length false) lbs = .ok plan)
    (hNoRe : plan.needsReorder = false)
    (hEvalLen : evalVals.length = lbs.length)
    (hDefLen : defaultVals.length = pns.length) :
    reorderArgWords plan evalVals defaultVals = .ok evalVals := by
  obtain ⟨hArEq, _, _, _⟩ := planCallArgSlots_noDefault_bijection pns lbs plan hOk
  obtain ⟨_, _, _, _, _, _, _, hId⟩ :=
    planCallArgSlots_sound pns (List.replicate pns.length false) lbs plan hOk
  obtain ⟨out, hReOk, hOutLen, hRoute, _⟩ :=
    reorderArgWords_total_sound pns (List.replicate pns.length false) lbs plan evalVals defaultVals
      hOk hEvalLen hDefLen
  have hEq : out = evalVals := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < lbs.length
    · exact hRoute i i (hId hNoRe i hi)
    · have h1 : out[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have h2 : evalVals[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      rw [h1, h2]
  rw [hReOk, hEq]

/-! ============================================================================
    SECTION 4: UNIFORM S39 CALL DISPATCH (`finish_call_emit`, `fn_sig_fits_call`)
    ============================================================================ -/

/-- Function or foreign signature in `ModuleEnv` (`stage1_driver/types.zed`). -/
structure FnSig where
  name       : String
  paramNames : List String
  paramTypes : List S1Type
  hasDefault : List Bool
  isForeign  : Bool := false
  deriving Repr, DecidableEq

/-- Stage 1 module environment for call dispatch (`lower_call.zed:461-491`). -/
structure ModuleEnv where
  aliases  : AliasEnv
  fns      : List FnSig
  foreigns : List FnSig
  deriving Repr, DecidableEq

/-- Checks that every evaluated argument `avs[i]` at written index `i` is type-compatible
    with the formal parameter slot `plan.argToSlot[i]` of `sig`.
    Exact structural mirror of the loop in `fn_sig_fits_call` (`lower_call_ambig.zed:129-135`),
    written by structural recursion for instant kernel reduction. -/
def checkArgTypesLoop (env : AliasEnv) (sig : FnSig) :
    List Nat → List LowerVal → Bool
  | _, [] => true
  | [], _ :: _ => false
  | sl :: slRest, v :: vRest =>
      let wt := sig.paramTypes[sl]?.getD .any
      if sl < sig.paramNames.length && typesCoerceCompat env (valTypeOf v) wt then
        checkArgTypesLoop env sig slRest vRest
      else
        false

/-- Returns `true` iff user/foreign signature `sig` accepts call `lbs`/`avs`
    (arity, labels, and types). Exact mirror of `fn_sig_fits_call`
    (`lower_call_ambig.zed:122-137`). -/
def fnSigFitsCall (me : ModuleEnv) (sig : FnSig) (lbs : List ArgLabel)
    (avs : List LowerVal) : Bool :=
  match planCallArgSlots sig.paramNames sig.hasDefault lbs with
  | .error _ => false
  | .ok plan => checkArgTypesLoop me.aliases sig plan.argToSlot avs

/-- First index in `fns` with matching name `cname` where `fnSigFitsCall` is `true`. -/
def findFittingFnAux (me : ModuleEnv) (cname : String) (lbs : List ArgLabel)
    (avs : List LowerVal) : List FnSig → Nat → Option Nat
  | [], _ => none
  | sig :: rest, idx =>
      if sig.name == cname && fnSigFitsCall me sig lbs avs then some idx
      else findFittingFnAux me cname lbs avs rest (idx + 1)

/-- First index in `fns` with matching name `cname` (fallback when no overload fits). -/
def findFirstNamedFnAux (cname : String) : List FnSig → Nat → Option Nat
  | [], _ => none
  | sig :: rest, idx =>
      if sig.name == cname then some idx
      else findFirstNamedFnAux cname rest (idx + 1)

/-- Models `resolve_fn_overload_args` (`lower_call.zed:473`): prefers a fitting
    overload of `cname`, falling back to the first declared overload of `cname`. -/
def resolveFnOverload (me : ModuleEnv) (cname : String) (lbs : List ArgLabel)
    (avs : List LowerVal) : Option Nat :=
  match findFittingFnAux me cname lbs avs me.fns 0 with
  | some idx => some idx
  | none     => findFirstNamedFnAux cname me.fns 0

/-- Lookup a foreign signature by name in `me.foreigns`. -/
def lookupForeign : List FnSig → String → Option FnSig
  | [], _ => none
  | sig :: rest, cname => if sig.name == cname then some sig else lookupForeign rest cname

/-- Call dispatch outcome of `finish_call_emit` (`lower_call.zed:461-491`). -/
inductive CallDispatchOutcome where
  | emitAtomCtor       (cname : String)
  | emitCompileBuiltin
  | emitBuiltinOrCtor  (cname : String)
  | callUserFn         (fidx : Nat)
  | callForeignFn      (sig : FnSig)
  | errAmbiguousCall   (cname : String)
  deriving Repr, DecidableEq

/-- Exact structural mirror of `finish_call_emit` (`lower_call.zed:461-491`). -/
def finishCallEmit (me : ModuleEnv) (cname : String) (isAtomCtor : Bool)
    (lbs : List ArgLabel) (avs : List LowerVal) : CallDispatchOutcome :=
  if isAtomCtor then
    .emitAtomCtor cname
  else if cname == "compile" && avs.length ≥ 1 then
    .emitCompileBuiltin
  else
    let bFits := builtinFitsCall me.aliases cname avs
    match resolveFnOverload me cname lbs avs with
    | none =>
        match lookupForeign me.foreigns cname with
        | none => .emitBuiltinOrCtor cname
        | some fsig =>
            let uFits := fnSigFitsCall me fsig lbs avs
            if uFits && bFits then .errAmbiguousCall cname
            else if !uFits && bFits then .emitBuiltinOrCtor cname
            else .callForeignFn fsig
    | some fidx =>
        match me.fns[fidx]? with
        | none => .emitBuiltinOrCtor cname
        | some sig =>
            let uFits := fnSigFitsCall me sig lbs avs
            if uFits && bFits then .errAmbiguousCall cname
            else if !uFits && bFits then .emitBuiltinOrCtor cname
            else .callUserFn fidx

/-! ### Section 4 Theorems: Uniform S39 Ambiguity & Non-Shadowing Soundness -/

theorem finishCallEmit_atom_ctor (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) :
    finishCallEmit me cname true lbs avs = .emitAtomCtor cname := rfl

theorem finishCallEmit_compile_builtin (me : ModuleEnv)
    (lbs : List ArgLabel) (v0 : LowerVal) (rest : List LowerVal) :
    finishCallEmit me "compile" false lbs (v0 :: rest) = .emitCompileBuiltin := by
  simp [finishCallEmit]

/-- **S39 Uniform Builtin-vs-User Ambiguity Theorem**:
    Whenever a non-atom, non-`compile` call resolves to user function `fidx` with
    signature `sig`, and BOTH `fnSigFitsCall` AND `builtinFitsCall` are `true`,
    `finishCallEmit` ALWAYS emits `E_AMBIGUOUS_CALL`. -/
theorem finishCallEmit_user_ambig (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) (fidx : Nat) (sig : FnSig)
    (hNotCompile : !(cname == "compile" && decide (avs.length ≥ 1)))
    (hRes : resolveFnOverload me cname lbs avs = some fidx)
    (hSig : me.fns[fidx]? = some sig)
    (hU : fnSigFitsCall me sig lbs avs = true)
    (hB : builtinFitsCall me.aliases cname avs = true) :
    finishCallEmit me cname false lbs avs = .errAmbiguousCall cname := by
  have hNC : (cname == "compile" && decide (avs.length ≥ 1)) = false := by
    cases h : (cname == "compile" && decide (avs.length ≥ 1)) <;> simp_all
  unfold finishCallEmit
  simp [hNC, hRes, hSig, hU, hB]

/-- **S39 Uniform Builtin-vs-Foreign Ambiguity Theorem**:
    Whenever no user overload matches, a foreign signature `fsig` is found, and
    BOTH `fnSigFitsCall` AND `builtinFitsCall` are `true`, `finishCallEmit`
    ALWAYS emits `E_AMBIGUOUS_CALL`. -/
theorem finishCallEmit_foreign_ambig (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) (fsig : FnSig)
    (hNotCompile : !(cname == "compile" && decide (avs.length ≥ 1)))
    (hNoUser : resolveFnOverload me cname lbs avs = none)
    (hFor : lookupForeign me.foreigns cname = some fsig)
    (hU : fnSigFitsCall me fsig lbs avs = true)
    (hB : builtinFitsCall me.aliases cname avs = true) :
    finishCallEmit me cname false lbs avs = .errAmbiguousCall cname := by
  have hNC : (cname == "compile" && decide (avs.length ≥ 1)) = false := by
    cases h : (cname == "compile" && decide (avs.length ≥ 1)) <;> simp_all
  unfold finishCallEmit
  simp [hNC, hNoUser, hFor, hU, hB]

/-- **S39 Zero Silent Builtin Shadowing (User Fn)**:
    If `finishCallEmit` dispatches to any user function `fidx`, then
    `builtinFitsCall` MUST be `false`. No core builtin can ever be silently
    shadowed by a user function. -/
theorem finishCallEmit_no_silent_builtin_shadow (me : ModuleEnv) (cname : String)
    (isAtomCtor : Bool) (lbs : List ArgLabel) (avs : List LowerVal)
    (fidx : Nat)
    (hOut : finishCallEmit me cname isAtomCtor lbs avs = .callUserFn fidx) :
    builtinFitsCall me.aliases cname avs = false := by
  unfold finishCallEmit at hOut
  split at hOut; · cases hOut
  split at hOut; · cases hOut
  cases hRes : resolveFnOverload me cname lbs avs with
  | none =>
      rw [hRes] at hOut
      cases hF : lookupForeign me.foreigns cname with
      | none => simp [hF] at hOut
      | some fsig =>
          simp only [hF] at hOut
          split at hOut <;> try cases hOut
          split at hOut <;> cases hOut
  | some fidx' =>
      rw [hRes] at hOut
      cases hGet : me.fns[fidx']? with
      | none => simp [hGet] at hOut
      | some sig' =>
          simp only [hGet] at hOut
          cases hB : builtinFitsCall me.aliases cname avs with
          | false => rfl
          | true =>
              cases hU' : fnSigFitsCall me sig' lbs avs with
              | true => simp [hB, hU'] at hOut
              | false => simp [hB, hU'] at hOut

/-- **S39 Zero Silent Builtin Shadowing (Foreign Fn)**:
    If `finishCallEmit` dispatches to any foreign function `fsig`, then
    `builtinFitsCall` MUST be `false`. -/
theorem finishCallEmit_no_silent_foreign_shadow (me : ModuleEnv) (cname : String)
    (isAtomCtor : Bool) (lbs : List ArgLabel) (avs : List LowerVal) (fsig : FnSig)
    (hOut : finishCallEmit me cname isAtomCtor lbs avs = .callForeignFn fsig) :
    builtinFitsCall me.aliases cname avs = false := by
  unfold finishCallEmit at hOut
  split at hOut; · cases hOut
  split at hOut; · cases hOut
  cases hRes : resolveFnOverload me cname lbs avs with
  | some fidx =>
      rw [hRes] at hOut
      cases hGet : me.fns[fidx]? with
      | none => simp [hGet] at hOut
      | some sig =>
          simp only [hGet] at hOut
          split at hOut <;> try cases hOut
          split at hOut <;> cases hOut
  | none =>
      rw [hRes] at hOut
      cases hF : lookupForeign me.foreigns cname with
      | none => simp [hF] at hOut
      | some fsig' =>
          simp only [hF] at hOut
          cases hB : builtinFitsCall me.aliases cname avs with
          | false => rfl
          | true =>
              cases hU' : fnSigFitsCall me fsig' lbs avs with
              | true => simp [hB, hU'] at hOut
              | false => simp [hB, hU'] at hOut

/-- **S39 Zero Silent User Shadowing**:
    If `finishCallEmit` dispatches to a builtin while a user overload `fidx` was
    resolved, then that user overload MUST NOT fit the call (`fnSigFitsCall = false`). -/
theorem finishCallEmit_no_silent_user_shadow (me : ModuleEnv) (cname : String)
    (isAtomCtor : Bool) (lbs : List ArgLabel) (avs : List LowerVal)
    (fidx : Nat) (sig : FnSig)
    (hOut : finishCallEmit me cname isAtomCtor lbs avs = .emitBuiltinOrCtor cname)
    (hRes : resolveFnOverload me cname lbs avs = some fidx)
    (hSig : me.fns[fidx]? = some sig) :
    fnSigFitsCall me sig lbs avs = false := by
  unfold finishCallEmit at hOut
  split at hOut; · cases hOut
  split at hOut; · cases hOut
  rw [hRes] at hOut
  simp only [hSig] at hOut
  cases hU : fnSigFitsCall me sig lbs avs with
  | false => rfl
  | true =>
      cases hB : builtinFitsCall me.aliases cname avs <;> simp [hU, hB] at hOut

/-- **S39 Non-Overlapping User Overload Acceptance**:
    When a user overload fits (`uFits = true`) and no core builtin fits
    (`bFits = false`), `finishCallEmit` cleanly dispatches to `.callUserFn fidx`. -/
theorem finishCallEmit_non_overlapping_user_accepted (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) (fidx : Nat) (sig : FnSig)
    (hNotCompile : !(cname == "compile" && decide (avs.length ≥ 1)))
    (hRes : resolveFnOverload me cname lbs avs = some fidx)
    (hSig : me.fns[fidx]? = some sig)
    (hU : fnSigFitsCall me sig lbs avs = true)
    (hB : builtinFitsCall me.aliases cname avs = false) :
    finishCallEmit me cname false lbs avs = .callUserFn fidx := by
  have hNC : (cname == "compile" && decide (avs.length ≥ 1)) = false := by
    cases h : (cname == "compile" && decide (avs.length ≥ 1)) <;> simp_all
  unfold finishCallEmit
  simp [hNC, hRes, hSig, hU, hB]

/-- **S39 Same-Module Coexistence (Builtin Fallback)**:
    When a non-overlapping user overload of `cname` exists in the module, a call
    whose argument types/arity match the builtin (`bFits = true`) and NOT the
    user overload (`uFits = false`) cleanly dispatches to `.emitBuiltinOrCtor cname`. -/
theorem finishCallEmit_coexistence_builtin_fallback (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) (fidx : Nat) (sig : FnSig)
    (hNotCompile : !(cname == "compile" && decide (avs.length ≥ 1)))
    (hRes : resolveFnOverload me cname lbs avs = some fidx)
    (hSig : me.fns[fidx]? = some sig)
    (hU : fnSigFitsCall me sig lbs avs = false)
    (hB : builtinFitsCall me.aliases cname avs = true) :
    finishCallEmit me cname false lbs avs = .emitBuiltinOrCtor cname := by
  have hNC : (cname == "compile" && decide (avs.length ≥ 1)) = false := by
    cases h : (cname == "compile" && decide (avs.length ≥ 1)) <;> simp_all
  unfold finishCallEmit
  simp [hNC, hRes, hSig, hU, hB]

/-- **S39 Exact 2x2 Dispatch Partition** for any resolved user function. -/
theorem finishCallEmit_exact_2x2_partition (me : ModuleEnv) (cname : String)
    (lbs : List ArgLabel) (avs : List LowerVal) (fidx : Nat) (sig : FnSig)
    (hNotCompile : !(cname == "compile" && decide (avs.length ≥ 1)))
    (hRes : resolveFnOverload me cname lbs avs = some fidx)
    (hSig : me.fns[fidx]? = some sig) :
    (fnSigFitsCall me sig lbs avs = true  ∧ builtinFitsCall me.aliases cname avs = true  →
      finishCallEmit me cname false lbs avs = .errAmbiguousCall cname) ∧
    (fnSigFitsCall me sig lbs avs = false ∧ builtinFitsCall me.aliases cname avs = true  →
      finishCallEmit me cname false lbs avs = .emitBuiltinOrCtor cname) ∧
    (fnSigFitsCall me sig lbs avs = true  ∧ builtinFitsCall me.aliases cname avs = false →
      finishCallEmit me cname false lbs avs = .callUserFn fidx) ∧
    (fnSigFitsCall me sig lbs avs = false ∧ builtinFitsCall me.aliases cname avs = false →
      finishCallEmit me cname false lbs avs = .callUserFn fidx) := by
  refine ⟨fun ⟨hU, hB⟩ => finishCallEmit_user_ambig me cname lbs avs fidx sig hNotCompile hRes hSig hU hB,
          fun ⟨hU, hB⟩ => finishCallEmit_coexistence_builtin_fallback me cname lbs avs fidx sig hNotCompile hRes hSig hU hB,
          fun ⟨hU, hB⟩ => finishCallEmit_non_overlapping_user_accepted me cname lbs avs fidx sig hNotCompile hRes hSig hU hB,
          fun ⟨hU, hB⟩ => by
            have hNC : (cname == "compile" && decide (avs.length ≥ 1)) = false := by
              cases h : (cname == "compile" && decide (avs.length ≥ 1)) <;> simp_all
            unfold finishCallEmit
            simp [hNC, hRes, hSig, hU, hB]⟩

/-- Helper: `fnSigFitsCall` holds for any arity 0..3 `#any`-typed signature called
    with positional `#any` arguments. -/
theorem fnSigFitsCall_any_arity_le_3 (env : AliasEnv) (cname : String) (ar : Nat)
    (hLe : ar ≤ 3) :
    let sig : FnSig := {
      name := cname
      paramNames := List.replicate ar "x"
      paramTypes := List.replicate ar .any
      hasDefault := List.replicate ar false
    }
    let me : ModuleEnv := { aliases := env, fns := [sig], foreigns := [] }
    fnSigFitsCall me sig (List.replicate ar none) (List.replicate ar (.scalar .any 0)) = true := by
  match ar with
  | 0 => simp [fnSigFitsCall, planCallArgSlots, planLoop, validateMissingSlots,
               validateMissingAux, checkArgTypesLoop]
  | 1 => simp [fnSigFitsCall, planCallArgSlots, planLoop, planStep, validateMissingSlots,
               validateMissingAux, checkArgTypesLoop, valTypeOf, typesCoerceCompat_any_left]
  | 2 => simp [fnSigFitsCall, planCallArgSlots, planLoop, planStep, validateMissingSlots,
               validateMissingAux, checkArgTypesLoop, valTypeOf, typesCoerceCompat_any_left]
  | 3 => simp [fnSigFitsCall, planCallArgSlots, planLoop, planStep, validateMissingSlots,
               validateMissingAux, checkArgTypesLoop, valTypeOf, typesCoerceCompat_any_left]
  | n + 4 => omega

/-- **S39 Universal 60-Builtin Ambiguity Theorem**:
    For EVERY single core builtin `cname ∈ allCoreBuiltinNames` (all 60 builtins
    across arities 0..3), if a module declares a user function `cname` of matching
    arity accepting `#any` arguments, calling `cname` with positional `#any`
    arguments ALWAYS triggers `E_AMBIGUOUS_CALL`. -/
theorem finishCallEmit_uniform_all_60_builtins (env : AliasEnv) (cname : String)
    (hMem : cname ∈ allCoreBuiltinNames) :
    ∃ bc, classifyBuiltin cname = some bc ∧
      let sig : FnSig := {
        name := cname
        paramNames := List.replicate bc.arity "x"
        paramTypes := List.replicate bc.arity .any
        hasDefault := List.replicate bc.arity false
      }
      let me : ModuleEnv := { aliases := env, fns := [sig], foreigns := [] }
      let lbs := List.replicate bc.arity (none : ArgLabel)
      let avs := List.replicate bc.arity (LowerVal.scalar .any 0)
      finishCallEmit me cname false lbs avs = .errAmbiguousCall cname := by
  have hIsSome := classifyBuiltin_complete cname hMem
  cases hCls : classifyBuiltin cname with
  | none => rw [hCls] at hIsSome; cases hIsSome
  | some bc =>
      refine ⟨bc, rfl, ?_⟩
      dsimp only
      have hArLe : bc.arity ≤ 3 := by cases bc <;> decide
      have hNotCompile : cname ≠ "compile" := by
        intro hEq; subst hEq; simp [classifyBuiltin] at hCls
      have hNotCompBool : !(cname == "compile" && decide ((List.replicate bc.arity (LowerVal.scalar .any 0)).length ≥ 1)) = true := by
        have hNe : (cname == "compile") = false := beq_false_of_ne hNotCompile
        simp [hNe]
      have hU := fnSigFitsCall_any_arity_le_3 env cname bc.arity hArLe
      have hB := builtinFitsCall_any_universal env cname bc hCls
      apply finishCallEmit_user_ambig _ cname _ _ 0 _
      · exact hNotCompBool
      · simp [resolveFnOverload, findFittingFnAux, hU]
      · rfl
      · exact hU
      · exact hB

/-! ============================================================================
    SECTION 5: AST FUNCTION-VALUE PARAMETER-NAME RESOLUTION &
    `reorder_fnval_call_args` SOUNDNESS (S27)
    ============================================================================ -/

/-- AST type fragment modeled from `arrow_pns_from_ty` (`lower_call_ambig.zed:190-215`). -/
inductive AstTy where
  | arrow (paramNames : List String)
  | named (aliasName : String)
  | orTy  (members : List AstTy)
  | atom  (tag : String)
  | other
  deriving Repr

/-- Predicate matching `#atom(_)` / `#atomApply(_)` in `arrow_pns_from_ty`. -/
def AstTy.isAtom : AstTy → Bool
  | .atom _ => true
  | _       => false

/-- Lookup an AST type alias by name. -/
def lookupAstAlias : List (String × AstTy) → String → Option AstTy
  | [], _              => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupAstAlias rest nm

/-- Helper scanning union members for a single non-atom arrow member. -/
def scanOrTy (f : AstTy → Option (List String)) :
    List AstTy → Option (List String) → Nat → Option (List String) × Nat
  | [], hit, cnt => (hit, cnt)
  | m :: rest, hit, cnt =>
      if !m.isAtom then
        scanOrTy f rest (f m) (cnt + 1)
      else
        scanOrTy f rest hit cnt

/-- Extracts declared arrow parameter names from AST type `ty`, following local
    type aliases and single non-atom guarded unions.
    Exact structural mirror of `arrow_pns_from_ty` (`lower_call_ambig.zed:190-215`),
    structurally recursive on `fuel` for instant kernel reduction. -/
def arrowPnsFromTy (aliases : List (String × AstTy)) : Nat → AstTy → Option (List String)
  | 0, _ => none
  | _ + 1, .arrow pns => some pns
  | fuel + 1, .named nm =>
      match lookupAstAlias aliases nm with
      | some ty' => arrowPnsFromTy aliases fuel ty'
      | none     => none
  | fuel + 1, .orTy ms =>
      let st := scanOrTy (arrowPnsFromTy aliases fuel) ms none 0
      if st.2 == 1 then st.1 else none
  | _ + 1, .atom _ => none
  | _ + 1, .other  => none

/-- Struct field metadata for `find_field_arrow_pns` (`lower_call_ambig.zed:253-280`). -/
structure StructFieldMeta where
  structName : String
  fieldName  : String
  fieldTy    : AstTy
  deriving Repr

/-- Resolves arrow parameter names for struct field `fnm` (optionally scoped to
    `sname`), failing closed (`none`) if two matching structs disagree on parameter
    names. Exact mirror of `find_field_arrow_pns` (`lower_call_ambig.zed:253-280`). -/
def findFieldArrowPns (aliases : List (String × AstTy)) (fields : List StructFieldMeta)
    (sname : String) (fnm : String) : Option (List String) :=
  let rec loop : List StructFieldMeta → Option (List String) → Bool → Option (List String)
    | [], hit, amb => if amb then none else hit
    | sf :: rest, hit, amb =>
        if amb then none
        else if (sname == "" || sf.structName == sname) && sf.fieldName == fnm then
          match arrowPnsFromTy aliases 6 sf.fieldTy, hit with
          | none, _ => loop rest hit amb
          | some p, none => loop rest (some p) amb
          | some p, some prev => loop rest (some prev) (prev != p)
        else
          loop rest hit amb
  loop fields none false

/-- AST expression fragment for callee parameter-name resolution
    (`fnval_pns_from_expr`, `lower_call_ambig.zed:388-424`). -/
inductive FnValExpr where
  | lambda      (pns : List String)
  | varRef      (name : String)
  | callRet     (fnName : String)
  | fieldAccess (recvStruct : String) (fieldName : String)
  | ifJoin      (thenBr elseBr : FnValExpr)
  | blockTail   (tail : FnValExpr)
  | annotated   (inner : FnValExpr)
  | opaque
  deriving Repr

/-- Lifted closure metadata entry (`PendingClosure` in `lower_call_ambig.zed:462-466`). -/
structure PendingClosureMeta where
  symIdx     : Nat
  paramNames : List String
  deriving Repr, DecidableEq

/-- Local binding entry for `lookup_name_pns` (`lower_call_ambig.zed:320-385`). -/
inductive LocalBindMeta where
  | typedParam (ty : AstTy)
  | exprBind   (annTy : Option AstTy) (rhs : FnValExpr)
  | localFn    (pns : List String)
  deriving Repr

/-- Environment for function-value parameter-name resolution. -/
structure FnValEnv where
  pcs        : List PendingClosureMeta
  modFns     : List FnSig
  astAliases : List (String × AstTy)
  bindings   : List (String × LocalBindMeta)
  fnRetTys   : List (String × AstTy)
  fields     : List StructFieldMeta
  deriving Repr

def lookupPendingClosure : List PendingClosureMeta → Nat → Option (List String)
  | [], _ => none
  | pc :: rest, sym => if pc.symIdx == sym then some pc.paramNames else lookupPendingClosure rest sym

def lookupBinding : List (String × LocalBindMeta) → String → Option LocalBindMeta
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupBinding rest nm

def lookupFnRetTy : List (String × AstTy) → String → Option AstTy
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else lookupFnRetTy rest nm

def lookupModFnPns : List FnSig → String → Option (List String)
  | [], _ => none
  | sig :: rest, nm => if sig.name == nm then some sig.paramNames else lookupModFnPns rest nm

/-- Resolves declared parameter names of callee expression `e` in `fenv`, or `none`
    if anonymous/ambiguous. Exact structural mirror of `fnval_pns_from_expr`
    (`lower_call_ambig.zed:388-424`). -/
def fnvalPnsFromExpr (fenv : FnValEnv) : Nat → FnValExpr → Option (List String)
  | 0, _ => none
  | _ + 1, .lambda pns => some pns
  | fuel + 1, .annotated inner => fnvalPnsFromExpr fenv fuel inner
  | fuel + 1, .varRef nm =>
      match lookupBinding fenv.bindings nm with
      | some (.typedParam ty) => arrowPnsFromTy fenv.astAliases 6 ty
      | some (.localFn pns)   => some pns
      | some (.exprBind (some ty) rhs) =>
          match arrowPnsFromTy fenv.astAliases 6 ty with
          | some pns => some pns
          | none     => fnvalPnsFromExpr fenv fuel rhs
      | some (.exprBind none rhs) => fnvalPnsFromExpr fenv fuel rhs
      | none => lookupModFnPns fenv.modFns nm
  | _ + 1, .callRet fnm =>
      match lookupFnRetTy fenv.fnRetTys fnm with
      | some rt => arrowPnsFromTy fenv.astAliases 6 rt
      | none    => none
  | _ + 1, .fieldAccess sname fnm =>
      findFieldArrowPns fenv.astAliases fenv.fields sname fnm
  | fuel + 1, .ifJoin thenBr elseBr =>
      match fnvalPnsFromExpr fenv fuel thenBr, fnvalPnsFromExpr fenv fuel elseBr with
      | some p1, some p2 => if p1 == p2 then some p1 else none
      | _, _             => none
  | fuel + 1, .blockTail tail =>
      fnvalPnsFromExpr fenv fuel tail
  | _ + 1, .opaque => none

/-- Full priority-chain resolution of callee parameter names in
    `reorder_fnval_call_args` (`lower_call_ambig.zed:462-472`):
    1. Lifted closure `pcs` match (`ksym`)
    2. Known function ref `orig` in `fenv.modFns`
    3. AST callee expression `fnvalPnsFromExpr`
    Returns `none` iff the callee is anonymous/ambiguous. -/
def resolveFnValParamNamesOpt (fenv : FnValEnv) (ksym orig : Option Nat)
    (calleeExpr : Option FnValExpr) : Option (List String) :=
  let fromPc :=
    match ksym with
    | some s =>
        match lookupPendingClosure fenv.pcs s with
        | some p => if p.length > 0 then some p else none
        | none   => none
    | none => none
  match fromPc with
  | some p => some p
  | none =>
      match orig with
      | some oi =>
          match fenv.modFns[oi]? with
          | some sig => some sig.paramNames
          | none     => none
      | none =>
          match calleeExpr with
          | some e => fnvalPnsFromExpr fenv 6 e
          | none   => none

/-- Returns `true` iff any argument label in `lbs` is named (`some _`). -/
def hasNamedArgs : List ArgLabel → Bool
  | [] => false
  | some _ :: _ => true
  | none :: rest => hasNamedArgs rest

/-- Models `has_pos_after_named` (`lower_call_ambig.zed:426-431`). -/
def hasPosAfterNamedAux : List ArgLabel → Bool → Bool
  | [], _ => false
  | none :: rest, seenNamed => if seenNamed then true else hasPosAfterNamedAux rest false
  | some _ :: rest, _       => hasPosAfterNamedAux rest true

def hasPosAfterNamed (lbs : List ArgLabel) : Bool :=
  hasPosAfterNamedAux lbs false

/-- Error codes returned by `reorder_fnval_call_args` (`lower_call_ambig.zed:433-489`). -/
inductive FnValCallError where
  | posAfterNamed
  | unknownArg   (lbl : String)
  | duplicateArg (lbl : String)
  | missingArg   (param : String)
  | callArity
  | argOob
  deriving Repr, DecidableEq

/-- Maps `PlanError` to `FnValCallError` (`fmt_fnval_err`, `lower_call_ambig.zed:433-439`). -/
def fmtFnvalErr : PlanError → FnValCallError
  | .posAfterNamed    => .posAfterNamed
  | .unknownArg lbl   => .unknownArg lbl
  | .duplicateArg lbl => .duplicateArg lbl
  | .missingArg p     => .missingArg p
  | .callArity        => .callArity

/-- Reorders evaluated argument values `avs` using `slotFromArg` without defaults
    (loop at `lower_call_ambig.zed:478-487`). -/
def permuteFnValArgsAux {α : Type} (avs : List α) :
    List (Option Nat) → Except FnValCallError (List α)
  | [] => .ok []
  | some s :: rest =>
      match avs[s]? with
      | none => .error .argOob
      | some v =>
          match permuteFnValArgsAux avs rest with
          | .error e => .error e
          | .ok tl   => .ok (v :: tl)
  | none :: _ => .error .argOob

/-- Exact structural mirror of `reorder_fnval_call_args` (`lower_call_ambig.zed:444-491`). -/
def reorderFnvalCallArgs {α : Type} (fenv : FnValEnv) (ksym orig : Option Nat)
    (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs : List α) : Except FnValCallError (List α) :=
  if !hasNamedArgs lbs then
    .ok avs
  else if hasPosAfterNamed lbs then
    .error .posAfterNamed
  else
    let pns0 := resolveFnValParamNamesOpt fenv ksym orig calleeExpr
    let nAnon := if ptysLen > 0 then ptysLen else avs.length
    let pns := match pns0 with
      | none    => List.replicate nAnon ""
      | some ps => ps
    match planCallArgSlots pns (List.replicate pns.length false) lbs with
    | .error e => .error (fmtFnvalErr e)
    | .ok plan => permuteFnValArgsAux avs plan.slotFromArg

/-! ### Section 5 Theorems: AST Resolution, Fail-Closedness & Permutation Soundness -/

theorem arrowPnsFromTy_arrow (aliases : List (String × AstTy)) (fuel : Nat) (pns : List String) :
    arrowPnsFromTy aliases (fuel + 1) (.arrow pns) = some pns := by
  simp [arrowPnsFromTy]

theorem arrowPnsFromTy_alias_hit (aliases : List (String × AstTy)) (fuel : Nat)
    (nm : String) (pns : List String)
    (hHit : lookupAstAlias aliases nm = some (.arrow pns)) :
    arrowPnsFromTy aliases (fuel + 2) (.named nm) = some pns := by
  simp [arrowPnsFromTy, hHit]

theorem arrowPnsFromTy_guarded_union (aliases : List (String × AstTy)) (fuel : Nat)
    (tag : String) (pns : List String) :
    arrowPnsFromTy aliases (fuel + 2) (.orTy [.atom tag, .arrow pns]) = some pns := by
  simp [arrowPnsFromTy, scanOrTy, AstTy.isAtom]

/-- **`if`-Join Agreement Soundness**: `fnvalPnsFromExpr (.ifJoin t e)` resolves to
    `some p` iff BOTH branches resolve to the EXACT same parameter-name list `p`. -/
theorem fnvalPnsFromExpr_ifJoin_iff (fenv : FnValEnv) (fuel : Nat)
    (thenBr elseBr : FnValExpr) (p : List String) :
    fnvalPnsFromExpr fenv (fuel + 1) (.ifJoin thenBr elseBr) = some p ↔
    fnvalPnsFromExpr fenv fuel thenBr = some p ∧ fnvalPnsFromExpr fenv fuel elseBr = some p := by
  simp only [fnvalPnsFromExpr]
  cases h1 : fnvalPnsFromExpr fenv fuel thenBr <;>
  cases h2 : fnvalPnsFromExpr fenv fuel elseBr <;> simp
  rename_i p1 p2
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- **`if`-Join Mismatch Fail-Closedness**: if the two branches have distinct
    parameter-name lists (`p1 ≠ p2`), `ifJoin` resolves to `none`. -/
theorem fnvalPnsFromExpr_ifJoin_mismatch_none (fenv : FnValEnv) (fuel : Nat)
    (thenBr elseBr : FnValExpr) (p1 p2 : List String)
    (h1 : fnvalPnsFromExpr fenv fuel thenBr = some p1)
    (h2 : fnvalPnsFromExpr fenv fuel elseBr = some p2)
    (hNe : p1 ≠ p2) :
    fnvalPnsFromExpr fenv (fuel + 1) (.ifJoin thenBr elseBr) = none := by
  simp [fnvalPnsFromExpr, h1, h2, hNe]

/-- **Struct-Field Ambiguity Fail-Closedness**: when the receiver struct is unknown
    (`sname = ""`) and two structs define field `fnm` with conflicting arrow parameter
    names (`p1 ≠ p2`), `findFieldArrowPns` returns `none`. -/
theorem findFieldArrowPns_conflict_none (aliases : List (String × AstTy))
    (s1 s2 fnm : String) (p1 p2 : List String) (hNe : p1 ≠ p2) :
    findFieldArrowPns aliases
      [⟨s1, fnm, .arrow p1⟩, ⟨s2, fnm, .arrow p2⟩] "" fnm = none := by
  have hBne : (p1 != p2) = true := bne_iff_ne.mpr hNe
  simp [findFieldArrowPns, findFieldArrowPns.loop, arrowPnsFromTy, hBne]

/-- **Positional Passthrough Theorem**: calling any function value (named OR
    anonymous) with all-positional arguments returns `.ok avs` unchanged. -/
theorem reorderFnvalCallArgs_positional_passthrough {α : Type} (fenv : FnValEnv)
    (ksym orig : Option Nat) (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs : List α)
    (hNoNamed : hasNamedArgs lbs = false) :
    reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs = .ok avs := by
  simp [reorderFnvalCallArgs, hNoNamed]

/-- **Positional-After-Named Rejection Theorem** on function values. -/
theorem reorderFnvalCallArgs_pos_after_named_reject {α : Type} (fenv : FnValEnv)
    (ksym orig : Option Nat) (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs : List α)
    (hHas : hasNamedArgs lbs = true) (hBad : hasPosAfterNamed lbs = true) :
    reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs = .error .posAfterNamed := by
  simp [reorderFnvalCallArgs, hHas, hBad]

theorem hasNamedArgs_implies_exists (lbs : List ArgLabel) (h : hasNamedArgs lbs = true) :
    ∃ i lbl, i < lbs.length ∧ lbs[i]? = some (some lbl) := by
  induction lbs with
  | nil => simp [hasNamedArgs] at h
  | cons x rest ih =>
      cases x with
      | some lbl => exact ⟨0, lbl, Nat.zero_lt_succ _, rfl⟩
      | none =>
          simp only [hasNamedArgs] at h
          obtain ⟨i, lbl, hi, hAt⟩ := ih h
          exact ⟨i + 1, lbl, Nat.succ_lt_succ hi, by simpa using hAt⟩

/-- **Anonymous Callee Named-Argument Fail-Closed Theorem**:
    Whenever `resolveFnValParamNamesOpt` returns `none` (anonymous `(int, int) -> int`,
    mismatched `if`-join, ambiguous struct field, or opaque expression) and ANY
    named argument is supplied, `reorderFnvalCallArgs` ALWAYS fails closed (NEVER `.ok`). -/
theorem reorderFnvalCallArgs_anonymous_named_reject {α : Type} (fenv : FnValEnv)
    (ksym orig : Option Nat) (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs : List α)
    (hAnon : resolveFnValParamNamesOpt fenv ksym orig calleeExpr = none)
    (hHas  : hasNamedArgs lbs = true) :
    ∀ out, reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs ≠ .ok out := by
  intro out hOk
  unfold reorderFnvalCallArgs at hOk
  simp only [hHas, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
  split at hOk; · cases hOk
  simp only [hAnon] at hOk
  generalize hn : (if 0 < ptysLen then ptysLen else avs.length) = n at hOk
  obtain ⟨i, lbl, hi, hAt⟩ := hasNamedArgs_implies_exists lbs hHas
  cases hPlan : planCallArgSlots
      (List.replicate n "")
      (List.replicate n false)
      lbs with
  | error e => simp [hPlan] at hOk
  | ok plan =>
      exact planCallArgSlots_rejects_named_on_anonymous
        n
        (List.replicate n false)
        lbs i lbl hi hAt plan hPlan

/-- Helper: `permuteFnValArgsAux` succeeds without OOB whenever every slot is
    `some s` with `s < avs.length`. -/
theorem permuteFnValArgsAux_sound {α : Type} (avs : List α) (slots : List (Option Nat))
    (hAllSome : ∀ (k : Nat), k < slots.length → ∃ s, slots[k]? = some (some s) ∧ s < avs.length) :
    ∃ out : List α, permuteFnValArgsAux avs slots = .ok out ∧
      out.length = slots.length ∧
      (∀ (k s : Nat), slots[k]? = some (some s) → out[k]? = avs[s]?) := by
  induction slots with
  | nil =>
      refine ⟨[], rfl, rfl, ?_⟩
      intro k s hk; simp at hk
  | cons slot rest ih =>
      obtain ⟨s, hsEq, hsLt⟩ := hAllSome 0 (Nat.zero_lt_succ _)
      simp only [List.getElem?_cons_zero] at hsEq
      injection hsEq with hSlotEq
      subst hSlotEq
      have hAvsSome : ∃ v, avs[s]? = some v := ⟨avs[s], List.getElem?_eq_getElem hsLt⟩
      obtain ⟨v, hv⟩ := hAvsSome
      obtain ⟨tl, hTlOk, hTlLen, hTlAt⟩ :=
        ih (fun k hk => hAllSome (k + 1) (Nat.succ_lt_succ hk))
      refine ⟨v :: tl, by simp [permuteFnValArgsAux, hv, hTlOk], by simp [hTlLen], ?_⟩
      intro k s' hk
      cases k with
      | zero =>
          simp at hk; subst hk; simpa using hv.symm
      | succ k' =>
          simpa using hTlAt k' s' (by simpa using hk)

/-- **S27 Function-Value OOB-Unreachability Theorem**:
    When `avs.length = lbs.length`, `reorderFnvalCallArgs` can NEVER fail with
    `E_CALL_ARG_OOB`! -/
theorem reorderFnvalCallArgs_oob_unreachable {α : Type} (fenv : FnValEnv)
    (ksym orig : Option Nat) (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs : List α)
    (hLen : avs.length = lbs.length) :
    reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs ≠ .error .argOob := by
  intro hErr
  unfold reorderFnvalCallArgs at hErr
  split at hErr; · cases hErr
  split at hErr; · cases hErr
  cases hPlan : planCallArgSlots
      (match resolveFnValParamNamesOpt fenv ksym orig calleeExpr with
       | none => List.replicate (if ptysLen > 0 then ptysLen else avs.length) ""
       | some ps => ps)
      (List.replicate
        (match resolveFnValParamNamesOpt fenv ksym orig calleeExpr with
         | none => List.replicate (if ptysLen > 0 then ptysLen else avs.length) ""
         | some ps => ps).length false)
      lbs with
  | error e =>
      simp only [hPlan] at hErr
      cases e <;> simp [fmtFnvalErr] at hErr
  | ok plan =>
      simp only [hPlan] at hErr
      obtain ⟨hArEq, _, hBijP, _⟩ := planCallArgSlots_noDefault_bijection _ lbs plan hPlan
      obtain ⟨hSLen, _, _, _, _, _, _, _⟩ := planCallArgSlots_sound _ _ lbs plan hPlan
      obtain ⟨out, hPermOk, _, _⟩ :=
        permuteFnValArgsAux_sound avs plan.slotFromArg (fun k hk => by
          obtain ⟨i, hiLt, hiSlot, _⟩ := hBijP k (by rw [← hSLen]; exact hk)
          exact ⟨i, hiSlot, by omega⟩)
      rw [hPermOk] at hErr
      cases hErr

/-- **S27 Function-Value End-to-End Permutation & Completeness Soundness Theorem**:
    Whenever `reorderFnvalCallArgs` succeeds on a named call (`hasNamedArgs lbs = true`,
    `avs.length = lbs.length`), then:
    1. `resolveFnValParamNamesOpt` resolved a concrete parameter-name list `pns`.
    2. `out.length = pns.length = avs.length` (exact arity completeness).
    3. There exists a validated `ArgMapPlan` forming a total bijection on `Fin avs.length`.
    4. Every named argument `(lbl, avs[i])` at written index `i` is routed to the
       unique formal parameter slot `p` with `pns[p]? = some lbl` and `out[p]? = avs[i]?`. -/
theorem reorderFnvalCallArgs_permutation_sound {α : Type} (fenv : FnValEnv)
    (ksym orig : Option Nat) (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (lbs : List ArgLabel) (avs out : List α)
    (hHas : hasNamedArgs lbs = true)
    (hLen : avs.length = lbs.length)
    (hOk  : reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs = .ok out) :
    ∃ (pns : List String) (plan : ArgMapPlan),
      resolveFnValParamNamesOpt fenv ksym orig calleeExpr = some pns ∧
      planCallArgSlots pns (List.replicate pns.length false) lbs = .ok plan ∧
      out.length = pns.length ∧
      pns.length = avs.length ∧
      (∀ (i p : Nat), plan.argToSlot[i]? = some p → out[p]? = avs[i]?) ∧
      (∀ (i : Nat) (lbl : String), i < lbs.length → lbs[i]? = some (some lbl) →
        ∃ p, p < pns.length ∧ pns[p]? = some lbl ∧ out[p]? = avs[i]?) := by
  cases hRes : resolveFnValParamNamesOpt fenv ksym orig calleeExpr with
  | none =>
      exfalso
      exact reorderFnvalCallArgs_anonymous_named_reject fenv ksym orig calleeExpr ptysLen
        lbs avs hRes hHas out hOk
  | some pns =>
      unfold reorderFnvalCallArgs at hOk
      simp only [hHas, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      split at hOk; · cases hOk
      simp only [hRes] at hOk
      cases hPlan : planCallArgSlots pns (List.replicate pns.length false) lbs with
      | error e => simp [hPlan] at hOk
      | ok plan =>
          simp only [hPlan] at hOk
          obtain ⟨hSLen, hALen, _, hLeft, _, _, hLbl, _⟩ :=
            planCallArgSlots_sound pns (List.replicate pns.length false) lbs plan hPlan
          obtain ⟨hArEq, _, hBijP, hBijI⟩ :=
            planCallArgSlots_noDefault_bijection pns lbs plan hPlan
          obtain ⟨out', hPermOk, hOutLen, hOutAt⟩ :=
            permuteFnValArgsAux_sound avs plan.slotFromArg (fun k hk => by
              obtain ⟨i, hiLt, hiSlot, _⟩ := hBijP k (by rw [← hSLen]; exact hk)
              exact ⟨i, hiSlot, by omega⟩)
          rw [hPermOk] at hOk
          injection hOk with hOutEq
          subst hOutEq
          refine ⟨pns, plan, rfl, hPlan, by rw [hOutLen, hSLen], by omega, ?_, ?_⟩
          · intro i p hi
            exact hOutAt p i (hLeft i p hi).2
          · intro i lbl hi hAt
            obtain ⟨p, hpLt, hpMap, hpSlot⟩ := hBijI i hi
            obtain ⟨hpName, _, _⟩ := hLbl i lbl p hi hAt hpMap
            exact ⟨p, hpLt, hpName, hOutAt p i hpSlot⟩

/-- **Direct-vs-Function-Value Semantic Equivalence Theorem**:
    Calling any pure semantic function `sem : List α → β` directly via
    `planCallArgSlots` + `reorderArgWords` and calling it as a function value via
    `reorderFnvalCallArgs` (when `resolveFnValParamNamesOpt = some pns`) yield the
    EXACT SAME reordered argument vector and identical evaluated result. -/
theorem direct_vs_fnval_semantic_equivalence {α β : Type}
    (sem : List α → β) (fenv : FnValEnv) (ksym orig : Option Nat)
    (calleeExpr : Option FnValExpr) (ptysLen : Nat)
    (pns : List String) (lbs : List ArgLabel) (avs defaultVals outDirect outFnVal : List α)
    (plan : ArgMapPlan)
    (hHas : hasNamedArgs lbs = true)
    (hLen : avs.length = lbs.length)
    (hDefLen : defaultVals.length = pns.length)
    (hRes : resolveFnValParamNamesOpt fenv ksym orig calleeExpr = some pns)
    (hPlan : planCallArgSlots pns (List.replicate pns.length false) lbs = .ok plan)
    (hDir : reorderArgWords plan avs defaultVals = .ok outDirect)
    (hFv  : reorderFnvalCallArgs fenv ksym orig calleeExpr ptysLen lbs avs = .ok outFnVal) :
    outDirect = outFnVal ∧ sem outDirect = sem outFnVal := by
  obtain ⟨pns', plan', hRes', hPlan', hOutFvLen, _, hFvRoute, _⟩ :=
    reorderFnvalCallArgs_permutation_sound fenv ksym orig calleeExpr ptysLen lbs avs outFnVal
      hHas hLen hFv
  rw [hRes] at hRes'
  injection hRes' with hPnsEq
  subst hPnsEq
  rw [hPlan] at hPlan'
  injection hPlan' with hPlanEq
  subst hPlanEq
  obtain ⟨outD', hDirOk, hDirLen, hDirRoute, _⟩ :=
    reorderArgWords_total_sound pns (List.replicate pns.length false) lbs plan avs defaultVals
      hPlan hLen hDefLen
  rw [hDirOk] at hDir
  injection hDir with hDEq
  subst hDEq
  obtain ⟨_, _, hBijP, _⟩ := planCallArgSlots_noDefault_bijection pns lbs plan hPlan
  have hListEq : outD' = outFnVal := by
    apply List.ext_getElem?
    intro p
    by_cases hp : p < pns.length
    · obtain ⟨i, _, _, hiMap⟩ := hBijP p hp
      rw [hDirRoute i p hiMap, hFvRoute i p hiMap]
    · have h1 : outD'[p]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have h2 : outFnVal[p]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      rw [h1, h2]
  exact ⟨hListEq, congrArg sem hListEq⟩

/-! ============================================================================
    SECTION 6: KERNEL-VERIFIED RTG WITNESS SUITE & MASTER CAPSTONE THEOREM
    (Mirrors `audit_claude_s39_s27_ambig_fnval_rtg_tests.zed`)
    ============================================================================ -/

private def mkSig (nm : String) (pns : List String) (pts : List S1Type) : FnSig :=
  { name := nm, paramNames := pns, paramTypes := pts, hasDefault := List.replicate pns.length false }

private def mkSingleFnEnv (sig : FnSig) : ModuleEnv :=
  { aliases := [], fns := [sig], foreigns := [] }

/-! ### S39 Part 1 Witnesses: Overlapping Builtins Emit `E_AMBIGUOUS_CALL` -/

theorem witness_s39_max_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "max" ["a", "b"] [.int, .int]))
      "max" false [none, none] [.scalar .int 3, .scalar .int 5] = .errAmbiguousCall "max" := rfl

theorem witness_s39_min_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "min" ["a", "b"] [.int, .int]))
      "min" false [none, none] [.scalar .int 3, .scalar .int 5] = .errAmbiguousCall "min" := rfl

theorem witness_s39_abs_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "abs" ["x"] [.int]))
      "abs" false [none] [.scalar .int (-5)] = .errAmbiguousCall "abs" := rfl

theorem witness_s39_max_f64_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "max" ["a", "b"] [.f64, .f64]))
      "max" false [none, none] [.scalar .f64 1, .scalar .f64 2] = .errAmbiguousCall "max" := rfl

theorem witness_s39_abs_f64_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "abs" ["x"] [.f64]))
      "abs" false [none] [.scalar .f64 (-2)] = .errAmbiguousCall "abs" := rfl

theorem witness_s39_pow_f64_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "pow" ["a", "b"] [.f64, .f64]))
      "pow" false [none, none] [.scalar .f64 2, .scalar .f64 3] = .errAmbiguousCall "pow" := rfl

theorem witness_s39_sqrt_f64_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "sqrt" ["x"] [.f64]))
      "sqrt" false [none] [.scalar .f64 9] = .errAmbiguousCall "sqrt" := rfl

theorem witness_s39_clamp_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "clamp" ["x", "lo", "hi"] [.int, .int, .int]))
      "clamp" false [none, none, none] [.scalar .int 5, .scalar .int 0, .scalar .int 10] =
      .errAmbiguousCall "clamp" := rfl

theorem witness_s39_sign_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "sign" ["x"] [.int]))
      "sign" false [none] [.scalar .int (-5)] = .errAmbiguousCall "sign" := rfl

theorem witness_s39_lcm_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "lcm" ["a", "b"] [.int, .int]))
      "lcm" false [none, none] [.scalar .int 4, .scalar .int 6] = .errAmbiguousCall "lcm" := rfl

theorem witness_s39_len_arr_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "len" ["xs"] [.array .int]))
      "len" false [none] [.arr .int 3 0] = .errAmbiguousCall "len" := rfl

theorem witness_s39_bitAnd_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "bitAnd" ["a", "b"] [.int, .int]))
      "bitAnd" false [none, none] [.scalar .int 50, .scalar .int 3] = .errAmbiguousCall "bitAnd" := rfl

theorem witness_s39_shl_int_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "shl" ["a", "b"] [.int, .int]))
      "shl" false [none, none] [.scalar .int 50, .scalar .int 3] = .errAmbiguousCall "shl" := rfl

theorem witness_s39_readLine_nullary_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "readLine" [] []))
      "readLine" false [] [] = .errAmbiguousCall "readLine" := rfl

theorem witness_s39_writeFile_str_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "writeFile" ["p", "s"] [.str, .str]))
      "writeFile" false [none, none] [.scalar .str 0, .scalar .str 1] = .errAmbiguousCall "writeFile" := rfl

theorem witness_s39_fma_f64_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "fma" ["a", "b", "c"] [.f64, .f64, .f64]))
      "fma" false [none, none, none] [.scalar .f64 1, .scalar .f64 2, .scalar .f64 3] =
      .errAmbiguousCall "fma" := rfl

theorem witness_s39_abs_guarded_union_ambig :
    finishCallEmit (mkSingleFnEnv (mkSig "abs" ["x"] [.int]))
      "abs" false [none] [.scalar (.union [.atom "err", .int]) (-5)] =
      .errAmbiguousCall "abs" := rfl

/-! ### S39 Part 2 Witnesses: Non-Overlapping User Overloads & Coexistence -/

theorem witness_s39_max_str_user_and_int_builtin_coexist :
    let me := mkSingleFnEnv (mkSig "max" ["s"] [.str])
    finishCallEmit me "max" false [none] [.scalar .str 0] = .callUserFn 0 ∧
    finishCallEmit me "max" false [none, none] [.scalar .int 3, .scalar .int 5] =
      .emitBuiltinOrCtor "max" := ⟨rfl, rfl⟩

theorem witness_s39_max_pair_unary_user :
    finishCallEmit (mkSingleFnEnv (mkSig "max" ["p"] [.structTy "Pair"]))
      "max" false [none] [.scalar (.structTy "Pair") 0] = .callUserFn 0 := rfl

theorem witness_s39_max_pair_binary_user :
    finishCallEmit (mkSingleFnEnv (mkSig "max" ["a", "b"] [.structTy "Pair", .structTy "Pair"]))
      "max" false [none, none] [.scalar (.structTy "Pair") 0, .scalar (.structTy "Pair") 1] =
      .callUserFn 0 := rfl

theorem witness_s39_abs_str_user_and_int_builtin_coexist :
    let me := mkSingleFnEnv (mkSig "abs" ["s"] [.str])
    finishCallEmit me "abs" false [none] [.scalar .str 0] = .callUserFn 0 ∧
    finishCallEmit me "abs" false [none] [.scalar .int (-5)] = .emitBuiltinOrCtor "abs" := ⟨rfl, rfl⟩

theorem witness_s39_len_bag_struct_user :
    finishCallEmit (mkSingleFnEnv (mkSig "len" ["b"] [.structTy "Bag"]))
      "len" false [none] [.scalar (.structTy "Bag") 0] = .callUserFn 0 := rfl

theorem witness_s39_pow_int_int_user :
    finishCallEmit (mkSingleFnEnv (mkSig "pow" ["a", "b"] [.int, .int]))
      "pow" false [none, none] [.scalar .int 2, .scalar .int 3] = .callUserFn 0 := rfl

theorem witness_s39_bitAnd_str_user_and_int_builtin_coexist :
    let me := mkSingleFnEnv (mkSig "bitAnd" ["s", "t"] [.str, .str])
    finishCallEmit me "bitAnd" false [none, none] [.scalar .str 0, .scalar .str 1] = .callUserFn 0 ∧
    finishCallEmit me "bitAnd" false [none, none] [.scalar .int 6, .scalar .int 3] =
      .emitBuiltinOrCtor "bitAnd" := ⟨rfl, rfl⟩

/-! ### S27 Part 1 Witnesses: Function-Value Named-Argument Reordering -/

private def emptyFnValEnv : FnValEnv :=
  { pcs := [], modFns := [], astAliases := [], bindings := [], fnRetTys := [], fields := [] }

theorem witness_s27_fnref_alias_reorder :
    let fenv : FnValEnv := { emptyFnValEnv with modFns := [mkSig "f" ["a", "b"] [.int, .int]] }
    reorderFnvalCallArgs fenv none (some 0) none 2 [some "b", some "a"] [1, 2] = .ok [2, 1] := rfl

theorem witness_s27_named_arrow_param_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["a", "b"]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [some "b", some "a"] [1, 2] =
      .ok [2, 1] := rfl

theorem witness_s27_type_alias_subop_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with
      astAliases := [("SubOp", .arrow ["a", "b"])]
      bindings := [("g", .typedParam (.named "SubOp"))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [some "b", some "a"] [1, 2] =
      .ok [2, 1] := rfl

theorem witness_s27_returned_fn_direct_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with fnRetTys := [("make_sub", .arrow ["a", "b"])]
    }
    reorderFnvalCallArgs fenv none none (some (.callRet "make_sub")) 2 [some "b", some "a"] [1, 2] =
      .ok [2, 1] := rfl

theorem witness_s27_struct_field_comb_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with fields := [⟨"Ops", "comb", .arrow ["a", "b"]⟩]
    }
    reorderFnvalCallArgs fenv none none (some (.fieldAccess "Ops" "comb")) 2 [some "b", some "a"] [1, 2] =
      .ok [2, 1] := rfl

theorem witness_s27_if_join_matching_pns_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with
      modFns := [mkSig "f1" ["a", "b"] [.int, .int], mkSig "f2" ["a", "b"] [.int, .int]]
    }
    reorderFnvalCallArgs fenv none none
      (some (.ifJoin (.varRef "f1") (.varRef "f2"))) 2 [some "b", some "a"] [1, 2] =
      .ok [2, 1] := rfl

theorem witness_s27_anonymous_positional_allowed :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["", ""]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [none, none] [2, 1] =
      .ok [2, 1] := rfl

theorem witness_s27_three_param_mixed_reorder :
    let fenv : FnValEnv := {
      emptyFnValEnv with pcs := [⟨7, ["a", "b", "c"]⟩]
    }
    reorderFnvalCallArgs fenv (some 7) none none 3 [none, some "c", some "b"] [1, 0, 2] =
      .ok [1, 2, 0] := rfl

/-! ### S27 Part 2 Witnesses: Fail-Closed Rejections -/

theorem witness_s27_reject_unknown_label_fnref :
    let fenv : FnValEnv := { emptyFnValEnv with modFns := [mkSig "f" ["a", "b"] [.int, .int]] }
    reorderFnvalCallArgs fenv none (some 0) none 2 [some "zz", some "a"] [1, 2] =
      .error (.unknownArg "zz") := rfl

theorem witness_s27_reject_named_on_anonymous :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["", ""]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [some "b", some "a"] [1, 2] =
      .error (.unknownArg "b") := rfl

theorem witness_s27_reject_mixed_on_anonymous :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["", ""]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [none, some "b"] [1, 2] =
      .error (.unknownArg "b") := rfl

theorem witness_s27_reject_duplicate_named :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["a", "b"]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [some "a", some "a"] [1, 2] =
      .error (.duplicateArg "a") := rfl

theorem witness_s27_reject_pos_plus_named_duplicate :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["a", "b"]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [none, some "a"] [1, 2] =
      .error (.duplicateArg "a") := rfl

theorem witness_s27_reject_pos_after_named :
    let fenv : FnValEnv := {
      emptyFnValEnv with bindings := [("g", .typedParam (.arrow ["a", "b"]))]
    }
    reorderFnvalCallArgs fenv none none (some (.varRef "g")) 2 [some "a", none] [1, 2] =
      .error .posAfterNamed := rfl

theorem witness_s27_reject_mismatched_if_join :
    let fenv : FnValEnv := {
      emptyFnValEnv with
      modFns := [mkSig "f1" ["a", "b"] [.int, .int], mkSig "f2" ["x", "y"] [.int, .int]]
    }
    reorderFnvalCallArgs fenv none none
      (some (.ifJoin (.varRef "f1") (.varRef "f2"))) 2 [some "b", some "a"] [1, 2] =
      .error (.unknownArg "b") := rfl

/-! ### Master Capstone Theorem (S39 + S27 End-to-End) -/

/-- **Master Capstone Soundness Theorem (CLAUDE_AUDIT S39 + S27)**:
    Combines the core formal guarantees of the Stage 1 call-dispatch ambiguity
    checker and function-value named-argument planner:
    1. All 60 core builtins are pairwise distinct and classified with unique arities.
    2. Uniform S39 ambiguity: whenever a resolved user/foreign overload AND any
       core builtin both fit a call, `finishCallEmit` emits `E_AMBIGUOUS_CALL`
       (zero silent builtin shadowing, zero silent user shadowing).
    3. S27 total bijection & OOB-freedom: every accepted named function-value call
       defines an exact bijection between written arguments and formal parameters,
       never fails with `E_CALL_ARG_OOB`, and routes every named argument to its
       declared parameter slot.
    4. S27 anonymous fail-closedness: any named argument on an anonymous function
       value is rejected fail-closed. -/
theorem stage1_s39_s27_master_soundness :
    allCoreBuiltinNames.Nodup ∧
    allCoreBuiltinNames.length = 60 ∧
    (∀ env cname, cname ∈ allCoreBuiltinNames →
      ∃ bc, classifyBuiltin cname = some bc ∧
        let sig : FnSig := {
          name := cname
          paramNames := List.replicate bc.arity "x"
          paramTypes := List.replicate bc.arity .any
          hasDefault := List.replicate bc.arity false
        }
        let me : ModuleEnv := { aliases := env, fns := [sig], foreigns := [] }
        finishCallEmit me cname false (List.replicate bc.arity none)
          (List.replicate bc.arity (.scalar .any 0)) = .errAmbiguousCall cname) ∧
    (∀ (me : ModuleEnv) (cname : String) (isAtom : Bool) (lbs : List ArgLabel)
       (avs : List LowerVal) (fidx : Nat),
      finishCallEmit me cname isAtom lbs avs = .callUserFn fidx →
      builtinFitsCall me.aliases cname avs = false) ∧
    (∀ (fenv : FnValEnv) (ksym orig : Option Nat) (ce : Option FnValExpr) (ptysLen : Nat)
       (lbs : List ArgLabel) (avs : List LowerVal),
      avs.length = lbs.length →
      reorderFnvalCallArgs fenv ksym orig ce ptysLen lbs avs ≠ .error .argOob) ∧
    (∀ (fenv : FnValEnv) (ksym orig : Option Nat) (ce : Option FnValExpr) (ptysLen : Nat)
       (lbs : List ArgLabel) (avs : List LowerVal),
      resolveFnValParamNamesOpt fenv ksym orig ce = none →
      hasNamedArgs lbs = true →
      ∀ out, reorderFnvalCallArgs fenv ksym orig ce ptysLen lbs avs ≠ .ok out) :=
  ⟨allCoreBuiltinNames_nodup,
   allCoreBuiltinNames_count,
   finishCallEmit_uniform_all_60_builtins,
   finishCallEmit_no_silent_builtin_shadow,
   reorderFnvalCallArgs_oob_unreachable,
   reorderFnvalCallArgs_anonymous_named_reject⟩

end ZedVerify.Stage1S39S27BuiltinAmbiguityFnValNamedArgsSound
