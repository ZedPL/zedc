/-
  Wave 88 — `CLAUDE_AUDIT C54`: Single-Field Scalar Struct Unboxed RC Classification
  Soundness (`verify/lean/SingleFieldStructUnboxedRcSound.lean`).

  Formally proves that recursive field-inspecting `isRcWord` (aligned with
  `zed/selfhost/stage1_driver/rc_meta.zed`, `lower_builtins_coll_ctor.zed`,
  `lower_rt_s53.zed`, and `lower_display.zed`):
    1. Returns `false` for 1-field unboxed scalar structs (`struct W { raw: int }`,
       `struct Flag { ok: bool }`, and arbitrarily nested 1-field scalar wrappers
       `struct Outer { w: W }`) as well as 0-field structs and empty tuples.
    2. Returns `true` for RC-carrying 1-field structs (`struct WrapStr { s: str }`,
       `struct WrapZ { z: ZSet }`, `struct WrapI { i: ISet }`), multi-field structs,
       default-bearing structs, Z-sets (`#zset`), interval sets (`#iset`), and all
       other heap-allocated containers/boxed values.
    3. Guarantees full Perceus lifecycle safety in `Map((k, v))` constructors:
       zero pointer dereference of raw integers, zero use-after-free, zero
       double-free, and zero memory leaks across single- and multi-entry maps.
    4. Refutes 6 concrete buggy classification policies via negative-control theorems.

  Pure Lean 4.36 core (`Init` only — zero external packages, zero proof holes,
  zero postulates, zero escape hatches, zero warnings under
  `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.SingleFieldStructUnboxedRcSound

/-! ## 1. Stage 1 Type Universe, Struct Layouts, and Module Environment -/

/-- Ground-truth 64-bit boxed word representation of a Stage 1 value stored in
    a generic container slot (such as `Map` keys/values or `Array` words). -/
inductive WordRep where
  | rawScalar
  | rcHeapPtr
  deriving DecidableEq, Repr

/-- Complete Stage 1 static type universe (`S1Type` from `s1_types.zed`),
    including `#iset` (interval sets), `#zset` (Z-sets), `#struct`, `#alias`,
    and `#tuple`. -/
inductive S1Type where
  | tInt
  | tF64
  | tFloatW (bits : Nat)
  | tBool
  | tUnit
  | tVoid
  | tAny
  | tStr
  | tRat
  | tBytes
  | tArray (elem : S1Type)
  | tMap (key val : S1Type)
  | tSet (elem : S1Type)
  | tISet
  | tZSet
  | tFn (arity : Nat)
  | tMainArgs
  | tRecord (fieldCount : Nat)
  | tTuple (arity : Nat)
  | tAtom (tag : Nat)
  | tAtomVal (tag : Nat) (payload : S1Type)
  | tUnion (memberCount : Nat)
  | tStruct (id : Nat)
  | tAlias (target : S1Type)
  deriving DecidableEq, Repr

/-- Metadata for a single struct field: its static type and whether a default
    initializer prevents inline scalarization (`rc_meta.zed:sl_is_scalarized`). -/
structure FieldDef where
  fieldType : S1Type
  hasDefault : Bool
  deriving DecidableEq, Repr

/-- Struct declaration metadata: ordered list of fields. -/
structure StructDef where
  fields : List FieldDef
  deriving DecidableEq, Repr

/-- Module environment mapping struct IDs to their declarations. -/
structure ModEnv where
  structs : Nat → Option StructDef

/-! ## 2. Ground-Truth Word Representation & Recursive `isRcWord` -/

/-- Fuel-bounded ground-truth 64-bit word representation.
    - 0-field struct: unboxed raw scalar `0`.
    - 1-field struct without default: unboxed directly as its sole field's word
      representation (recursively inspecting the field type).
    - 1-field struct with default, multi-field struct (`≥ 2` fields), unknown
      struct ID, or fuel-exhausted recursive lookup: heap-boxed RC pointer.
    - `#zset`, `#iset`, `#str`, `#rat`, `#bytes`, `#array`, `#map`, `#set`,
      `#fn`, `#mainArgs`, `#record`, `#atom`, `#atomVal`, `#union`, non-empty
      `#tuple`: heap-boxed RC pointer.
    - `#int`, `#f64`, `#floatW`, `#bool`, `#unit`, `#void`, `#any`, empty `#tuple`:
      raw scalar word. -/
def groundWordRepFuel (env : ModEnv) : Nat → S1Type → WordRep
  | _, .tInt => .rawScalar
  | _, .tF64 => .rawScalar
  | _, .tFloatW _ => .rawScalar
  | _, .tBool => .rawScalar
  | _, .tUnit => .rawScalar
  | _, .tVoid => .rawScalar
  | _, .tAny => .rawScalar
  | _, .tStr => .rcHeapPtr
  | _, .tRat => .rcHeapPtr
  | _, .tBytes => .rcHeapPtr
  | _, .tArray _ => .rcHeapPtr
  | _, .tMap _ _ => .rcHeapPtr
  | _, .tSet _ => .rcHeapPtr
  | _, .tISet => .rcHeapPtr
  | _, .tZSet => .rcHeapPtr
  | _, .tFn _ => .rcHeapPtr
  | _, .tMainArgs => .rcHeapPtr
  | _, .tRecord _ => .rcHeapPtr
  | _, .tTuple arity => if arity == 0 then .rawScalar else .rcHeapPtr
  | _, .tAtom _ => .rcHeapPtr
  | _, .tAtomVal _ _ => .rcHeapPtr
  | _, .tUnion _ => .rcHeapPtr
  | 0, .tStruct _ => .rcHeapPtr
  | fuel + 1, .tStruct sid =>
    match env.structs sid with
    | none => .rcHeapPtr
    | some sd =>
      match sd.fields with
      | [] => .rawScalar
      | [f] => if f.hasDefault then .rcHeapPtr else groundWordRepFuel env fuel f.fieldType
      | _ :: _ :: _ => .rcHeapPtr
  | 0, .tAlias _ => .rcHeapPtr
  | fuel + 1, .tAlias target => groundWordRepFuel env fuel target

/-- Recursive field-inspecting RC word classifier `isRcWordFuel` (zero wildcard
    catch-all arms; fail-closed to `true` on unresolved structs or fuel exhaustion). -/
def isRcWordFuel (env : ModEnv) : Nat → S1Type → Bool
  | _, .tInt => false
  | _, .tF64 => false
  | _, .tFloatW _ => false
  | _, .tBool => false
  | _, .tUnit => false
  | _, .tVoid => false
  | _, .tAny => false
  | _, .tStr => true
  | _, .tRat => true
  | _, .tBytes => true
  | _, .tArray _ => true
  | _, .tMap _ _ => true
  | _, .tSet _ => true
  | _, .tISet => true
  | _, .tZSet => true
  | _, .tFn _ => true
  | _, .tMainArgs => true
  | _, .tRecord _ => true
  | _, .tTuple arity => arity != 0
  | _, .tAtom _ => true
  | _, .tAtomVal _ _ => true
  | _, .tUnion _ => true
  | 0, .tStruct _ => true
  | fuel + 1, .tStruct sid =>
    match env.structs sid with
    | none => true
    | some sd =>
      match sd.fields with
      | [] => false
      | [f] => if f.hasDefault then true else isRcWordFuel env fuel f.fieldType
      | _ :: _ :: _ => true
  | 0, .tAlias _ => true
  | fuel + 1, .tAlias target => isRcWordFuel env fuel target

/-- Default fuel depth for executable `isRcWord` queries (sufficient for all
    non-cyclic struct/alias chains up to depth 64). -/
def defaultFuel : Nat := 64

/-- Top-level executable RC word classifier. -/
def isRcWord (env : ModEnv) (ty : S1Type) : Bool :=
  isRcWordFuel env defaultFuel ty

/-- Top-level ground-truth word representation at default fuel. -/
def groundWordRep (env : ModEnv) (ty : S1Type) : WordRep :=
  groundWordRepFuel env defaultFuel ty

/-! ## 3. Core Classification Soundness & Recursive Field Theorems -/

/-- Theorem 1: Exact soundness & completeness of `isRcWordFuel` against
    `groundWordRepFuel` at every fuel level and for every `S1Type`. -/
theorem isRcWordFuel_iff_groundHeapPtr (env : ModEnv) :
    ∀ (fuel : Nat) (ty : S1Type),
      isRcWordFuel env fuel ty = true ↔ groundWordRepFuel env fuel ty = .rcHeapPtr
  | 0, ty => by
    cases ty with
    | tTuple arity =>
      cases arity <;> simp [isRcWordFuel, groundWordRepFuel]
    | _ => simp [isRcWordFuel, groundWordRepFuel]
  | fuel + 1, ty => by
    cases ty with
    | tTuple arity =>
      cases arity <;> simp [isRcWordFuel, groundWordRepFuel]
    | tStruct sid =>
      simp only [isRcWordFuel, groundWordRepFuel]
      cases h : env.structs sid with
      | none => simp
      | some sd =>
        cases sd with
        | mk fields =>
          cases fields with
          | nil => simp
          | cons f rest =>
            cases rest with
            | nil =>
              cases f with
              | mk ft hd =>
                cases hd with
                | true => simp
                | false =>
                  simpa using isRcWordFuel_iff_groundHeapPtr env fuel ft
            | cons f2 rest2 => simp
    | tAlias target =>
      simp only [isRcWordFuel, groundWordRepFuel]
      exact isRcWordFuel_iff_groundHeapPtr env fuel target
    | _ => simp [isRcWordFuel, groundWordRepFuel]

/-- Theorem 2: Exact dual characterization — `isRcWordFuel = false` iff the
    boxed word is a raw scalar (not an RC heap pointer). -/
theorem isRcWordFuel_false_iff_rawScalar (env : ModEnv) (fuel : Nat) (ty : S1Type) :
    isRcWordFuel env fuel ty = false ↔ groundWordRepFuel env fuel ty = .rawScalar := by
  have h := isRcWordFuel_iff_groundHeapPtr env fuel ty
  cases hr : groundWordRepFuel env fuel ty <;> cases hb : isRcWordFuel env fuel ty <;> simp_all

/-- Theorem 3: Top-level `isRcWord` exact soundness & completeness. -/
theorem isRcWord_iff_groundHeapPtr (env : ModEnv) (ty : S1Type) :
    isRcWord env ty = true ↔ groundWordRep env ty = .rcHeapPtr :=
  isRcWordFuel_iff_groundHeapPtr env defaultFuel ty

/-- Theorem 4: Top-level `isRcWord = false` iff `groundWordRep = .rawScalar`. -/
theorem isRcWord_false_iff_rawScalar (env : ModEnv) (ty : S1Type) :
    isRcWord env ty = false ↔ groundWordRep env ty = .rawScalar :=
  isRcWordFuel_false_iff_rawScalar env defaultFuel ty

/-- Theorem 5: Recursive unfolding law for any 1-field non-default struct. -/
theorem isRcWordFuel_single_field_unfold (env : ModEnv) (fuel sid : Nat) (ft : S1Type)
    (h : env.structs sid = some { fields := [{ fieldType := ft, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = isRcWordFuel env fuel ft := by
  simp [isRcWordFuel, h]

/-- Theorem 6: A 1-field `int` struct (`struct W { raw: int }`) ALWAYS classifies
    as non-RC (`false`). -/
theorem isRcWordFuel_single_field_int (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tInt, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = false := by
  simp [isRcWordFuel, h]

/-- Theorem 7: A 1-field `bool` struct (`struct Flag { ok: bool }`) classifies
    as non-RC (`false`). -/
theorem isRcWordFuel_single_field_bool (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tBool, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = false := by
  simp [isRcWordFuel, h]

/-- Theorem 8: A 1-field `f64` struct (`struct Metric { x: f64 }`) classifies
    as non-RC (`false`). -/
theorem isRcWordFuel_single_field_f64 (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tF64, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = false := by
  simp [isRcWordFuel, h]

/-- Theorem 9: Nested 1-field scalar wrapper (`struct Outer { w: W }` where
    `struct W { raw: int }`) recursively classifies as non-RC (`false`). -/
theorem isRcWordFuel_nested_single_field_scalar (env : ModEnv) (fuel outerId innerId : Nat)
    (hOuter : env.structs outerId =
      some { fields := [{ fieldType := .tStruct innerId, hasDefault := false }] })
    (hInner : env.structs innerId =
      some { fields := [{ fieldType := .tInt, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 2) (.tStruct outerId) = false := by
  simp [isRcWordFuel, hOuter, hInner]

/-- Theorem 10: A 1-field RC-carrying struct (`struct WrapStr { s: str }`)
    classifies as RC (`true`). -/
theorem isRcWordFuel_single_field_rc_str (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tStr, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 11: A 1-field struct wrapping a Z-set (`struct WrapZ { z: ZSet }`)
    classifies as RC (`true`). -/
theorem isRcWordFuel_single_field_rc_zset (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tZSet, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 12: A 1-field struct wrapping an interval set (`struct WrapI { i: ISet }`)
    classifies as RC (`true`). -/
theorem isRcWordFuel_single_field_rc_iset (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [{ fieldType := .tISet, hasDefault := false }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 13: Any 1-field struct whose field has a default value is heap-boxed
    and classifies as RC (`true`), even if the field type is `int`. -/
theorem isRcWordFuel_single_field_with_default (env : ModEnv) (fuel sid : Nat) (ft : S1Type)
    (h : env.structs sid = some { fields := [{ fieldType := ft, hasDefault := true }] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 14: Any multi-field struct (`≥ 2` fields, even all `int`s) is
    heap-boxed as a single 64-bit word and classifies as RC (`true`). -/
theorem isRcWordFuel_multifield_struct (env : ModEnv) (fuel sid : Nat)
    (f1 f2 : FieldDef) (rest : List FieldDef)
    (h : env.structs sid = some { fields := f1 :: f2 :: rest }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 15: A 0-field empty struct (`struct Empty {}`) classifies as non-RC (`false`). -/
theorem isRcWordFuel_empty_struct (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = some { fields := [] }) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = false := by
  simp [isRcWordFuel, h]

/-- Theorem 16: Missing/unknown struct IDs fail closed to `true`. -/
theorem isRcWordFuel_missing_struct (env : ModEnv) (fuel sid : Nat)
    (h : env.structs sid = none) :
    isRcWordFuel env (fuel + 1) (.tStruct sid) = true := by
  simp [isRcWordFuel, h]

/-- Theorem 17: Z-sets (`#zset`) and interval sets (`#iset`) unconditionally
    classify as RC (`true`). -/
theorem isRcWordFuel_zset_and_iset (env : ModEnv) (fuel : Nat) :
    isRcWordFuel env fuel .tZSet = true ∧ isRcWordFuel env fuel .tISet = true := by
  cases fuel <;> exact ⟨rfl, rfl⟩

/-- Theorem 18: All built-in heap containers (`Array`, `Map`, `Set`, `Str`,
    `Rat`, `Bytes`) unconditionally classify as RC (`true`). -/
theorem isRcWordFuel_containers (env : ModEnv) (fuel : Nat) (k v : S1Type) :
    isRcWordFuel env fuel (.tArray k) = true ∧
    isRcWordFuel env fuel (.tMap k v) = true ∧
    isRcWordFuel env fuel (.tSet k) = true ∧
    isRcWordFuel env fuel .tStr = true ∧
    isRcWordFuel env fuel .tRat = true ∧
    isRcWordFuel env fuel .tBytes = true := by
  cases fuel <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 19: Empty tuple `#tuple(0)` is non-RC (`false`) while any non-empty
    tuple `#tuple(n + 1)` is RC (`true`). -/
theorem isRcWordFuel_tuple_iff (env : ModEnv) (fuel n : Nat) :
    isRcWordFuel env fuel (.tTuple 0) = false ∧
    isRcWordFuel env fuel (.tTuple (n + 1)) = true := by
  cases fuel <;> exact ⟨rfl, rfl⟩

/-- Theorem 20: Alias unfolding preserves `isRcWordFuel` exactly. -/
theorem isRcWordFuel_alias_unfold (env : ModEnv) (fuel : Nat) (target : S1Type) :
    isRcWordFuel env (fuel + 1) (.tAlias target) = isRcWordFuel env fuel target := rfl

/-! ## 4. Acyclic Depth-Boundedness & Fuel Invariance -/

/-- Inductive witness that resolving `ty` in `env` terminates within `d`
    recursive struct/alias steps without hitting fuel exhaustion. -/
inductive ResolvesWithin (env : ModEnv) : Nat → S1Type → Prop where
  | atom (d : Nat) (ty : S1Type)
      (hNotStruct : ∀ sid, ty ≠ .tStruct sid)
      (hNotAlias : ∀ inner, ty ≠ .tAlias inner) :
      ResolvesWithin env d ty
  | missingStruct (d sid : Nat) (h : env.structs sid = none) :
      ResolvesWithin env (d + 1) (.tStruct sid)
  | emptyStruct (d sid : Nat) (h : env.structs sid = some { fields := [] }) :
      ResolvesWithin env (d + 1) (.tStruct sid)
  | singleDefault (d sid : Nat) (ft : S1Type)
      (h : env.structs sid = some { fields := [{ fieldType := ft, hasDefault := true }] }) :
      ResolvesWithin env (d + 1) (.tStruct sid)
  | singleRec (d sid : Nat) (ft : S1Type)
      (h : env.structs sid = some { fields := [{ fieldType := ft, hasDefault := false }] })
      (hRec : ResolvesWithin env d ft) :
      ResolvesWithin env (d + 1) (.tStruct sid)
  | multiStruct (d sid : Nat) (f1 f2 : FieldDef) (rest : List FieldDef)
      (h : env.structs sid = some { fields := f1 :: f2 :: rest }) :
      ResolvesWithin env (d + 1) (.tStruct sid)
  | aliasRec (d : Nat) (inner : S1Type)
      (hRec : ResolvesWithin env d inner) :
      ResolvesWithin env (d + 1) (.tAlias inner)

/-- Theorem 21: Fuel invariance — once `ty` resolves within depth `d`, any two
    fuel budgets `f1, f2 ≥ d` yield the exact same `isRcWordFuel` classification. -/
theorem isRcWordFuel_fuel_invariant {env : ModEnv} {d : Nat} {ty : S1Type}
    (hRes : ResolvesWithin env d ty) :
    ∀ {f1 f2 : Nat}, d ≤ f1 → d ≤ f2 →
      isRcWordFuel env f1 ty = isRcWordFuel env f2 ty := by
  induction hRes with
  | atom d ty hNS hNA =>
    intro f1 f2 _ _
    cases ty with
    | tStruct sid => exact absurd rfl (hNS sid)
    | tAlias inner => exact absurd rfl (hNA inner)
    | tTuple arity => simp [isRcWordFuel]
    | _ => simp [isRcWordFuel]
  | missingStruct d sid h =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp [isRcWordFuel, h]
  | emptyStruct d sid h =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp [isRcWordFuel, h]
  | singleDefault d sid ft h =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp [isRcWordFuel, h]
  | singleRec d sid ft h _ ih =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp only [isRcWordFuel, h, Bool.false_eq_true, ↓reduceIte]
    exact ih (Nat.le_add_right d k1) (Nat.le_add_right d k2)
  | multiStruct d sid f1' f2' rest h =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp [isRcWordFuel, h]
  | aliasRec d inner _ ih =>
    intro f1 f2 h1 h2
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le h2
    have h1' : d + 1 + k1 = (d + k1) + 1 := by omega
    have h2' : d + 1 + k2 = (d + k2) + 1 := by omega
    rw [h1', h2']
    simp only [isRcWordFuel]
    exact ih (Nat.le_add_right d k1) (Nat.le_add_right d k2)

/-! ## 5. `Map((k, v))` Constructor `kvr` Bitmask & Perceus Runtime Semantics -/

/-- Parameterized RC classification policy (used to compare sound `isRcWord`
    against buggy negative-control policies). -/
abbrev RcPolicy := ModEnv → S1Type → Bool

/-- `Map((k, v))` constructor `kvr` bitmask (`lower_rt_s53.zed:223-225`,
    `lower_builtins_coll_ctor.zed:118`):
    - bit 0 (`1`): key word is RC pointer
    - bit 1 (`2`): value word is RC pointer -/
def mapKvr (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) : Nat :=
  (if pol env kty then 1 else 0) + (if pol env vty then 2 else 0)

def bit0 (n : Nat) : Bool := n % 2 == 1
def bit1 (n : Nat) : Bool := (n / 2) % 2 == 1

/-- Theorem 22: `bit0` of `mapKvr` recovers the key RC classification exactly. -/
theorem mapKvr_bit0 (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) :
    bit0 (mapKvr pol env kty vty) = pol env kty := by
  unfold mapKvr bit0
  cases pol env kty <;> cases pol env vty <;> rfl

/-- Theorem 23: `bit1` of `mapKvr` recovers the value RC classification exactly. -/
theorem mapKvr_bit1 (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) :
    bit1 (mapKvr pol env kty vty) = pol env vty := by
  unfold mapKvr bit1
  cases pol env kty <;> cases pol env vty <;> rfl

/-- Theorem 24: `mapKvr` is always a valid 2-bit mask (`< 4`). -/
theorem mapKvr_lt_four (pol : RcPolicy) (env : ModEnv) (kty vty : S1Type) :
    mapKvr pol env kty vty < 4 := by
  unfold mapKvr
  cases pol env kty <;> cases pol env vty <;> decide

/-- Runtime 64-bit word value stored in a `Map` entry slot. -/
inductive WordVal where
  | rawInt (bits : Nat)
  | heapPtr (rc : Nat) (freed : Bool)
  deriving DecidableEq, Repr

/-- Runtime memory safety fault triggered by an invalid Perceus RC operation. -/
inductive RcFault where
  | ptrDerefOfRawInt
  | useAfterFree
  | doubleFree
  deriving DecidableEq, Repr

/-- Result of a single runtime RC retain/drop/read step. -/
inductive StepResult where
  | ok (w : WordVal)
  | fault (f : RcFault)
  deriving DecidableEq, Repr

/-- End-to-end outcome of a `Map((k, v))` constructor + caller-drop + read + teardown. -/
inductive LifecycleOutcome where
  | safe
  | fault (f : RcFault)
  | leaked
  deriving DecidableEq, Repr

/-- Runtime `s1_rc_dup` on a single 64-bit word conditioned on `flag`.
    If `flag = true` on a `rawInt`, the runtime dereferences the raw integer
    as a heap header pointer → `.fault .ptrDerefOfRawInt`! -/
def rcDupWord (flag : Bool) (w : WordVal) : StepResult :=
  if !flag then
    .ok w
  else
    match w with
    | .rawInt _ => .fault .ptrDerefOfRawInt
    | .heapPtr _ true => .fault .useAfterFree
    | .heapPtr 0 false => .fault .useAfterFree
    | .heapPtr (rc + 1) false => .ok (.heapPtr (rc + 2) false)

/-- Runtime `s1_rc_drop` on a single 64-bit word conditioned on `flag`.
    If `flag = true` on a `rawInt`, dereferences the raw integer → `.fault .ptrDerefOfRawInt`! -/
def rcDropWord (flag : Bool) (w : WordVal) : StepResult :=
  if !flag then
    .ok w
  else
    match w with
    | .rawInt _ => .fault .ptrDerefOfRawInt
    | .heapPtr _ true => .fault .doubleFree
    | .heapPtr 0 false => .fault .doubleFree
    | .heapPtr 1 false => .ok (.heapPtr 0 true)
    | .heapPtr (rc + 2) false => .ok (.heapPtr (rc + 1) false)

/-- Runtime read of a stored word from a live `Map` entry.
    Reading a freed heap pointer triggers `.fault .useAfterFree`. -/
def readStoredWord (w : WordVal) : StepResult :=
  match w with
  | .rawInt b => .ok (.rawInt b)
  | .heapPtr _ true => .fault .useAfterFree
  | .heapPtr 0 false => .fault .useAfterFree
  | .heapPtr (rc + 1) false => .ok (.heapPtr (rc + 1) false)

/-- Checks whether a word has been cleanly finalized after both caller and map
    have dropped their references (raw scalars are always clean; heap pointers
    must have reached `rc = 0, freed = true`). -/
def isCleanAfterTeardown : WordVal → Bool
  | .rawInt _ => true
  | .heapPtr 0 true => true
  | .heapPtr _ _ => false

/-- Ground-truth well-typedness of a freshly produced 64-bit word `w` of static
    type `ty` before insertion into `Map((k, v))`:
    - raw scalars carry `.rawInt bits`
    - RC heap pointers carry a live `.heapPtr 1 false` (owned by caller). -/
def FreshWordWellTyped (env : ModEnv) (fuel : Nat) (w : WordVal) (ty : S1Type) : Prop :=
  match groundWordRepFuel env fuel ty with
  | .rawScalar => ∃ bits, w = .rawInt bits
  | .rcHeapPtr => w = .heapPtr 1 false

/-- Single-slot Perceus lifecycle for one word stored in a `Map` entry:
    1. `s1_map_set_rc` retains the word iff `policyFlag = true`.
    2. Caller drops its local ownership iff `groundIsRc = true`.
    3. Program reads the entry back from the `Map`.
    4. `s1_map_drop` teardown drops the word iff `policyFlag = true`.
    5. Verify zero leaks (`isCleanAfterTeardown`). -/
def evalSlotLifecycle (policyFlag groundIsRc : Bool) (w0 : WordVal) : LifecycleOutcome :=
  match rcDupWord policyFlag w0 with
  | .fault f => .fault f
  | .ok w1 =>
    match rcDropWord groundIsRc w1 with
    | .fault f => .fault f
    | .ok w2 =>
      match readStoredWord w2 with
      | .fault f => .fault f
      | .ok w3 =>
        match rcDropWord policyFlag w3 with
        | .fault f => .fault f
        | .ok w4 =>
          if isCleanAfterTeardown w4 then .safe else .leaked

/-- Full `Map((k, v))` constructor lifecycle combining key and value slots using
    the encoded 2-bit `kvr = mapKvr pol env kty vty` flag. -/
def evalMapCtorLifecycle (pol : RcPolicy) (env : ModEnv) (fuel : Nat)
    (kty vty : S1Type) (kw vw : WordVal) : LifecycleOutcome :=
  let kvr := mapKvr pol env kty vty
  let kGround := match groundWordRepFuel env fuel kty with | .rcHeapPtr => true | .rawScalar => false
  let vGround := match groundWordRepFuel env fuel vty with | .rcHeapPtr => true | .rawScalar => false
  match evalSlotLifecycle (bit0 kvr) kGround kw with
  | .safe => evalSlotLifecycle (bit1 kvr) vGround vw
  | other => other

/-- Multi-entry `Map((k₁, v₁), ..., (kₙ, vₙ))` constructor lifecycle:
    returns `.safe` iff every entry in the constructor list executes safely. -/
def evalMapMultiCtorLifecycle (pol : RcPolicy) (env : ModEnv) (fuel : Nat)
    (kty vty : S1Type) : List (WordVal × WordVal) → LifecycleOutcome
  | [] => .safe
  | (kw, vw) :: rest =>
    match evalMapCtorLifecycle pol env fuel kty vty kw vw with
    | .safe => evalMapMultiCtorLifecycle pol env fuel kty vty rest
    | other => other

/-! ## 6. Main Lifecycle Soundness Theorems -/

/-- Theorem 25: Single-slot lifecycle is ALWAYS `.safe` whenever the classifier
    agrees with `groundWordRepFuel` on a well-typed fresh word. -/
theorem evalSlotLifecycle_sound (env : ModEnv) (fuel : Nat) (w : WordVal) (ty : S1Type)
    (hwt : FreshWordWellTyped env fuel w ty) :
    evalSlotLifecycle (isRcWordFuel env fuel ty)
      (match groundWordRepFuel env fuel ty with | .rcHeapPtr => true | .rawScalar => false) w =
      .safe := by
  unfold FreshWordWellTyped at hwt
  cases hrep : groundWordRepFuel env fuel ty with
  | rawScalar =>
    rw [hrep] at hwt
    obtain ⟨bits, rfl⟩ := hwt
    have hfalse : isRcWordFuel env fuel ty = false :=
      (isRcWordFuel_false_iff_rawScalar env fuel ty).mpr hrep
    rw [hfalse]
    rfl
  | rcHeapPtr =>
    rw [hrep] at hwt
    subst hwt
    have htrue : isRcWordFuel env fuel ty = true :=
      (isRcWordFuel_iff_groundHeapPtr env fuel ty).mpr hrep
    rw [htrue]
    rfl

/-- Theorem 26 (Main `Map((k, v))` Soundness): For ANY environment `env`, fuel
    level `fuel`, key/value types `kty`/`vty`, and well-typed words `(kw, vw)`,
    `Map((k, v))` with `isRcWordFuel` completes with `.safe` — zero pointer
    dereference of raw integers, zero use-after-free, zero double-free, and zero leaks. -/
theorem mapCtorLifecycle_sound (env : ModEnv) (fuel : Nat)
    (kty vty : S1Type) (kw vw : WordVal)
    (hk : FreshWordWellTyped env fuel kw kty)
    (hv : FreshWordWellTyped env fuel vw vty) :
    evalMapCtorLifecycle (fun e t => isRcWordFuel e fuel t) env fuel kty vty kw vw = .safe := by
  dsimp only [evalMapCtorLifecycle]
  rw [mapKvr_bit0, mapKvr_bit1]
  rw [evalSlotLifecycle_sound env fuel kw kty hk]
  exact evalSlotLifecycle_sound env fuel vw vty hv

/-- Theorem 27: For a 1-field scalar struct `struct W { raw: int }` as key in
    `Map((W(bits), v))`, `bit0 (mapKvr ...)` is `false` and `rcDupWord`/`rcDropWord`
    never dereference the raw integer word. -/
theorem mapCtor_single_field_scalar_key_no_ptr_deref (env : ModEnv) (fuel sid bits : Nat)
    (vty : S1Type) (vw : WordVal)
    (hW : env.structs sid = some { fields := [{ fieldType := .tInt, hasDefault := false }] })
    (hv : FreshWordWellTyped env (fuel + 1) vw vty) :
    bit0 (mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env (.tStruct sid) vty) = false ∧
    evalMapCtorLifecycle (fun e t => isRcWordFuel e (fuel + 1) t)
      env (fuel + 1) (.tStruct sid) vty (.rawInt bits) vw = .safe := by
  have hkBit : bit0 (mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env (.tStruct sid) vty) = false := by
    rw [mapKvr_bit0]
    exact isRcWordFuel_single_field_int env fuel sid hW
  have hkWt : FreshWordWellTyped env (fuel + 1) (.rawInt bits) (.tStruct sid) := by
    unfold FreshWordWellTyped
    simp [groundWordRepFuel, hW]
  exact ⟨hkBit, mapCtorLifecycle_sound env (fuel + 1) (.tStruct sid) vty (.rawInt bits) vw hkWt hv⟩

/-- Theorem 28: For a 1-field scalar struct `struct W { raw: int }` as value in
    `Map((k, W(bits)))`, `bit1 (mapKvr ...)` is `false` and the lifecycle is `.safe`. -/
theorem mapCtor_single_field_scalar_val_no_ptr_deref (env : ModEnv) (fuel sid bits : Nat)
    (kty : S1Type) (kw : WordVal)
    (hW : env.structs sid = some { fields := [{ fieldType := .tInt, hasDefault := false }] })
    (hk : FreshWordWellTyped env (fuel + 1) kw kty) :
    bit1 (mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env kty (.tStruct sid)) = false ∧
    evalMapCtorLifecycle (fun e t => isRcWordFuel e (fuel + 1) t)
      env (fuel + 1) kty (.tStruct sid) kw (.rawInt bits) = .safe := by
  have hvBit : bit1 (mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env kty (.tStruct sid)) = false := by
    rw [mapKvr_bit1]
    exact isRcWordFuel_single_field_int env fuel sid hW
  have hvWt : FreshWordWellTyped env (fuel + 1) (.rawInt bits) (.tStruct sid) := by
    unfold FreshWordWellTyped
    simp [groundWordRepFuel, hW]
  exact ⟨hvBit, mapCtorLifecycle_sound env (fuel + 1) kty (.tStruct sid) kw (.rawInt bits) hk hvWt⟩

/-- Theorem 29: `Map((W(a), W(b)))` with 1-field scalar struct keys and values
    encodes `kvr = 0` and completes with `.safe`. -/
theorem mapCtor_single_field_scalar_both_kvr_zero (env : ModEnv) (fuel sid a b : Nat)
    (hW : env.structs sid = some { fields := [{ fieldType := .tInt, hasDefault := false }] }) :
    mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env (.tStruct sid) (.tStruct sid) = 0 ∧
    evalMapCtorLifecycle (fun e t => isRcWordFuel e (fuel + 1) t)
      env (fuel + 1) (.tStruct sid) (.tStruct sid) (.rawInt a) (.rawInt b) = .safe := by
  have hFalse : isRcWordFuel env (fuel + 1) (.tStruct sid) = false :=
    isRcWordFuel_single_field_int env fuel sid hW
  have hkvr : mapKvr (fun e t => isRcWordFuel e (fuel + 1) t) env (.tStruct sid) (.tStruct sid) = 0 := by
    simp [mapKvr, hFalse]
  have hwtA : FreshWordWellTyped env (fuel + 1) (.rawInt a) (.tStruct sid) := by
    unfold FreshWordWellTyped; simp [groundWordRepFuel, hW]
  have hwtB : FreshWordWellTyped env (fuel + 1) (.rawInt b) (.tStruct sid) := by
    unfold FreshWordWellTyped; simp [groundWordRepFuel, hW]
  exact ⟨hkvr, mapCtorLifecycle_sound env (fuel + 1) (.tStruct sid) (.tStruct sid) (.rawInt a) (.rawInt b) hwtA hwtB⟩

/-- Theorem 30: `Map((ZSet, ISet))` encodes `kvr = 3` (both RC) and completes
    with `.safe` (zero UAF, zero leak). -/
theorem mapCtor_zset_iset_sound (env : ModEnv) (fuel : Nat) :
    mapKvr (fun e t => isRcWordFuel e fuel t) env .tZSet .tISet = 3 ∧
    evalMapCtorLifecycle (fun e t => isRcWordFuel e fuel t)
      env fuel .tZSet .tISet (.heapPtr 1 false) (.heapPtr 1 false) = .safe := by
  have hkvr : mapKvr (fun e t => isRcWordFuel e fuel t) env .tZSet .tISet = 3 := by
    cases fuel <;> rfl
  have hkWt : FreshWordWellTyped env fuel (.heapPtr 1 false) .tZSet := by
    unfold FreshWordWellTyped; simp [groundWordRepFuel]
  have hvWt : FreshWordWellTyped env fuel (.heapPtr 1 false) .tISet := by
    unfold FreshWordWellTyped; simp [groundWordRepFuel]
  exact ⟨hkvr, mapCtorLifecycle_sound env fuel .tZSet .tISet (.heapPtr 1 false) (.heapPtr 1 false) hkWt hvWt⟩

/-- Theorem 31: Multi-entry `Map((k₁, v₁), ..., (kₙ, vₙ))` constructor soundness
    by induction on arbitrary entry lists. -/
theorem mapMultiCtorLifecycle_sound (env : ModEnv) (fuel : Nat) (kty vty : S1Type)
    (entries : List (WordVal × WordVal))
    (hall : ∀ p ∈ entries, FreshWordWellTyped env fuel p.1 kty ∧ FreshWordWellTyped env fuel p.2 vty) :
    evalMapMultiCtorLifecycle (fun e t => isRcWordFuel e fuel t) env fuel kty vty entries = .safe := by
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨kw, vw⟩ := hd
    have hhd := hall (kw, vw) (List.Mem.head tl)
    unfold evalMapMultiCtorLifecycle
    rw [mapCtorLifecycle_sound env fuel kty vty kw vw hhd.1 hhd.2]
    exact ih (fun p hp => hall p (List.Mem.tail _ hp))

/-! ## 7. Sample Concrete Environment & Executable `rfl`/`decide` Witnesses -/

/-- Concrete sample module environment exercising every C54 struct category:
    - `0`: `struct W { raw: int }` (1-field scalar struct)
    - `1`: `struct Flag { ok: bool }` (1-field bool struct)
    - `2`: `struct OuterW { inner: W }` (nested 1-field scalar struct)
    - `3`: `struct WrapStr { s: str }` (1-field RC string struct)
    - `4`: `struct WrapZSet { z: ZSet }` (1-field RC Z-set struct)
    - `5`: `struct WrapISet { iv: ISet }` (1-field RC interval-set struct)
    - `6`: `struct PairInt { a: int, b: int }` (2-field boxed scalar struct)
    - `7`: `struct DefW { raw: int = 0 }` (1-field struct with default -> boxed)
    - `8`: `struct Empty {}` (0-field empty struct) -/
def sampleEnv : ModEnv where
  structs
    | 0 => some { fields := [{ fieldType := .tInt, hasDefault := false }] }
    | 1 => some { fields := [{ fieldType := .tBool, hasDefault := false }] }
    | 2 => some { fields := [{ fieldType := .tStruct 0, hasDefault := false }] }
    | 3 => some { fields := [{ fieldType := .tStr, hasDefault := false }] }
    | 4 => some { fields := [{ fieldType := .tZSet, hasDefault := false }] }
    | 5 => some { fields := [{ fieldType := .tISet, hasDefault := false }] }
    | 6 => some { fields := [
        { fieldType := .tInt, hasDefault := false },
        { fieldType := .tInt, hasDefault := false }
      ] }
    | 7 => some { fields := [{ fieldType := .tInt, hasDefault := true }] }
    | 8 => some { fields := [] }
    | _ => none

/-- Witness 1 (`rfl`): `struct W { raw: int }` classifies as non-RC (`false`). -/
theorem witness_struct_W_non_rc : isRcWord sampleEnv (.tStruct 0) = false := rfl

/-- Witness 2 (`rfl`): Nested `struct OuterW { inner: W }` recursively classifies as non-RC (`false`). -/
theorem witness_nested_OuterW_non_rc : isRcWord sampleEnv (.tStruct 2) = false := rfl

/-- Witness 3 (`decide`): RC-carrying 1-field structs (`WrapStr`, `WrapZSet`, `WrapISet`),
    2-field `PairInt`, default-bearing `DefW`, `#zset`, and `#iset` all classify as `true`. -/
theorem witness_rc_structs_and_sets_true :
    isRcWord sampleEnv (.tStruct 3) = true ∧
    isRcWord sampleEnv (.tStruct 4) = true ∧
    isRcWord sampleEnv (.tStruct 5) = true ∧
    isRcWord sampleEnv (.tStruct 6) = true ∧
    isRcWord sampleEnv (.tStruct 7) = true ∧
    isRcWord sampleEnv .tZSet = true ∧
    isRcWord sampleEnv .tISet = true := by
  decide

/-- Witness 4 (`rfl`): `Map((W(42), "hello"))` encodes `kvr = 2` (key scalar, val RC)
    and executes the full Perceus lifecycle safely. -/
theorem witness_map_W_str_safe :
    mapKvr isRcWord sampleEnv (.tStruct 0) .tStr = 2 ∧
    evalMapCtorLifecycle isRcWord sampleEnv defaultFuel
      (.tStruct 0) .tStr (.rawInt 42) (.heapPtr 1 false) = .safe := ⟨rfl, rfl⟩

/-- Witness 5 (`rfl`): `Map((W(7), OuterW(9)))` encodes `kvr = 0` and executes safely. -/
theorem witness_map_W_OuterW_safe :
    mapKvr isRcWord sampleEnv (.tStruct 0) (.tStruct 2) = 0 ∧
    evalMapCtorLifecycle isRcWord sampleEnv defaultFuel
      (.tStruct 0) (.tStruct 2) (.rawInt 7) (.rawInt 9) = .safe := ⟨rfl, rfl⟩

/-- Witness 6 (`rfl`): `Map((ZSet, ISet))` encodes `kvr = 3` and executes safely. -/
theorem witness_map_zset_iset_safe :
    mapKvr isRcWord sampleEnv .tZSet .tISet = 3 ∧
    evalMapCtorLifecycle isRcWord sampleEnv defaultFuel
      .tZSet .tISet (.heapPtr 1 false) (.heapPtr 1 false) = .safe := ⟨rfl, rfl⟩

/-- Witness 7 (`rfl`): Multi-entry `Map((W(1), "a"), (W(2), "b"), (W(3), "c"))`
    executes safely end-to-end. -/
theorem witness_map_multi_entry_W_str_safe :
    evalMapMultiCtorLifecycle isRcWord sampleEnv defaultFuel (.tStruct 0) .tStr
      [(.rawInt 1, .heapPtr 1 false),
       (.rawInt 2, .heapPtr 1 false),
       (.rawInt 3, .heapPtr 1 false)] = .safe := rfl

/-! ## 8. Negative-Control Refutations (6 Concrete Buggy Variants) -/

/-- Universal `Map((k, v))` safety specification that any sound RC policy MUST satisfy. -/
def UniversalMapSafety (pol : RcPolicy) (fuel : Nat) : Prop :=
  ∀ (env : ModEnv) (kty vty : S1Type) (kw vw : WordVal),
    FreshWordWellTyped env fuel kw kty →
    FreshWordWellTyped env fuel vw vty →
    evalMapCtorLifecycle pol env fuel kty vty kw vw = .safe

/-- Buggy Policy 1 (Pre-C54 `s1_type_ctor_word_is_rc` without env inspection):
    blindly treats every `#struct(_)` as an RC pointer (`true`). -/
def buggyAllStructsRc (env : ModEnv) : S1Type → Bool
  | .tStruct _ => true
  | ty => isRcWord env ty

/-- Negative Control 1: `buggyAllStructsRc` triggers `.fault .ptrDerefOfRawInt`
    on `Map((W(42), "hello"))`, refuting `UniversalMapSafety`. -/
theorem refute_buggyAllStructsRc :
    evalMapCtorLifecycle buggyAllStructsRc sampleEnv defaultFuel
      (.tStruct 0) .tStr (.rawInt 42) (.heapPtr 1 false) = .fault .ptrDerefOfRawInt ∧
    ¬ UniversalMapSafety buggyAllStructsRc defaultFuel := by
  refine ⟨rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 42) (.tStruct 0) :=
    ⟨42, rfl⟩
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) .tStr := rfl
  have h := hSafe sampleEnv (.tStruct 0) .tStr (.rawInt 42) (.heapPtr 1 false) hk hv
  exact absurd h (by decide)

/-- Buggy Policy 2 (Over-aggressive single-field optimization):
    returns `false` for EVERY 1-field struct without inspecting the field type. -/
def buggyAllSingleFieldNonRc (env : ModEnv) : S1Type → Bool
  | .tStruct sid =>
    match env.structs sid with
    | some sd =>
      match sd.fields with
      | [_] => false
      | _ => isRcWord env (.tStruct sid)
    | none => true
  | ty => isRcWord env ty

/-- Negative Control 2: `buggyAllSingleFieldNonRc` triggers `.fault .useAfterFree`
    on `Map((WrapStr("hi"), 1))`, refuting `UniversalMapSafety`. -/
theorem refute_buggyAllSingleFieldNonRc :
    evalMapCtorLifecycle buggyAllSingleFieldNonRc sampleEnv defaultFuel
      (.tStruct 3) .tInt (.heapPtr 1 false) (.rawInt 1) = .fault .useAfterFree ∧
    ¬ UniversalMapSafety buggyAllSingleFieldNonRc defaultFuel := by
  refine ⟨rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) (.tStruct 3) := rfl
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 1) .tInt := ⟨1, rfl⟩
  have h := hSafe sampleEnv (.tStruct 3) .tInt (.heapPtr 1 false) (.rawInt 1) hk hv
  exact absurd h (by decide)

/-- Buggy Policy 3 (Non-recursive 1-level inspection):
    inspects only 1 level of struct fields and treats any nested `.tStruct _` field
    as RC (`true`) without recursing. -/
def buggyShallowSingleField (env : ModEnv) : S1Type → Bool
  | .tStruct sid =>
    match env.structs sid with
    | none => true
    | some sd =>
      match sd.fields with
      | [] => false
      | [f] =>
        if f.hasDefault then true
        else match f.fieldType with
          | .tStruct _ => true
          | other => isRcWord env other
      | _ :: _ :: _ => true
  | ty => isRcWord env ty

/-- Negative Control 3: `buggyShallowSingleField` triggers `.fault .ptrDerefOfRawInt`
    on nested `struct OuterW { inner: W }` in `Map((OuterW(9), "ok"))`. -/
theorem refute_buggyShallowSingleField :
    evalMapCtorLifecycle buggyShallowSingleField sampleEnv defaultFuel
      (.tStruct 2) .tStr (.rawInt 9) (.heapPtr 1 false) = .fault .ptrDerefOfRawInt ∧
    ¬ UniversalMapSafety buggyShallowSingleField defaultFuel := by
  refine ⟨rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 9) (.tStruct 2) := ⟨9, rfl⟩
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) .tStr := rfl
  have h := hSafe sampleEnv (.tStruct 2) .tStr (.rawInt 9) (.heapPtr 1 false) hk hv
  exact absurd h (by decide)

/-- Buggy Policy 4 (Pre-C54 wildcard drop of `#zset` and `#iset`):
    returns `false` for `.tZSet` and `.tISet`. -/
def buggyOmitZSetISet (env : ModEnv) : S1Type → Bool
  | .tZSet => false
  | .tISet => false
  | ty => isRcWord env ty

/-- Negative Control 4: `buggyOmitZSetISet` triggers `.fault .useAfterFree` on
    both `Map((ZSet, 0))` and `Map((0, ISet))`, refuting `UniversalMapSafety`. -/
theorem refute_buggyOmitZSetISet :
    evalMapCtorLifecycle buggyOmitZSetISet sampleEnv defaultFuel
      .tZSet .tInt (.heapPtr 1 false) (.rawInt 0) = .fault .useAfterFree ∧
    evalMapCtorLifecycle buggyOmitZSetISet sampleEnv defaultFuel
      .tInt .tISet (.rawInt 0) (.heapPtr 1 false) = .fault .useAfterFree ∧
    ¬ UniversalMapSafety buggyOmitZSetISet defaultFuel := by
  refine ⟨rfl, rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) .tZSet := rfl
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 0) .tInt := ⟨0, rfl⟩
  have h := hSafe sampleEnv .tZSet .tInt (.heapPtr 1 false) (.rawInt 0) hk hv
  exact absurd h (by decide)

/-- Buggy Policy 5 (Misclassifies 2-field scalar structs as non-RC):
    confuses 2-word SSA scalarization with 1-word boxed storage (`PairInt` is
    boxed into `S1_KIND_PAIR` when stored as a single 64-bit map word). -/
def buggyTwoFieldScalarAsNonRc (env : ModEnv) : S1Type → Bool
  | .tStruct sid =>
    match env.structs sid with
    | some sd =>
      match sd.fields with
      | [_, _] => false
      | _ => isRcWord env (.tStruct sid)
    | none => true
  | ty => isRcWord env ty

/-- Negative Control 5: `buggyTwoFieldScalarAsNonRc` triggers `.fault .useAfterFree`
    on `Map((PairInt(1, 2), 0))`, refuting `UniversalMapSafety`. -/
theorem refute_buggyTwoFieldScalarAsNonRc :
    evalMapCtorLifecycle buggyTwoFieldScalarAsNonRc sampleEnv defaultFuel
      (.tStruct 6) .tInt (.heapPtr 1 false) (.rawInt 0) = .fault .useAfterFree ∧
    ¬ UniversalMapSafety buggyTwoFieldScalarAsNonRc defaultFuel := by
  refine ⟨rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) (.tStruct 6) := rfl
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 0) .tInt := ⟨0, rfl⟩
  have h := hSafe sampleEnv (.tStruct 6) .tInt (.heapPtr 1 false) (.rawInt 0) hk hv
  exact absurd h (by decide)

/-- Buggy Policy 6 (Ignores `hasDefault = true` on 1-field scalar structs):
    forgets that a default initializer disables scalarization and boxes the struct. -/
def buggyIgnoreHasDefault (env : ModEnv) : S1Type → Bool
  | .tStruct sid =>
    match env.structs sid with
    | some sd =>
      match sd.fields with
      | [f] => isRcWord env f.fieldType
      | _ => isRcWord env (.tStruct sid)
    | none => true
  | ty => isRcWord env ty

/-- Negative Control 6: `buggyIgnoreHasDefault` triggers `.fault .useAfterFree`
    on `Map((DefW(0), 1))`, refuting `UniversalMapSafety`. -/
theorem refute_buggyIgnoreHasDefault :
    evalMapCtorLifecycle buggyIgnoreHasDefault sampleEnv defaultFuel
      (.tStruct 7) .tInt (.heapPtr 1 false) (.rawInt 1) = .fault .useAfterFree ∧
    ¬ UniversalMapSafety buggyIgnoreHasDefault defaultFuel := by
  refine ⟨rfl, ?_⟩
  intro hSafe
  have hk : FreshWordWellTyped sampleEnv defaultFuel (.heapPtr 1 false) (.tStruct 7) := rfl
  have hv : FreshWordWellTyped sampleEnv defaultFuel (.rawInt 1) .tInt := ⟨1, rfl⟩
  have h := hSafe sampleEnv (.tStruct 7) .tInt (.heapPtr 1 false) (.rawInt 1) hk hv
  exact absurd h (by decide)

/-! ## 9. Master C54 Soundness Theorem -/

/-- Master Theorem: Unites recursive field-inspecting `isRcWord` exactness,
    1-field scalar struct unboxed non-RC classification, RC-carrying struct /
    Z-set / interval-set coverage, universal single- and multi-entry `Map((k, v))`
    constructor Perceus safety, and all 6 negative-control refutations. -/
theorem c54_single_field_struct_unboxed_rc_master_soundness :
    (∀ env fuel ty, isRcWordFuel env fuel ty = true ↔ groundWordRepFuel env fuel ty = .rcHeapPtr) ∧
    (∀ env fuel sid,
      env.structs sid = some { fields := [{ fieldType := .tInt, hasDefault := false }] } →
      isRcWordFuel env (fuel + 1) (.tStruct sid) = false) ∧
    (∀ env fuel, isRcWordFuel env fuel .tZSet = true ∧ isRcWordFuel env fuel .tISet = true) ∧
    UniversalMapSafety isRcWord defaultFuel ∧
    (∀ env fuel kty vty entries,
      (∀ p ∈ entries, FreshWordWellTyped env fuel p.1 kty ∧ FreshWordWellTyped env fuel p.2 vty) →
      evalMapMultiCtorLifecycle (fun e t => isRcWordFuel e fuel t) env fuel kty vty entries = .safe) ∧
    ¬ UniversalMapSafety buggyAllStructsRc defaultFuel ∧
    ¬ UniversalMapSafety buggyAllSingleFieldNonRc defaultFuel ∧
    ¬ UniversalMapSafety buggyShallowSingleField defaultFuel ∧
    ¬ UniversalMapSafety buggyOmitZSetISet defaultFuel ∧
    ¬ UniversalMapSafety buggyTwoFieldScalarAsNonRc defaultFuel ∧
    ¬ UniversalMapSafety buggyIgnoreHasDefault defaultFuel :=
  ⟨fun env fuel ty => isRcWordFuel_iff_groundHeapPtr env fuel ty,
   fun env fuel sid h => isRcWordFuel_single_field_int env fuel sid h,
   fun env fuel => isRcWordFuel_zset_and_iset env fuel,
   fun env kty vty kw vw hk hv => mapCtorLifecycle_sound env defaultFuel kty vty kw vw hk hv,
   fun env fuel kty vty entries hall => mapMultiCtorLifecycle_sound env fuel kty vty entries hall,
   refute_buggyAllStructsRc.2,
   refute_buggyAllSingleFieldNonRc.2,
   refute_buggyShallowSingleField.2,
   refute_buggyOmitZSetISet.2.2,
   refute_buggyTwoFieldScalarAsNonRc.2,
   refute_buggyIgnoreHasDefault.2⟩

end ZedVerify.SingleFieldStructUnboxedRcSound
