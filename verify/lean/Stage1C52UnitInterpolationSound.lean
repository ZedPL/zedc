/-!
# C52 Typed String Interpolation with Quantity Unit Suffixes & Plain Scalar Preservation

Formalizes Stage 1 typed string interpolation (`"${..}"`, language spec §4.13,
SI Brochure §5.4.3, `CLAUDE_AUDIT` C52 & C50) in `zed/selfhost/stage1_driver/lower_interp.zed`,
`rc_lower.zed`, and `domains/units_affine/print_core.zed`.

Models:
1. Pure constructive UTF-8/Unicode character sequences (`abbrev Text := List Char`) with
   purely constructive kernel proofs.
2. Canonical physical `UnitSpec` annotations (`dimensionless`, tight angular units
   `°`, `′`, `″`, and space-separated SI/derived unit symbols such as `m`, `m/s`, `kg`, `%`, `B`).
3. Static Stage 1 types `S1Type` distinguishing plain scalars (`tScalar`), dimensioned
   quantities (`tQuantity`), tagged unions (`tTagged`), and non-printable aggregates
   (`tArr`, `tStruct`, `tVoid`).
4. Concrete inductive AST (`Expr`, `InterpPart`), static type inference (`inferType`),
   compile-time hole planning (`planHoleFormat`), and Stage 1 Low-ZIR lowering
   (`lowerInterpParts` emitting `IrInstr` sequences).
5. Big-step reference operational semantics (`evalExpr`, `evalInterpParts`) and
   Low-ZIR execution semantics (`execIr`).

Proves:
- Exact preservation of plain scalars and dimensionless quantities (zero spurious suffix).
- Exact unit-suffix formatting for SI and tight angular quantities (suffix never dropped).
- Compile-time rejection (`E_TYPE_MISMATCH`) of non-scalar/aggregate interpolation holes.
- Type preservation & totality of `evalExpr` on well-typed expressions.
- Lowering totality, output-type soundness (`#str` or `#str | <atoms>`), and
  end-to-end semantic equivalence `execIr venv prog = evalInterpParts venv parts`.
- Failure-atom short-circuit propagation on tagged quantity holes without emitting
  stale payload text or dangling unit suffixes.
- Executable `decide` refutations of both the legacy unit-erasing lowering bug and
  a naive always-spaced angular-unit bug, plus positive end-to-end witnesses.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1C52UnitInterpolationSound

-- ============================================================================
-- Section 1: Pure Constructive Text Representation & Physical Unit Specs
-- ============================================================================

/-- Pure constructive Unicode character sequence (models `Utf8String` constructively). -/
abbrev Text := List Char

/-- Pure constructive decimal digit character for `0..9`. -/
def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- Fuel-bounded structural base-10 formatter for `Nat` (terminates structurally). -/
def natToTextAux : Nat → Nat → Text → Text
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let acc' := digitChar (n % 10) :: acc
    if n < 10 then acc' else natToTextAux fuel (n / 10) acc'

/-- Formats a `Nat` in base 10 into `Text`. -/
def formatNat (n : Nat) : Text :=
  natToTextAux (n + 1) n []

/-- Formats a signed `Int` in base 10 into `Text` (models `s1_int_to_dec`). -/
def formatInt : Int → Text
  | .ofNat n => formatNat n
  | .negSucc n => '-' :: formatNat (n + 1)

/-- Formats a `Bool` into `Text` (`"true"` / `"false"`). -/
def formatBool : Bool → Text
  | true => ['t', 'r', 'u', 'e']
  | false => ['f', 'a', 'l', 's', 'e']

/-- Formats a rational `num/den` into `Text` (models `s1_rat_to_str`). -/
def formatRat (num : Int) (den : Nat) : Text :=
  formatInt num ++ ['/'] ++ formatNat den

/-- Canonical physical unit specification attached to a numeric quantity. -/
inductive UnitSpec where
  | dimensionless
  | degree
  | arcmin
  | arcsec
  | siUnit (sym : Text)
  deriving Repr, DecidableEq

/-- Returns `true` iff `u` denotes a dimensionless unkinded scalar (`1`). -/
def UnitSpec.isDimensionless : UnitSpec → Bool
  | .dimensionless => true
  | .siUnit [] => true
  | _ => false

/-- Returns `true` iff `u` is a tight angular unit (`°`, `′`, `″`) attached without a space. -/
def UnitSpec.isTightAngular : UnitSpec → Bool
  | .degree | .arcmin | .arcsec => true
  | _ => false

/-- Canonical unit well-formedness: `.siUnit s` carries a non-empty symbol. -/
def UnitSpec.WellFormed : UnitSpec → Prop
  | .siUnit s => s ≠ []
  | _ => True

/-- Formats the suffix appended after a numeric string for unit `u`.
    Dimensionless quantities emit `[]`, angular units emit `['°']` / `['′']` / `['″']`
    directly without a space (SI Brochure §5.4.3), and non-empty SI/derived units emit
    `' ' :: sym` (spec §4.13). -/
def formatUnitSuffix : UnitSpec → Text
  | .dimensionless => []
  | .degree => ['°']
  | .arcmin => ['′']
  | .arcsec => ['″']
  | .siUnit [] => []
  | .siUnit (c :: cs) => ' ' :: c :: cs

/-- Formats a quantity whose scalar text is `numText` and unit is `u`. -/
def formatQuantityText (numText : Text) (u : UnitSpec) : Text :=
  numText ++ formatUnitSuffix u

/-- Theorem 1: Dimensionless unit produces an empty suffix. -/
theorem formatUnitSuffix_dimensionless :
    formatUnitSuffix .dimensionless = [] := rfl

/-- Theorem 2: Formatting a dimensionless quantity preserves the scalar text verbatim. -/
theorem formatQuantityText_dimensionless (numText : Text) :
    formatQuantityText numText .dimensionless = numText :=
  List.append_nil numText

/-- Theorem 3: Angular units attach tightly without an intervening space (SI Brochure §5.4.3). -/
theorem formatQuantityText_angular (numText : Text) :
    formatQuantityText numText .degree = numText ++ ['°'] ∧
    formatQuantityText numText .arcmin = numText ++ ['′'] ∧
    formatQuantityText numText .arcsec = numText ++ ['″'] :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 4: Well-formed SI/derived units attach with exactly one separating space. -/
theorem formatQuantityText_siUnit (numText sym : Text) (hne : sym ≠ []) :
    formatQuantityText numText (.siUnit sym) = numText ++ (' ' :: sym) := by
  cases sym with
  | nil => exact absurd rfl hne
  | cons c cs => rfl

/-- Helper: appending a non-empty list strictly changes the list. -/
private theorem list_append_ne_self_of_ne_nil {α : Type} (a b : List α) (hb : b ≠ []) :
    a ++ b ≠ a := by
  intro heq
  have h1 : a ++ b = a ++ [] := heq.trans (List.append_nil a).symm
  exact hb (List.append_cancel_left h1)

/-- Theorem 5: Every non-dimensionless well-formed unit yields a non-empty suffix. -/
theorem formatUnitSuffix_ne_empty_of_not_dim (u : UnitSpec)
    (hwf : u.WellFormed) (hnd : u.isDimensionless = false) :
    formatUnitSuffix u ≠ [] := by
  cases u with
  | dimensionless => cases hnd
  | degree => intro h; cases h
  | arcmin => intro h; cases h
  | arcsec => intro h; cases h
  | siUnit s =>
    cases s with
    | nil => exact absurd rfl hwf
    | cons c cs => intro h; cases h

/-- Theorem 6: A non-dimensionless quantity never collapses to bare scalar text. -/
theorem formatQuantityText_ne_plain (numText : Text) (u : UnitSpec)
    (hwf : u.WellFormed) (hnd : u.isDimensionless = false) :
    formatQuantityText numText u ≠ numText :=
  list_append_ne_self_of_ne_nil numText (formatUnitSuffix u)
    (formatUnitSuffix_ne_empty_of_not_dim u hwf hnd)

/-- Theorem 7: `formatQuantityText` is injective in the numeric text for any fixed unit. -/
theorem formatQuantityText_injective_num (t1 t2 : Text) (u : UnitSpec)
    (h : formatQuantityText t1 u = formatQuantityText t2 u) : t1 = t2 :=
  List.append_cancel_right h

-- ============================================================================
-- Section 2: Stage 1 Static Types (`S1Type`) & Hole Formatting Planner
-- ============================================================================

/-- Plain scalar kinds permitted directly inside `${..}` without `.serializeText`. -/
inductive ScalarKind where
  | kInt
  | kF64
  | kBool
  | kStr
  | kRat
  deriving Repr, DecidableEq

/-- Numeric scalar bases that may carry a physical `UnitSpec`. -/
inductive QuantityBase where
  | qInt
  | qF64
  | qRat
  deriving Repr, DecidableEq

/-- Embeds a `QuantityBase` into its underlying `ScalarKind`. -/
def QuantityBase.toScalarKind : QuantityBase → ScalarKind
  | .qInt => .kInt
  | .qF64 => .kF64
  | .qRat => .kRat

/-- Stage 1 static type system covering plain scalars, dimensioned quantities,
    tagged failure-atom unions (`T | #atom...`), and non-printable aggregates. -/
inductive S1Type where
  | tScalar (k : ScalarKind)
  | tQuantity (q : QuantityBase) (u : UnitSpec)
  | tAtom (name : Text)
  | tTagged (payload : S1Type) (atoms : List Text)
  | tArr (elem : S1Type)
  | tStruct (name : Text)
  | tVoid
  deriving Repr, DecidableEq

/-- Compile-time lowering plan for a single `${expr}` interpolation hole. -/
inductive HoleFormatPlan where
  | fmtPlainScalar (k : ScalarKind)
  | fmtQuantity (q : QuantityBase) (u : UnitSpec)
  | fmtTaggedPlain (k : ScalarKind) (atoms : List Text)
  | fmtTaggedQuantity (q : QuantityBase) (u : UnitSpec) (atoms : List Text)
  deriving Repr, DecidableEq

/-- Static C50/C52 interpolation hole validator and formatting planner.
    Returns `none` (`E_TYPE_MISMATCH`) for arrays, structs, void, bare atoms,
    and nested tagged unions. -/
def planHoleFormat : S1Type → Option HoleFormatPlan
  | .tScalar k => some (.fmtPlainScalar k)
  | .tQuantity q u => some (.fmtQuantity q u)
  | .tTagged (.tScalar k) atoms => some (.fmtTaggedPlain k atoms)
  | .tTagged (.tQuantity q u) atoms => some (.fmtTaggedQuantity q u atoms)
  | _ => none

/-- Theorem 8: Every plain scalar type is accepted and planned without a unit suffix. -/
theorem planHoleFormat_plain_scalar (k : ScalarKind) :
    planHoleFormat (.tScalar k) = some (.fmtPlainScalar k) := rfl

/-- Theorem 9: Every quantity type is accepted and preserves its exact `(q, u)` unit metadata. -/
theorem planHoleFormat_quantity (q : QuantityBase) (u : UnitSpec) :
    planHoleFormat (.tQuantity q u) = some (.fmtQuantity q u) := rfl

/-- Theorem 10: Non-scalar aggregates, void, and bare atoms are rejected at compile time (C50). -/
theorem planHoleFormat_rejects_non_scalars (e : S1Type) (sn an : Text) :
    planHoleFormat (.tArr e) = none ∧
    planHoleFormat (.tStruct sn) = none ∧
    planHoleFormat .tVoid = none ∧
    planHoleFormat (.tAtom an) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 11: Tagged unions over non-scalar payloads are rejected at compile time. -/
theorem planHoleFormat_rejects_tagged_non_scalar (e : S1Type) (sn : Text) (atoms : List Text) :
    planHoleFormat (.tTagged (.tArr e) atoms) = none ∧
    planHoleFormat (.tTagged (.tStruct sn) atoms) = none ∧
    planHoleFormat (.tTagged .tVoid atoms) = none :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 12: Exact inversion principle for `planHoleFormat`. -/
theorem planHoleFormat_inversion {ty : S1Type} {plan : HoleFormatPlan}
    (h : planHoleFormat ty = some plan) :
    (∃ k, ty = .tScalar k ∧ plan = .fmtPlainScalar k) ∨
    (∃ q u, ty = .tQuantity q u ∧ plan = .fmtQuantity q u) ∨
    (∃ k atoms, ty = .tTagged (.tScalar k) atoms ∧ plan = .fmtTaggedPlain k atoms) ∨
    (∃ q u atoms, ty = .tTagged (.tQuantity q u) atoms ∧ plan = .fmtTaggedQuantity q u atoms) := by
  cases ty with
  | tScalar k =>
    cases h; exact Or.inl ⟨k, rfl, rfl⟩
  | tQuantity q u =>
    cases h; exact Or.inr (Or.inl ⟨q, u, rfl, rfl⟩)
  | tTagged inner atoms =>
    cases inner with
    | tScalar k => cases h; exact Or.inr (Or.inr (Or.inl ⟨k, atoms, rfl, rfl⟩))
    | tQuantity q u => cases h; exact Or.inr (Or.inr (Or.inr ⟨q, u, atoms, rfl, rfl⟩))
    | tAtom _ | tTagged _ _ | tArr _ | tStruct _ | tVoid => cases h
  | tAtom _ | tArr _ | tStruct _ | tVoid => cases h

-- ============================================================================
-- Section 3: Concrete AST, Runtime Values & Big-Step Reference Semantics
-- ============================================================================

/-- Numeric payload carried by a runtime quantity value. -/
inductive QuantityVal where
  | qvInt (n : Int)
  | qvF64 (repr : Text)
  | qvRat (num : Int) (den : Nat)
  deriving Repr, DecidableEq

/-- Runtime values in the Stage 1 interpolation model. -/
inductive Val where
  | vInt (n : Int)
  | vF64 (repr : Text)
  | vBool (b : Bool)
  | vStr (s : Text)
  | vRat (num : Int) (den : Nat)
  | vQuantity (qv : QuantityVal) (u : UnitSpec)
  | vTaggedOk (payload : Val)
  | vTaggedFail (atom : Text)
  | vArr (elems : List Val)
  | vStruct (name : Text)
  | vVoid
  deriving Repr

/-- Concrete expressions usable inside string interpolation holes. -/
inductive Expr where
  | eInt (n : Int)
  | eF64 (repr : Text)
  | eBool (b : Bool)
  | eStr (s : Text)
  | eRat (num : Int) (den : Nat)
  | eQtyInt (n : Int) (u : UnitSpec)
  | eQtyF64 (repr : Text) (u : UnitSpec)
  | eQtyRat (num : Int) (den : Nat) (u : UnitSpec)
  | eVar (name : Text)
  | eTaggedOk (inner : Expr) (atoms : List Text)
  | eTaggedFail (atom : Text) (payloadTy : S1Type) (atoms : List Text)
  | eArr (elemTy : S1Type)
  | eStruct (name : Text)
  | eVoid
  deriving Repr, DecidableEq

/-- Parts of a `#stringInterp` AST node: literal text or interpolated `${expr}` hole. -/
inductive InterpPart where
  | lit (s : Text)
  | hole (e : Expr)
  deriving Repr, DecidableEq

/-- Static typing environment mapping variable names to `S1Type`. -/
abbrev TyEnv := List (Text × S1Type)

/-- Runtime value environment mapping variable names to `Val`. -/
abbrev ValEnv := List (Text × Val)

/-- Lookup in an association list by `Text` key. -/
def envLookup {α : Type} : List (Text × α) → Text → Option α
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else envLookup rest name

/-- Well-typedness relation for `QuantityVal` against `QuantityBase`. -/
def HasTypeQty : QuantityVal → QuantityBase → Prop
  | .qvInt _, .qInt => True
  | .qvF64 _, .qF64 => True
  | .qvRat _ _, .qRat => True
  | _, _ => False

/-- Well-typedness relation for runtime `Val` against static `S1Type`. -/
def HasTypeVal : Val → S1Type → Prop
  | .vInt _, .tScalar .kInt => True
  | .vF64 _, .tScalar .kF64 => True
  | .vBool _, .tScalar .kBool => True
  | .vStr _, .tScalar .kStr => True
  | .vRat _ _, .tScalar .kRat => True
  | .vQuantity qv u, .tQuantity qb u' => HasTypeQty qv qb ∧ u = u'
  | .vTaggedOk pv, .tTagged pty _ => HasTypeVal pv pty
  | .vTaggedFail a, .tTagged _ atoms => a ∈ atoms
  | .vArr _, .tArr _ => True
  | .vStruct n, .tStruct n' => n = n'
  | .vVoid, .tVoid => True
  | _, _ => False

/-- Environment consistency: every variable typed in `tenv` evaluates in `venv` to a value
    of that exact type. -/
def EnvWellTyped (tenv : TyEnv) (venv : ValEnv) : Prop :=
  ∀ x ty, envLookup tenv x = some ty → ∃ v, envLookup venv x = some v ∧ HasTypeVal v ty

/-- Static type inference for hole expressions. -/
def inferType (tenv : TyEnv) : Expr → Option S1Type
  | .eInt _ => some (.tScalar .kInt)
  | .eF64 _ => some (.tScalar .kF64)
  | .eBool _ => some (.tScalar .kBool)
  | .eStr _ => some (.tScalar .kStr)
  | .eRat _ _ => some (.tScalar .kRat)
  | .eQtyInt _ u => some (.tQuantity .qInt u)
  | .eQtyF64 _ u => some (.tQuantity .qF64 u)
  | .eQtyRat _ _ u => some (.tQuantity .qRat u)
  | .eVar x => envLookup tenv x
  | .eTaggedOk inner atoms =>
    match inferType tenv inner with
    | some pty => some (.tTagged pty atoms)
    | none => none
  | .eTaggedFail a pty atoms =>
    if a ∈ atoms then some (.tTagged pty atoms) else none
  | .eArr elemTy => some (.tArr elemTy)
  | .eStruct name => some (.tStruct name)
  | .eVoid => some .tVoid

/-- Big-step evaluation of hole expressions. -/
def evalExpr (venv : ValEnv) : Expr → Option Val
  | .eInt n => some (.vInt n)
  | .eF64 r => some (.vF64 r)
  | .eBool b => some (.vBool b)
  | .eStr s => some (.vStr s)
  | .eRat n d => some (.vRat n d)
  | .eQtyInt n u => some (.vQuantity (.qvInt n) u)
  | .eQtyF64 r u => some (.vQuantity (.qvF64 r) u)
  | .eQtyRat n d u => some (.vQuantity (.qvRat n d) u)
  | .eVar x => envLookup venv x
  | .eTaggedOk inner _ =>
    match evalExpr venv inner with
    | some pv => some (.vTaggedOk pv)
    | none => none
  | .eTaggedFail a _ _ => some (.vTaggedFail a)
  | .eArr _ => some (.vArr [])
  | .eStruct name => some (.vStruct name)
  | .eVoid => some .vVoid

/-- Theorem 13 (Expression Evaluation Totality & Type Preservation):
    Every well-typed expression in a consistent environment evaluates to a value of its type. -/
theorem evalExpr_preserves_type {tenv : TyEnv} {venv : ValEnv} {e : Expr} {ty : S1Type}
    (henv : EnvWellTyped tenv venv) (ht : inferType tenv e = some ty) :
    ∃ v, evalExpr venv e = some v ∧ HasTypeVal v ty := by
  induction e generalizing ty with
  | eInt n => cases ht; exact ⟨.vInt n, rfl, trivial⟩
  | eF64 r => cases ht; exact ⟨.vF64 r, rfl, trivial⟩
  | eBool b => cases ht; exact ⟨.vBool b, rfl, trivial⟩
  | eStr s => cases ht; exact ⟨.vStr s, rfl, trivial⟩
  | eRat n d => cases ht; exact ⟨.vRat n d, rfl, trivial⟩
  | eQtyInt n u => cases ht; exact ⟨.vQuantity (.qvInt n) u, rfl, ⟨trivial, rfl⟩⟩
  | eQtyF64 r u => cases ht; exact ⟨.vQuantity (.qvF64 r) u, rfl, ⟨trivial, rfl⟩⟩
  | eQtyRat n d u => cases ht; exact ⟨.vQuantity (.qvRat n d) u, rfl, ⟨trivial, rfl⟩⟩
  | eVar x =>
    simp only [inferType] at ht
    exact henv x ty ht
  | eTaggedOk inner atoms ih =>
    simp only [inferType] at ht
    cases hi : inferType tenv inner with
    | none => simp [hi] at ht
    | some pty =>
      simp [hi] at ht
      subst ht
      obtain ⟨pv, hpv, htpv⟩ := ih hi
      exact ⟨.vTaggedOk pv, by simp [evalExpr, hpv], htpv⟩
  | eTaggedFail a pty atoms =>
    simp only [inferType] at ht
    split at ht
    · rename_i hmem
      cases ht
      exact ⟨.vTaggedFail a, rfl, hmem⟩
    · cases ht
  | eArr elemTy => cases ht; exact ⟨.vArr [], rfl, trivial⟩
  | eStruct name => cases ht; exact ⟨.vStruct name, rfl, rfl⟩
  | eVoid => cases ht; exact ⟨.vVoid, rfl, trivial⟩

/-- Formats a runtime quantity payload without its unit suffix. -/
def formatQuantityVal : QuantityVal → Text
  | .qvInt n => formatInt n
  | .qvF64 r => r
  | .qvRat n d => formatRat n d

/-- Formats a plain scalar runtime value (returns `none` on non-scalars). -/
def formatPlainScalarVal : Val → Option Text
  | .vInt n => some (formatInt n)
  | .vF64 r => some r
  | .vBool b => some (formatBool b)
  | .vStr s => some s
  | .vRat n d => some (formatRat n d)
  | _ => none

/-- Result of formatting a single evaluated hole in the reference semantics. -/
inductive HoleEvalRes where
  | ok (text : Text)
  | fail (atom : Text)
  deriving Repr, DecidableEq

/-- Reference formatting semantics for a runtime value inside `${..}`:
    - Plain scalars format bare (no unit suffix).
    - Quantities format `numText ++ formatUnitSuffix u`.
    - Tagged `vTaggedOk pv` formats `pv` recursively.
    - Tagged `vTaggedFail a` short-circuits with `.fail a`. -/
def formatValRef : Val → Option HoleEvalRes
  | .vInt n => some (.ok (formatInt n))
  | .vF64 r => some (.ok r)
  | .vBool b => some (.ok (formatBool b))
  | .vStr s => some (.ok s)
  | .vRat n d => some (.ok (formatRat n d))
  | .vQuantity qv u => some (.ok (formatQuantityText (formatQuantityVal qv) u))
  | .vTaggedOk (.vInt n) => some (.ok (formatInt n))
  | .vTaggedOk (.vF64 r) => some (.ok r)
  | .vTaggedOk (.vBool b) => some (.ok (formatBool b))
  | .vTaggedOk (.vStr s) => some (.ok s)
  | .vTaggedOk (.vRat n d) => some (.ok (formatRat n d))
  | .vTaggedOk (.vQuantity qv u) => some (.ok (formatQuantityText (formatQuantityVal qv) u))
  | .vTaggedFail a => some (.fail a)
  | _ => none

/-- Reference big-step evaluation of an interpolated string part list, accumulating into `acc`. -/
def evalInterpPartsAcc (venv : ValEnv) (acc : Text) : List InterpPart → Option HoleEvalRes
  | [] => some (.ok acc)
  | .lit s :: rest => evalInterpPartsAcc venv (acc ++ s) rest
  | .hole e :: rest =>
    match evalExpr venv e with
    | none => none
    | some v =>
      match formatValRef v with
      | none => none
      | some (.fail a) => some (.fail a)
      | some (.ok txt) => evalInterpPartsAcc venv (acc ++ txt) rest

/-- Reference big-step evaluation of `#stringInterp(parts)` starting from `[]`. -/
def evalInterpParts (venv : ValEnv) (parts : List InterpPart) : Option HoleEvalRes :=
  evalInterpPartsAcc venv [] parts

-- ============================================================================
-- Section 4: Stage 1 Low-ZIR Lowering & Target Execution Semantics
-- ============================================================================

/-- Stage 1 Low-ZIR instructions emitted by `lower_interp.zed` & `rc_lower.zed`. -/
inductive IrInstr where
  | irAppendLit (s : Text)
  | irAppendPlainScalar (e : Expr) (k : ScalarKind)
  | irAppendQuantity (e : Expr) (q : QuantityBase) (u : UnitSpec)
  | irAppendTaggedPlain (e : Expr) (k : ScalarKind)
  | irAppendTaggedQuantity (e : Expr) (q : QuantityBase) (u : UnitSpec)
  deriving Repr, DecidableEq

/-- Merges failure atom lists into the interpolation result type, matching `merge_only_atoms`
    in `zed/selfhost/stage1_driver/lower_interp.zed`. -/
def mergeInterpOutTy (cur : S1Type) (newAtoms : List Text) : S1Type :=
  match cur with
  | .tTagged (.tScalar .kStr) existing => .tTagged (.tScalar .kStr) (existing ++ newAtoms)
  | _ => .tTagged (.tScalar .kStr) newAtoms

/-- Lowers a single `InterpPart` into one `IrInstr` and updates the output type. -/
def lowerInterpPart (tenv : TyEnv) (curOutTy : S1Type) : InterpPart → Option (IrInstr × S1Type)
  | .lit s => some (.irAppendLit s, curOutTy)
  | .hole e =>
    match inferType tenv e with
    | none => none
    | some ty =>
      match planHoleFormat ty with
      | none => none
      | some (.fmtPlainScalar k) => some (.irAppendPlainScalar e k, curOutTy)
      | some (.fmtQuantity q u) => some (.irAppendQuantity e q u, curOutTy)
      | some (.fmtTaggedPlain k atoms) =>
        some (.irAppendTaggedPlain e k, mergeInterpOutTy curOutTy atoms)
      | some (.fmtTaggedQuantity q u atoms) =>
        some (.irAppendTaggedQuantity e q u, mergeInterpOutTy curOutTy atoms)

/-- Lowers a complete `#stringInterp(parts)` list into an `IrInstr` program and result `S1Type`. -/
def lowerInterpPartsAcc (tenv : TyEnv) (curOutTy : S1Type) :
    List InterpPart → Option (List IrInstr × S1Type)
  | [] => some ([], curOutTy)
  | p :: rest =>
    match lowerInterpPart tenv curOutTy p with
    | none => none
    | some (ins, out1) =>
      match lowerInterpPartsAcc tenv out1 rest with
      | none => none
      | some (inss, outFinal) => some (ins :: inss, outFinal)

/-- Entry point for C52 Stage 1 interpolation lowering (seeded with `#str` accumulator). -/
def lowerInterpParts (tenv : TyEnv) (parts : List InterpPart) : Option (List IrInstr × S1Type) :=
  lowerInterpPartsAcc tenv (.tScalar .kStr) parts

/-- Typed scalar formatting dispatched by static `ScalarKind` (models `emit_format_interp_word`). -/
def execFormatScalar (v : Val) (k : ScalarKind) : Option Text :=
  match k, v with
  | .kInt, .vInt n => some (formatInt n)
  | .kF64, .vF64 r => some r
  | .kBool, .vBool b => some (formatBool b)
  | .kStr, .vStr s => some s
  | .kRat, .vRat n d => some (formatRat n d)
  | _, _ => none

/-- Typed quantity formatting dispatched by static `(QuantityBase, UnitSpec)` (C52 fix):
    formats the scalar payload and appends `formatUnitSuffix u` via `.rodata` + `s1_str_concat`. -/
def execFormatQuantity (v : Val) (q : QuantityBase) (u : UnitSpec) : Option Text :=
  match q, v with
  | .qInt, .vQuantity (.qvInt n) _ => some (formatQuantityText (formatInt n) u)
  | .qF64, .vQuantity (.qvF64 r) _ => some (formatQuantityText r u)
  | .qRat, .vQuantity (.qvRat n d) _ => some (formatQuantityText (formatRat n d) u)
  | _, _ => none

/-- Executes a single lowered `IrInstr` against the current string accumulator `acc`. -/
def execIrStep (venv : ValEnv) (acc : Text) : IrInstr → Option HoleEvalRes
  | .irAppendLit s => some (.ok (acc ++ s))
  | .irAppendPlainScalar e k =>
    match evalExpr venv e with
    | none => none
    | some v =>
      match execFormatScalar v k with
      | none => none
      | some txt => some (.ok (acc ++ txt))
  | .irAppendQuantity e q u =>
    match evalExpr venv e with
    | none => none
    | some v =>
      match execFormatQuantity v q u with
      | none => none
      | some txt => some (.ok (acc ++ txt))
  | .irAppendTaggedPlain e k =>
    match evalExpr venv e with
    | none => none
    | some (.vTaggedFail a) => some (.fail a)
    | some (.vTaggedOk pv) =>
      match execFormatScalar pv k with
      | none => none
      | some txt => some (.ok (acc ++ txt))
    | some _ => none
  | .irAppendTaggedQuantity e q u =>
    match evalExpr venv e with
    | none => none
    | some (.vTaggedFail a) => some (.fail a)
    | some (.vTaggedOk pv) =>
      match execFormatQuantity pv q u with
      | none => none
      | some txt => some (.ok (acc ++ txt))
    | some _ => none

/-- Executes a lowered `List IrInstr` program with short-circuit failure propagation. -/
def execIrAcc (venv : ValEnv) (acc : Text) : List IrInstr → Option HoleEvalRes
  | [] => some (.ok acc)
  | ins :: rest =>
    match execIrStep venv acc ins with
    | none => none
    | some (.fail a) => some (.fail a)
    | some (.ok acc') => execIrAcc venv acc' rest

/-- Entry point for executing lowered interpolation IR starting from `[]`. -/
def execIr (venv : ValEnv) (prog : List IrInstr) : Option HoleEvalRes :=
  execIrAcc venv [] prog

-- ============================================================================
-- Section 5: Soundness, Output-Type Invariant, Totality & Equivalence Proofs
-- ============================================================================

/-- Predicate characterizing valid Stage 1 interpolation accumulator output types:
    either plain `#str` or single-non-atom `#str | <atoms>`. -/
def IsInterpOutTy : S1Type → Prop
  | .tScalar .kStr => True
  | .tTagged (.tScalar .kStr) _ => True
  | _ => False

/-- Theorem 14: `mergeInterpOutTy` always produces a valid `#str | <atoms>` output type. -/
theorem mergeInterpOutTy_valid (cur : S1Type) (atoms : List Text) :
    IsInterpOutTy (mergeInterpOutTy cur atoms) := by
  cases cur with
  | tTagged inner _ =>
    cases inner with
    | tScalar k =>
      cases k <;> simp [mergeInterpOutTy, IsInterpOutTy]
    | _ => simp [mergeInterpOutTy, IsInterpOutTy]
  | _ => simp [mergeInterpOutTy, IsInterpOutTy]

/-- Theorem 15: Lowering preserves the `#str` / `#str | <atoms>` output-type invariant. -/
theorem lowerInterpPartsAcc_outTy_valid {tenv : TyEnv} {cur outTy : S1Type}
    {parts : List InterpPart} {prog : List IrInstr}
    (hcur : IsInterpOutTy cur) (hl : lowerInterpPartsAcc tenv cur parts = some (prog, outTy)) :
    IsInterpOutTy outTy := by
  induction parts generalizing cur prog outTy with
  | nil =>
    cases hl
    exact hcur
  | cons p rest ih =>
    simp only [lowerInterpPartsAcc] at hl
    cases hp : lowerInterpPart tenv cur p with
    | none => simp [hp] at hl
    | some pair =>
      rcases pair with ⟨ins, out1⟩
      simp only [hp] at hl
      cases hr : lowerInterpPartsAcc tenv out1 rest with
      | none => simp [hr] at hl
      | some pair2 =>
        rcases pair2 with ⟨inss, outF⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hl
        rcases hl with ⟨_, rfl⟩
        have hout1 : IsInterpOutTy out1 := by
          cases p with
          | lit s =>
            simp only [lowerInterpPart, Option.some.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨_, rfl⟩
            exact hcur
          | hole e =>
            simp only [lowerInterpPart] at hp
            cases ht : inferType tenv e with
            | none => simp [ht] at hp
            | some ty =>
              simp only [ht] at hp
              cases hpl : planHoleFormat ty with
              | none => simp [hpl] at hp
              | some plan =>
                cases plan with
                | fmtPlainScalar _ | fmtQuantity _ _ =>
                  simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨_, rfl⟩
                  exact hcur
                | fmtTaggedPlain _ atoms | fmtTaggedQuantity _ _ atoms =>
                  simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨_, rfl⟩
                  exact mergeInterpOutTy_valid cur atoms
        exact ih hout1 hr

/-- Theorem 16: Top-level lowering always yields a `#str` or `#str | <atoms>` output type. -/
theorem lowerInterpParts_outTy_valid {tenv : TyEnv} {parts : List InterpPart}
    {prog : List IrInstr} {outTy : S1Type}
    (hl : lowerInterpParts tenv parts = some (prog, outTy)) :
    IsInterpOutTy outTy :=
  lowerInterpPartsAcc_outTy_valid (by simp [IsInterpOutTy] : IsInterpOutTy (.tScalar .kStr)) hl

/-- Helper: Well-typed plain scalar value formats identically in IR and reference semantics. -/
private theorem execFormatScalar_eq_ref {v : Val} {k : ScalarKind}
    (ht : HasTypeVal v (.tScalar k)) :
    ∃ s, execFormatScalar v k = some s ∧ formatValRef v = some (.ok s) := by
  cases k <;> cases v <;> simp [HasTypeVal] at ht
  · exact ⟨formatInt _, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨formatBool _, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨formatRat _ _, rfl, rfl⟩

/-- Helper: Well-typed quantity value formats identically in IR and reference semantics,
    preserving the exact unit suffix `formatUnitSuffix u`. -/
private theorem execFormatQuantity_eq_ref {v : Val} {q : QuantityBase} {u : UnitSpec}
    (ht : HasTypeVal v (.tQuantity q u)) :
    ∃ s, execFormatQuantity v q u = some s ∧
         formatValRef v = some (.ok s) ∧
         (∃ numText, s = formatQuantityText numText u) := by
  cases q <;> cases v <;> simp [HasTypeVal] at ht
  · rename_i qv u'
    rcases ht with ⟨hq, rfl⟩
    cases qv <;> simp [HasTypeQty] at hq
    exact ⟨formatQuantityText (formatInt _) u', rfl, rfl, ⟨formatInt _, rfl⟩⟩
  · rename_i qv u'
    rcases ht with ⟨hq, rfl⟩
    cases qv <;> simp [HasTypeQty] at hq
    exact ⟨formatQuantityText _ u', rfl, rfl, ⟨_, rfl⟩⟩
  · rename_i qv u'
    rcases ht with ⟨hq, rfl⟩
    cases qv <;> simp [HasTypeQty] at hq
    exact ⟨formatQuantityText (formatRat _ _) u', rfl, rfl, ⟨formatRat _ _, rfl⟩⟩

/-- Helper: Single lowered `IrInstr` simulates one `InterpPart` step identically. -/
private theorem lowerInterpPart_step_sim {tenv : TyEnv} {venv : ValEnv} {cur out1 : S1Type}
    {p : InterpPart} {ins : IrInstr}
    (henv : EnvWellTyped tenv venv)
    (hp : lowerInterpPart tenv cur p = some (ins, out1)) (acc : Text) :
    match p with
    | .lit s => execIrStep venv acc ins = some (.ok (acc ++ s))
    | .hole e =>
      ∃ v res, evalExpr venv e = some v ∧ formatValRef v = some res ∧
        match res with
        | .ok txt => execIrStep venv acc ins = some (.ok (acc ++ txt))
        | .fail a => execIrStep venv acc ins = some (.fail a) := by
  cases p with
  | lit s =>
    simp only [lowerInterpPart, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, _⟩
    rfl
  | hole e =>
    simp only [lowerInterpPart] at hp
    cases ht : inferType tenv e with
    | none => simp [ht] at hp
    | some ty =>
      simp only [ht] at hp
      cases hpl : planHoleFormat ty with
      | none => simp [hpl] at hp
      | some plan =>
        obtain ⟨v, hev, htv⟩ := evalExpr_preserves_type henv ht
        have hinv := planHoleFormat_inversion hpl
        rcases hinv with ⟨k, rfl, rfl⟩ | ⟨q, u, rfl, rfl⟩ | ⟨k, atoms, rfl, rfl⟩ | ⟨q, u, atoms, rfl, rfl⟩
        · simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          obtain ⟨txt, hexec, href⟩ := execFormatScalar_eq_ref htv
          exact ⟨v, .ok txt, hev, href, by simp [execIrStep, hev, hexec]⟩
        · simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          obtain ⟨txt, hexec, href, _⟩ := execFormatQuantity_eq_ref htv
          exact ⟨v, .ok txt, hev, href, by simp [execIrStep, hev, hexec]⟩
        · simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          cases v with
          | vTaggedFail a =>
            exact ⟨.vTaggedFail a, .fail a, hev, rfl, by simp [execIrStep, hev]⟩
          | vTaggedOk pv =>
            have htpv : HasTypeVal pv (.tScalar k) := htv
            obtain ⟨txt, hexec, href0⟩ := execFormatScalar_eq_ref htpv
            have href : formatValRef (.vTaggedOk pv) = some (.ok txt) := by
              cases k <;> cases pv <;> simp [HasTypeVal] at htpv <;> exact href0
            exact ⟨.vTaggedOk pv, .ok txt, hev, href, by simp [execIrStep, hev, hexec]⟩
          | vInt _ | vF64 _ | vBool _ | vStr _ | vRat _ _ | vQuantity _ _
          | vArr _ | vStruct _ | vVoid =>
            simp [HasTypeVal] at htv
        · simp only [hpl, Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, _⟩
          cases v with
          | vTaggedFail a =>
            exact ⟨.vTaggedFail a, .fail a, hev, rfl, by simp [execIrStep, hev]⟩
          | vTaggedOk pv =>
            have htpv : HasTypeVal pv (.tQuantity q u) := htv
            obtain ⟨txt, hexec, href0, _⟩ := execFormatQuantity_eq_ref htpv
            have href : formatValRef (.vTaggedOk pv) = some (.ok txt) := by
              cases pv with
              | vQuantity qv u' => exact href0
              | vInt _ | vF64 _ | vBool _ | vStr _ | vRat _ _ | vTaggedOk _
              | vTaggedFail _ | vArr _ | vStruct _ | vVoid =>
                simp [HasTypeVal] at htpv
            exact ⟨.vTaggedOk pv, .ok txt, hev, href, by simp [execIrStep, hev, hexec]⟩
          | vInt _ | vF64 _ | vBool _ | vStr _ | vRat _ _ | vQuantity _ _
          | vArr _ | vStruct _ | vVoid =>
            simp [HasTypeVal] at htv

/-- Theorem 17 (Main End-to-End Compiler Simulation / Semantic Equivalence):
    For any well-typed environment `(tenv, venv)` and any interpolation part list `parts`
    that lowers to `(prog, outTy)`, executing the lowered Low-ZIR `prog` produces the
    exact same result as the high-level reference semantics `evalInterpParts`. -/
theorem lowerInterpPartsAcc_exec_equiv {tenv : TyEnv} {venv : ValEnv}
    {cur outTy : S1Type} {parts : List InterpPart} {prog : List IrInstr}
    (henv : EnvWellTyped tenv venv)
    (hl : lowerInterpPartsAcc tenv cur parts = some (prog, outTy))
    (acc : Text) :
    execIrAcc venv acc prog = evalInterpPartsAcc venv acc parts := by
  induction parts generalizing cur outTy prog acc with
  | nil =>
    cases hl
    rfl
  | cons p rest ih =>
    simp only [lowerInterpPartsAcc] at hl
    cases hp : lowerInterpPart tenv cur p with
    | none => simp [hp] at hl
    | some pair =>
      rcases pair with ⟨ins, out1⟩
      simp only [hp] at hl
      cases hr : lowerInterpPartsAcc tenv out1 rest with
      | none => simp [hr] at hl
      | some pair2 =>
        rcases pair2 with ⟨inss, outF⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩
        have hsim := lowerInterpPart_step_sim henv hp acc
        cases p with
        | lit s =>
          simp only [execIrAcc, hsim, evalInterpPartsAcc]
          exact ih hr (acc ++ s)
        | hole e =>
          rcases hsim with ⟨v, res, hev, href, hstep⟩
          cases res with
          | fail a =>
            simp [execIrAcc, hstep, evalInterpPartsAcc, hev, href]
          | ok txt =>
            simp only [execIrAcc, hstep, evalInterpPartsAcc, hev, href]
            exact ih hr (acc ++ txt)

/-- Theorem 18 (Top-Level C52 Soundness Theorem):
    Lowered Stage 1 interpolation IR is semantically equivalent to the reference spec. -/
theorem lowerInterpParts_exec_sound {tenv : TyEnv} {venv : ValEnv}
    {parts : List InterpPart} {prog : List IrInstr} {outTy : S1Type}
    (henv : EnvWellTyped tenv venv)
    (hl : lowerInterpParts tenv parts = some (prog, outTy)) :
    execIr venv prog = evalInterpParts venv parts :=
  lowerInterpPartsAcc_exec_equiv henv hl []

/-- Well-typedness predicate for an interpolation part list: every hole has a
    printable scalar, quantity, or tagged scalar/quantity type. -/
def PartsWellTyped (tenv : TyEnv) : List InterpPart → Prop
  | [] => True
  | .lit _ :: rest => PartsWellTyped tenv rest
  | .hole e :: rest =>
    (∃ ty plan, inferType tenv e = some ty ∧ planHoleFormat ty = some plan) ∧
    PartsWellTyped tenv rest

/-- Theorem 19 (Lowering Totality):
    Every well-typed interpolation part list lowers cleanly to an IR program. -/
theorem lowerInterpParts_total {tenv : TyEnv} {parts : List InterpPart}
    (hwt : PartsWellTyped tenv parts) :
    ∃ prog outTy, lowerInterpParts tenv parts = some (prog, outTy) := by
  suffices ∀ cur, ∃ prog outTy, lowerInterpPartsAcc tenv cur parts = some (prog, outTy) from
    this (.tScalar .kStr)
  induction parts with
  | nil => intro cur; exact ⟨[], cur, rfl⟩
  | cons p rest ih =>
    intro cur
    cases p with
    | lit s =>
      obtain ⟨inss, outF, hr⟩ := ih hwt cur
      exact ⟨.irAppendLit s :: inss, outF, by simp [lowerInterpPartsAcc, lowerInterpPart, hr]⟩
    | hole e =>
      rcases hwt with ⟨⟨ty, plan, hty, hpl⟩, hrest⟩
      cases plan with
      | fmtPlainScalar k =>
        obtain ⟨inss, outF, hr⟩ := ih hrest cur
        exact ⟨.irAppendPlainScalar e k :: inss, outF,
          by simp [lowerInterpPartsAcc, lowerInterpPart, hty, hpl, hr]⟩
      | fmtQuantity q u =>
        obtain ⟨inss, outF, hr⟩ := ih hrest cur
        exact ⟨.irAppendQuantity e q u :: inss, outF,
          by simp [lowerInterpPartsAcc, lowerInterpPart, hty, hpl, hr]⟩
      | fmtTaggedPlain k atoms =>
        obtain ⟨inss, outF, hr⟩ := ih hrest (mergeInterpOutTy cur atoms)
        exact ⟨.irAppendTaggedPlain e k :: inss, outF,
          by simp [lowerInterpPartsAcc, lowerInterpPart, hty, hpl, hr]⟩
      | fmtTaggedQuantity q u atoms =>
        obtain ⟨inss, outF, hr⟩ := ih hrest (mergeInterpOutTy cur atoms)
        exact ⟨.irAppendTaggedQuantity e q u :: inss, outF,
          by simp [lowerInterpPartsAcc, lowerInterpPart, hty, hpl, hr]⟩

/-- Theorem 20 (C52 Quantity Unit-Suffix Preservation):
    Interpolating a single well-typed quantity `e : tQuantity q u` produces
    `numText ++ formatUnitSuffix u`, never dropping a well-formed non-dimensionless unit. -/
theorem c52_single_quantity_has_unit_suffix {tenv : TyEnv} {venv : ValEnv}
    {e : Expr} {q : QuantityBase} {u : UnitSpec}
    (henv : EnvWellTyped tenv venv)
    (ht : inferType tenv e = some (.tQuantity q u))
    (hwf : u.WellFormed) (hnd : u.isDimensionless = false) :
    ∃ prog numText,
      lowerInterpParts tenv [.hole e] = some (prog, .tScalar .kStr) ∧
      execIr venv prog = some (.ok (formatQuantityText numText u)) ∧
      formatQuantityText numText u ≠ numText := by
  have hl : lowerInterpParts tenv [.hole e] = some ([.irAppendQuantity e q u], .tScalar .kStr) := by
    simp [lowerInterpParts, lowerInterpPartsAcc, lowerInterpPart, ht, planHoleFormat]
  obtain ⟨v, hev, htv⟩ := evalExpr_preserves_type henv ht
  obtain ⟨txt, hexec, _, ⟨numText, rfl⟩⟩ := execFormatQuantity_eq_ref htv
  refine ⟨[.irAppendQuantity e q u], numText, hl, ?_,
    formatQuantityText_ne_plain numText u hwf hnd⟩
  simp [execIr, execIrAcc, execIrStep, hev, hexec]

/-- Theorem 21 (C52 Plain-Scalar Preservation):
    Interpolating a single well-typed plain scalar `e : tScalar k` produces the exact
    bare scalar text with zero unit suffix appended. -/
theorem c52_single_plain_scalar_preserved {tenv : TyEnv} {venv : ValEnv}
    {e : Expr} {k : ScalarKind}
    (henv : EnvWellTyped tenv venv)
    (ht : inferType tenv e = some (.tScalar k)) :
    ∃ prog v scalarText,
      lowerInterpParts tenv [.hole e] = some (prog, .tScalar .kStr) ∧
      evalExpr venv e = some v ∧
      formatPlainScalarVal v = some scalarText ∧
      execIr venv prog = some (.ok scalarText) := by
  have hl : lowerInterpParts tenv [.hole e] = some ([.irAppendPlainScalar e k], .tScalar .kStr) := by
    simp [lowerInterpParts, lowerInterpPartsAcc, lowerInterpPart, ht, planHoleFormat]
  obtain ⟨v, hev, htv⟩ := evalExpr_preserves_type henv ht
  obtain ⟨txt, hexec, _⟩ := execFormatScalar_eq_ref htv
  have hplain : formatPlainScalarVal v = some txt := by
    cases k <;> cases v <;> simp [HasTypeVal] at htv <;>
      simp [execFormatScalar] at hexec <;> subst hexec <;> rfl
  exact ⟨[.irAppendPlainScalar e k], v, txt, hl, hev, hplain,
    by simp [execIr, execIrAcc, execIrStep, hev, hexec]⟩

/-- Theorem 22 (Tagged Quantity Failure Short-Circuit):
    When a tagged quantity hole evaluates to `vTaggedFail a`, execution immediately
    bubbles `.fail a` without formatting a stale scalar or appending the unit suffix. -/
theorem c52_tagged_quantity_fail_propagates {tenv : TyEnv} {venv : ValEnv}
    {e : Expr} {q : QuantityBase} {u : UnitSpec} {atoms : List Text} {a : Text}
    {suffix : List InterpPart}
    (ht : inferType tenv e = some (.tTagged (.tQuantity q u) atoms))
    (hev : evalExpr venv e = some (.vTaggedFail a))
    (hrest : ∃ inss outF, lowerInterpPartsAcc tenv (.tTagged (.tScalar .kStr) atoms) suffix = some (inss, outF)) :
    ∃ prog outTy,
      lowerInterpParts tenv (.hole e :: suffix) = some (prog, outTy) ∧
      execIr venv prog = some (.fail a) := by
  rcases hrest with ⟨inss, outF, hr⟩
  have hl : lowerInterpParts tenv (.hole e :: suffix) =
      some (.irAppendTaggedQuantity e q u :: inss, outF) := by
    simp [lowerInterpParts, lowerInterpPartsAcc, lowerInterpPart, ht, planHoleFormat,
      mergeInterpOutTy, hr]
  exact ⟨.irAppendTaggedQuantity e q u :: inss, outF, hl,
    by simp [execIr, execIrAcc, execIrStep, hev]⟩

-- ============================================================================
-- Section 6: Legacy Buggy Lowering Models & Executable Refutations (`decide`)
-- ============================================================================

/-- Models the pre-C52 buggy lowering that erased `UnitSpec` on quantities and
    formatted them identically to bare scalars. -/
def buggyLegacyFormatVal : Val → Option HoleEvalRes
  | .vQuantity qv _ => some (.ok (formatQuantityVal qv))
  | v => formatValRef v

def buggyLegacyEvalPartsAcc (venv : ValEnv) (acc : Text) : List InterpPart → Option HoleEvalRes
  | [] => some (.ok acc)
  | .lit s :: rest => buggyLegacyEvalPartsAcc venv (acc ++ s) rest
  | .hole e :: rest =>
    match evalExpr venv e with
    | none => none
    | some v =>
      match buggyLegacyFormatVal v with
      | none => none
      | some (.fail a) => some (.fail a)
      | some (.ok txt) => buggyLegacyEvalPartsAcc venv (acc ++ txt) rest

/-- Models a naive buggy fix that always inserts a space before every non-dimensionless
    unit, violating SI Brochure §5.4.3 on angular units (`"90 °"` instead of `"90°"`). -/
def naiveAlwaysSpaceSuffix : UnitSpec → Text
  | .dimensionless => []
  | .degree => [' ', '°']
  | .arcmin => [' ', '′']
  | .arcsec => [' ', '″']
  | .siUnit [] => []
  | .siUnit (c :: cs) => ' ' :: c :: cs

/-- Helper running C52 lowering followed by IR execution for executable tests. -/
def compileAndRun (tenv : TyEnv) (venv : ValEnv) (parts : List InterpPart) : Option HoleEvalRes :=
  match lowerInterpParts tenv parts with
  | none => none
  | some (prog, _) => execIr venv prog

/-- Counterexample 1 (Refutation of pre-C52 bug on SI length `"42 m"`):
    C52 emits `"d=42 m"`, whereas legacy unit-erasing lowering emits `"d=42"`. -/
theorem refute_legacy_drops_meters :
    let parts : List InterpPart := [.lit ['d', '='], .hole (.eQtyInt 42 (.siUnit ['m']))]
    compileAndRun [] [] parts = some (.ok ['d', '=', '4', '2', ' ', 'm']) ∧
    buggyLegacyEvalPartsAcc [] [] parts = some (.ok ['d', '=', '4', '2']) ∧
    compileAndRun [] [] parts ≠ buggyLegacyEvalPartsAcc [] [] parts := by
  decide

/-- Counterexample 2 (Refutation of pre-C52 bug on compound SI unit `"9.8 m/s"`):
    C52 emits `"v=9.8 m/s"`, whereas legacy drops `" m/s"`. -/
theorem refute_legacy_drops_compound_unit :
    let parts : List InterpPart :=
      [.lit ['v', '='], .hole (.eQtyF64 ['9', '.', '8'] (.siUnit ['m', '/', 's']))]
    compileAndRun [] [] parts = some (.ok ['v', '=', '9', '.', '8', ' ', 'm', '/', 's']) ∧
    buggyLegacyEvalPartsAcc [] [] parts = some (.ok ['v', '=', '9', '.', '8']) ∧
    compileAndRun [] [] parts ≠ buggyLegacyEvalPartsAcc [] [] parts := by
  decide

/-- Counterexample 3 (Refutation of naive always-spaced formatter on angular `°`, `′`, `″`):
    C52 emits tight `"90° 30′ 15″"` per SI Brochure §5.4.3; naive spacing emits wrong `"90 °"`. -/
theorem refute_naive_always_space_angular :
    let parts : List InterpPart :=
      [ .hole (.eQtyInt 90 .degree), .lit [' ']
      , .hole (.eQtyInt 30 .arcmin), .lit [' ']
      , .hole (.eQtyInt 15 .arcsec) ]
    compileAndRun [] [] parts =
      some (.ok ['9', '0', '°', ' ', '3', '0', '′', ' ', '1', '5', '″']) ∧
    (['9', '0'] ++ naiveAlwaysSpaceSuffix .degree) = ['9', '0', ' ', '°'] ∧
    formatQuantityText ['9', '0'] .degree ≠ ['9', '0'] ++ naiveAlwaysSpaceSuffix .degree := by
  decide

/-- Witness 4 (Plain-scalar preservation & non-regression):
    Plain `int`, `f64`, `bool`, `str`, and `rat` holes format identically to legacy. -/
theorem witness_plain_scalars_preserved :
    let parts : List InterpPart :=
      [ .hole (.eInt 7), .lit [',']
      , .hole (.eF64 ['3', '.', '5']), .lit [',']
      , .hole (.eBool true), .lit [',']
      , .hole (.eStr ['h', 'i']), .lit [',']
      , .hole (.eRat 3 4) ]
    compileAndRun [] [] parts =
      some (.ok ['7', ',', '3', '.', '5', ',', 't', 'r', 'u', 'e', ',', 'h', 'i', ',', '3', '/', '4']) ∧
    compileAndRun [] [] parts = buggyLegacyEvalPartsAcc [] [] parts := by
  decide

/-- Witness 5 (Dimensionless quantity formats bare like a plain scalar): -/
theorem witness_dimensionless_quantity_bare :
    let parts : List InterpPart := [.lit ['r', '='], .hole (.eQtyInt 5 .dimensionless)]
    compileAndRun [] [] parts = some (.ok ['r', '=', '5']) := by
  decide

/-- Witness 6 (Mixed plain scalar + quantity + environment variable in one string): -/
theorem witness_mixed_env_interpolation :
    let kLen : Text := ['l', 'e', 'n']
    let kIdx : Text := ['i', 'd', 'x']
    let tenv : TyEnv := [(kLen, .tQuantity .qInt (.siUnit ['m'])), (kIdx, .tScalar .kInt)]
    let venv : ValEnv := [(kLen, .vQuantity (.qvInt 12) (.siUnit ['m'])), (kIdx, .vInt 3)]
    let parts : List InterpPart :=
      [.lit ['#'], .hole (.eVar kIdx), .lit [':', ' '], .hole (.eVar kLen)]
    compileAndRun tenv venv parts = some (.ok ['#', '3', ':', ' ', '1', '2', ' ', 'm']) := by
  decide

/-- Witness 7 (Tagged quantity `#ok` formats with unit; `#fail` propagates atom cleanly): -/
theorem witness_tagged_quantity_ok_and_fail :
    let aOob : Text := ['o', 'o', 'b']
    let uKm : UnitSpec := .siUnit ['k', 'm']
    let okParts : List InterpPart :=
      [.lit ['d', '='], .hole (.eTaggedOk (.eQtyInt 15 uKm) [aOob])]
    let failParts : List InterpPart :=
      [ .lit ['d', '=']
      , .hole (.eTaggedFail aOob (.tQuantity .qInt uKm) [aOob])
      , .lit ['!'] ]
    compileAndRun [] [] okParts = some (.ok ['d', '=', '1', '5', ' ', 'k', 'm']) ∧
    compileAndRun [] [] failParts = some (.fail aOob) := by
  decide

/-- Witness 8 (C50 compile-time rejection of non-scalar array/struct holes preserved): -/
theorem witness_non_scalar_holes_rejected :
    lowerInterpParts [] [.hole (.eArr (.tScalar .kInt))] = none ∧
    lowerInterpParts [] [.hole (.eStruct ['P'])] = none ∧
    lowerInterpParts [] [.hole .eVoid] = none := by
  decide

end ZedVerify.Stage1C52UnitInterpolationSound
