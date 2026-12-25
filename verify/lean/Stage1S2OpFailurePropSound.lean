/-
  Wave 39 — Stage 1 S2 Operator/Condition/Loop/Fold Failure Propagation &
  B10/S22 Static Guard Soundness Proofs (`w39_lean_s2_op_failure_prop_sound`).

  Models:
  1. Zed tagged failure-union values (`Val | ErrAtom`) matching `#tagged(tv, pv, uty)`
     in `zed/selfhost/stage1_driver/lower_frames.zed` and the guarded diamond
     `open_guarded_tagged` / `close_guarded_tagged` in
     `zed/selfhost/stage1_driver/lower_guard.zed`:
     - Non-error payloads carry tag `0`; error atoms carry strictly positive tags `> 0`.
     - Exact round-trip encoding/decoding and tag-disjointness proofs.
     - Guarded diamond soundness: error atoms bubble untouched while unboxed `PrimVal`
       payloads flow into raw continuations.
  2. S2 operator, comparison, branch, loop-update, and fold failure propagation:
     - Explicit `ExecOutcome` distinguishing clean `val (TaggedVal)` from `fault (SafetyFault)`
       (`errInRawArith`, `errInRawCmp`, `errInRawBranch`, `outOfBoundsAccess`, `missingKeyAccess`).
     - Proves `evalS2Expr`, `evalS2Loop`, and `evalS2Fold` NEVER fault on any well-typed
       input, never leak an unhandled `ErrAtom` into raw arithmetic, comparison, or branch
       operands, and short-circuit/bubble the first error atom cleanly across unary ops,
       binary ops, comparisons, branches, loop init/cond/update, and folds.
  3. The 7 B10/S22 static guard proof rules (modeling `lower_guard_facts.zed`,
     `const_map.zed`, `check/bimap.zed`, and monotonic worklist loops):
     - Rule 1 (`.set`): `m.set(k, v)` guarantees `contains(k)` (zero `#notFound`) and
       preserves all previously contained keys.
     - Rule 2 (complete const map): compile-time constant map complete over finite domain
       `dom` guarantees total lookup for every `k ∈ dom`.
     - Rule 3 (`contains`): dominating SSA-pinned `m.contains(k)` / `k in m` guard
       guarantees total `m.get(k)` (zero `#notFound`).
     - Rule 4 (`.inv`): bijective map `BiMap` inverse `.inv` is involutive
       (`bm.inv.inv = bm`) and total on `range(bm)` (zero `#notFound`).
     - Rule 5 (`bitAnd`): `bitAnd(x, mask) ≤ mask`, so `mask < arr.length` guarantees
       `0 ≤ bitAnd(x, mask) < arr.length` (zero `#outOfBounds`).
     - Rule 6 (`i + 1 < len` / `i + c < len`): with `0 ≤ i` and `0 ≤ c`, `i + c < len`
       guarantees `0 ≤ i + k < len` for every `0 ≤ k ≤ c` (including both `i` and `i + 1`).
     - Rule 7 (monotonic worklist): monotonic array/map growth preserves all previously
       proved index bounds, map memberships, and full `GuardEnvSound` invariants across
       arbitrary multi-step worklist iterations, and `queue.length > 0` guarantees total pop.
  4. Unified master soundness theorems + 10 constructive negative-control counterexamples
     proving exactly what breaks when any S2 or B10/S22 guard is omitted.

  Standalone zero-trust Lean 4.36 proof (zero imports, standard core axioms only).
-/

namespace ZedVerify.Stage1S2OpFailurePropSound

/-! ============================================================================
    PART 1: TAGGED FAILURE-UNION VALUES (`Val | ErrAtom`) & GUARDED DIAMOND
    ============================================================================ -/

/-- Zed runtime failure atoms (carried in tagged failure-union values `Val | ErrAtom`). -/
inductive ErrAtom where
  | outOfBounds
  | notFound
  | divByZero
  | empty
  | custom (id : Nat)
  deriving DecidableEq, Repr

/-- Runtime tag ID assigned to each `ErrAtom` (strictly positive; `0` is reserved for `ok`). -/
def ErrAtom.tagId : ErrAtom → Nat
  | .outOfBounds => 1
  | .notFound    => 2
  | .divByZero   => 3
  | .empty       => 4
  | .custom id   => id + 5

/-- Decodes a strictly positive runtime tag ID back to its `ErrAtom`. -/
def ErrAtom.ofTagId : Nat → Option ErrAtom
  | 0     => none
  | 1     => some .outOfBounds
  | 2     => some .notFound
  | 3     => some .divByZero
  | 4     => some .empty
  | n + 5 => some (.custom n)

theorem ErrAtom.tagId_pos (a : ErrAtom) : 0 < a.tagId := by
  cases a <;> simp [ErrAtom.tagId]

theorem ErrAtom.ofTagId_tagId (a : ErrAtom) : ErrAtom.ofTagId a.tagId = some a := by
  cases a <;> rfl

theorem ErrAtom.tagId_injective {a b : ErrAtom} (h : a.tagId = b.tagId) : a = b := by
  have h1 : ErrAtom.ofTagId a.tagId = ErrAtom.ofTagId b.tagId := congrArg ErrAtom.ofTagId h
  rw [ErrAtom.ofTagId_tagId, ErrAtom.ofTagId_tagId] at h1
  injection h1

/-- Non-error primitive runtime values (`Val`). -/
inductive PrimVal where
  | intVal (z : Int)
  | boolVal (b : Bool)
  deriving DecidableEq, Repr

/-- Zed tagged failure-union value (`Val | ErrAtom`). -/
inductive TaggedVal where
  | ok (v : PrimVal)
  | err (a : ErrAtom)
  deriving DecidableEq, Repr

def TaggedVal.isOk : TaggedVal → Bool
  | .ok _  => true
  | .err _ => false

def TaggedVal.isErr : TaggedVal → Bool
  | .ok _  => false
  | .err _ => true

/-- Low-level `#tagged(tv, pv, uty)` register pair: `tag = 0` means `ok payload`, `tag > 0` means `err`. -/
structure TaggedWord where
  tag : Nat
  payload : PrimVal
  deriving DecidableEq, Repr

/-- Encodes a `TaggedVal` into a low-level `TaggedWord` (`tv = 0` for `ok`, `tv = a.tagId > 0` for `err`). -/
def encodeTagged : TaggedVal → TaggedWord
  | .ok v  => { tag := 0, payload := v }
  | .err a => { tag := a.tagId, payload := .intVal 0 }

/-- Decodes a low-level `TaggedWord` back to `TaggedVal`. -/
def decodeTagged (w : TaggedWord) : Option TaggedVal :=
  match w.tag with
  | 0 => some (.ok w.payload)
  | t => match ErrAtom.ofTagId t with
         | some a => some (.err a)
         | none   => none

theorem decodeTagged_encodeTagged (tv : TaggedVal) :
    decodeTagged (encodeTagged tv) = some tv := by
  cases tv with
  | ok v => rfl
  | err a =>
    cases a <;> rfl

theorem encodeTagged_ok_tag_zero (v : PrimVal) :
    (encodeTagged (.ok v)).tag = 0 := rfl

theorem encodeTagged_err_tag_pos (a : ErrAtom) :
    0 < (encodeTagged (.err a)).tag := ErrAtom.tagId_pos a

theorem encodeTagged_ok_err_disjoint (v : PrimVal) (a : ErrAtom) :
    (encodeTagged (.ok v)).tag ≠ (encodeTagged (.err a)).tag := by
  have hpos := encodeTagged_err_tag_pos a
  simp only [encodeTagged_ok_tag_zero]
  omega

/-- Guarded diamond (`open_guarded_tagged` + `close_guarded_tagged` in `lower_guard.zed`):
    if `tv != 0` bubbles the error atom directly; otherwise unboxes `pv` and runs `k`. -/
def guardedDiamond (tv : TaggedVal) (k : PrimVal → TaggedVal) : TaggedVal :=
  let w := encodeTagged tv
  if w.tag = 0 then
    k w.payload
  else
    match ErrAtom.ofTagId w.tag with
    | some a => .err a
    | none   => .err .outOfBounds

theorem guardedDiamond_ok (v : PrimVal) (k : PrimVal → TaggedVal) :
    guardedDiamond (.ok v) k = k v := rfl

theorem guardedDiamond_err (a : ErrAtom) (k : PrimVal → TaggedVal) :
    guardedDiamond (.err a) k = .err a := by
  unfold guardedDiamond
  have hpos : 0 < a.tagId := ErrAtom.tagId_pos a
  have hne : a.tagId ≠ 0 := Nat.ne_of_gt hpos
  simp [encodeTagged, hne, ErrAtom.ofTagId_tagId]

/-! ============================================================================
    PART 2: S2 OPERATOR, COMPARISON, BRANCH, LOOP-UPDATE & FOLD PROPAGATION
    ============================================================================ -/

/-- Explicit runtime safety faults prevented by S2 failure propagation & B10/S22 guards. -/
inductive SafetyFault where
  | errInRawArith (a : ErrAtom)
  | errInRawCmp (a : ErrAtom)
  | errInRawBranch (a : ErrAtom)
  | typeMismatchInRawOp
  | outOfBoundsAccess (idx : Int) (len : Nat)
  | missingKeyAccess (k : Nat)
  deriving DecidableEq, Repr

/-- Execution outcome: either a clean `TaggedVal` (normal value or propagated `ErrAtom`)
    or a `SafetyFault` indicating an unhandled error escape or OOB/missing-key crash. -/
inductive ExecOutcome where
  | val (tv : TaggedVal)
  | fault (f : SafetyFault)
  deriving DecidableEq, Repr

def ExecOutcome.isSafe : ExecOutcome → Prop
  | .val _   => True
  | .fault _ => False

def ExecOutcome.isSafeBool : ExecOutcome → Bool
  | .val _   => true
  | .fault _ => false

/-- Unary arithmetic operators. -/
inductive UnOp where
  | neg
  deriving DecidableEq, Repr

/-- Binary arithmetic / bitwise operators. -/
inductive BinArithOp where
  | add
  | sub
  | mul
  | div
  | bitAnd
  deriving DecidableEq, Repr

/-- Binary comparison operators. -/
inductive CmpOp where
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq, Repr

/-- Total raw unary integer operation on an already-unboxed `Int`. -/
def evalRawUnOp : UnOp → Int → Int
  | .neg, x => -x

/-- Total raw binary integer operation on already-unboxed `Int`s (handling div-by-zero cleanly). -/
def evalRawBinArith : BinArithOp → Int → Int → TaggedVal
  | .add, x, y    => .ok (.intVal (x + y))
  | .sub, x, y    => .ok (.intVal (x - y))
  | .mul, x, y    => .ok (.intVal (x * y))
  | .div, x, y    => if y = 0 then .err .divByZero else .ok (.intVal (x / y))
  | .bitAnd, x, y => .ok (.intVal (Int.ofNat (x.toNat &&& y.toNat)))

/-- Total raw binary comparison on already-unboxed `Int`s. -/
def evalRawCmp : CmpOp → Int → Int → Bool
  | .eq, x, y => decide (x = y)
  | .ne, x, y => decide (x ≠ y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)

/-- Variable identifier. -/
abbrev VarId := Nat

/-- Array identifier. -/
abbrev ArrId := Nat

/-- Map identifier. -/
abbrev MapId := Nat

/-- Dynamic runtime state for S2 expressions and B10/S22 memory/map operations. -/
structure DynEnv where
  vars : VarId → TaggedVal
  arrs : ArrId → List Int
  maps : MapId → List (Nat × Int)

/-- Pure list-based map lookup. -/
def mapLookup (m : List (Nat × Int)) (k : Nat) : Option Int :=
  match m with
  | [] => none
  | (k0, v0) :: rest => if k0 = k then some v0 else mapLookup rest k

/-- Pure list-based map membership predicate (`m.contains(k)`). -/
def mapContains (m : List (Nat × Int)) (k : Nat) : Bool :=
  (mapLookup m k).isSome

/-- Pure list-based map update (`m.set(k, v)`). -/
def mapSet (m : List (Nat × Int)) (k : Nat) (v : Int) : List (Nat × Int) :=
  (k, v) :: m

/-- Checked array indexing (`arr[idx]`): returns `.ok (.intVal v)` in bounds, `.err .outOfBounds` otherwise. -/
def arrGetChecked (arr : List Int) (idx : Int) : TaggedVal :=
  if h0 : (0 : Int) ≤ idx then
    let n := idx.toNat
    if hlt : n < arr.length then
      .ok (.intVal arr[n])
    else
      .err .outOfBounds
  else
    .err .outOfBounds

/-- Unchecked array indexing (raw memory load): faults with `outOfBoundsAccess` if out of bounds! -/
def arrGetUnchecked (arr : List Int) (idx : Int) : ExecOutcome :=
  if h0 : (0 : Int) ≤ idx then
    let n := idx.toNat
    if hlt : n < arr.length then
      .val (.ok (.intVal arr[n]))
    else
      .fault (.outOfBoundsAccess idx arr.length)
  else
    .fault (.outOfBoundsAccess idx arr.length)

/-- Checked map lookup (`m.get(k)`): returns `.ok (.intVal v)` if present, `.err .notFound` otherwise. -/
def mapGetChecked (m : List (Nat × Int)) (k : Nat) : TaggedVal :=
  match mapLookup m k with
  | some v => .ok (.intVal v)
  | none   => .err .notFound

/-- Unchecked map lookup (raw map load): faults with `missingKeyAccess` if key absent! -/
def mapGetUnchecked (m : List (Nat × Int)) (k : Nat) : ExecOutcome :=
  match mapLookup m k with
  | some v => .val (.ok (.intVal v))
  | none   => .fault (.missingKeyAccess k)

/-- S2 expression language supporting literals, variables, failure atoms, unary/binary ops,
    comparisons, branches, checked array/map reads, and error recovery (`else` / `catch`). -/
inductive S2Expr where
  | intLit (z : Int)
  | boolLit (b : Bool)
  | errLit (a : ErrAtom)
  | var (x : VarId)
  | unOp (op : UnOp) (e : S2Expr)
  | binArith (op : BinArithOp) (lhs rhs : S2Expr)
  | cmp (op : CmpOp) (lhs rhs : S2Expr)
  | ite (cond thenE elseE : S2Expr)
  | arrIdx (arr : ArrId) (idx : S2Expr)
  | mapGet (m : MapId) (key : S2Expr)
  | catchErr (e fallback : S2Expr)
  deriving DecidableEq, Repr

/-- Simple base type for S2 static typing (failure unions `Val | ErrAtom` share their base `Val` type). -/
inductive BaseTy where
  | intTy
  | boolTy
  deriving DecidableEq, Repr

/-- Static type environment assigning a `BaseTy` to each variable (whose runtime value is `Val | ErrAtom`). -/
abbrev TyEnv := VarId → BaseTy

/-- A `TaggedVal` conforms to `BaseTy` if either it is an `ErrAtom` or its `PrimVal` matches `BaseTy`. -/
def TaggedValHasTy : TaggedVal → BaseTy → Prop
  | .err _, _           => True
  | .ok (.intVal _), .intTy   => True
  | .ok (.boolVal _), .boolTy => True
  | .ok (.intVal _), .boolTy  => False
  | .ok (.boolVal _), .intTy  => False

/-- Dynamic environment conforms to `TyEnv`. -/
def DynEnvHasTy (d : DynEnv) (Γ : TyEnv) : Prop :=
  ∀ x, TaggedValHasTy (d.vars x) (Γ x)

/-- Typing judgment for `S2Expr`. -/
inductive S2HasTy (Γ : TyEnv) : S2Expr → BaseTy → Prop where
  | intLit (z : Int) : S2HasTy Γ (.intLit z) .intTy
  | boolLit (b : Bool) : S2HasTy Γ (.boolLit b) .boolTy
  | errLit (a : ErrAtom) (τ : BaseTy) : S2HasTy Γ (.errLit a) τ
  | var (x : VarId) : S2HasTy Γ (.var x) (Γ x)
  | unOp {op : UnOp} {e : S2Expr} :
      S2HasTy Γ e .intTy → S2HasTy Γ (.unOp op e) .intTy
  | binArith {op : BinArithOp} {l r : S2Expr} :
      S2HasTy Γ l .intTy → S2HasTy Γ r .intTy → S2HasTy Γ (.binArith op l r) .intTy
  | cmp {op : CmpOp} {l r : S2Expr} :
      S2HasTy Γ l .intTy → S2HasTy Γ r .intTy → S2HasTy Γ (.cmp op l r) .boolTy
  | ite {c t e : S2Expr} {τ : BaseTy} :
      S2HasTy Γ c .boolTy → S2HasTy Γ t τ → S2HasTy Γ e τ → S2HasTy Γ (.ite c t e) τ
  | arrIdx {a : ArrId} {ix : S2Expr} :
      S2HasTy Γ ix .intTy → S2HasTy Γ (.arrIdx a ix) .intTy
  | mapGet {m : MapId} {k : S2Expr} :
      S2HasTy Γ k .intTy → S2HasTy Γ (.mapGet m k) .intTy
  | catchErr {e f : S2Expr} {τ : BaseTy} :
      S2HasTy Γ e τ → S2HasTy Γ f τ → S2HasTy Γ (.catchErr e f) τ

/-- Guarded S2 evaluator (`evalS2Expr`): every operator, comparison, branch, and container
    access guards tagged failure-union operands via left-to-right short-circuit propagation
    before entering any raw primitive operation. -/
def evalS2Expr (d : DynEnv) : S2Expr → ExecOutcome
  | .intLit z => .val (.ok (.intVal z))
  | .boolLit b => .val (.ok (.boolVal b))
  | .errLit a => .val (.err a)
  | .var x => .val (d.vars x)
  | .unOp op e =>
      match evalS2Expr d e with
      | .fault f => .fault f
      | .val (.err a) => .val (.err a)
      | .val (.ok (.intVal z)) => .val (.ok (.intVal (evalRawUnOp op z)))
      | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
  | .binArith op l r =>
      match evalS2Expr d l with
      | .fault f => .fault f
      | .val (.err a) => .val (.err a)
      | .val (.ok (.intVal x)) =>
          match evalS2Expr d r with
          | .fault f => .fault f
          | .val (.err a) => .val (.err a)
          | .val (.ok (.intVal y)) => .val (evalRawBinArith op x y)
          | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
      | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
  | .cmp op l r =>
      match evalS2Expr d l with
      | .fault f => .fault f
      | .val (.err a) => .val (.err a)
      | .val (.ok (.intVal x)) =>
          match evalS2Expr d r with
          | .fault f => .fault f
          | .val (.err a) => .val (.err a)
          | .val (.ok (.intVal y)) => .val (.ok (.boolVal (evalRawCmp op x y)))
          | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
      | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
  | .ite c t e =>
      match evalS2Expr d c with
      | .fault f => .fault f
      | .val (.err a) => .val (.err a)
      | .val (.ok (.boolVal true)) => evalS2Expr d t
      | .val (.ok (.boolVal false)) => evalS2Expr d e
      | .val (.ok (.intVal _)) => .fault .typeMismatchInRawOp
  | .arrIdx a ix =>
      match evalS2Expr d ix with
      | .fault f => .fault f
      | .val (.err ea) => .val (.err ea)
      | .val (.ok (.intVal z)) => .val (arrGetChecked (d.arrs a) z)
      | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
  | .mapGet m k =>
      match evalS2Expr d k with
      | .fault f => .fault f
      | .val (.err ea) => .val (.err ea)
      | .val (.ok (.intVal z)) =>
          if 0 ≤ z then .val (mapGetChecked (d.maps m) z.toNat)
          else .val (.err .notFound)
      | .val (.ok (.boolVal _)) => .fault .typeMismatchInRawOp
  | .catchErr e fb =>
      match evalS2Expr d e with
      | .fault f => .fault f
      | .val (.ok v) => .val (.ok v)
      | .val (.err _) => evalS2Expr d fb

/-- Unguarded evaluator modeling what happens when S2 failure propagation is OMITTED:
    an `ErrAtom` operand escapes straight into raw arithmetic, comparison, or branch! -/
def evalUnguardedArith (op : BinArithOp) (lv rv : TaggedVal) : ExecOutcome :=
  match lv with
  | .err a => .fault (.errInRawArith a)
  | .ok (.intVal x) =>
      match rv with
      | .err a => .fault (.errInRawArith a)
      | .ok (.intVal y) => .val (evalRawBinArith op x y)
      | .ok (.boolVal _) => .fault .typeMismatchInRawOp
  | .ok (.boolVal _) => .fault .typeMismatchInRawOp

def evalUnguardedCmp (op : CmpOp) (lv rv : TaggedVal) : ExecOutcome :=
  match lv with
  | .err a => .fault (.errInRawCmp a)
  | .ok (.intVal x) =>
      match rv with
      | .err a => .fault (.errInRawCmp a)
      | .ok (.intVal y) => .val (.ok (.boolVal (evalRawCmp op x y)))
      | .ok (.boolVal _) => .fault .typeMismatchInRawOp
  | .ok (.boolVal _) => .fault .typeMismatchInRawOp

def evalUnguardedBranch (cv : TaggedVal) (tv ev : TaggedVal) : ExecOutcome :=
  match cv with
  | .err a => .fault (.errInRawBranch a)
  | .ok (.boolVal true) => .val tv
  | .ok (.boolVal false) => .val ev
  | .ok (.intVal _) => .fault .typeMismatchInRawOp

/-- Helper: `evalRawBinArith` always returns a `TaggedVal` conforming to `.intTy`. -/
theorem evalRawBinArith_hasTy (op : BinArithOp) (x y : Int) :
    TaggedValHasTy (evalRawBinArith op x y) .intTy := by
  cases op with
  | div =>
    simp only [evalRawBinArith]
    split <;> trivial
  | add | sub | mul | bitAnd => trivial

/-- Helper: `arrGetChecked` always returns a `TaggedVal` conforming to `.intTy`. -/
theorem arrGetChecked_hasTy (arr : List Int) (idx : Int) :
    TaggedValHasTy (arrGetChecked arr idx) .intTy := by
  unfold arrGetChecked
  split
  · dsimp only
    split <;> trivial
  · trivial

/-- Helper: `mapGetChecked` always returns a `TaggedVal` conforming to `.intTy`. -/
theorem mapGetChecked_hasTy (m : List (Nat × Int)) (k : Nat) :
    TaggedValHasTy (mapGetChecked m k) .intTy := by
  unfold mapGetChecked
  cases mapLookup m k <;> trivial

/-- **Master S2 Expression Soundness & Type Preservation Theorem (`s2_expr_sound`)**:
    Every well-typed `S2Expr` evaluated in a well-typed `DynEnv` produces a clean
    `ExecOutcome.val tv` (NEVER a `SafetyFault`) whose `TaggedVal` conforms to `τ`.
    In particular, no unhandled `ErrAtom` can ever escape into raw arithmetic,
    comparison, branch, or out-of-bounds memory access. -/
theorem s2_expr_sound {Γ : TyEnv} {d : DynEnv} {e : S2Expr} {τ : BaseTy}
    (hd : DynEnvHasTy d Γ) (ht : S2HasTy Γ e τ) :
    ∃ tv, evalS2Expr d e = .val tv ∧ TaggedValHasTy tv τ := by
  induction ht with
  | intLit z => exact ⟨.ok (.intVal z), rfl, trivial⟩
  | boolLit b => exact ⟨.ok (.boolVal b), rfl, trivial⟩
  | errLit a τ => exact ⟨.err a, rfl, trivial⟩
  | var x => exact ⟨d.vars x, rfl, hd x⟩
  | unOp _ ih =>
    rcases ih with ⟨tv, hev, hty⟩
    simp only [evalS2Expr, hev]
    cases tv with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pv =>
      cases pv with
      | intVal z => exact ⟨.ok (.intVal (evalRawUnOp _ z)), rfl, trivial⟩
      | boolVal _ => cases hty
  | binArith _ _ ihl ihr =>
    rcases ihl with ⟨tvl, hevl, htyl⟩
    simp only [evalS2Expr, hevl]
    cases tvl with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pvl =>
      cases pvl with
      | boolVal _ => cases htyl
      | intVal x =>
        rcases ihr with ⟨tvr, hevr, htyr⟩
        simp only [hevr]
        cases tvr with
        | err a => exact ⟨.err a, rfl, trivial⟩
        | ok pvr =>
          cases pvr with
          | boolVal _ => cases htyr
          | intVal y => exact ⟨evalRawBinArith _ x y, rfl, evalRawBinArith_hasTy _ x y⟩
  | cmp _ _ ihl ihr =>
    rcases ihl with ⟨tvl, hevl, htyl⟩
    simp only [evalS2Expr, hevl]
    cases tvl with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pvl =>
      cases pvl with
      | boolVal _ => cases htyl
      | intVal x =>
        rcases ihr with ⟨tvr, hevr, htyr⟩
        simp only [hevr]
        cases tvr with
        | err a => exact ⟨.err a, rfl, trivial⟩
        | ok pvr =>
          cases pvr with
          | boolVal _ => cases htyr
          | intVal y => exact ⟨.ok (.boolVal (evalRawCmp _ x y)), rfl, trivial⟩
  | ite _ _ _ ihc iht ihe =>
    rcases ihc with ⟨tvc, hevc, htyc⟩
    simp only [evalS2Expr, hevc]
    cases tvc with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pvc =>
      cases pvc with
      | intVal _ => cases htyc
      | boolVal b =>
        cases b with
        | true => exact iht
        | false => exact ihe
  | arrIdx _ ih =>
    rcases ih with ⟨tv, hev, hty⟩
    simp only [evalS2Expr, hev]
    cases tv with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pv =>
      cases pv with
      | boolVal _ => cases hty
      | intVal z => exact ⟨arrGetChecked (d.arrs _) z, rfl, arrGetChecked_hasTy _ z⟩
  | mapGet _ ih =>
    rcases ih with ⟨tv, hev, hty⟩
    simp only [evalS2Expr, hev]
    cases tv with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pv =>
      cases pv with
      | boolVal _ => cases hty
      | intVal z =>
        by_cases hz : (0 : Int) ≤ z
        · simp only [hz, ↓reduceIte]
          exact ⟨mapGetChecked (d.maps _) z.toNat, rfl, mapGetChecked_hasTy _ z.toNat⟩
        · simp only [hz, ↓reduceIte]
          exact ⟨.err .notFound, rfl, trivial⟩
  | catchErr _ _ ihe ihf =>
    rcases ihe with ⟨tve, heve, htye⟩
    simp only [evalS2Expr, heve]
    cases tve with
    | ok v => exact ⟨.ok v, rfl, htye⟩
    | err _ => exact ihf

/-- Corollary: `evalS2Expr` NEVER faults on any well-typed expression. -/
theorem s2_expr_no_fault {Γ : TyEnv} {d : DynEnv} {e : S2Expr} {τ : BaseTy}
    (hd : DynEnvHasTy d Γ) (ht : S2HasTy Γ e τ) :
    (evalS2Expr d e).isSafe := by
  rcases s2_expr_sound hd ht with ⟨tv, hev, _⟩
  rw [hev]
  trivial

/-- Exact short-circuit propagation theorems for S2 operators, comparisons, and branches. -/
theorem s2_binArith_err_left_bubbles (d : DynEnv) (op : BinArithOp) (l r : S2Expr) (a : ErrAtom)
    (hl : evalS2Expr d l = .val (.err a)) :
    evalS2Expr d (.binArith op l r) = .val (.err a) := by
  simp [evalS2Expr, hl]

theorem s2_binArith_err_right_bubbles (d : DynEnv) (op : BinArithOp) (l r : S2Expr)
    (x : Int) (a : ErrAtom)
    (hl : evalS2Expr d l = .val (.ok (.intVal x)))
    (hr : evalS2Expr d r = .val (.err a)) :
    evalS2Expr d (.binArith op l r) = .val (.err a) := by
  simp [evalS2Expr, hl, hr]

theorem s2_cmp_err_left_bubbles (d : DynEnv) (op : CmpOp) (l r : S2Expr) (a : ErrAtom)
    (hl : evalS2Expr d l = .val (.err a)) :
    evalS2Expr d (.cmp op l r) = .val (.err a) := by
  simp [evalS2Expr, hl]

theorem s2_cmp_err_right_bubbles (d : DynEnv) (op : CmpOp) (l r : S2Expr)
    (x : Int) (a : ErrAtom)
    (hl : evalS2Expr d l = .val (.ok (.intVal x)))
    (hr : evalS2Expr d r = .val (.err a)) :
    evalS2Expr d (.cmp op l r) = .val (.err a) := by
  simp [evalS2Expr, hl, hr]

theorem s2_branch_err_cond_bubbles (d : DynEnv) (c t e : S2Expr) (a : ErrAtom)
    (hc : evalS2Expr d c = .val (.err a)) :
    evalS2Expr d (.ite c t e) = .val (.err a) := by
  simp [evalS2Expr, hc]

/-! ### S2 Loop-Condition & Loop-Update Failure Propagation -/

/-- Updates a single variable binding in `DynEnv`. -/
def DynEnv.setVar (d : DynEnv) (x : VarId) (v : TaggedVal) : DynEnv :=
  { d with vars := fun y => if y = x then v else d.vars y }

theorem dynEnvHasTy_setVar {d : DynEnv} {Γ : TyEnv} {x : VarId} {v : TaggedVal}
    (hd : DynEnvHasTy d Γ) (hv : TaggedValHasTy v (Γ x)) :
    DynEnvHasTy (d.setVar x v) Γ := by
  intro y
  unfold DynEnv.setVar
  dsimp only
  split
  · next heq => subst heq; exact hv
  · exact hd y

/-- A Zed `loop { initial .acc = init; while cond; acc' = update }.acc` descriptor. -/
structure S2Loop where
  accVar : VarId
  initExpr : S2Expr
  condExpr : S2Expr
  updateExpr : S2Expr
  deriving DecidableEq, Repr

/-- Fuel-indexed S2 loop stepper:
    - If `cond` evaluates to `.err a`, bubbles `.val (.err a)` immediately without running `update`.
    - If `cond` evaluates to `false`, returns current `.val (.ok acc)`.
    - If `cond` evaluates to `true`, evaluates `update`; if `update` yields `.err a`,
      bubbles `.val (.err a)` immediately without corrupting accumulator or continuing! -/
def evalS2LoopStep (d : DynEnv) (lp : S2Loop) : Nat → TaggedVal → ExecOutcome
  | 0, acc => .val acc
  | _ + 1, .err a => .val (.err a)
  | fuel + 1, .ok pv =>
      let d1 := d.setVar lp.accVar (.ok pv)
      match evalS2Expr d1 lp.condExpr with
      | .fault f => .fault f
      | .val (.err a) => .val (.err a)
      | .val (.ok (.boolVal false)) => .val (.ok pv)
      | .val (.ok (.boolVal true)) =>
          match evalS2Expr d1 lp.updateExpr with
          | .fault f => .fault f
          | .val (.err a) => .val (.err a)
          | .val (.ok pv') => evalS2LoopStep d lp fuel (.ok pv')
      | .val (.ok (.intVal _)) => .fault .typeMismatchInRawOp

/-- Full S2 loop evaluation starting from `lp.initExpr`. -/
def evalS2Loop (d : DynEnv) (lp : S2Loop) (fuel : Nat) : ExecOutcome :=
  match evalS2Expr d lp.initExpr with
  | .fault f => .fault f
  | .val (.err a) => .val (.err a)
  | .val (.ok pv) => evalS2LoopStep d lp fuel (.ok pv)

/-- Well-typed S2 loop specification. -/
structure S2LoopHasTy (Γ : TyEnv) (lp : S2Loop) : Prop where
  initTy   : S2HasTy Γ lp.initExpr (Γ lp.accVar)
  condTy   : S2HasTy Γ lp.condExpr .boolTy
  updateTy : S2HasTy Γ lp.updateExpr (Γ lp.accVar)

theorem s2_loop_step_sound {Γ : TyEnv} {d : DynEnv} {lp : S2Loop}
    (hd : DynEnvHasTy d Γ) (hlp : S2LoopHasTy Γ lp) :
    ∀ fuel acc, TaggedValHasTy acc (Γ lp.accVar) →
      ∃ tv, evalS2LoopStep d lp fuel acc = .val tv ∧ TaggedValHasTy tv (Γ lp.accVar) := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc hacc
    exact ⟨acc, rfl, hacc⟩
  | succ n ih =>
    intro acc hacc
    cases acc with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pv =>
      have hd1 : DynEnvHasTy (d.setVar lp.accVar (.ok pv)) Γ := dynEnvHasTy_setVar hd hacc
      rcases s2_expr_sound hd1 hlp.condTy with ⟨tvc, hevc, htyc⟩
      simp only [evalS2LoopStep, hevc]
      cases tvc with
      | err a => exact ⟨.err a, rfl, trivial⟩
      | ok pvc =>
        cases pvc with
        | intVal _ => cases htyc
        | boolVal b =>
          cases b with
          | false => exact ⟨.ok pv, rfl, hacc⟩
          | true =>
            rcases s2_expr_sound hd1 hlp.updateTy with ⟨tvu, hevu, htyu⟩
            simp only [hevu]
            cases tvu with
            | err a => exact ⟨.err a, rfl, trivial⟩
            | ok pvu => exact ih (.ok pvu) htyu

/-- **Master S2 Loop Soundness Theorem (`s2_loop_sound`)**:
    For any fuel `fuel`, a well-typed S2 loop NEVER faults and preserves `TaggedValHasTy`. -/
theorem s2_loop_sound {Γ : TyEnv} {d : DynEnv} {lp : S2Loop} (fuel : Nat)
    (hd : DynEnvHasTy d Γ) (hlp : S2LoopHasTy Γ lp) :
    ∃ tv, evalS2Loop d lp fuel = .val tv ∧ TaggedValHasTy tv (Γ lp.accVar) := by
  rcases s2_expr_sound hd hlp.initTy with ⟨tvi, hevi, htyi⟩
  simp only [evalS2Loop, hevi]
  cases tvi with
  | err a => exact ⟨.err a, rfl, trivial⟩
  | ok pvi => exact s2_loop_step_sound hd hlp fuel (.ok pvi) htyi

theorem s2_loop_no_fault {Γ : TyEnv} {d : DynEnv} {lp : S2Loop} (fuel : Nat)
    (hd : DynEnvHasTy d Γ) (hlp : S2LoopHasTy Γ lp) :
    (evalS2Loop d lp fuel).isSafe := by
  rcases s2_loop_sound fuel hd hlp with ⟨tv, hev, _⟩
  rw [hev]
  trivial

/-- If loop `update` fails with `.err a` on an active iteration, `evalS2LoopStep`
    bubbles `.val (.err a)` immediately without executing further iterations. -/
theorem s2_loop_update_err_bubbles (d : DynEnv) (lp : S2Loop) (fuel : Nat)
    (pv : PrimVal) (a : ErrAtom)
    (hcond : evalS2Expr (d.setVar lp.accVar (.ok pv)) lp.condExpr = .val (.ok (.boolVal true)))
    (hupd : evalS2Expr (d.setVar lp.accVar (.ok pv)) lp.updateExpr = .val (.err a)) :
    evalS2LoopStep d lp (fuel + 1) (.ok pv) = .val (.err a) := by
  simp [evalS2LoopStep, hcond, hupd]

/-! ### S2 Fold Failure Propagation -/

/-- Guarded S2 left-fold over a list of `TaggedVal` elements using a binary arithmetic op.
    If the accumulator or any element is `.err a`, or if the step produces `.err a` (e.g. div-by-zero),
    the fold short-circuits and returns `.val (.err a)` without ever feeding an error atom to raw op. -/
def evalS2Fold (op : BinArithOp) : TaggedVal → List TaggedVal → ExecOutcome
  | .err a, _ => .val (.err a)
  | .ok pv, [] => .val (.ok pv)
  | .ok (.boolVal _), _ :: _ => .fault .typeMismatchInRawOp
  | .ok (.intVal _), (.err a) :: _ => .val (.err a)
  | .ok (.intVal _), (.ok (.boolVal _)) :: _ => .fault .typeMismatchInRawOp
  | .ok (.intVal acc), (.ok (.intVal x)) :: xs =>
      evalS2Fold op (evalRawBinArith op acc x) xs

/-- **Master S2 Fold Soundness Theorem (`s2_fold_sound`)**:
    For any `Int | ErrAtom` accumulator and list of `Int | ErrAtom` elements,
    `evalS2Fold` NEVER faults and always returns an `Int | ErrAtom` value. -/
theorem s2_fold_sound (op : BinArithOp) (xs : List TaggedVal)
    (hxs : ∀ x ∈ xs, TaggedValHasTy x .intTy) :
    ∀ acc, TaggedValHasTy acc .intTy →
      ∃ tv, evalS2Fold op acc xs = .val tv ∧ TaggedValHasTy tv .intTy := by
  induction xs with
  | nil =>
    intro acc hacc
    cases acc with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pv => exact ⟨.ok pv, rfl, hacc⟩
  | cons hd tl ih =>
    intro acc hacc
    have hhd : TaggedValHasTy hd .intTy := hxs hd (List.mem_cons_self)
    have htl : ∀ x ∈ tl, TaggedValHasTy x .intTy :=
      fun x hx => hxs x (List.mem_cons_of_mem hd hx)
    cases acc with
    | err a => exact ⟨.err a, rfl, trivial⟩
    | ok pva =>
      cases pva with
      | boolVal _ => cases hacc
      | intVal aInt =>
        cases hd with
        | err ea => exact ⟨.err ea, rfl, trivial⟩
        | ok pvx =>
          cases pvx with
          | boolVal _ => cases hhd
          | intVal xInt =>
            exact ih htl (evalRawBinArith op aInt xInt) (evalRawBinArith_hasTy op aInt xInt)

theorem s2_fold_no_fault (op : BinArithOp) (acc : TaggedVal) (xs : List TaggedVal)
    (hacc : TaggedValHasTy acc .intTy) (hxs : ∀ x ∈ xs, TaggedValHasTy x .intTy) :
    (evalS2Fold op acc xs).isSafe := by
  rcases s2_fold_sound op xs hxs acc hacc with ⟨tv, hev, _⟩
  rw [hev]
  trivial

theorem s2_fold_err_acc_short_circuits (op : BinArithOp) (a : ErrAtom) (xs : List TaggedVal) :
    evalS2Fold op (.err a) xs = .val (.err a) := by
  cases xs <;> rfl

theorem s2_fold_err_elem_short_circuits (op : BinArithOp) (z : Int) (a : ErrAtom)
    (xs : List TaggedVal) :
    evalS2Fold op (.ok (.intVal z)) ((.err a) :: xs) = .val (.err a) := rfl

/-! ============================================================================
    PART 3: THE 7 `B10`/`S22` STATIC GUARD PROOF RULES
    ============================================================================ -/

/-! ### Rule 1 (`B10` / `.set`): `m.set(k, v)` Guarantees Key Presence & Preserves Existing Keys -/

theorem rule1_set_contains (m : List (Nat × Int)) (k : Nat) (v : Int) :
    mapContains (mapSet m k v) k = true := by
  simp [mapSet, mapContains, mapLookup]

theorem rule1_set_get_checked_ok (m : List (Nat × Int)) (k : Nat) (v : Int) :
    mapGetChecked (mapSet m k v) k = .ok (.intVal v) := by
  simp [mapSet, mapGetChecked, mapLookup]

theorem rule1_set_unchecked_eq_checked (m : List (Nat × Int)) (k : Nat) (v : Int) :
    mapGetUnchecked (mapSet m k v) k = .val (mapGetChecked (mapSet m k v) k) ∧
    (mapGetUnchecked (mapSet m k v) k).isSafe := by
  simp [mapSet, mapGetUnchecked, mapGetChecked, mapLookup, ExecOutcome.isSafe]

theorem rule1_set_preserves_contains (m : List (Nat × Int)) (k k' : Nat) (v : Int)
    (h : mapContains m k' = true) :
    mapContains (mapSet m k v) k' = true := by
  unfold mapSet mapContains mapLookup
  split
  · rfl
  · exact h

/-! ### Rule 2 (`B10` / Complete Const Map): Total Lookup Over Finite Domain -/

/-- A compile-time constant map `cm` is complete over finite domain `dom` iff
    every key in `dom` is present in `cm`. -/
def ConstMapComplete (cm : List (Nat × Int)) (dom : List Nat) : Prop :=
  ∀ k, k ∈ dom → mapContains cm k = true

/-- Computable verifier matching `try_lookup_const_map` completeness check. -/
def checkConstMapComplete (cm : List (Nat × Int)) (dom : List Nat) : Bool :=
  dom.all (fun k => mapContains cm k)

theorem checkConstMapComplete_sound (cm : List (Nat × Int)) (dom : List Nat)
    (h : checkConstMapComplete cm dom = true) :
    ConstMapComplete cm dom := by
  intro k hk
  unfold checkConstMapComplete at h
  exact List.all_eq_true.mp h k hk

theorem rule2_const_map_total (cm : List (Nat × Int)) (dom : List Nat) (k : Nat)
    (hcomp : ConstMapComplete cm dom) (hk : k ∈ dom) :
    ∃ v, mapGetChecked cm k = .ok (.intVal v) ∧
         mapGetUnchecked cm k = .val (.ok (.intVal v)) := by
  have hmem : mapContains cm k = true := hcomp k hk
  unfold mapContains at hmem
  cases hlu : mapLookup cm k with
  | none => rw [hlu] at hmem; cases hmem
  | some v => exact ⟨v, by simp [mapGetChecked, hlu], by simp [mapGetUnchecked, hlu]⟩

/-! ### Rule 3 (`B10` / Dominating `contains` Guard): Zero `#notFound` Under `m.contains(k)` -/

theorem rule3_contains_guard_total (m : List (Nat × Int)) (k : Nat)
    (hguard : mapContains m k = true) :
    ∃ v, mapGetChecked m k = .ok (.intVal v) ∧
         mapGetUnchecked m k = .val (.ok (.intVal v)) := by
  unfold mapContains at hguard
  cases hlu : mapLookup m k with
  | none => rw [hlu] at hguard; cases hguard
  | some v => exact ⟨v, by simp [mapGetChecked, hlu], by simp [mapGetUnchecked, hlu]⟩

/-! ### Rule 4 (`B10` / Bijective Map `.inv`): Involution & Total Inverse Lookup -/

/-- Bijective map (`BiMap`) storing `(key, value)` pairs (`check/bimap.zed`). -/
abbrev BiMap := List (Nat × Nat)

def biMapLookup : BiMap → Nat → Option Nat
  | [], _ => none
  | (k0, v0) :: rest, k => if k0 = k then some v0 else biMapLookup rest k

def biMapInv (bm : BiMap) : BiMap :=
  bm.map (fun p => (p.2, p.1))

def biMapValues (bm : BiMap) : List Nat :=
  bm.map (fun p => p.2)

/-- A `BiMap` is valid iff both keys and values are pairwise distinct (no collisions in either direction). -/
def BiMapValid (bm : BiMap) : Prop :=
  (bm.map Prod.fst).Nodup ∧ (bm.map Prod.snd).Nodup

def biMapGetChecked (bm : BiMap) (k : Nat) : TaggedVal :=
  match biMapLookup bm k with
  | some v => .ok (.intVal (Int.ofNat v))
  | none   => .err .notFound

def biMapGetUnchecked (bm : BiMap) (k : Nat) : ExecOutcome :=
  match biMapLookup bm k with
  | some v => .val (.ok (.intVal (Int.ofNat v)))
  | none   => .fault (.missingKeyAccess k)

/-- Rule 4a: `.inv.inv` is the identity (`#identity` lowering in `check/bimap.zed`). -/
theorem rule4_bimap_inv_involutive (bm : BiMap) :
    biMapInv (biMapInv bm) = bm := by
  induction bm with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk k v =>
      unfold biMapInv at ih ⊢
      simp only [List.map_cons]
      exact congrArg (List.cons (k, v)) ih

/-- Helper: if `(k, v) ∈ bm` and values are distinct, `biMapLookup (biMapInv bm) v = some k`. -/
theorem biMapLookup_inv_of_mem {bm : BiMap} {k v : Nat}
    (hnodup : (bm.map Prod.snd).Nodup) (hmem : (k, v) ∈ bm) :
    biMapLookup (biMapInv bm) v = some k := by
  induction bm with
  | nil => cases hmem
  | cons p rest ih =>
    cases p with
    | mk k0 v0 =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hnotin, hrest⟩
      simp only [biMapInv, List.map_cons, biMapLookup]
      cases hmem with
      | head _ => simp
      | tail _ htail =>
        have hne : v0 ≠ v := by
          intro heq
          subst heq
          exact hnotin (List.mem_map.mpr ⟨(k, v0), htail, rfl⟩)
        simp only [hne, ↓reduceIte]
        exact ih hrest htail

/-- Helper: if `biMapLookup bm k = some v`, then `(k, v) ∈ bm`. -/
theorem mem_of_biMapLookup {bm : BiMap} {k v : Nat}
    (h : biMapLookup bm k = some v) : (k, v) ∈ bm := by
  induction bm with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | mk k0 v0 =>
      simp only [biMapLookup] at h
      split at h
      · next heq =>
        subst heq
        injection h with hv
        subst hv
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- Rule 4b: For any valid `BiMap`, `bm.inv[bm[k]] = k` (exact round-trip, zero `#notFound`). -/
theorem rule4_bimap_inv_roundtrip {bm : BiMap} {k v : Nat}
    (hval : BiMapValid bm) (hlu : biMapLookup bm k = some v) :
    biMapLookup (biMapInv bm) v = some k ∧
    biMapGetChecked (biMapInv bm) v = .ok (.intVal (Int.ofNat k)) ∧
    biMapGetUnchecked (biMapInv bm) v = .val (.ok (.intVal (Int.ofNat k))) := by
  have hmem := mem_of_biMapLookup hlu
  have hinv := biMapLookup_inv_of_mem hval.2 hmem
  exact ⟨hinv, by simp [biMapGetChecked, hinv], by simp [biMapGetUnchecked, hinv]⟩

/-- Rule 4c: For any valid `BiMap` and any `v ∈ biMapValues bm`, `bm.inv[v]` is total. -/
theorem rule4_bimap_inv_range_total {bm : BiMap} {v : Nat}
    (hval : BiMapValid bm) (hv : v ∈ biMapValues bm) :
    ∃ k, biMapGetChecked (biMapInv bm) v = .ok (.intVal (Int.ofNat k)) ∧
         biMapGetUnchecked (biMapInv bm) v = .val (.ok (.intVal (Int.ofNat k))) := by
  unfold biMapValues at hv
  rcases List.mem_map.mp hv with ⟨⟨k, v'⟩, hmem, heq⟩
  dsimp only at heq
  subst heq
  have hinv := biMapLookup_inv_of_mem hval.2 hmem
  exact ⟨k, by simp [biMapGetChecked, hinv], by simp [biMapGetUnchecked, hinv]⟩

/-! ### Rule 5 (`S22` / `bitAnd` Mask Guard): `bitAnd(x, mask) < len` When `mask < len` -/

/-- Rule 5: For ANY `x : Nat` and `mask < arr.length`, `bitAnd(x, mask)` is strictly in bounds,
    so `arr[bitAnd(x, mask)]` NEVER returns `#outOfBounds` and unchecked load equals checked load! -/
theorem rule5_bitAnd_in_bounds (arr : List Int) (x mask : Nat) (hmask : mask < arr.length) :
    (x &&& mask) < arr.length ∧
    arrGetUnchecked arr (Int.ofNat (x &&& mask)) = .val (arrGetChecked arr (Int.ofNat (x &&& mask))) ∧
    (arrGetChecked arr (Int.ofNat (x &&& mask))).isOk = true := by
  have hle : (x &&& mask) ≤ mask := Nat.and_le_right
  have hlt : (x &&& mask) < arr.length := Nat.lt_of_le_of_lt hle hmask
  refine ⟨hlt, ?_, ?_⟩
  · unfold arrGetUnchecked arrGetChecked
    simp [hlt]
  · unfold arrGetChecked
    simp [hlt, TaggedVal.isOk]

/-! ### Rule 6 (`S22` / `i + 1 < len` & `i + c < len` Guard) -/

/-- Rule 6 (General): With `0 ≤ i`, `0 ≤ c`, and `i + c < arr.length`, EVERY offset `i + k`
    with `0 ≤ k ≤ c` is strictly in bounds (matching `record_upper_cmp` in `lower_guard_facts.zed`). -/
theorem rule6_i_plus_c_in_bounds (arr : List Int) (i c k : Int)
    (hi : 0 ≤ i) (hk0 : 0 ≤ k) (hkc : k ≤ c) (hlt : i + c < Int.ofNat arr.length) :
    arrGetUnchecked arr (i + k) = .val (arrGetChecked arr (i + k)) ∧
    (arrGetChecked arr (i + k)).isOk = true := by
  have hnonneg : (0 : Int) ≤ i + k := by omega
  have hltInt : i + k < (arr.length : Int) := by
    change i + c < (arr.length : Int) at hlt
    omega
  have hltNat : (i + k).toNat < arr.length := by omega
  constructor
  · unfold arrGetUnchecked arrGetChecked
    simp [hnonneg, hltNat]
  · unfold arrGetChecked
    simp [hnonneg, hltNat, TaggedVal.isOk]

/-- Rule 6 (Canonical `i + 1 < len` Specialization):
    With `0 ≤ i` and `i + 1 < arr.length`, BOTH `arr[i]` AND `arr[i + 1]` are strictly in bounds! -/
theorem rule6_i_plus_1_both_in_bounds (arr : List Int) (i : Int)
    (hi : 0 ≤ i) (hlt : i + 1 < Int.ofNat arr.length) :
    (arrGetUnchecked arr i = .val (arrGetChecked arr i) ∧ (arrGetChecked arr i).isOk = true) ∧
    (arrGetUnchecked arr (i + 1) = .val (arrGetChecked arr (i + 1)) ∧
     (arrGetChecked arr (i + 1)).isOk = true) := by
  have h0 := rule6_i_plus_c_in_bounds arr i 1 0 hi (by omega) (by omega) hlt
  have h1 := rule6_i_plus_c_in_bounds arr i 1 1 hi (by omega) (by omega) hlt
  simp only [Int.add_zero] at h0
  exact ⟨h0, h1⟩

/-! ### Rule 7 (`S22` / Monotonic Worklist Guard): Growth Preservation & Non-Empty Pop -/

/-- State of an iterative worklist loop over an array, a memo/visited map, and a pending queue. -/
structure WorklistState where
  arr : List Int
  memo : List (Nat × Int)
  queue : List Nat
  deriving DecidableEq, Repr

/-- Monotonic worklist step: `arr` only grows in length (e.g. `push`) and `memo` only gains keys
    (e.g. `.set`), never shrinking `arr` or deleting keys from `memo`. -/
def MonotonicWorklistStep (s s' : WorklistState) : Prop :=
  s.arr.length ≤ s'.arr.length ∧
  ∀ k, mapContains s.memo k = true → mapContains s'.memo k = true

/-- Reflexive-transitive closure of monotonic worklist steps (arbitrary finite number of iterations). -/
inductive MonotonicWorklistSteps : WorklistState → WorklistState → Prop where
  | refl (s : WorklistState) : MonotonicWorklistSteps s s
  | step {s1 s2 s3 : WorklistState} :
      MonotonicWorklistStep s1 s2 → MonotonicWorklistSteps s2 s3 → MonotonicWorklistSteps s1 s3

/-- Checked worklist pop (`queue.pop()`): returns `.ok (.intVal top)` when non-empty, `.err .empty` otherwise. -/
def worklistPopChecked (q : List Nat) : TaggedVal :=
  match q.reverse with
  | top :: _ => .ok (.intVal (Int.ofNat top))
  | []       => .err .empty

/-- Unchecked worklist pop: faults with `outOfBoundsAccess` if queue is empty! -/
def worklistPopUnchecked (q : List Nat) : ExecOutcome :=
  match q.reverse with
  | top :: _ => .val (.ok (.intVal (Int.ofNat top)))
  | []       => .fault (.outOfBoundsAccess 0 0)

theorem rule7_monotonic_steps_trans {s1 s2 : WorklistState}
    (h : MonotonicWorklistSteps s1 s2) :
    MonotonicWorklistStep s1 s2 := by
  induction h with
  | refl s => exact ⟨Nat.le_refl _, fun _ hk => hk⟩
  | step h12 _ ih =>
    exact ⟨Nat.le_trans h12.1 ih.1, fun k hk => ih.2 k (h12.2 k hk)⟩

/-- Rule 7a: Any array index proved in-bounds before monotonic worklist execution stays in-bounds after! -/
theorem rule7_monotonic_worklist_preserves_arr_bound {s0 s1 : WorklistState} {i : Int}
    (hsteps : MonotonicWorklistSteps s0 s1)
    (hi0 : 0 ≤ i) (hlt0 : i < Int.ofNat s0.arr.length) :
    arrGetUnchecked s1.arr i = .val (arrGetChecked s1.arr i) ∧
    (arrGetChecked s1.arr i).isOk = true := by
  have hmono := rule7_monotonic_steps_trans hsteps
  have hlt0' : i < (s0.arr.length : Int) := hlt0
  have hlenLe : (s0.arr.length : Int) ≤ (s1.arr.length : Int) := Int.ofNat_le.mpr hmono.1
  have hltNat : i.toNat < s1.arr.length := by omega
  constructor
  · unfold arrGetUnchecked arrGetChecked
    simp [hi0, hltNat]
  · unfold arrGetChecked
    simp [hi0, hltNat, TaggedVal.isOk]

/-- Rule 7b: Any map key proved present before monotonic worklist execution stays present after! -/
theorem rule7_monotonic_worklist_preserves_map_contains {s0 s1 : WorklistState} {k : Nat}
    (hsteps : MonotonicWorklistSteps s0 s1)
    (hmem0 : mapContains s0.memo k = true) :
    ∃ v, mapGetChecked s1.memo k = .ok (.intVal v) ∧
         mapGetUnchecked s1.memo k = .val (.ok (.intVal v)) := by
  have hmono := rule7_monotonic_steps_trans hsteps
  exact rule3_contains_guard_total s1.memo k (hmono.2 k hmem0)

/-- Rule 7c: A `while queue.len > 0` guard guarantees `worklistPop` is total (zero `#empty` / OOB). -/
theorem rule7_worklist_pop_guarded (q : List Nat) (hne : 0 < q.length) :
    worklistPopUnchecked q = .val (worklistPopChecked q) ∧
    (worklistPopChecked q).isOk = true := by
  unfold worklistPopUnchecked worklistPopChecked
  cases hrev : q.reverse with
  | nil =>
    have hlen : q.reverse.length = q.length := List.length_reverse
    rw [hrev] at hlen
    simp at hlen
    omega
  | cons top rest =>
    simp [TaggedVal.isOk]

/-- Concrete monotonic push+set worklist step helper (`arr.push x`, `memo.set k v`). -/
def worklistPushAndSet (s : WorklistState) (x : Int) (k : Nat) (v : Int)
    (q' : List Nat) : WorklistState :=
  { arr := s.arr ++ [x], memo := mapSet s.memo k v, queue := q' }

theorem worklistPushAndSet_is_monotonic (s : WorklistState) (x : Int) (k : Nat) (v : Int)
    (q' : List Nat) :
    MonotonicWorklistStep s (worklistPushAndSet s x k v q') := by
  refine ⟨?_, ?_⟩
  · simp [worklistPushAndSet]
  · intro k' hk'
    exact rule1_set_preserves_contains s.memo k k' v hk'

/-! ============================================================================
    PART 4: UNIFIED STATIC GUARD ENVIRONMENT & MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Unified `B10`/`S22` static guard proof certificate for a memory/map access. -/
inductive GuardCert where
  | mapAfterSet (m : MapId) (k : Nat) (v : Int)
  | constMapComplete (cm : List (Nat × Int)) (dom : List Nat) (k : Nat)
  | mapContainsGuard (m : MapId) (k : Nat)
  | biMapInvGuard (bm : BiMap) (v : Nat)
  | bitAndMask (a : ArrId) (x mask : Nat)
  | iPlusOneLtLen (a : ArrId) (i : Int) (usePlusOne : Bool)
  | monotonicWorklistIdx (s0 s1 : WorklistState) (i : Int)
  deriving DecidableEq, Repr

/-- Validity side-condition for each of the 7 `B10`/`S22` static guard certificates. -/
def GuardCertValid (d : DynEnv) : GuardCert → Prop
  | .mapAfterSet _ _ _ => True
  | .constMapComplete cm dom k => checkConstMapComplete cm dom = true ∧ k ∈ dom
  | .mapContainsGuard m k => mapContains (d.maps m) k = true
  | .biMapInvGuard bm v => BiMapValid bm ∧ v ∈ biMapValues bm
  | .bitAndMask a _ mask => mask < (d.arrs a).length
  | .iPlusOneLtLen a i _ => 0 ≤ i ∧ i + 1 < Int.ofNat (d.arrs a).length
  | .monotonicWorklistIdx s0 s1 i =>
      MonotonicWorklistSteps s0 s1 ∧ 0 ≤ i ∧ i < Int.ofNat s0.arr.length

/-- Unchecked execution of the memory/map operation licensed by a `GuardCert`. -/
def execGuardedUnchecked (d : DynEnv) : GuardCert → ExecOutcome
  | .mapAfterSet m k v => mapGetUnchecked (mapSet (d.maps m) k v) k
  | .constMapComplete cm _ k => mapGetUnchecked cm k
  | .mapContainsGuard m k => mapGetUnchecked (d.maps m) k
  | .biMapInvGuard bm v => biMapGetUnchecked (biMapInv bm) v
  | .bitAndMask a x mask => arrGetUnchecked (d.arrs a) (Int.ofNat (x &&& mask))
  | .iPlusOneLtLen a i false => arrGetUnchecked (d.arrs a) i
  | .iPlusOneLtLen a i true => arrGetUnchecked (d.arrs a) (i + 1)
  | .monotonicWorklistIdx _ s1 i => arrGetUnchecked s1.arr i

/-- Checked reference execution of the same operation. -/
def execGuardedChecked (d : DynEnv) : GuardCert → TaggedVal
  | .mapAfterSet m k v => mapGetChecked (mapSet (d.maps m) k v) k
  | .constMapComplete cm _ k => mapGetChecked cm k
  | .mapContainsGuard m k => mapGetChecked (d.maps m) k
  | .biMapInvGuard bm v => biMapGetChecked (biMapInv bm) v
  | .bitAndMask a x mask => arrGetChecked (d.arrs a) (Int.ofNat (x &&& mask))
  | .iPlusOneLtLen a i false => arrGetChecked (d.arrs a) i
  | .iPlusOneLtLen a i true => arrGetChecked (d.arrs a) (i + 1)
  | .monotonicWorklistIdx _ s1 i => arrGetChecked s1.arr i

/-- **Master `B10`/`S22` Static Guard Soundness Theorem (`b10_s22_all_seven_rules_sound`)**:
    For EVERY valid certificate across all 7 `B10`/`S22` static guard rules (`.set`, complete
    const map, `contains`, `.inv`, `bitAnd`, `i + 1 < len`, monotonic worklist), the unchecked
    operation NEVER faults, equals the checked operation, and always returns `.ok _`. -/
theorem b10_s22_all_seven_rules_sound (d : DynEnv) (cert : GuardCert)
    (hvalid : GuardCertValid d cert) :
    execGuardedUnchecked d cert = .val (execGuardedChecked d cert) ∧
    (execGuardedChecked d cert).isOk = true ∧
    (execGuardedUnchecked d cert).isSafe := by
  cases cert with
  | mapAfterSet m k v =>
    have h1 := rule1_set_unchecked_eq_checked (d.maps m) k v
    have h2 := rule1_set_get_checked_ok (d.maps m) k v
    refine ⟨h1.1, ?_, h1.2⟩
    simp [execGuardedChecked, h2, TaggedVal.isOk]
  | constMapComplete cm dom k =>
    rcases hvalid with ⟨hchk, hk⟩
    rcases rule2_const_map_total cm dom k (checkConstMapComplete_sound cm dom hchk) hk with
      ⟨v, hck, hun⟩
    refine ⟨by simp [execGuardedUnchecked, execGuardedChecked, hun, hck], ?_, ?_⟩
    · simp [execGuardedChecked, hck, TaggedVal.isOk]
    · simp [execGuardedUnchecked, hun, ExecOutcome.isSafe]
  | mapContainsGuard m k =>
    rcases rule3_contains_guard_total (d.maps m) k hvalid with ⟨v, hck, hun⟩
    refine ⟨by simp [execGuardedUnchecked, execGuardedChecked, hun, hck], ?_, ?_⟩
    · simp [execGuardedChecked, hck, TaggedVal.isOk]
    · simp [execGuardedUnchecked, hun, ExecOutcome.isSafe]
  | biMapInvGuard bm v =>
    rcases hvalid with ⟨hbm, hv⟩
    rcases rule4_bimap_inv_range_total hbm hv with ⟨k, hck, hun⟩
    refine ⟨by simp [execGuardedUnchecked, execGuardedChecked, hun, hck], ?_, ?_⟩
    · simp [execGuardedChecked, hck, TaggedVal.isOk]
    · simp [execGuardedUnchecked, hun, ExecOutcome.isSafe]
  | bitAndMask a x mask =>
    rcases rule5_bitAnd_in_bounds (d.arrs a) x mask hvalid with ⟨_, heq, hok⟩
    refine ⟨heq, hok, ?_⟩
    simp only [execGuardedUnchecked]
    rw [heq]
    trivial
  | iPlusOneLtLen a i usePlusOne =>
    rcases hvalid with ⟨hi, hlt⟩
    rcases rule6_i_plus_1_both_in_bounds (d.arrs a) i hi hlt with ⟨⟨heq0, hok0⟩, ⟨heq1, hok1⟩⟩
    cases usePlusOne with
    | false =>
      refine ⟨heq0, hok0, ?_⟩
      simp [execGuardedUnchecked, heq0, ExecOutcome.isSafe]
    | true =>
      refine ⟨heq1, hok1, ?_⟩
      simp [execGuardedUnchecked, heq1, ExecOutcome.isSafe]
  | monotonicWorklistIdx s0 s1 i =>
    rcases hvalid with ⟨hsteps, hi0, hlt0⟩
    rcases rule7_monotonic_worklist_preserves_arr_bound hsteps hi0 hlt0 with ⟨heq, hok⟩
    refine ⟨heq, hok, ?_⟩
    simp [execGuardedUnchecked, heq, ExecOutcome.isSafe]

/-- **Unified Master Theorem (`master_s2_b10_s22_soundness`)**:
    Combines S2 expression, loop, and fold failure propagation with all 7 B10/S22 static
    guard rules: no unhandled `ErrAtom` ever escapes into raw arithmetic, comparison,
    or branch operands, and no guarded memory/map access can ever fault out-of-bounds
    or `#notFound`. -/
theorem master_s2_b10_s22_soundness
    {Γ : TyEnv} {d : DynEnv} {e : S2Expr} {τ : BaseTy}
    {lp : S2Loop} (fuel : Nat)
    (op : BinArithOp) (foldAcc : TaggedVal) (foldXs : List TaggedVal)
    (cert : GuardCert)
    (hd : DynEnvHasTy d Γ)
    (he : S2HasTy Γ e τ)
    (hlp : S2LoopHasTy Γ lp)
    (hfAcc : TaggedValHasTy foldAcc .intTy)
    (hfXs : ∀ x ∈ foldXs, TaggedValHasTy x .intTy)
    (hcert : GuardCertValid d cert) :
    (evalS2Expr d e).isSafe ∧
    (evalS2Loop d lp fuel).isSafe ∧
    (evalS2Fold op foldAcc foldXs).isSafe ∧
    execGuardedUnchecked d cert = .val (execGuardedChecked d cert) ∧
    (execGuardedChecked d cert).isOk = true := by
  have h1 := s2_expr_no_fault hd he
  have h2 := s2_loop_no_fault fuel hd hlp
  have h3 := s2_fold_no_fault op foldAcc foldXs hfAcc hfXs
  rcases b10_s22_all_seven_rules_sound d cert hcert with ⟨h4, h5, _⟩
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ============================================================================
    PART 5: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Default concrete runtime environment used by constructive negative-control witnesses. -/
def negEnv : DynEnv :=
  { vars := fun x =>
      if x = 0 then .err .outOfBounds
      else if x = 1 then .ok (.intVal 10)
      else if x = 2 then .err .notFound
      else if x = 3 then .err .divByZero
      else .ok (.intVal 0),
    arrs := fun _ => [10, 20, 30, 40],
    maps := fun _ => [(1, 100), (2, 200)] }

/-- **Negative Control 1 (`neg_unguarded_arith_err_escapes`)**:
    When the S2 arithmetic guard is omitted, an `.outOfBounds` error atom escapes into raw `add`
    and triggers `.fault (.errInRawArith .outOfBounds)`. Under `evalS2Expr`, it cleanly bubbles
    as `.val (.err .outOfBounds)`. -/
theorem neg_unguarded_arith_err_escapes :
    evalUnguardedArith .add (negEnv.vars 0) (negEnv.vars 1) = .fault (.errInRawArith .outOfBounds) ∧
    evalS2Expr negEnv (.binArith .add (.var 0) (.var 1)) = .val (.err .outOfBounds) := by
  decide

/-- **Negative Control 2 (`neg_unguarded_cmp_err_escapes`)**:
    When the S2 comparison guard is omitted, a `.notFound` error atom escapes into raw `<`
    and triggers `.fault (.errInRawCmp .notFound)`. Under `evalS2Expr`, it cleanly bubbles
    as `.val (.err .notFound)`. -/
theorem neg_unguarded_cmp_err_escapes :
    evalUnguardedCmp .lt (negEnv.vars 1) (negEnv.vars 2) = .fault (.errInRawCmp .notFound) ∧
    evalS2Expr negEnv (.cmp .lt (.var 1) (.var 2)) = .val (.err .notFound) := by
  decide

/-- **Negative Control 3 (`neg_unguarded_branch_err_escapes`)**:
    When the S2 branch-condition guard is omitted, a `.divByZero` error atom escapes into raw `if`
    and triggers `.fault (.errInRawBranch .divByZero)`. Under `evalS2Expr`, it cleanly bubbles
    as `.val (.err .divByZero)` without evaluating either branch. -/
theorem neg_unguarded_branch_err_escapes :
    evalUnguardedBranch (negEnv.vars 3) (.ok (.intVal 1)) (.ok (.intVal 2)) =
      .fault (.errInRawBranch .divByZero) ∧
    evalS2Expr negEnv (.ite (.var 3) (.intLit 1) (.intLit 2)) = .val (.err .divByZero) := by
  decide

/-- **Negative Control 4 (`neg_unguarded_loop_update_err_escapes`)**:
    When a loop update produces `.err .divByZero` (e.g. `10 / 0`), an unguarded next-iteration
    comparison feeds `.err .divByZero` into raw `<` (`.fault (.errInRawCmp .divByZero)`),
    whereas `evalS2Loop` short-circuits immediately and returns `.val (.err .divByZero)`. -/
theorem neg_unguarded_loop_update_err_escapes :
    let lp : S2Loop := {
      accVar := 5,
      initExpr := .intLit 10,
      condExpr := .cmp .gt (.var 5) (.intLit 0),
      updateExpr := .binArith .div (.var 5) (.intLit 0)
    }
    evalS2Loop negEnv lp 4 = .val (.err .divByZero) ∧
    evalUnguardedCmp .gt (.err .divByZero) (.ok (.intVal 0)) = .fault (.errInRawCmp .divByZero) := by
  decide

/-- **Negative Control 5 (`neg_b10_missing_set_or_contains_guard_notFound`)**:
    Omitting the Rule 1 (`.set`) or Rule 3 (`contains`) guard on key `99` causes unchecked
    map lookup to fault with `.fault (.missingKeyAccess 99)` (and checked lookup returns `.err .notFound`). -/
theorem neg_b10_missing_set_or_contains_guard_notFound :
    mapContains (negEnv.maps 0) 99 = false ∧
    mapGetUnchecked (negEnv.maps 0) 99 = .fault (.missingKeyAccess 99) ∧
    mapGetChecked (negEnv.maps 0) 99 = .err .notFound := by
  decide

/-- **Negative Control 6 (`neg_b10_incomplete_const_map_notFound`)**:
    When a compile-time const map omits key `3` from finite domain `[1, 2, 3]`,
    `checkConstMapComplete` rejects it (`false`) and unchecked lookup faults on key `3`. -/
theorem neg_b10_incomplete_const_map_notFound :
    let cm : List (Nat × Int) := [(1, 100), (2, 200)]
    let dom : List Nat := [1, 2, 3]
    checkConstMapComplete cm dom = false ∧
    mapGetUnchecked cm 3 = .fault (.missingKeyAccess 3) := by
  decide

/-- **Negative Control 7 (`neg_b10_non_injective_map_inv_collision`)**:
    When a map is NOT a valid `BiMap` (keys `1` and `2` collide on value `42`),
    `.inv` loses key `2`: `biMapLookup (biMapInv m) 42 = some 1 ≠ some 2`.
    Proves injectivity (`BiMapValid`) is strictly required for Rule 4. -/
theorem neg_b10_non_injective_map_inv_collision :
    let badBm : BiMap := [(1, 42), (2, 42)]
    biMapLookup badBm 2 = some 42 ∧
    biMapLookup (biMapInv badBm) 42 = some 1 ∧
    biMapLookup (biMapInv badBm) 42 ≠ some 2 := by
  decide

/-- **Negative Control 8 (`neg_s22_bitAnd_mask_ge_len_oob`)**:
    When the Rule 5 precondition `mask < arr.length` is violated (`mask = 7 ≥ 4`),
    `bitAnd(5, 7) = 5` escapes array bounds and triggers `.fault (.outOfBoundsAccess 5 4)`. -/
theorem neg_s22_bitAnd_mask_ge_len_oob :
    let arr : List Int := [10, 20, 30, 40]
    (5 &&& 7) = 5 ∧
    arrGetUnchecked arr (Int.ofNat (5 &&& 7)) = .fault (.outOfBoundsAccess 5 4) := by
  decide

/-- **Negative Control 9 (`neg_s22_i_plus_1_without_plus_1_guard_oob`)**:
    When only `i < arr.length` holds (omitting the Rule 6 `i + 1 < arr.length` guard),
    at `i = 3` (`3 < 4`), `arr[i + 1]` triggers `.fault (.outOfBoundsAccess 4 4)`. -/
theorem neg_s22_i_plus_1_without_plus_1_guard_oob :
    let arr : List Int := [10, 20, 30, 40]
    arrGetUnchecked arr 3 = .val (.ok (.intVal 40)) ∧
    arrGetUnchecked arr (3 + 1) = .fault (.outOfBoundsAccess 4 4) := by
  decide

/-- **Negative Control 10 (`neg_s22_non_monotonic_worklist_shrink_oob`)**:
    When a worklist step is NOT monotonic (shrinking `arr` from length 4 to 2),
    an index `i = 3` that was valid before the step triggers `.fault (.outOfBoundsAccess 3 2)` after. -/
theorem neg_s22_non_monotonic_worklist_shrink_oob :
    let s0 : WorklistState := { arr := [10, 20, 30, 40], memo := [(1, 100)], queue := [0] }
    let sBad : WorklistState := { arr := [10, 20], memo := [(1, 100)], queue := [] }
    arrGetUnchecked s0.arr 3 = .val (.ok (.intVal 40)) ∧
    arrGetUnchecked sBad.arr 3 = .fault (.outOfBoundsAccess 3 2) := by
  decide

/-! ============================================================================
    AXIOM VERIFICATION (`#print axioms` ON ALL MASTER THEOREMS & NEGATIVE CONTROLS)
    ============================================================================ -/

#print axioms ZedVerify.Stage1S2OpFailurePropSound.decodeTagged_encodeTagged
#print axioms ZedVerify.Stage1S2OpFailurePropSound.guardedDiamond_err
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_expr_sound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_expr_no_fault
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_loop_sound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_loop_no_fault
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_fold_sound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.s2_fold_no_fault
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule1_set_unchecked_eq_checked
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule2_const_map_total
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule3_contains_guard_total
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule4_bimap_inv_involutive
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule4_bimap_inv_roundtrip
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule4_bimap_inv_range_total
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule5_bitAnd_in_bounds
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule6_i_plus_1_both_in_bounds
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule7_monotonic_worklist_preserves_arr_bound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule7_monotonic_worklist_preserves_map_contains
#print axioms ZedVerify.Stage1S2OpFailurePropSound.rule7_worklist_pop_guarded
#print axioms ZedVerify.Stage1S2OpFailurePropSound.b10_s22_all_seven_rules_sound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.master_s2_b10_s22_soundness
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_unguarded_arith_err_escapes
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_unguarded_cmp_err_escapes
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_unguarded_branch_err_escapes
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_unguarded_loop_update_err_escapes
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_b10_missing_set_or_contains_guard_notFound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_b10_incomplete_const_map_notFound
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_b10_non_injective_map_inv_collision
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_s22_bitAnd_mask_ge_len_oob
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_s22_i_plus_1_without_plus_1_guard_oob
#print axioms ZedVerify.Stage1S2OpFailurePropSound.neg_s22_non_monotonic_worklist_shrink_oob

end ZedVerify.Stage1S2OpFailurePropSound
