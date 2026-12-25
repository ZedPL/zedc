/-
  Wave 52 — Stage 1 CLAUDE_AUDIT S37 & S22:
  Scope-Aware Lexical Shadowing Invalidation, Loop-Header Guard Preservation,
  and Exact `#outOfBounds` Elimination Soundness
  (`verify/lean/Stage1S37S22GuardFactsShadowSound.lean`).

  Zero-trust standalone Lean 4.36 proof (no imports, no axioms, no sorry).
  Formalizes `zed/selfhost/stage1_driver/lower_guard_facts.zed` &
  `zed/selfhost/stage1_driver/lower_guard_facts_ext.zed`:
  1. Lexical shadowing invalidation for array-bounds guard facts (`i < xs.len`,
     affine `i + off < xs.len`, `xs.len >= k`, `n = xs.len + loff`, `j = i + off`,
     `i == K`) upon rebinding `i`, rebinding `xs`, or entering inner block /
     pattern / lambda scopes, plus outer-scope restoration on block exit.
  2. Built-in receiver restriction: `.len`/`.byte_len` non-negativity is derived
     strictly for built-in `[T]`, `str`, and `bytes` receivers, never user structs.
  3. Scope-aware module-constant evaluation refusing shadowed module constants.
  4. Polarity-aware conditional guard refinement (`then` & `else` branches,
     including De Morgan `!(a || b)` -> `!a && !b`).
  5. Loop-header guard preservation (`loop k { while k < xs.len; ... }`) with
     monotone step induction, container invariance, and loop-body rebind safety.
  6. Exact `#outOfBounds` elimination soundness: certified `recv[ix]`,
     `xs.set(i, v)`, `xs.get(i)`, `s.char_at(i)`, `s.byte_at(i)` never produce
     `#outOfBounds` and agree identically with checked runtime semantics.
  7. Positive completeness witnesses (zero false positives on valid guarded idioms)
     and adversarial negative-control counterexamples.
-/

namespace ZedVerify.Stage1S37S22GuardFactsShadowSound

/-! ## Section 1: Core Types, Concrete Values, and Checked Runtime Semantics -/

abbrev Var := Nat

inductive BindKind where
  | localBind
  | blockShadow
  | patBind
  | lambdaParam
  | loopStep
  | loopBodyRebind
  deriving DecidableEq, Repr

inductive LenProp where
  | len
  | byteLen
  deriving DecidableEq, Repr

inductive RecvTy where
  | tInt
  | tArr
  | tStr
  | tBytes
  | tUserStruct
  deriving DecidableEq, Repr

inductive MethodKind where
  | mGet
  | mSet
  | mCharAt
  | mByteAt
  deriving DecidableEq, Repr

inductive Val where
  | vInt (z : Int)
  | vArr (elems : List Int)
  | vStr (chars : List Nat) (bytes : List Nat)
  | vBytes (bytes : List Nat)
  | vUserStruct (lenField byteLenField : Int)
  deriving DecidableEq, Repr

inductive IndexResult (α : Type) where
  | ok (val : α)
  | outOfBounds
  deriving DecidableEq, Repr

def valMatchesTy : Val → RecvTy → Bool
  | .vInt _, .tInt => true
  | .vArr _, .tArr => true
  | .vStr _ _, .tStr => true
  | .vBytes _, .tBytes => true
  | .vUserStruct _ _, .tUserStruct => true
  | _, _ => false

abbrev RuntimeEnv := Var → Option Val
abbrev TyEnv := Var → Option RecvTy
abbrev ModConsts := Var → Option Int

def emptyEnv {α : Type} : Var → Option α := fun _ => none

def envBind {α : Type} (env : Var → Option α) (x : Var) (v : α) : Var → Option α :=
  fun y => if y == x then some v else env y

def envBindList {α : Type} (env : Var → Option α) : List (Var × α) → Var → Option α
  | [] => env
  | (x, v) :: rest => envBindList (envBind env x v) rest

def EnvWellTyped (renv : RuntimeEnv) (tenv : TyEnv) : Prop :=
  ∀ x, match renv x, tenv x with
    | some v, some ty => valMatchesTy v ty = true
    | none, none => True
    | _, _ => False

/-- Strictly built-in receivers whose `.len`/`.byte_len` are guaranteed non-negative. -/
def isBuiltinLenRecv : RecvTy → LenProp → Bool
  | .tArr, .len => true
  | .tStr, .len => true
  | .tStr, .byteLen => true
  | .tBytes, .len => true
  | .tBytes, .byteLen => true
  | _, _ => false

def containerLenProp (isByte : Bool) : LenProp :=
  if isByte then .byteLen else .len

def evalLenProp : Val → LenProp → Option Int
  | .vArr elems, .len => some (elems.length : Int)
  | .vStr chars _, .len => some (chars.length : Int)
  | .vStr _ bytes, .byteLen => some (bytes.length : Int)
  | .vBytes bytes, .len => some (bytes.length : Int)
  | .vBytes bytes, .byteLen => some (bytes.length : Int)
  | .vUserStruct lf _, .len => some lf
  | .vUserStruct _ blf, .byteLen => some blf
  | _, _ => none

def evalBuiltinLen (renv : RuntimeEnv) (c : Var) (isByte : Bool) : Option Nat :=
  match renv c, isByte with
  | some (.vArr elems), false => some elems.length
  | some (.vStr chars _), false => some chars.length
  | some (.vStr _ bytes), true => some bytes.length
  | some (.vBytes bytes), _ => some bytes.length
  | _, _ => none

/-- Concrete list element lookup returning `Option α`. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: tl, n + 1 => listGet? tl n

/-- Concrete list element update returning a new list of identical length. -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, n + 1, v => hd :: listSet tl n v

private theorem listGet?_some_of_lt {α : Type} :
    ∀ (xs : List α) (n : Nat), n < xs.length → ∃ a, listGet? xs n = some a
  | [], _, h => by cases h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: tl, n + 1, h => listGet?_some_of_lt tl n (Nat.lt_of_succ_lt_succ h)

private theorem listSet_length {α : Type} :
    ∀ (xs : List α) (n : Nat) (v : α), (listSet xs n v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: tl, n + 1, v => by simp [listSet, listSet_length tl n v]

private theorem listGet?_listSet_same {α : Type} :
    ∀ (xs : List α) (n : Nat) (v : α), n < xs.length → listGet? (listSet xs n v) n = some v
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, n + 1, v, h => listGet?_listSet_same tl n v (Nat.lt_of_succ_lt_succ h)

/-! ## Section 2: Guard Expressions, Conditions, and Scope-Aware Guard Facts -/

inductive GuardExpr where
  | intLit (k : Int)
  | var (x : Var)
  | addConst (e : GuardExpr) (c : Int)
  | lenOf (r : Var) (prop : LenProp)
  deriving DecidableEq, Repr

def evalExpr (renv : RuntimeEnv) (mconsts : ModConsts) : GuardExpr → Option Val
  | .intLit k => some (.vInt k)
  | .var x =>
      match renv x with
      | some v => some v
      | none => (mconsts x).map Val.vInt
  | .addConst e c =>
      match evalExpr renv mconsts e with
      | some (.vInt z) => some (.vInt (z + c))
      | _ => none
  | .lenOf r prop =>
      match renv r with
      | some v => (evalLenProp v prop).map Val.vInt
      | none => none

/-- Scope-aware constant evaluator (S37): refuses module constants shadowed in `tenv`. -/
def evalGuardConst (tenv : TyEnv) (mconsts : ModConsts) : GuardExpr → Option Int
  | .intLit k => some k
  | .var x =>
      match tenv x with
      | some _ => none
      | none => mconsts x
  | .addConst e c =>
      match evalGuardConst tenv mconsts e with
      | some k => some (k + c)
      | none => none
  | .lenOf _ _ => none

/-- Buggy pre-S37 constant evaluator: ignores lexical shadowing in `tenv`. -/
def evalGuardConstBuggy (mconsts : ModConsts) : GuardExpr → Option Int
  | .intLit k => some k
  | .var x => mconsts x
  | .addConst e c =>
      match evalGuardConstBuggy mconsts e with
      | some k => some (k + c)
      | none => none
  | .lenOf _ _ => none

/-- Peels nested `addConst` layers into `(baseExpr, totalOffset)`. -/
def peelOffset : GuardExpr → GuardExpr × Int
  | .addConst e c =>
      let (b, o) := peelOffset e
      (b, o + c)
  | e => (e, 0)

inductive GuardFact where
  | loBound (x : Var) (lo : Int)
  | hiBound (x : Var) (hi : Int)
  | ltMargin (x c : Var) (isByte : Bool) (margin : Int)
  | minLen (c : Var) (isByte : Bool) (k : Nat)
  | lenAlias (n c : Var) (isByte : Bool) (loff : Int)
  | affAlias (j x : Var) (off : Int)
  | eqConst (x : Var) (k : Int)
  deriving DecidableEq, Repr

abbrev GuardFacts := List GuardFact

/-- Returns `true` iff `f` depends on variable `x` (either as index, container, or alias). -/
def factMentions (x : Var) : GuardFact → Bool
  | .loBound y _ => y == x
  | .hiBound y _ => y == x
  | .ltMargin y c _ _ => y == x || c == x
  | .minLen c _ _ => c == x
  | .lenAlias n c _ _ => n == x || c == x
  | .affAlias j y _ => j == x || y == x
  | .eqConst y _ => y == x

/-- Removes every guard fact mentioning `x` upon rebinding or shadowing `x`. -/
def invalidateVar (x : Var) (gf : GuardFacts) : GuardFacts :=
  gf.filter (fun f => !factMentions x f)

/-- Iteratively invalidates a list of shadowed/rebound variables. -/
def invalidateVars (xs : List Var) (gf : GuardFacts) : GuardFacts :=
  xs.foldl (fun acc x => invalidateVar x acc) gf

/-- Scope transition invalidating facts for local, block, pattern, lambda, or loop rebinds. -/
def enterShadowScope (_kind : BindKind) (shadowed : List Var) (gf : GuardFacts) : GuardFacts :=
  invalidateVars shadowed gf

/-- Semantic validity of an individual guard fact in runtime environment `renv`. -/
def factHolds (renv : RuntimeEnv) : GuardFact → Prop
  | .loBound x lo => ∃ z, renv x = some (.vInt z) ∧ lo ≤ z
  | .hiBound x hi => ∃ z, renv x = some (.vInt z) ∧ z ≤ hi
  | .ltMargin x c isByte margin =>
      ∃ z n, renv x = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some n ∧ z + margin < (n : Int)
  | .minLen c isByte k =>
      ∃ n, evalBuiltinLen renv c isByte = some n ∧ k ≤ n
  | .lenAlias n c isByte loff =>
      ∃ z m, renv n = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some m ∧ z = (m : Int) + loff
  | .affAlias j x off =>
      ∃ zj zx, renv j = some (.vInt zj) ∧ renv x = some (.vInt zx) ∧ zj = zx + off
  | .eqConst x k => renv x = some (.vInt k)

def FactsSound (renv : RuntimeEnv) (gf : GuardFacts) : Prop :=
  ∀ f ∈ gf, factHolds renv f

/-- Safe `.len`/`.byte_len` non-negativity recording (S37): requires built-in receiver type. -/
def recordLenAssign (tenv : TyEnv) (gf : GuardFacts) (dst r : Var) (prop : LenProp) : GuardFacts :=
  let gf1 := invalidateVar dst gf
  match tenv r with
  | some ty => if isBuiltinLenRecv ty prop then .loBound dst 0 :: gf1 else gf1
  | none => gf1

/-- Safe `n = c.len + loff` alias recording (S22/S37): invalidates `n` first, requires `n ≠ c`. -/
def recordLenAlias (tenv : TyEnv) (gf : GuardFacts) (n c : Var) (isByte : Bool) (loff : Int) : GuardFacts :=
  let gf1 := invalidateVar n gf
  if n == c then gf1
  else
    match tenv c with
    | some ty =>
        if isBuiltinLenRecv ty (containerLenProp isByte) then
          .lenAlias n c isByte loff :: gf1
        else gf1
    | none => gf1

/-- Safe `j = x + off` affine alias recording (S22/S37): invalidates `j` first, requires `j ≠ x`. -/
def recordAffineAlias (tenv : TyEnv) (gf : GuardFacts) (j x : Var) (off : Int) : GuardFacts :=
  let gf1 := invalidateVar j gf
  if j == x then gf1
  else
    match tenv x with
    | some .tInt => .affAlias j x off :: gf1
    | _ => gf1

/-- Buggy pre-S37 `.len`/`.byte_len` recording: assumes any `.len`/`.byte_len` is `>= 0`. -/
def recordLenAssignBuggy (gf : GuardFacts) (dst : Var) : GuardFacts :=
  .loBound dst 0 :: gf

/-- Looks up an existing `lenAlias` fact for variable `n`. -/
def findLenAlias (n : Var) : GuardFacts → Option (Var × Bool × Int)
  | [] => none
  | .lenAlias n' c isByte loff :: rest =>
      if n' == n then some (c, isByte, loff) else findLenAlias n rest
  | _ :: rest => findLenAlias n rest

/-- Looks up an existing `affAlias` fact for variable `j`. -/
def findAffAlias (j : Var) : GuardFacts → Option (Var × Int)
  | [] => none
  | .affAlias j' x off :: rest =>
      if j' == j then some (x, off) else findAffAlias j rest
  | _ :: rest => findAffAlias j rest

inductive GuardCond where
  | geConst (x : Var) (c : Int)
  | leConst (x : Var) (c : Int)
  | ltRecvLenOff (x : Var) (off : Int) (c : Var) (isByte : Bool)
  | ltAliasLen (x : Var) (aliasVar : Var)
  | lenGeConst (c : Var) (isByte : Bool) (k : Nat)
  | eqExpr (x : Var) (rhs : GuardExpr)
  | notC (a : GuardCond)
  | andC (a b : GuardCond)
  | orC (a b : GuardCond)
  deriving DecidableEq, Repr

/-- Concrete boolean evaluation of a guard condition. -/
def evalCond (renv : RuntimeEnv) (mconsts : ModConsts) : GuardCond → Bool
  | .geConst x c =>
      match renv x with
      | some (.vInt z) => decide (c ≤ z)
      | _ => false
  | .leConst x c =>
      match renv x with
      | some (.vInt z) => decide (z ≤ c)
      | _ => false
  | .ltRecvLenOff x off c isByte =>
      match renv x, evalBuiltinLen renv c isByte with
      | some (.vInt z), some n => decide (z + off < (n : Int))
      | _, _ => false
  | .ltAliasLen x aliasVar =>
      match renv x, renv aliasVar with
      | some (.vInt zx), some (.vInt zn) => decide (zx < zn)
      | _, _ => false
  | .lenGeConst c isByte k =>
      match evalBuiltinLen renv c isByte with
      | some n => decide (k ≤ n)
      | none => false
  | .eqExpr x rhs =>
      match renv x, evalExpr renv mconsts rhs with
      | some (.vInt z1), some (.vInt z2) => decide (z1 = z2)
      | _, _ => false
  | .notC a => !evalCond renv mconsts a
  | .andC a b => evalCond renv mconsts a && evalCond renv mconsts b
  | .orC a b => evalCond renv mconsts a || evalCond renv mconsts b

/-- Polarity-aware conditional guard refinement matching `add_guard_facts_for_cond`.
    `pol = false` refines the `then` branch (`cond = true`);
    `pol = true` refines the `else` branch (`cond = false`). -/
def addCondGuard (tenv : TyEnv) (mconsts : ModConsts) : GuardCond → Bool → GuardFacts → GuardFacts
  | .notC a, pol, gf => addCondGuard tenv mconsts a (!pol) gf
  | .andC a b, false, gf => addCondGuard tenv mconsts b false (addCondGuard tenv mconsts a false gf)
  | .andC _ _, true, gf => gf
  | .orC a b, true, gf => addCondGuard tenv mconsts b true (addCondGuard tenv mconsts a true gf)
  | .orC _ _, false, gf => gf
  | .geConst x c, false, gf =>
      match tenv x with
      | some .tInt => .loBound x c :: gf
      | _ => gf
  | .geConst x c, true, gf =>
      match tenv x with
      | some .tInt => .hiBound x (c - 1) :: gf
      | _ => gf
  | .leConst x c, false, gf =>
      match tenv x with
      | some .tInt => .hiBound x c :: gf
      | _ => gf
  | .leConst x c, true, gf =>
      match tenv x with
      | some .tInt => .loBound x (c + 1) :: gf
      | _ => gf
  | .ltRecvLenOff x off c isByte, false, gf =>
      match tenv x, tenv c with
      | some .tInt, some ty =>
          if isBuiltinLenRecv ty (containerLenProp isByte) then
            .ltMargin x c isByte off :: gf
          else gf
      | _, _ => gf
  | .ltRecvLenOff _ _ _ _, true, gf => gf
  | .ltAliasLen x aliasVar, false, gf =>
      match tenv x, findLenAlias aliasVar gf with
      | some .tInt, some (c, isByte, loff) => .ltMargin x c isByte (-loff) :: gf
      | _, _ => gf
  | .ltAliasLen _ _, true, gf => gf
  | .lenGeConst c isByte k, false, gf =>
      match tenv c with
      | some ty =>
          if isBuiltinLenRecv ty (containerLenProp isByte) then .minLen c isByte k :: gf else gf
      | none => gf
  | .lenGeConst _ _ _, true, gf => gf
  | .eqExpr x rhs, false, gf =>
      match tenv x, evalGuardConst tenv mconsts rhs with
      | some .tInt, some k => .eqConst x k :: gf
      | _, _ => gf
  | .eqExpr _ _, true, gf => gf

/-- Loop-header guard refinement matching `add_loop_guard_facts` in `lower_guard_facts.zed`. -/
def addLoopGuardFacts (tenv : TyEnv) (mconsts : ModConsts) (stepVar : Var)
    (whileCond : Option GuardCond) (gf : GuardFacts) : GuardFacts :=
  let gf1 :=
    match tenv stepVar with
    | some .tInt => .loBound stepVar 0 :: gf
    | _ => gf
  match whileCond with
  | none => gf1
  | some wc => addCondGuard tenv mconsts wc false gf1

/-! ## Section 3: Guard Queries and Checked vs. Elided Container Operations -/

def hasMinLenAbove (c : Var) (isByte : Bool) (k : Int) (gf : GuardFacts) : Bool :=
  gf.any fun
    | .minLen c' b' n => c' == c && b' == isByte && decide (0 ≤ k ∧ k < (n : Int))
    | _ => false

def hasLoGeOffset (x : Var) (off : Int) (gf : GuardFacts) : Bool :=
  gf.any fun
    | .loBound y lo => y == x && decide (0 ≤ lo + off)
    | _ => false

def hasHiLtMinLen (x c : Var) (isByte : Bool) (off : Int) (gf : GuardFacts) : Bool :=
  gf.any fun
    | .hiBound y hi =>
        y == x && gf.any fun
          | .minLen c' b' n => c' == c && b' == isByte && decide (hi + off < (n : Int))
          | _ => false
    | _ => false

def hasLtMarginCovering (x c : Var) (isByte : Bool) (off : Int) (gf : GuardFacts) : Bool :=
  gf.any fun
    | .ltMargin y c' b' margin =>
        y == x && c' == c && b' == isByte && decide (off ≤ margin)
    | _ => false

def checkBaseOffsetGuarded (gf : GuardFacts) (c : Var) (x : Var) (off : Int) (isByte : Bool) : Bool :=
  (hasLoGeOffset x off gf && hasLtMarginCovering x c isByte off gf) ||
  (hasLoGeOffset x off gf && hasHiLtMinLen x c isByte off gf) ||
  gf.any fun
    | .eqConst y k => y == x && hasMinLenAbove c isByte (k + off) gf
    | _ => false

/-- Core S37+S22 array/string/bytes index guard check matching `is_arr_idx_guarded_core`. -/
def isIndexGuarded (tenv : TyEnv) (mconsts : ModConsts) (gf : GuardFacts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalGuardConst tenv mconsts ix with
  | some k => hasMinLenAbove c isByte k gf
  | none =>
      let (baseE, off) := peelOffset ix
      match baseE with
      | .var x =>
          checkBaseOffsetGuarded gf c x off isByte ||
          match findAffAlias x gf with
          | some (bx, aoff) => checkBaseOffsetGuarded gf c bx (aoff + off) isByte
          | none => false
      | _ => false

/-- S22 method guard check matching `is_method_idx_guarded` for `.get`, `.set`, `.char_at`, `.byte_at`. -/
def isMethodIdxGuarded (tenv : TyEnv) (mconsts : ModConsts) (gf : GuardFacts)
    (c : Var) (ix : GuardExpr) (m : MethodKind) : Bool :=
  match tenv c, m with
  | some .tArr, .mSet => isIndexGuarded tenv mconsts gf c ix false
  | some .tArr, .mGet => isIndexGuarded tenv mconsts gf c ix false
  | some .tStr, .mCharAt => isIndexGuarded tenv mconsts gf c ix false
  | some .tStr, .mByteAt => isIndexGuarded tenv mconsts gf c ix true
  | some .tBytes, .mByteAt => isIndexGuarded tenv mconsts gf c ix false
  | _, _ => false

/-- Buggy pre-S37 constant-index guard check ignoring lexical shadowing. -/
def isIndexGuardedBuggyShadowedConst (mconsts : ModConsts) (gf : GuardFacts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalGuardConstBuggy mconsts ix with
  | some k => hasMinLenAbove c isByte k gf
  | none => false

/-- Runtime bounds predicate (`0 <= z < len`). -/
def safeIndexCheck (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Bool :=
  match evalBuiltinLen renv c isByte, evalExpr renv mconsts ix with
  | some n, some (.vInt z) => decide (0 ≤ z ∧ z < (n : Int))
  | _, _ => false

/-- Checked container read returning `IndexResult Int` (models `T | #outOfBounds`). -/
def evalCheckedRead (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : IndexResult Int :=
  match renv c, evalExpr renv mconsts ix with
  | some (.vArr elems), some (.vInt z) =>
      if isByte then .outOfBounds
      else if 0 ≤ z ∧ z < (elems.length : Int) then
        match listGet? elems z.toNat with
        | some v => .ok v
        | none => .outOfBounds
      else .outOfBounds
  | some (.vStr chars bytes), some (.vInt z) =>
      let src := if isByte then bytes else chars
      if 0 ≤ z ∧ z < (src.length : Int) then
        match listGet? src z.toNat with
        | some v => .ok (v : Int)
        | none => .outOfBounds
      else .outOfBounds
  | some (.vBytes bytes), some (.vInt z) =>
      if 0 ≤ z ∧ z < (bytes.length : Int) then
        match listGet? bytes z.toNat with
        | some v => .ok (v : Int)
        | none => .outOfBounds
      else .outOfBounds
  | _, _ => .outOfBounds

/-- Elided total container read when `isIndexGuarded` certifies bounds (no `#outOfBounds` branch). -/
def evalElidedRead (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (isByte : Bool) : Int :=
  match renv c, evalExpr renv mconsts ix with
  | some (.vArr elems), some (.vInt z) =>
      match listGet? elems z.toNat with | some v => v | none => 0
  | some (.vStr chars bytes), some (.vInt z) =>
      let src := if isByte then bytes else chars
      match listGet? src z.toNat with | some v => (v : Int) | none => 0
  | some (.vBytes bytes), some (.vInt z) =>
      match listGet? bytes z.toNat with | some v => (v : Int) | none => 0
  | _, _ => 0

/-- Checked `xs.set(ix, newVal)` returning `IndexResult (List Int)` (`[int] | #outOfBounds`). -/
def evalCheckedArraySet (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (newVal : Int) : IndexResult (List Int) :=
  match renv c, evalExpr renv mconsts ix with
  | some (.vArr elems), some (.vInt z) =>
      if 0 ≤ z ∧ z < (elems.length : Int) then
        .ok (listSet elems z.toNat newVal)
      else .outOfBounds
  | _, _ => .outOfBounds

/-- Elided total `xs.set(ix, newVal)` without `#outOfBounds` wrapper. -/
def evalElidedArraySet (renv : RuntimeEnv) (mconsts : ModConsts)
    (c : Var) (ix : GuardExpr) (newVal : Int) : List Int :=
  match renv c, evalExpr renv mconsts ix with
  | some (.vArr elems), some (.vInt z) => listSet elems z.toNat newVal
  | _, _ => []

/-! ## Section 4: Environment, Built-In Receiver & Constant-Evaluation Theorems (S37) -/

/-- Theorem 1: Rebinding a variable with a type-matching value preserves `EnvWellTyped`. -/
theorem envBind_wellTyped {renv : RuntimeEnv} {tenv : TyEnv} (x : Var) {v : Val} {ty : RecvTy}
    (hwt : EnvWellTyped renv tenv) (hv : valMatchesTy v ty = true) :
    EnvWellTyped (envBind renv x v) (envBind tenv x ty) := by
  intro y
  simp only [envBind]
  by_cases hyx : (y == x) = true
  · simp [hyx, hv]
  · simp [hyx]; exact hwt y

/-- Theorem 2: Distinct variable lookups are unaffected by `envBind`. -/
theorem envBind_ne {α : Type} (env : Var → Option α) (x y : Var) (v : α) (hne : y ≠ x) :
    envBind env x v y = env y := by
  simp [envBind, beq_false_of_ne hne]

/-- Theorem 3: `.len` and `.byte_len` on built-in receivers are always non-negative (S37). -/
theorem builtin_len_prop_nonneg {renv : RuntimeEnv} {tenv : TyEnv} {r : Var}
    {ty : RecvTy} {prop : LenProp} {v : Val} {z : Int}
    (hwt : EnvWellTyped renv tenv) (hty : tenv r = some ty) (hrv : renv r = some v)
    (hbi : isBuiltinLenRecv ty prop = true) (heval : evalLenProp v prop = some z) :
    0 ≤ z := by
  have hmatch := hwt r
  rw [hrv, hty] at hmatch
  cases ty <;> cases prop <;> simp [isBuiltinLenRecv] at hbi <;>
    cases v <;> simp [valMatchesTy] at hmatch <;> simp [evalLenProp] at heval <;>
    subst heval <;> omega

/-- Theorem 4: Scope-aware constant evaluation is sound and refuses shadowed module constants (S37). -/
theorem evalGuardConst_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} :
    ∀ {e : GuardExpr} {k : Int},
      EnvWellTyped renv tenv →
      evalGuardConst tenv mconsts e = some k →
      evalExpr renv mconsts e = some (.vInt k)
  | .intLit z, k, _, hc => by
      simp [evalGuardConst] at hc; subst hc; rfl
  | .var x, k, hwt, hc => by
      simp only [evalGuardConst] at hc
      cases htx : tenv x with
      | some ty => rw [htx] at hc; cases hc
      | none =>
          rw [htx] at hc
          have hrx : renv x = none := by
            have h := hwt x; rw [htx] at h
            cases hrx0 : renv x with
            | none => rfl
            | some v => rw [hrx0] at h; exact False.elim h
          simp [evalExpr, hrx, hc]
  | .addConst e c, k, hwt, hc => by
      simp only [evalGuardConst] at hc
      cases hsub : evalGuardConst tenv mconsts e with
      | none => rw [hsub] at hc; cases hc
      | some k0 =>
          rw [hsub] at hc; cases hc
          have ih := evalGuardConst_sound hwt hsub
          simp [evalExpr, ih]
  | .lenOf _ _, _, _, hc => by
      simp [evalGuardConst] at hc

/-- Theorem 5: Any locally shadowed variable is unconditionally rejected by `evalGuardConst`. -/
theorem evalGuardConst_shadowed_none {tenv : TyEnv} {mconsts : ModConsts} {x : Var} {ty : RecvTy}
    (htx : tenv x = some ty) :
    evalGuardConst tenv mconsts (.var x) = none := by
  simp [evalGuardConst, htx]

/-- Helper: `peelOffset` preserves integer evaluation semantics. -/
private theorem peelOffset_eval {renv : RuntimeEnv} {mconsts : ModConsts} :
    ∀ (e : GuardExpr) (baseE : GuardExpr) (off : Int) (zb : Int),
      peelOffset e = (baseE, off) →
      evalExpr renv mconsts baseE = some (.vInt zb) →
      evalExpr renv mconsts e = some (.vInt (zb + off))
  | .intLit k, baseE, off, zb, hp, hev => by
      simp [peelOffset] at hp; rcases hp with ⟨rfl, rfl⟩
      simp [evalExpr] at hev; subst hev; simp [evalExpr]
  | .var x, baseE, off, zb, hp, hev => by
      simp [peelOffset] at hp; rcases hp with ⟨rfl, rfl⟩
      simp [hev]
  | .lenOf r p, baseE, off, zb, hp, hev => by
      simp [peelOffset] at hp; rcases hp with ⟨rfl, rfl⟩
      simp [hev]
  | .addConst inner c, baseE, off, zb, hp, hev => by
      simp only [peelOffset] at hp
      cases hsub : peelOffset inner with
      | mk b0 o0 =>
          rw [hsub] at hp; cases hp
          have ih := peelOffset_eval inner b0 o0 zb hsub hev
          simp [evalExpr, ih, Int.add_assoc]

/-! ## Section 5: Lexical Shadowing Invalidation & Scope Nesting Theorems (S37) -/

private theorem evalBuiltinLen_envBind_ne (renv : RuntimeEnv) (x c : Var) (v : Val)
    (isByte : Bool) (hne : c ≠ x) :
    evalBuiltinLen (envBind renv x v) c isByte = evalBuiltinLen renv c isByte := by
  simp [evalBuiltinLen, envBind_ne renv x c v hne]

private theorem factHolds_envBind_of_not_mentions {renv : RuntimeEnv} {x : Var} {v : Val}
    {f : GuardFact} (hnm : factMentions x f = false) (hf : factHolds renv f) :
    factHolds (envBind renv x v) f := by
  cases f with
  | loBound y lo =>
      have hne : y ≠ x := by simpa [factMentions] using hnm
      rcases hf with ⟨z, hz, hge⟩
      exact ⟨z, by rw [envBind_ne renv x y v hne]; exact hz, hge⟩
  | hiBound y hi =>
      have hne : y ≠ x := by simpa [factMentions] using hnm
      rcases hf with ⟨z, hz, hle⟩
      exact ⟨z, by rw [envBind_ne renv x y v hne]; exact hz, hle⟩
  | ltMargin y c isByte margin =>
      simp only [factMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
      rcases hf with ⟨z, n, hz, hlen, hlt⟩
      exact ⟨z, n, by rw [envBind_ne renv x y v hnm.1]; exact hz,
        by rw [evalBuiltinLen_envBind_ne renv x c v isByte hnm.2]; exact hlen, hlt⟩
  | minLen c isByte k =>
      have hne : c ≠ x := by simpa [factMentions] using hnm
      rcases hf with ⟨n, hlen, hle⟩
      exact ⟨n, by rw [evalBuiltinLen_envBind_ne renv x c v isByte hne]; exact hlen, hle⟩
  | lenAlias n c isByte loff =>
      simp only [factMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
      rcases hf with ⟨z, m, hz, hlen, heq⟩
      exact ⟨z, m, by rw [envBind_ne renv x n v hnm.1]; exact hz,
        by rw [evalBuiltinLen_envBind_ne renv x c v isByte hnm.2]; exact hlen, heq⟩
  | affAlias j y off =>
      simp only [factMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnm
      rcases hf with ⟨zj, zy, hj, hy, heq⟩
      exact ⟨zj, zy, by rw [envBind_ne renv x j v hnm.1]; exact hj,
        by rw [envBind_ne renv x y v hnm.2]; exact hy, heq⟩
  | eqConst y k =>
      have hne : y ≠ x := by simpa [factMentions] using hnm
      simpa [factHolds, envBind_ne renv x y v hne] using hf

/-- Theorem 6: Invalidating a rebound/shadowed variable preserves soundness under arbitrary rebinding. -/
theorem invalidateVar_preserves_sound {renv : RuntimeEnv} {gf : GuardFacts}
    (x : Var) (v : Val) (hs : FactsSound renv gf) :
    FactsSound (envBind renv x v) (invalidateVar x gf) := by
  intro f hf
  simp only [invalidateVar, List.mem_filter, Bool.not_eq_true'] at hf
  exact factHolds_envBind_of_not_mentions hf.2 (hs f hf.1)

/-- Theorem 7: No guard fact mentioning `x` survives `invalidateVar x gf`. -/
theorem invalidateVar_removes_mentions (x : Var) (gf : GuardFacts) :
    ∀ f ∈ invalidateVar x gf, factMentions x f = false := by
  intro f hf
  simp only [invalidateVar, List.mem_filter, Bool.not_eq_true'] at hf
  exact hf.2

/-- Theorem 8: Guard facts not mentioning `x` are preserved intact (zero spurious invalidation). -/
theorem invalidateVar_keeps_disjoint (x : Var) (gf : GuardFacts) (f : GuardFact)
    (hmem : f ∈ gf) (hdisj : factMentions x f = false) :
    f ∈ invalidateVar x gf := by
  simp only [invalidateVar, List.mem_filter, Bool.not_eq_true']
  exact ⟨hmem, hdisj⟩

/-- Theorem 9: `invalidateVar` is idempotent. -/
theorem invalidateVar_idempotent (x : Var) (gf : GuardFacts) :
    invalidateVar x (invalidateVar x gf) = invalidateVar x gf := by
  induction gf with
  | nil => rfl
  | cons hd tl ih =>
      simp only [invalidateVar, List.filter] at ih ⊢
      cases hm : factMentions x hd with
      | true => simp [ih]
      | false => simp [hm, ih]

/-- Theorem 10: `invalidateVar` commutes across distinct or equal variables. -/
theorem invalidateVar_comm (x y : Var) (gf : GuardFacts) :
    invalidateVar x (invalidateVar y gf) = invalidateVar y (invalidateVar x gf) := by
  induction gf with
  | nil => rfl
  | cons hd tl ih =>
      simp only [invalidateVar, List.filter] at ih ⊢
      cases hx : factMentions x hd <;> cases hy : factMentions y hd <;> simp [hx, hy, ih]

/-- Theorem 11: Rebinding index variable `i` invalidates `i + off < xs.len`. -/
theorem rebind_index_invalidates_ltMargin (i xs : Var) (isByte : Bool) (margin : Int)
    (gf : GuardFacts) :
    GuardFact.ltMargin i xs isByte margin ∉ invalidateVar i gf := by
  intro hmem
  have hnm := invalidateVar_removes_mentions i gf _ hmem
  simp [factMentions] at hnm

/-- Theorem 12: Rebinding container variable `xs` invalidates both `i + off < xs.len` and `xs.len >= k`. -/
theorem rebind_container_invalidates_bounds (i xs : Var) (isByte : Bool) (margin : Int) (k : Nat)
    (gf : GuardFacts) :
    GuardFact.ltMargin i xs isByte margin ∉ invalidateVar xs gf ∧
    GuardFact.minLen xs isByte k ∉ invalidateVar xs gf := by
  constructor
  · intro hmem
    have hnm := invalidateVar_removes_mentions xs gf _ hmem
    simp [factMentions] at hnm
  · intro hmem
    have hnm := invalidateVar_removes_mentions xs gf _ hmem
    simp [factMentions] at hnm

/-- Theorem 13: Multi-variable lexical shadowing (block, pattern, lambda, local) preserves soundness. -/
theorem enterShadowScope_preserves_sound (kind : BindKind) :
    ∀ (bindings : List (Var × Val)) (renv : RuntimeEnv) (gf : GuardFacts),
      FactsSound renv gf →
      FactsSound (envBindList renv bindings) (enterShadowScope kind (bindings.map Prod.fst) gf) := by
  intro bindings
  induction bindings with
  | nil => intro _ _ hs; exact hs
  | cons hd tl ih =>
      intro renv gf hs
      rcases hd with ⟨x, v⟩
      simpa [enterShadowScope, invalidateVars, envBindList] using
        ih (envBind renv x v) (invalidateVar x gf) (invalidateVar_preserves_sound x v hs)

/-- Theorem 14: Entering an inner shadowing block and exiting restores the outer environment and soundness. -/
theorem block_shadow_exit_restores_outer_sound
    {outerRenv : RuntimeEnv} {outerGf : GuardFacts}
    (shadowed : List (Var × Val))
    (hOuter : FactsSound outerRenv outerGf) :
    FactsSound (envBindList outerRenv shadowed)
      (enterShadowScope .blockShadow (shadowed.map Prod.fst) outerGf) ∧
    FactsSound outerRenv outerGf :=
  ⟨enterShadowScope_preserves_sound .blockShadow shadowed outerRenv outerGf hOuter, hOuter⟩

private theorem factsSound_cons {renv : RuntimeEnv} {f : GuardFact} {gf : GuardFacts}
    (hf : factHolds renv f) (hs : FactsSound renv gf) : FactsSound renv (f :: gf) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hmem
  · exact hf
  · exact hs g hmem

/-- Theorem 15: Safe `.len`/`.byte_len` assignment recording preserves soundness (S37). -/
theorem recordLenAssign_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {gf : GuardFacts}
    {dst r : Var} {prop : LenProp} {rv : Val} {z : Int}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hrv : renv r = some rv) (heval : evalLenProp rv prop = some z) :
    FactsSound (envBind renv dst (.vInt z)) (recordLenAssign tenv gf dst r prop) := by
  have hbase := invalidateVar_preserves_sound dst (.vInt z) hs
  simp only [recordLenAssign]
  cases htr : tenv r with
  | none => exact hbase
  | some ty =>
      cases hbi : isBuiltinLenRecv ty prop with
      | false => simpa [hbi] using hbase
      | true =>
          simp only [hbi, ite_true]
          exact factsSound_cons
            ⟨z, by simp [envBind], builtin_len_prop_nonneg hwt htr hrv hbi heval⟩ hbase

/-- Theorem 16: Safe `n = c.len + loff` alias recording preserves soundness. -/
theorem recordLenAlias_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {gf : GuardFacts}
    {n c : Var} {isByte : Bool} {loff : Int} {m : Nat}
    (hs : FactsSound renv gf) (hlen : evalBuiltinLen renv c isByte = some m) :
    FactsSound (envBind renv n (.vInt ((m : Int) + loff)))
      (recordLenAlias tenv gf n c isByte loff) := by
  have hbase := invalidateVar_preserves_sound n (.vInt ((m : Int) + loff)) hs
  simp only [recordLenAlias]
  by_cases hnc : (n == c) = true
  · simp [hnc]; exact hbase
  · simp only [hnc]
    have hne : c ≠ n := by
      intro h; subst h; simp at hnc
    cases htc : tenv c with
    | none => exact hbase
    | some ty =>
        cases hbi : isBuiltinLenRecv ty (containerLenProp isByte) with
        | false => simpa [hbi] using hbase
        | true =>
            simp only [hbi, ite_true]
            apply factsSound_cons _ hbase
            exact ⟨(m : Int) + loff, m, by simp [envBind],
              by rw [evalBuiltinLen_envBind_ne renv n c _ isByte hne]; exact hlen, rfl⟩

/-- Theorem 17: Safe `j = x + off` affine alias recording preserves soundness. -/
theorem recordAffineAlias_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {gf : GuardFacts}
    {j x : Var} {off zx : Int}
    (hs : FactsSound renv gf) (hrx : renv x = some (.vInt zx)) :
    FactsSound (envBind renv j (.vInt (zx + off)))
      (recordAffineAlias tenv gf j x off) := by
  have hbase := invalidateVar_preserves_sound j (.vInt (zx + off)) hs
  simp only [recordAffineAlias]
  by_cases hjx : (j == x) = true
  · simp [hjx]; exact hbase
  · have hne : x ≠ j := by
      intro h; subst h; simp at hjx
    have hjxf : (j == x) = false := beq_false_of_ne (Ne.symm hne)
    simp only [hjxf, Bool.false_eq_true, ↓reduceIte]
    split
    · apply factsSound_cons _ hbase
      exact ⟨zx + off, zx, by simp [envBind],
        by rw [envBind_ne renv j x _ hne]; exact hrx, rfl⟩
    · exact hbase

/-! ## Section 6: Polarity-Aware Conditional Guard Refinement (S37 & S22) -/

private theorem findLenAlias_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {n c : Var} {isByte : Bool} {loff : Int}
    (hs : FactsSound renv gf) (hfind : findLenAlias n gf = some (c, isByte, loff)) :
    ∃ z m, renv n = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some m ∧ z = (m : Int) + loff := by
  induction gf with
  | nil => cases hfind
  | cons hd tl ih =>
      have htl : FactsSound renv tl := fun f hf => hs f (List.mem_cons_of_mem hd hf)
      cases hd with
      | lenAlias n' c' b' loff' =>
          simp only [findLenAlias] at hfind
          by_cases hnn : (n' == n) = true
          · simp only [hnn, ite_true, Option.some.injEq, Prod.mk.injEq] at hfind
            rcases hfind with ⟨rfl, rfl, rfl⟩
            have heq : n' = n := beq_iff_eq.mp hnn
            subst heq
            exact hs (.lenAlias n' c' b' loff') (List.mem_cons_self ..)
          · simp only [hnn] at hfind
            exact ih htl hfind
      | _ =>
          simp only [findLenAlias] at hfind
          exact ih htl hfind

private theorem findAffAlias_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {j x : Var} {off : Int}
    (hs : FactsSound renv gf) (hfind : findAffAlias j gf = some (x, off)) :
    ∃ zj zx, renv j = some (.vInt zj) ∧ renv x = some (.vInt zx) ∧ zj = zx + off := by
  induction gf with
  | nil => cases hfind
  | cons hd tl ih =>
      have htl : FactsSound renv tl := fun f hf => hs f (List.mem_cons_of_mem hd hf)
      cases hd with
      | affAlias j' x' off' =>
          simp only [findAffAlias] at hfind
          by_cases hjj : (j' == j) = true
          · simp only [hjj, ite_true, Option.some.injEq, Prod.mk.injEq] at hfind
            rcases hfind with ⟨rfl, rfl⟩
            have heq : j' = j := beq_iff_eq.mp hjj
            subst heq
            exact hs (.affAlias j' x' off') (List.mem_cons_self ..)
          · simp only [hjj] at hfind
            exact ih htl hfind
      | _ =>
          simp only [findAffAlias] at hfind
          exact ih htl hfind

/-- Theorem 18: Polarity-aware conditional guard refinement preserves `FactsSound`
    for both `then` (`pol = false`, `evalCond = true`) and `else` (`pol = true`, `evalCond = false`). -/
theorem addCondGuard_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} :
    ∀ (cond : GuardCond) (pol : Bool) (gf : GuardFacts),
      EnvWellTyped renv tenv →
      FactsSound renv gf →
      evalCond renv mconsts cond = !pol →
      FactsSound renv (addCondGuard tenv mconsts cond pol gf) := by
  intro cond
  induction cond with
  | notC a iha =>
      intro pol gf hwt hs hc
      simp only [addCondGuard]
      simp only [evalCond] at hc
      have ha : evalCond renv mconsts a = !(!pol) := by
        cases pol <;> cases h : evalCond renv mconsts a <;> simp [h] at hc ⊢
      exact iha (!pol) gf hwt hs ha
  | andC a b iha ihb =>
      intro pol gf hwt hs hc
      cases pol with
      | true => simpa [addCondGuard] using hs
      | false =>
          simp only [evalCond, Bool.not_false, Bool.and_eq_true] at hc
          simp only [addCondGuard]
          exact ihb false (addCondGuard tenv mconsts a false gf) hwt (iha false gf hwt hs hc.1) hc.2
  | orC a b iha ihb =>
      intro pol gf hwt hs hc
      cases pol with
      | false => simpa [addCondGuard] using hs
      | true =>
          simp only [evalCond, Bool.not_true, Bool.or_eq_false_iff] at hc
          simp only [addCondGuard]
          exact ihb true (addCondGuard tenv mconsts a true gf) hwt (iha true gf hwt hs hc.1) hc.2
  | geConst x c =>
      intro pol gf hwt hs hc
      cases pol with
      | false =>
          simp only [addCondGuard]; split
          · apply factsSound_cons _ hs
            simp only [evalCond, Bool.not_false] at hc; split at hc
            · next z hrx => exact ⟨z, hrx, of_decide_eq_true hc⟩
            · cases hc
          · exact hs
      | true =>
          simp only [addCondGuard]; split
          · next htx =>
            apply factsSound_cons _ hs
            have hm := hwt x; rw [htx] at hm
            cases hrx : renv x with
            | none => rw [hrx] at hm; exact False.elim hm
            | some v =>
                rw [hrx] at hm
                cases v with
                | vInt z =>
                    simp only [evalCond, hrx, Bool.not_true, decide_eq_false_iff_not] at hc
                    exact ⟨z, hrx, by omega⟩
                | _ => simp [valMatchesTy] at hm
          · exact hs
  | leConst x c =>
      intro pol gf hwt hs hc
      cases pol with
      | false =>
          simp only [addCondGuard]; split
          · apply factsSound_cons _ hs
            simp only [evalCond, Bool.not_false] at hc; split at hc
            · next z hrx => exact ⟨z, hrx, of_decide_eq_true hc⟩
            · cases hc
          · exact hs
      | true =>
          simp only [addCondGuard]; split
          · next htx =>
            apply factsSound_cons _ hs
            have hm := hwt x; rw [htx] at hm
            cases hrx : renv x with
            | none => rw [hrx] at hm; exact False.elim hm
            | some v =>
                rw [hrx] at hm
                cases v with
                | vInt z =>
                    simp only [evalCond, hrx, Bool.not_true, decide_eq_false_iff_not] at hc
                    exact ⟨z, hrx, by omega⟩
                | _ => simp [valMatchesTy] at hm
          · exact hs
  | ltRecvLenOff x off c isByte =>
      intro pol gf _ hs hc
      cases pol with
      | true => simpa [addCondGuard] using hs
      | false =>
          simp only [addCondGuard]; split
          · split
            · apply factsSound_cons _ hs
              simp only [evalCond, Bool.not_false] at hc; split at hc
              · next z n hrx hlen => exact ⟨z, n, hrx, hlen, of_decide_eq_true hc⟩
              · cases hc
            · exact hs
          · exact hs
  | ltAliasLen x aliasVar =>
      intro pol gf _ hs hc
      cases pol with
      | true => simpa [addCondGuard] using hs
      | false =>
          simp only [addCondGuard]; split
          · next c isByte loff _ hfind =>
            apply factsSound_cons _ hs
            rcases findLenAlias_sound hs hfind with ⟨zn, m, hrn, hlen, hzeq⟩
            simp only [evalCond, Bool.not_false, hrn] at hc; split at hc
            · next zx zn2 hrx hzn2 =>
              cases hzn2
              have hlt : zx < zn := of_decide_eq_true hc
              exact ⟨zx, m, hrx, hlen, by omega⟩
            · cases hc
          · exact hs
  | lenGeConst c isByte k =>
      intro pol gf _ hs hc
      cases pol with
      | true => simpa [addCondGuard] using hs
      | false =>
          simp only [addCondGuard]; split
          · split
            · apply factsSound_cons _ hs
              simp only [evalCond, Bool.not_false] at hc; split at hc
              · next n hlen => exact ⟨n, hlen, of_decide_eq_true hc⟩
              · cases hc
            · exact hs
          · exact hs
  | eqExpr x rhs =>
      intro pol gf hwt hs hc
      cases pol with
      | true => simpa [addCondGuard] using hs
      | false =>
          simp only [addCondGuard]; split
          · next k _ hrc =>
            apply factsSound_cons _ hs
            have hrhs := evalGuardConst_sound hwt hrc
            simp only [evalCond, Bool.not_false, hrhs] at hc; split at hc
            · next z1 z2 hrx h2 =>
              cases h2
              have hzk : z1 = k := of_decide_eq_true hc
              subst hzk
              exact hrx
            · cases hc
          · exact hs

/-- Theorem 19: De Morgan `else`-branch refinement of `!(i >= 0) || !(i < xs.len)` soundly
    establishes both `i >= 0` and `i < xs.len`. -/
theorem else_branch_or_deMorgan_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {x c : Var} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hElse : evalCond renv mconsts (.orC (.notC (.geConst x 0)) (.notC (.ltRecvLenOff x 0 c isByte))) = false) :
    FactsSound renv
      (addCondGuard tenv mconsts (.orC (.notC (.geConst x 0)) (.notC (.ltRecvLenOff x 0 c isByte))) true gf) :=
  addCondGuard_preserves_sound _ true gf hwt hs hElse

/-! ## Section 7: Loop-Header Guard Preservation (S22 / B10) -/

/-- Theorem 20: Loop-header guard refinement (`addLoopGuardFacts`) preserves soundness whenever
    the loop step variable is non-negative and the `while` condition (if any) evaluates to `true`. -/
theorem addLoopGuardFacts_preserves_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {stepVar : Var} {z : Int} {whileCond : Option GuardCond}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hstep : renv stepVar = some (.vInt z)) (hge0 : 0 ≤ z)
    (hwhile : ∀ wc, whileCond = some wc → evalCond renv mconsts wc = true) :
    FactsSound renv (addLoopGuardFacts tenv mconsts stepVar whileCond gf) := by
  have hs1 : FactsSound renv (match tenv stepVar with | some .tInt => .loBound stepVar 0 :: gf | _ => gf) := by
    split
    · exact factsSound_cons ⟨z, hstep, hge0⟩ hs
    · exact hs
  simp only [addLoopGuardFacts]
  cases whileCond with
  | none => exact hs1
  | some wc => exact addCondGuard_preserves_sound wc false _ hwt hs1 (hwhile wc rfl)

/-- Iterative loop step sequence starting at `initVal` and adding `delta t` at step `t`. -/
def iterStepVal (initVal : Int) (delta : Nat → Int) : Nat → Int
  | 0 => initVal
  | t + 1 => iterStepVal initVal delta t + delta t

/-- Theorem 21: Monotone non-decreasing loop induction — if `initVal >= 0` and every iteration's
    update satisfies `delta t >= 0`, then `iterStepVal initVal delta t >= 0` for every iteration `t`. -/
theorem monotone_step_nonneg_induction (initVal : Int) (delta : Nat → Int)
    (hinit : 0 ≤ initVal) (hmono : ∀ t, 0 ≤ delta t) :
    ∀ t, 0 ≤ iterStepVal initVal delta t := by
  intro t
  induction t with
  | zero => exact hinit
  | succ n ih =>
      simp only [iterStepVal]
      have hd := hmono n
      omega

/-- Theorem 22: Loop-header invariant preservation across arbitrary iteration `t` when `stepVar`
    is monotonically non-decreasing (`stepVar ≠ c`) and container `c` is not rebound in the loop. -/
theorem loop_invariant_container_preserves_guards
    {baseRenv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} {outerGf : GuardFacts}
    (stepVar : Var) (initVal : Int) (delta : Nat → Int) (whileCond : GuardCond)
    (hwt : EnvWellTyped baseRenv tenv)
    (hOuter : FactsSound baseRenv outerGf)
    (hinit : 0 ≤ initVal) (hmono : ∀ t, 0 ≤ delta t)
    (t : Nat)
    (hwhile : evalCond (envBind baseRenv stepVar (.vInt (iterStepVal initVal delta t))) mconsts whileCond = true) :
    let renvT := envBind baseRenv stepVar (.vInt (iterStepVal initVal delta t))
    let tenvT := envBind tenv stepVar .tInt
    FactsSound renvT
      (addLoopGuardFacts tenvT mconsts stepVar (some whileCond) (invalidateVar stepVar outerGf)) := by
  intro renvT tenvT
  have hwtT : EnvWellTyped renvT tenvT := envBind_wellTyped stepVar hwt rfl
  have hs0 : FactsSound renvT (invalidateVar stepVar outerGf) :=
    invalidateVar_preserves_sound stepVar (.vInt (iterStepVal initVal delta t)) hOuter
  have hstepVal : renvT stepVar = some (.vInt (iterStepVal initVal delta t)) := by
    simp [renvT, envBind]
  have hge0 : 0 ≤ iterStepVal initVal delta t :=
    monotone_step_nonneg_induction initVal delta hinit hmono t
  exact addLoopGuardFacts_preserves_sound hwtT hs0 hstepVal hge0 (fun wc hw => by cases hw; exact hwhile)

/-- Theorem 23: Rebinding a variable inside a loop body invalidates stale facts on that variable
    while preserving sound guard facts for any disjoint outer loop variable `outerVar`. -/
theorem loop_body_rebind_invalidates_safely
    {renv : RuntimeEnv} {gf : GuardFacts} {rebindVar outerVar outerArr : Var}
    {isByte : Bool} {margin : Int} {v : Val}
    (hs : FactsSound renv gf)
    (hOuterMem : GuardFact.ltMargin outerVar outerArr isByte margin ∈ gf)
    (hneIdx : outerVar ≠ rebindVar) (hneArr : outerArr ≠ rebindVar) :
    FactsSound (envBind renv rebindVar v) (enterShadowScope .loopBodyRebind [rebindVar] gf) ∧
    GuardFact.ltMargin outerVar outerArr isByte margin ∈ enterShadowScope .loopBodyRebind [rebindVar] gf := by
  refine ⟨?_, ?_⟩
  · simpa [enterShadowScope, invalidateVars] using invalidateVar_preserves_sound rebindVar v hs
  · simp only [enterShadowScope, invalidateVars, List.foldl]
    apply invalidateVar_keeps_disjoint rebindVar gf _ hOuterMem
    simp [factMentions, beq_false_of_ne hneIdx, beq_false_of_ne hneArr]

/-! ## Section 8: Exact `#outOfBounds` Elimination Soundness (S22) -/

private theorem hasMinLenAbove_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {c : Var} {isByte : Bool} {k : Int} (hs : FactsSound renv gf)
    (hm : hasMinLenAbove c isByte k gf = true) :
    ∃ n, evalBuiltinLen renv c isByte = some n ∧ 0 ≤ k ∧ k < (n : Int) := by
  simp only [hasMinLenAbove, List.any_eq_true] at hm
  rcases hm with ⟨f, hmem, hpred⟩
  cases f with
  | minLen c' b' m =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨⟨rfl, rfl⟩, hdec⟩
      have hbounds : 0 ≤ k ∧ k < (m : Int) := of_decide_eq_true hdec
      rcases hs (.minLen c' b' m) hmem with ⟨n, hlen, hmn⟩
      exact ⟨n, hlen, hbounds.1, by omega⟩
  | _ => cases hpred

private theorem hasLoGeOffset_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {x : Var} {off : Int} (hs : FactsSound renv gf)
    (hlo : hasLoGeOffset x off gf = true) :
    ∃ z, renv x = some (.vInt z) ∧ 0 ≤ z + off := by
  simp only [hasLoGeOffset, List.any_eq_true] at hlo
  rcases hlo with ⟨f, hmem, hpred⟩
  cases f with
  | loBound y lo =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨rfl, hdec⟩
      have h0 : 0 ≤ lo + off := of_decide_eq_true hdec
      rcases hs (.loBound y lo) hmem with ⟨z, hrx, hloz⟩
      exact ⟨z, hrx, by omega⟩
  | _ => cases hpred

private theorem hasHiLtMinLen_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {x c : Var} {isByte : Bool} {off : Int} (hs : FactsSound renv gf)
    (hhi : hasHiLtMinLen x c isByte off gf = true) :
    ∃ z n, renv x = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some n ∧ z + off < (n : Int) := by
  simp only [hasHiLtMinLen, List.any_eq_true] at hhi
  rcases hhi with ⟨f1, hm1, hp1⟩
  cases f1 with
  | hiBound y hi =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hp1
      rcases hp1 with ⟨rfl, f2, hm2, hp2⟩
      cases f2 with
      | minLen c' b' m =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hp2
          rcases hp2 with ⟨⟨rfl, rfl⟩, hdec⟩
          have hlt : hi + off < (m : Int) := of_decide_eq_true hdec
          rcases hs (.hiBound y hi) hm1 with ⟨z, hrx, hzhi⟩
          rcases hs (.minLen c' b' m) hm2 with ⟨n, hlen, hmn⟩
          exact ⟨z, n, hrx, hlen, by omega⟩
      | _ => cases hp2
  | _ => cases hp1

private theorem hasLtMarginCovering_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {x c : Var} {isByte : Bool} {off : Int} (hs : FactsSound renv gf)
    (hlt : hasLtMarginCovering x c isByte off gf = true) :
    ∃ z n, renv x = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some n ∧ z + off < (n : Int) := by
  simp only [hasLtMarginCovering, List.any_eq_true] at hlt
  rcases hlt with ⟨f, hmem, hpred⟩
  cases f with
  | ltMargin y c' b' margin =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hdec⟩
      have hoff : off ≤ margin := of_decide_eq_true hdec
      rcases hs (.ltMargin y c' b' margin) hmem with ⟨z, n, hrx, hlen, hzlt⟩
      exact ⟨z, n, hrx, hlen, by omega⟩
  | _ => cases hpred

private theorem checkBaseOffsetGuarded_sound {renv : RuntimeEnv} {gf : GuardFacts}
    {c x : Var} {off : Int} {isByte : Bool} (hs : FactsSound renv gf)
    (hchk : checkBaseOffsetGuarded gf c x off isByte = true) :
    ∃ z n, renv x = some (.vInt z) ∧ evalBuiltinLen renv c isByte = some n ∧
      0 ≤ z + off ∧ z + off < (n : Int) := by
  simp only [checkBaseOffsetGuarded, Bool.or_eq_true, Bool.and_eq_true] at hchk
  rcases hchk with (⟨hlo, hlt⟩ | ⟨hlo, hhi⟩) | heqC
  · rcases hasLoGeOffset_sound hs hlo with ⟨z1, hrx1, hge0⟩
    rcases hasLtMarginCovering_sound hs hlt with ⟨z2, n, hrx2, hlen, hzn⟩
    rw [hrx1] at hrx2; cases hrx2
    exact ⟨z1, n, hrx1, hlen, hge0, hzn⟩
  · rcases hasLoGeOffset_sound hs hlo with ⟨z1, hrx1, hge0⟩
    rcases hasHiLtMinLen_sound hs hhi with ⟨z2, n, hrx2, hlen, hzn⟩
    rw [hrx1] at hrx2; cases hrx2
    exact ⟨z1, n, hrx1, hlen, hge0, hzn⟩
  · simp only [List.any_eq_true] at heqC
    rcases heqC with ⟨f, hmem, hpred⟩
    cases f with
    | eqConst y k =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        rcases hpred with ⟨rfl, hm⟩
        have hrx : renv y = some (.vInt k) := hs (.eqConst y k) hmem
        rcases hasMinLenAbove_sound hs hm with ⟨n, hlen, hge0, hlt⟩
        exact ⟨k, n, hrx, hlen, hge0, hlt⟩
    | _ => cases hpred

/-- Theorem 24: Any index certified by `isIndexGuarded` is guaranteed strictly in-bounds (`0 <= z < n`). -/
theorem isIndexGuarded_implies_in_bounds {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isIndexGuarded tenv mconsts gf c ix isByte = true) :
    ∃ z n, evalExpr renv mconsts ix = some (.vInt z) ∧
      evalBuiltinLen renv c isByte = some n ∧ 0 ≤ z ∧ z < (n : Int) := by
  simp only [isIndexGuarded] at hg
  cases hc : evalGuardConst tenv mconsts ix with
  | some k =>
      rw [hc] at hg
      have hev := evalGuardConst_sound hwt hc
      rcases hasMinLenAbove_sound hs hg with ⟨n, hlen, hge0, hlt⟩
      exact ⟨k, n, hev, hlen, hge0, hlt⟩
  | none =>
      rw [hc] at hg
      cases hp : peelOffset ix with
      | mk baseE off =>
          rw [hp] at hg
          cases baseE with
          | var x =>
              simp only [Bool.or_eq_true] at hg
              rcases hg with hdirect | halias
              · rcases checkBaseOffsetGuarded_sound hs hdirect with ⟨zx, n, hrx, hlen, hge0, hlt⟩
                have hevBase : evalExpr renv mconsts (.var x) = some (.vInt zx) := by
                  simp [evalExpr, hrx]
                exact ⟨zx + off, n, peelOffset_eval ix (.var x) off zx hp hevBase, hlen, hge0, hlt⟩
              · cases hfa : findAffAlias x gf with
                | none => rw [hfa] at halias; cases halias
                | some p =>
                    rcases p with ⟨bx, aoff⟩
                    rw [hfa] at halias
                    rcases findAffAlias_sound hs hfa with ⟨zx, zbx, hrx, hrbx, hzeq⟩
                    rcases checkBaseOffsetGuarded_sound hs halias with ⟨zbx2, n, hrbx2, hlen, hge0, hlt⟩
                    rw [hrbx] at hrbx2; cases hrbx2
                    have hevBase : evalExpr renv mconsts (.var x) = some (.vInt zx) := by
                      simp [evalExpr, hrx]
                    have hevIx := peelOffset_eval ix (.var x) off zx hp hevBase
                    have hrew : zx + off = zbx + (aoff + off) := by omega
                    rw [hrew] at hevIx
                    exact ⟨zbx + (aoff + off), n, hevIx, hlen, hge0, hlt⟩
          | _ => cases hg

/-- Theorem 25: `isIndexGuarded` directly implies `safeIndexCheck = true`. -/
theorem isIndexGuarded_sound {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isIndexGuarded tenv mconsts gf c ix isByte = true) :
    safeIndexCheck renv mconsts c ix isByte = true := by
  rcases isIndexGuarded_implies_in_bounds hwt hs hg with ⟨z, n, hev, hlen, hge0, hlt⟩
  simp [safeIndexCheck, hlen, hev, hge0, hlt]

private theorem int_toNat_lt_of_lt {z : Int} {n : Nat} (hge : 0 ≤ z) (hlt : z < (n : Int)) :
    z.toNat < n := by
  omega

/-- Theorem 26 (Exact `#outOfBounds` Elimination for Reads — S22):
    Whenever `isIndexGuarded` holds, checked container reading NEVER returns `#outOfBounds`
    and returns the exact same value as the elided unchecked read. -/
theorem elided_read_eq_checked_read {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isIndexGuarded tenv mconsts gf c ix isByte = true) :
    evalCheckedRead renv mconsts c ix isByte = .ok (evalElidedRead renv mconsts c ix isByte) := by
  rcases isIndexGuarded_implies_in_bounds hwt hs hg with ⟨z, n, hev, hlen, hge0, hlt⟩
  simp only [evalCheckedRead, evalElidedRead, hev]
  cases hrc : renv c with
  | none => simp [evalBuiltinLen, hrc] at hlen
  | some v =>
      cases v with
      | vArr elems =>
          cases isByte with
          | true => simp [evalBuiltinLen, hrc] at hlen
          | false =>
              simp [evalBuiltinLen, hrc] at hlen; subst hlen
              have hltNat : z.toNat < elems.length := int_toNat_lt_of_lt hge0 hlt
              rcases listGet?_some_of_lt elems z.toNat hltNat with ⟨elem, hget⟩
              simp [hge0, hlt, hget]
      | vStr chars bytes =>
          cases isByte with
          | false =>
              simp [evalBuiltinLen, hrc] at hlen; subst hlen
              have hltNat : z.toNat < chars.length := int_toNat_lt_of_lt hge0 hlt
              rcases listGet?_some_of_lt chars z.toNat hltNat with ⟨ch, hget⟩
              simp [hge0, hlt, hget]
          | true =>
              simp [evalBuiltinLen, hrc] at hlen; subst hlen
              have hltNat : z.toNat < bytes.length := int_toNat_lt_of_lt hge0 hlt
              rcases listGet?_some_of_lt bytes z.toNat hltNat with ⟨b, hget⟩
              simp [hge0, hlt, hget]
      | vBytes bytes =>
          simp [evalBuiltinLen, hrc] at hlen; subst hlen
          have hltNat : z.toNat < bytes.length := int_toNat_lt_of_lt hge0 hlt
          rcases listGet?_some_of_lt bytes z.toNat hltNat with ⟨b, hget⟩
          simp [hge0, hlt, hget]
      | vInt _ => simp [evalBuiltinLen, hrc] at hlen
      | vUserStruct _ _ => simp [evalBuiltinLen, hrc] at hlen

/-- Theorem 27: Certified container reads never fail with `#outOfBounds`. -/
theorem elided_read_never_oob {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {isByte : Bool}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isIndexGuarded tenv mconsts gf c ix isByte = true) :
    evalCheckedRead renv mconsts c ix isByte ≠ .outOfBounds := by
  rw [elided_read_eq_checked_read hwt hs hg]
  intro h; cases h

/-- Theorem 28 (Exact `#outOfBounds` Elimination for `.set` — S22):
    Whenever `isMethodIdxGuarded ... .mSet` holds, checked `xs.set(ix, newVal)` never returns
    `#outOfBounds`, equals the elided unchecked update, preserves array length, and stores `newVal`. -/
theorem elided_set_eq_checked_set {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} (newVal : Int)
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hg : isMethodIdxGuarded tenv mconsts gf c ix .mSet = true) :
    evalCheckedArraySet renv mconsts c ix newVal = .ok (evalElidedArraySet renv mconsts c ix newVal) ∧
    ∃ elems z, renv c = some (.vArr elems) ∧
      evalExpr renv mconsts ix = some (.vInt z) ∧
      (evalElidedArraySet renv mconsts c ix newVal).length = elems.length ∧
      listGet? (evalElidedArraySet renv mconsts c ix newVal) z.toNat = some newVal := by
  cases htc : tenv c with
  | none => simp [isMethodIdxGuarded, htc] at hg
  | some ty =>
      cases ty <;> simp [isMethodIdxGuarded, htc] at hg
      rcases isIndexGuarded_implies_in_bounds hwt hs hg with ⟨z, n, hev, hlen, hge0, hlt⟩
      have hm := hwt c; rw [htc] at hm
      cases hrc : renv c with
      | none => rw [hrc] at hm; exact False.elim hm
      | some v =>
          rw [hrc] at hm
          cases v with
          | vArr elems =>
              simp [evalBuiltinLen, hrc] at hlen; subst hlen
              have hltNat : z.toNat < elems.length := int_toNat_lt_of_lt hge0 hlt
              refine ⟨?_, elems, z, by simp, hev, ?_, ?_⟩
              · simp [evalCheckedArraySet, evalElidedArraySet, hrc, hev, hge0, hlt]
              · simp [evalElidedArraySet, hrc, hev, listSet_length]
              · simp [evalElidedArraySet, hrc, hev, listGet?_listSet_same elems z.toNat newVal hltNat]
          | _ => simp [valMatchesTy] at hm

/-- Theorem 29: Certified `s.char_at(ix)`, `s.byte_at(ix)`, and `b.byte_at(ix)` never return `#outOfBounds`. -/
theorem isMethodIdxGuarded_char_byte_never_oob {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts}
    {gf : GuardFacts} {c : Var} {ix : GuardExpr} {m : MethodKind}
    (hwt : EnvWellTyped renv tenv) (hs : FactsSound renv gf)
    (hmKind : m = .mCharAt ∨ m = .mByteAt)
    (hg : isMethodIdxGuarded tenv mconsts gf c ix m = true) :
    evalCheckedRead renv mconsts c ix (m == .mByteAt && tenv c == some .tStr) ≠ .outOfBounds := by
  rcases hmKind with rfl | rfl
  · cases htc : tenv c with
    | none => simp [isMethodIdxGuarded, htc] at hg
    | some ty =>
        cases ty <;> simp [isMethodIdxGuarded, htc] at hg
        exact elided_read_never_oob hwt hs hg
  · cases htc : tenv c with
    | none => simp [isMethodIdxGuarded, htc] at hg
    | some ty =>
        cases ty <;> simp [isMethodIdxGuarded, htc] at hg
        · exact elided_read_never_oob hwt hs hg
        · exact elided_read_never_oob hwt hs hg

/-- Theorem 30 (Master End-to-End S37 & S22 Soundness):
    Composing lexical shadowing invalidation, conditional guard refinement, and index/method
    guard certification guarantees exact `#outOfBounds`-free reads and `.set` writes. -/
theorem master_s37_s22_end_to_end_sound
    {renv : RuntimeEnv} {tenv : TyEnv} {mconsts : ModConsts} {gf : GuardFacts}
    (kind : BindKind) (x : Var) (v : Val) (ty : RecvTy)
    (cond : GuardCond) (pol : Bool) (c : Var) (ix : GuardExpr) (newVal : Int)
    (hwt : EnvWellTyped renv tenv) (hv : valMatchesTy v ty = true) (hs : FactsSound renv gf)
    (hcond : evalCond (envBind renv x v) mconsts cond = !pol)
    (hguard : isMethodIdxGuarded (envBind tenv x ty) mconsts
      (addCondGuard (envBind tenv x ty) mconsts cond pol (enterShadowScope kind [x] gf))
      c ix .mSet = true) :
    let renv' := envBind renv x v
    evalCheckedRead renv' mconsts c ix false = .ok (evalElidedRead renv' mconsts c ix false) ∧
    evalCheckedArraySet renv' mconsts c ix newVal = .ok (evalElidedArraySet renv' mconsts c ix newVal) := by
  intro renv'
  have hwt' : EnvWellTyped renv' (envBind tenv x ty) := envBind_wellTyped x hwt hv
  have hs0 : FactsSound renv' (enterShadowScope kind [x] gf) := by
    simpa [enterShadowScope, invalidateVars] using invalidateVar_preserves_sound x v hs
  have hs' := addCondGuard_preserves_sound cond pol _ hwt' hs0 hcond
  have hset := (elided_set_eq_checked_set newVal hwt' hs' hguard).1
  have hidx : isIndexGuarded (envBind tenv x ty) mconsts
      (addCondGuard (envBind tenv x ty) mconsts cond pol (enterShadowScope kind [x] gf))
      c ix false = true := by
    cases htc : envBind tenv x ty c with
    | none => simp [isMethodIdxGuarded, htc] at hguard
    | some cty =>
        cases cty <;> simp [isMethodIdxGuarded, htc] at hguard
        exact hguard
  exact ⟨elided_read_eq_checked_read hwt' hs' hidx, hset⟩

/-! ## Section 9: Zero False-Positive Completeness Witnesses (Valid Guarded Idioms) -/

private def vArr : Var := 0
private def vIdx : Var := 1
private def vAliasN : Var := 2
private def vAliasJ : Var := 3
private def vStruct : Var := 4
private def vConstK : Var := 5

/-- Theorem 31 (Positive Witness 1): Standard `if i >= 0 && i < xs.len` certifies both `xs[i]`
    and `xs.set(i, v)` with zero false positives. -/
theorem pos_standard_if_guarded_read_and_set :
    let tenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 0 vArr false)
    let gf := addCondGuard tenv emptyEnv cond false []
    isIndexGuarded tenv emptyEnv gf vArr (.var vIdx) false = true ∧
    isMethodIdxGuarded tenv emptyEnv gf vArr (.var vIdx) .mSet = true := by
  decide

/-- Theorem 32 (Positive Witness 2): Affine offset guard `if i >= 0 && i + 1 < xs.len`
    certifies both `xs[i + 1]` and `xs[i]`. -/
theorem pos_affine_offset_guarded_read :
    let tenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 1 vArr false)
    let gf := addCondGuard tenv emptyEnv cond false []
    isIndexGuarded tenv emptyEnv gf vArr (.addConst (.var vIdx) 1) false = true ∧
    isIndexGuarded tenv emptyEnv gf vArr (.var vIdx) false = true := by
  decide

/-- Theorem 33 (Positive Witness 3): Loop-header guard `loop k { while k < xs.len; ... }`
    certifies both `xs[k]` and `xs.set(k, v)`. -/
theorem pos_loop_header_guarded_read_and_set :
    let tenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let gf := addLoopGuardFacts tenv emptyEnv vIdx (some (.ltRecvLenOff vIdx 0 vArr false)) []
    isIndexGuarded tenv emptyEnv gf vArr (.var vIdx) false = true ∧
    isMethodIdxGuarded tenv emptyEnv gf vArr (.var vIdx) .mSet = true := by
  decide

/-- Theorem 34 (Positive Witness 4): Length alias `n = xs.len; if i >= 0 && i < n` certifies `xs[i]`. -/
theorem pos_len_alias_guarded_read :
    let tenv0 := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let tenv1 := envBind tenv0 vAliasN .tInt
    let gf0 := recordLenAlias tenv0 [] vAliasN vArr false 0
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltAliasLen vIdx vAliasN)
    let gf1 := addCondGuard tenv1 emptyEnv cond false gf0
    isIndexGuarded tenv1 emptyEnv gf1 vArr (.var vIdx) false = true := by
  decide

/-- Theorem 35 (Positive Witness 5): De Morgan `else` branch of `if !(i >= 0) || !(i < xs.len)`
    certifies `xs[i]` without false positives. -/
theorem pos_else_branch_demorgan_guarded_read :
    let tenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.orC (.notC (.geConst vIdx 0)) (.notC (.ltRecvLenOff vIdx 0 vArr false))
    let gf := addCondGuard tenv emptyEnv cond true []
    isIndexGuarded tenv emptyEnv gf vArr (.var vIdx) false = true := by
  decide

/-- Theorem 36 (Positive Witness 6): Affine variable alias `j = i + 1; if i >= 0 && i + 1 < xs.len`
    certifies `xs[j]`. -/
theorem pos_affine_alias_guarded_read :
    let tenv0 := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let tenv1 := envBind tenv0 vAliasJ .tInt
    let gf0 := recordAffineAlias tenv0 [] vAliasJ vIdx 1
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 1 vArr false)
    let gf1 := addCondGuard tenv1 emptyEnv cond false gf0
    isIndexGuarded tenv1 emptyEnv gf1 vArr (.var vAliasJ) false = true := by
  decide

/-! ## Section 10: Adversarial Negative-Control Counterexamples (Why Pre-S37/S22 Fails) -/

/-- Theorem 37 (Negative Control 1): Rebinding `i = -1` after `if i >= 0 && i < xs.len` causes
    stale guards to certify an OOB read; S37 invalidation rejects it. -/
theorem neg_rebind_index_oob_blocked :
    let outerRenv := envBind (envBind emptyEnv vArr (.vArr [10, 20, 30, 40])) vIdx (.vInt 1)
    let outerTenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 0 vArr false)
    let outerGf := addCondGuard outerTenv emptyEnv cond false []
    let innerRenv := envBind outerRenv vIdx (.vInt (-1))
    let innerTenv := envBind outerTenv vIdx .tInt
    isIndexGuarded innerTenv emptyEnv outerGf vArr (.var vIdx) false = true ∧
    evalCheckedRead innerRenv emptyEnv vArr (.var vIdx) false = .outOfBounds ∧
    isIndexGuarded innerTenv emptyEnv (enterShadowScope .localBind [vIdx] outerGf) vArr (.var vIdx) false = false := by
  decide

/-- Theorem 38 (Negative Control 2): Rebinding container `xs = []` after `if i >= 0 && i < xs.len`
    causes stale guards to certify an OOB read on the empty array; S37 invalidation rejects it. -/
theorem neg_rebind_container_oob_blocked :
    let outerRenv := envBind (envBind emptyEnv vArr (.vArr [10, 20, 30])) vIdx (.vInt 2)
    let outerTenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 0 vArr false)
    let outerGf := addCondGuard outerTenv emptyEnv cond false []
    let innerRenv := envBind outerRenv vArr (.vArr [])
    let innerTenv := envBind outerTenv vArr .tArr
    isIndexGuarded innerTenv emptyEnv outerGf vArr (.var vIdx) false = true ∧
    evalCheckedRead innerRenv emptyEnv vArr (.var vIdx) false = .outOfBounds ∧
    isIndexGuarded innerTenv emptyEnv (enterShadowScope .localBind [vArr] outerGf) vArr (.var vIdx) false = false := by
  decide

/-- Theorem 39 (Negative Control 3): Inner block shadowing `i = 9` causes stale guards to certify
    an OOB read inside the block; S37 rejects the inner read while outer scope remains valid. -/
theorem neg_inner_block_shadow_oob_blocked :
    let outerRenv := envBind (envBind emptyEnv vArr (.vArr [7, 8, 9])) vIdx (.vInt 1)
    let outerTenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let cond := GuardCond.andC (.geConst vIdx 0) (.ltRecvLenOff vIdx 0 vArr false)
    let outerGf := addCondGuard outerTenv emptyEnv cond false []
    let innerRenv := envBind outerRenv vIdx (.vInt 9)
    let innerTenv := envBind outerTenv vIdx .tInt
    let innerGf := enterShadowScope .blockShadow [vIdx] outerGf
    isIndexGuarded innerTenv emptyEnv outerGf vArr (.var vIdx) false = true ∧
    evalCheckedRead innerRenv emptyEnv vArr (.var vIdx) false = .outOfBounds ∧
    isIndexGuarded innerTenv emptyEnv innerGf vArr (.var vIdx) false = false ∧
    evalCheckedRead outerRenv emptyEnv vArr (.var vIdx) false = .ok 8 := by
  decide

/-- Theorem 40 (Negative Control 4): Untyped `.len` non-negativity lets a user struct with
    `.len = -2` fool the buggy rule into certifying `xs[u.len]`; S37 rejects it. -/
theorem neg_user_struct_negative_len_blocked :
    let renv0 := envBind (envBind emptyEnv vArr (.vArr [1, 2, 3, 4])) vStruct (.vUserStruct (-2) (-3))
    let tenv0 := envBind (envBind emptyEnv vArr .tArr) vStruct .tUserStruct
    let renv1 := envBind renv0 vIdx (.vInt (-2))
    let tenv1 := envBind tenv0 vIdx .tInt
    let buggyGf := addCondGuard tenv1 emptyEnv (.ltRecvLenOff vIdx 0 vArr false) false (recordLenAssignBuggy [] vIdx)
    let safeGf := addCondGuard tenv1 emptyEnv (.ltRecvLenOff vIdx 0 vArr false) false
      (recordLenAssign tenv0 [] vIdx vStruct .len)
    isIndexGuarded tenv1 emptyEnv buggyGf vArr (.var vIdx) false = true ∧
    evalCheckedRead renv1 emptyEnv vArr (.var vIdx) false = .outOfBounds ∧
    isIndexGuarded tenv1 emptyEnv safeGf vArr (.var vIdx) false = false := by
  decide

/-- Theorem 41 (Negative Control 5): Shadowed module constant `K = 0` shadowed by local `K = 9`
    on a length-3 array fools the buggy evaluator; S37 refuses the shadowed constant. -/
theorem neg_shadowed_module_const_oob_blocked :
    let mconsts : ModConsts := envBind emptyEnv vConstK 0
    let renv := envBind (envBind emptyEnv vArr (.vArr [10, 20, 30])) vConstK (.vInt 9)
    let tenv := envBind (envBind emptyEnv vArr .tArr) vConstK .tInt
    let gf := addCondGuard tenv mconsts (.lenGeConst vArr false 3) false []
    isIndexGuardedBuggyShadowedConst mconsts gf vArr (.var vConstK) false = true ∧
    evalCheckedRead renv mconsts vArr (.var vConstK) false = .outOfBounds ∧
    isIndexGuarded tenv mconsts gf vArr (.var vConstK) false = false := by
  decide

/-- Theorem 42 (Negative Control 6): Rebinding `i = 5` inside a guarded loop before `xs.set(i, 99)`
    would cause an unsafe OOB write without S37+S22 invalidation; S37+S22 rejects it. -/
theorem neg_rebind_index_before_set_oob_blocked :
    let outerRenv := envBind (envBind emptyEnv vArr (.vArr [1, 2, 3])) vIdx (.vInt 0)
    let outerTenv := envBind (envBind emptyEnv vArr .tArr) vIdx .tInt
    let loopGf := addLoopGuardFacts outerTenv emptyEnv vIdx (some (.ltRecvLenOff vIdx 0 vArr false)) []
    let innerRenv := envBind outerRenv vIdx (.vInt 5)
    let innerTenv := envBind outerTenv vIdx .tInt
    let safeGf := enterShadowScope .loopBodyRebind [vIdx] loopGf
    isMethodIdxGuarded innerTenv emptyEnv loopGf vArr (.var vIdx) .mSet = true ∧
    evalCheckedArraySet innerRenv emptyEnv vArr (.var vIdx) 99 = .outOfBounds ∧
    isMethodIdxGuarded innerTenv emptyEnv safeGf vArr (.var vIdx) .mSet = false := by
  decide

end ZedVerify.Stage1S37S22GuardFactsShadowSound
