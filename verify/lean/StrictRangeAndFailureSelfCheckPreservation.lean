/-
  StrictRangeAndFailureSelfCheckPreservation.lean
  Wave 90 (`w90_lean_19_v21_selfcheck`) — Strict Range-Refinement & Unhandled-Failure
  Static Checker Soundness across Self-Hosted Compiler Modules (`v21` Self-Check).

  Standalone zero-trust Lean 4.36 formalization (pure Lean 4 core / `Init`, zero external
  imports, zero unproven placeholders, custom axioms, or FFI/runtime escape hatches):
    1. Closed integer refinement ranges `int[lo..=hi]` (`IntRange`), decidable subtyping
       `subRangeBool`, partial-order laws, meet/join lattice laws, arithmetic interval
       soundness (`addRange`, `subRangeOp`, `negRange`), and path-sensitive guard narrowing
       (`narrowLe`, `narrowGt`, `narrowGe`, `narrowLt`, `narrowNeZero`).
    2. Unignorable failure-atom sets (`FailSet` over `#outOfBounds`, `#divByZero`,
       `#notFound`, `#rangeViolation`, `#err`), exact subset/union/difference algebra, and
       combined strict expression types `StrictTy = int[lo..=hi] | FailSet`.
    3. Multi-module expression AST, cross-module function signatures (`FnSig`) with zero
       opaque-range bypass, and fault-instrumented operational semantics (`eval`) separating
       clean values (`Val.ok` / `Val.fail`) from explicit `SafetyFault`s (`S85` discarded
       failure, unhandled division-by-zero, out-of-bounds indexing, range violation,
       unhandled return failure, missing callee, operand failure leak).
    4. Executable fail-closed static checker (`checkExpr`, `checkFn`, `checkModule`,
       `checkWorkspace`) mirroring `v21` self-hosted compiler static gates
       (`run_workspace_static_checks`, `S85` wildcard-discard check, imported range checks,
       unhandled `div`/`mod` and array-length checks, and `else` handler discharge).
    5. Complete soundness & preservation theorem suite (`checkExpr_sound`, `checkFn_sound`,
       `checkModule_sound`, `checkWorkspace_sound`, cross-module call-chain preservation,
       fail-closed workspace composition, `S85` discard rejection, and `else` discharge).
    6. Six concrete negative-control refutation theorems (`¬ ...`) proving that relaxing
       any single static gate (discard `S85`, imported range check, `div` non-zero check,
       array-index `< len` strictness, selective `else` discharge, or workspace `all` gate)
       breaks soundness.
    7. Eight executable `rfl`/`decide` witnesses exercising range subtyping, guard-narrowed
       indexing, `div` failure tracking, `else` discharge, `S85` rejection, and two-module
       `v21` workspace self-check pass/fail behavior.
-/

namespace ZedVerify.StrictRangeAndFailureSelfCheckPreservation

/-! ## 1. Strict Integer Refinement Ranges (`IntRange`) and Guard Narrowing -/

/-- Closed integer refinement range `int[lo..=hi]`. When `hi < lo`, the range is empty. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace IntRange

/-- Singleton refinement range `int[k..=k]`. -/
def singleton (k : Int) : IntRange := ⟨k, k⟩

/-- Concrete membership: `x ∈ int[lo..=hi]` iff `lo ≤ x ∧ x ≤ hi`. -/
def mem (r : IntRange) (x : Int) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Non-emptiness (inhabitation) predicate. -/
def NonEmpty (r : IntRange) : Prop :=
  r.lo ≤ r.hi

/-- Executable decidable check that `0 ∉ int[lo..=hi]`. -/
def isNonZeroBool (r : IntRange) : Bool :=
  decide (0 < r.lo) || decide (r.hi < 0)

/-- Semantic non-zero predicate. -/
def NonZero (r : IntRange) : Prop :=
  ∀ x, r.mem x → x ≠ 0

/-- Syntactic closed-interval subtyping: `[a, b] <: [c, d] ↔ c ≤ a ∧ b ≤ d`. -/
def SubRange (r1 r2 : IntRange) : Prop :=
  r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi

/-- Executable decidable range subtyping check. -/
def subRangeBool (r1 r2 : IntRange) : Bool :=
  decide (r2.lo ≤ r1.lo) && decide (r1.hi ≤ r2.hi)

/-- Interval intersection (meet). -/
def meet (r1 r2 : IntRange) : IntRange :=
  ⟨max r1.lo r2.lo, min r1.hi r2.hi⟩

/-- Interval hull (join). -/
def join (r1 r2 : IntRange) : IntRange :=
  ⟨min r1.lo r2.lo, max r1.hi r2.hi⟩

/-- Exact interval addition: `[a, b] + [c, d] = [a + c, b + d]`. -/
def addRange (r1 r2 : IntRange) : IntRange :=
  ⟨r1.lo + r2.lo, r1.hi + r2.hi⟩

/-- Exact interval subtraction: `[a, b] - [c, d] = [a - d, b - c]`. -/
def subRangeOp (r1 r2 : IntRange) : IntRange :=
  ⟨r1.lo - r2.hi, r1.hi - r2.lo⟩

/-- Exact interval negation: `-[a, b] = [-b, -a]`. -/
def negRange (r : IntRange) : IntRange :=
  ⟨-r.hi, -r.lo⟩

/-- Narrow range under branch guard `x ≤ k`. -/
def narrowLe (r : IntRange) (k : Int) : IntRange :=
  ⟨r.lo, min r.hi k⟩

/-- Narrow range under negated branch guard `x > k` (i.e. `k + 1 ≤ x`). -/
def narrowGt (r : IntRange) (k : Int) : IntRange :=
  ⟨max r.lo (k + 1), r.hi⟩

/-- Narrow range under branch guard `x ≥ k`. -/
def narrowGe (r : IntRange) (k : Int) : IntRange :=
  ⟨max r.lo k, r.hi⟩

/-- Narrow range under branch guard `x < k` (i.e. `x ≤ k - 1`). -/
def narrowLt (r : IntRange) (k : Int) : IntRange :=
  ⟨r.lo, min r.hi (k - 1)⟩

/-- Narrow range under branch guard `x ≠ 0` when one endpoint is `0`. -/
def narrowNeZero (r : IntRange) : IntRange :=
  if r.lo == 0 then ⟨1, r.hi⟩
  else if r.hi == 0 then ⟨r.lo, -1⟩
  else r

/-- Executable safe-index check for an array of length `len`: `0 ≤ lo ∧ hi < len`. -/
def isSafeIndexBool (r : IntRange) (len : Int) : Bool :=
  decide (0 ≤ r.lo) && decide (r.hi < len)

/-- Executable empty-range check `hi < lo`. -/
def isEmptyBool (r : IntRange) : Bool :=
  decide (r.hi < r.lo)

theorem subRangeBool_iff (r1 r2 : IntRange) :
    r1.subRangeBool r2 = true ↔ r1.SubRange r2 := by
  unfold subRangeBool SubRange
  simp [Bool.and_eq_true, decide_eq_true_eq]

theorem subRange_refl (r : IntRange) : r.SubRange r := by
  unfold SubRange
  omega

theorem subRange_trans {r1 r2 r3 : IntRange}
    (h12 : r1.SubRange r2) (h23 : r2.SubRange r3) : r1.SubRange r3 := by
  unfold SubRange at *
  omega

theorem subRange_antisymm {r1 r2 : IntRange}
    (h12 : r1.SubRange r2) (h21 : r2.SubRange r1) : r1 = r2 := by
  cases r1; cases r2
  unfold SubRange at *
  dsimp only at *
  simp only [mk.injEq]
  omega

theorem subRange_mem {r1 r2 : IntRange} {x : Int}
    (hsub : r1.SubRange r2) (hmem : r1.mem x) : r2.mem x := by
  unfold SubRange mem at *
  omega

theorem isNonZeroBool_sound {r : IntRange} (h : r.isNonZeroBool = true) : r.NonZero := by
  unfold isNonZeroBool at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  intro x hmem
  unfold mem at hmem
  omega

theorem isSafeIndexBool_sound {r : IntRange} {len x : Int}
    (h : r.isSafeIndexBool len = true) (hmem : r.mem x) : 0 ≤ x ∧ x < len := by
  unfold isSafeIndexBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold mem at hmem
  omega

theorem mem_meet_iff (r1 r2 : IntRange) (x : Int) :
    (r1.meet r2).mem x ↔ r1.mem x ∧ r2.mem x := by
  unfold meet mem
  dsimp only
  omega

theorem mem_join_left {r1 r2 : IntRange} {x : Int} (h : r1.mem x) :
    (r1.join r2).mem x := by
  unfold join mem at *
  dsimp only
  omega

theorem mem_join_right {r1 r2 : IntRange} {x : Int} (h : r2.mem x) :
    (r1.join r2).mem x := by
  unfold join mem at *
  dsimp only
  omega

theorem join_subRange_iff (r1 r2 r3 : IntRange) :
    (r1.join r2).SubRange r3 ↔ r1.SubRange r3 ∧ r2.SubRange r3 := by
  unfold join SubRange
  dsimp only
  omega

theorem addRange_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (r1.addRange r2).mem (x + y) := by
  unfold addRange mem at *
  dsimp only
  omega

theorem addRange_mono {r1 r1' r2 r2' : IntRange}
    (h1 : r1.SubRange r1') (h2 : r2.SubRange r2') :
    (r1.addRange r2).SubRange (r1'.addRange r2') := by
  unfold addRange SubRange at *
  dsimp only
  omega

theorem subRangeOp_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (r1.subRangeOp r2).mem (x - y) := by
  unfold subRangeOp mem at *
  dsimp only
  omega

theorem negRange_sound {r : IntRange} {x : Int}
    (hx : r.mem x) : r.negRange.mem (-x) := by
  unfold negRange mem at *
  dsimp only
  omega

theorem narrowLe_sound {r : IntRange} {k x : Int}
    (hx : r.mem x) (hguard : x ≤ k) : (r.narrowLe k).mem x := by
  unfold narrowLe mem at *
  dsimp only
  omega

theorem narrowGt_sound {r : IntRange} {k x : Int}
    (hx : r.mem x) (hguard : ¬ (x ≤ k)) : (r.narrowGt k).mem x := by
  unfold narrowGt mem at *
  dsimp only
  omega

theorem narrowLe_subRange (r : IntRange) (k : Int) :
    (r.narrowLe k).SubRange r := by
  unfold narrowLe SubRange
  dsimp only
  omega

theorem narrowGt_subRange (r : IntRange) (k : Int) :
    (r.narrowGt k).SubRange r := by
  unfold narrowGt SubRange
  dsimp only
  omega

theorem narrowNeZero_sound {r : IntRange} {x : Int}
    (hx : r.mem x) (hnz : x ≠ 0) : r.narrowNeZero.mem x := by
  unfold narrowNeZero mem at *
  split
  · rename_i hlo
    have hlo' : r.lo = 0 := by simpa using hlo
    dsimp only
    omega
  · split
    · rename_i hhi
      have hhi' : r.hi = 0 := by simpa using hhi
      dsimp only
      omega
    · exact hx

theorem narrowNeZero_nonZero_of_nonneg {r : IntRange} (hlo : r.lo = 0) :
    r.narrowNeZero.isNonZeroBool = true := by
  unfold narrowNeZero isNonZeroBool
  simp [hlo]

end IntRange

/-! ## 2. Unignorable Failure-Atom Sets (`FailSet`) and Strict Types (`StrictTy`) -/

/-- Unignorable failure atoms tracked by the `v21` self-hosted static checker. -/
inductive FailAtom where
  | outOfBounds
  | divByZero
  | notFound
  | rangeViolation
  | err
  deriving DecidableEq, Repr

/-- Exact finite subset of `FailAtom`. -/
structure FailSet where
  hasOob      : Bool := false
  hasDivZero  : Bool := false
  hasNotFound : Bool := false
  hasRange    : Bool := false
  hasErr      : Bool := false
  deriving DecidableEq, Repr

namespace FailSet

def empty : FailSet := {}

def all : FailSet :=
  { hasOob := true, hasDivZero := true, hasNotFound := true, hasRange := true, hasErr := true }

def singleton : FailAtom → FailSet
  | .outOfBounds    => { hasOob := true }
  | .divByZero      => { hasDivZero := true }
  | .notFound       => { hasNotFound := true }
  | .rangeViolation => { hasRange := true }
  | .err            => { hasErr := true }

def mem (a : FailAtom) (s : FailSet) : Bool :=
  match a with
  | .outOfBounds    => s.hasOob
  | .divByZero      => s.hasDivZero
  | .notFound       => s.hasNotFound
  | .rangeViolation => s.hasRange
  | .err            => s.hasErr

def isEmpty (s : FailSet) : Bool :=
  !s.hasOob && !s.hasDivZero && !s.hasNotFound && !s.hasRange && !s.hasErr

def union (s1 s2 : FailSet) : FailSet :=
  { hasOob      := s1.hasOob || s2.hasOob
    hasDivZero  := s1.hasDivZero || s2.hasDivZero
    hasNotFound := s1.hasNotFound || s2.hasNotFound
    hasRange    := s1.hasRange || s2.hasRange
    hasErr      := s1.hasErr || s2.hasErr }

def diff (s1 s2 : FailSet) : FailSet :=
  { hasOob      := s1.hasOob && !s2.hasOob
    hasDivZero  := s1.hasDivZero && !s2.hasDivZero
    hasNotFound := s1.hasNotFound && !s2.hasNotFound
    hasRange    := s1.hasRange && !s2.hasRange
    hasErr      := s1.hasErr && !s2.hasErr }

def subset (s1 s2 : FailSet) : Bool :=
  (!s1.hasOob || s2.hasOob) &&
  (!s1.hasDivZero || s2.hasDivZero) &&
  (!s1.hasNotFound || s2.hasNotFound) &&
  (!s1.hasRange || s2.hasRange) &&
  (!s1.hasErr || s2.hasErr)

theorem isEmpty_iff_eq_empty (s : FailSet) :
    s.isEmpty = true ↔ s = FailSet.empty := by
  cases s with
  | mk b1 b2 b3 b4 b5 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem isEmpty_no_mem {s : FailSet} (he : s.isEmpty = true) (a : FailAtom) :
    s.mem a = false := by
  rw [(isEmpty_iff_eq_empty s).mp he]
  cases a <;> rfl

theorem mem_singleton_self (a : FailAtom) : (singleton a).mem a = true := by
  cases a <;> rfl

theorem mem_union (s1 s2 : FailSet) (a : FailAtom) :
    (s1.union s2).mem a = (s1.mem a || s2.mem a) := by
  cases a <;> rfl

theorem mem_diff (s1 s2 : FailSet) (a : FailAtom) :
    (s1.diff s2).mem a = (s1.mem a && !s2.mem a) := by
  cases a <;> rfl

theorem subset_refl (s : FailSet) : s.subset s = true := by
  cases s
  unfold subset
  simp

theorem subset_mem {s1 s2 : FailSet} (hsub : s1.subset s2 = true)
    {a : FailAtom} (hmem : s1.mem a = true) : s2.mem a = true := by
  cases s1; cases s2
  unfold subset at hsub
  cases a <;> simp_all [mem]

private theorem bool_imp_trans (a b c : Bool)
    (h1 : (!a || b) = true) (h2 : (!b || c) = true) : (!a || c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem subset_trans {s1 s2 s3 : FailSet}
    (h12 : s1.subset s2 = true) (h23 : s2.subset s3 = true) :
    s1.subset s3 = true := by
  cases s1; cases s2; cases s3
  unfold subset at *
  simp only [Bool.and_eq_true] at *
  exact ⟨⟨⟨⟨bool_imp_trans _ _ _ h12.1.1.1.1 h23.1.1.1.1,
            bool_imp_trans _ _ _ h12.1.1.1.2 h23.1.1.1.2⟩,
           bool_imp_trans _ _ _ h12.1.1.2 h23.1.1.2⟩,
          bool_imp_trans _ _ _ h12.1.2 h23.1.2⟩,
         bool_imp_trans _ _ _ h12.2 h23.2⟩

theorem diff_self_empty (s : FailSet) : (s.diff s).isEmpty = true := by
  cases s
  unfold diff isEmpty
  simp

theorem union_empty_left (s : FailSet) : FailSet.empty.union s = s := by
  cases s
  rfl

theorem union_empty_right (s : FailSet) : s.union FailSet.empty = s := by
  cases s
  unfold union empty
  simp

end FailSet

/-- Combined strict refinement + failure-set type `int[lo..=hi] | FailSet`. -/
structure StrictTy where
  range : IntRange
  fails : FailSet
  deriving DecidableEq, Repr

namespace StrictTy

def pure (r : IntRange) : StrictTy := ⟨r, FailSet.empty⟩

def subTy (t1 t2 : StrictTy) : Prop :=
  t1.range.SubRange t2.range ∧ t1.fails.subset t2.fails = true

def subTyBool (t1 t2 : StrictTy) : Bool :=
  t1.range.subRangeBool t2.range && t1.fails.subset t2.fails

def join (t1 t2 : StrictTy) : StrictTy :=
  ⟨t1.range.join t2.range, t1.fails.union t2.fails⟩

theorem subTyBool_iff (t1 t2 : StrictTy) :
    t1.subTyBool t2 = true ↔ t1.subTy t2 := by
  unfold subTyBool subTy
  simp [Bool.and_eq_true, IntRange.subRangeBool_iff]

theorem subTy_refl (t : StrictTy) : t.subTy t :=
  ⟨IntRange.subRange_refl t.range, FailSet.subset_refl t.fails⟩

theorem subTy_trans {t1 t2 t3 : StrictTy}
    (h12 : t1.subTy t2) (h23 : t2.subTy t3) : t1.subTy t3 :=
  ⟨IntRange.subRange_trans h12.1 h23.1, FailSet.subset_trans h12.2 h23.2⟩

end StrictTy

/-! ## 3. Multi-Module AST, Signatures, and Fault-Instrumented Semantics -/

abbrev ModId := Nat
abbrev FnId  := Nat
abbrev VarId := Nat

/-- Cross-module function signature with strict parameter range and strict return type.
    Imported signatures carry their exact `IntRange` and `FailSet` without opaque bypass. -/
structure FnSig where
  modId      : ModId
  fnId       : FnId
  paramRange : IntRange
  retTy      : StrictTy
  deriving DecidableEq, Repr

/-- Expressions inside self-hosted compiler modules. -/
inductive Expr where
  | lit (k : Int)
  | var (x : VarId)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)
  | neg (e : Expr)
  | div (e1 e2 : Expr)
  | arrIdx (idx : Expr) (len : Int)
  | raise (a : FailAtom)
  | discard (e1 e2 : Expr)
  | handleElse (e : Expr) (caught : FailSet) (handler : Expr)
  | ifLe (x : VarId) (k : Int) (tBranch fBranch : Expr)
  | ifNeZero (x : VarId) (nzBranch zBranch : Expr)
  | call (callee : FnId) (arg : Expr)
  deriving DecidableEq, Repr

/-- Function definition inside a self-hosted compiler module. -/
structure FnDef where
  sig      : FnSig
  paramVar : VarId
  body     : Expr
  deriving DecidableEq, Repr

/-- Self-hosted compiler module containing a list of checked function definitions. -/
structure ModuleDef where
  modId : ModId
  fns   : List FnDef
  deriving DecidableEq, Repr

/-- Runtime clean value: either a normal integer or an unignorable failure atom. -/
inductive Val where
  | ok (n : Int)
  | fail (a : FailAtom)
  deriving DecidableEq, Repr

/-- Explicit runtime safety faults prevented by the `v21` static checker. -/
inductive SafetyFault where
  | unboundVar
  | operandFailureLeak (a : FailAtom)
  | unhandledDiscardFailure (a : FailAtom)
  | divByZeroFault
  | outOfBoundsFault
  | rangeViolationFault
  | missingCallee
  | unhandledReturnFailure (a : FailAtom)
  deriving DecidableEq, Repr

/-- Fault-instrumented evaluation outcome. -/
inductive EvalOutcome where
  | val (v : Val)
  | fault (f : SafetyFault)
  deriving DecidableEq, Repr

/-- Semantic satisfaction of a `StrictTy` by a runtime `Val`. -/
def Val.satisfies (v : Val) (t : StrictTy) : Prop :=
  match v with
  | .ok n   => t.range.mem n
  | .fail a => t.fails.mem a = true

theorem Val.satisfies_subTy {v : Val} {t1 t2 : StrictTy}
    (hsat : v.satisfies t1) (hsub : t1.subTy t2) : v.satisfies t2 := by
  cases v with
  | ok n => exact IntRange.subRange_mem hsub.1 hsat
  | fail a => exact FailSet.subset_mem hsub.2 hsat

theorem Val.satisfies_join_left {v : Val} {t1 t2 : StrictTy}
    (hsat : v.satisfies t1) : v.satisfies (t1.join t2) := by
  cases v with
  | ok n => exact IntRange.mem_join_left hsat
  | fail a =>
    simp only [Val.satisfies, StrictTy.join] at *
    rw [FailSet.mem_union, hsat]
    rfl

theorem Val.satisfies_join_right {v : Val} {t1 t2 : StrictTy}
    (hsat : v.satisfies t2) : v.satisfies (t1.join t2) := by
  cases v with
  | ok n => exact IntRange.mem_join_right hsat
  | fail a =>
    simp only [Val.satisfies, StrictTy.join] at *
    rw [FailSet.mem_union, hsat]
    simp

abbrev Env := VarId → Option Int
abbrev TyEnv := VarId → Option IntRange
abbrev SigTable := FnId → Option FnSig
abbrev CallOracle := FnId → Int → EvalOutcome

def Env.update (env : Env) (x : VarId) (v : Int) : Env :=
  fun y => if y == x then some v else env y

def TyEnv.update (tenv : TyEnv) (x : VarId) (r : IntRange) : TyEnv :=
  fun y => if y == x then some r else tenv y

/-- Runtime environment satisfies the static range environment. -/
def EnvSatisfies (env : Env) (tenv : TyEnv) : Prop :=
  ∀ x r, tenv x = some r → ∃ n, env x = some n ∧ r.mem n

theorem envSatisfies_update {env : Env} {tenv : TyEnv} {x : VarId} {n : Int} {r : IntRange}
    (henv : EnvSatisfies env tenv) (hval : env x = some n) (hmem : r.mem n) :
    EnvSatisfies env (tenv.update x r) := by
  intro y ry hy
  unfold TyEnv.update at hy
  by_cases hxy : y == x
  · simp [hxy] at hy
    subst hy
    have hyx : y = x := by simpa using hxy
    subst hyx
    exact ⟨n, hval, hmem⟩
  · simp [hxy] at hy
    exact henv y ry hy

/-- Cross-module call oracle soundness with respect to `SigTable`. -/
def OracleSound (oracle : CallOracle) (sigs : SigTable) : Prop :=
  ∀ cid sig arg, sigs cid = some sig → sig.paramRange.mem arg →
    ∃ v, oracle cid arg = .val v ∧ v.satisfies sig.retTy

/-- Fault-instrumented operational semantics for self-hosted compiler expressions.
    Note that `div` (truncating toward zero via `Int.tdiv`, matching Zed/C/Rust integer
    division) and `arrIdx` produce clean `Val.fail` atoms (`#divByZero`, `#outOfBounds`)
    on dynamic failure, whereas `discard` faults with `unhandledDiscardFailure` if its
    discarded expression evaluates to any `Val.fail` (`S85`), and `call` faults with
    `rangeViolationFault` if its argument violates the callee's declared `paramRange`. -/
def eval (oracle : CallOracle) (sigs : SigTable) (env : Env) : Expr → EvalOutcome
  | .lit k => .val (.ok k)
  | .var x =>
    match env x with
    | some n => .val (.ok n)
    | none   => .fault .unboundVar
  | .add e1 e2 =>
    match eval oracle sigs env e1 with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.operandFailureLeak a)
    | .val (.ok n1) =>
      match eval oracle sigs env e2 with
      | .fault f => .fault f
      | .val (.fail a) => .fault (.operandFailureLeak a)
      | .val (.ok n2) => .val (.ok (n1 + n2))
  | .sub e1 e2 =>
    match eval oracle sigs env e1 with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.operandFailureLeak a)
    | .val (.ok n1) =>
      match eval oracle sigs env e2 with
      | .fault f => .fault f
      | .val (.fail a) => .fault (.operandFailureLeak a)
      | .val (.ok n2) => .val (.ok (n1 - n2))
  | .neg e =>
    match eval oracle sigs env e with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.operandFailureLeak a)
    | .val (.ok n) => .val (.ok (-n))
  | .div e1 e2 =>
    match eval oracle sigs env e1 with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.operandFailureLeak a)
    | .val (.ok n1) =>
      match eval oracle sigs env e2 with
      | .fault f => .fault f
      | .val (.fail a) => .fault (.operandFailureLeak a)
      | .val (.ok n2) =>
        if n2 == 0 then .val (.fail .divByZero)
        else .val (.ok (Int.tdiv n1 n2))
  | .arrIdx idx len =>
    match eval oracle sigs env idx with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.operandFailureLeak a)
    | .val (.ok i) =>
      if decide (0 ≤ i) && decide (i < len) then .val (.ok i)
      else .val (.fail .outOfBounds)
  | .raise a => .val (.fail a)
  | .discard e1 e2 =>
    match eval oracle sigs env e1 with
    | .fault f => .fault f
    | .val (.fail a) => .fault (.unhandledDiscardFailure a)
    | .val (.ok _) => eval oracle sigs env e2
  | .handleElse e caught handler =>
    match eval oracle sigs env e with
    | .fault f => .fault f
    | .val (.ok n) => .val (.ok n)
    | .val (.fail a) =>
      if caught.mem a then eval oracle sigs env handler
      else .val (.fail a)
  | .ifLe x k tB fB =>
    match env x with
    | none => .fault .unboundVar
    | some n =>
      if decide (n ≤ k) then eval oracle sigs env tB
      else eval oracle sigs env fB
  | .ifNeZero x nzB zB =>
    match env x with
    | none => .fault .unboundVar
    | some n =>
      if n == 0 then eval oracle sigs env zB
      else eval oracle sigs env nzB
  | .call callee arg =>
    match sigs callee with
    | none => .fault .missingCallee
    | some sig =>
      match eval oracle sigs env arg with
      | .fault f => .fault f
      | .val (.fail a) => .fault (.operandFailureLeak a)
      | .val (.ok n) =>
        if decide (sig.paramRange.lo ≤ n) && decide (n ≤ sig.paramRange.hi) then
          oracle callee n
        else
          .fault .rangeViolationFault

/-- Function-level return-boundary evaluator: checks that the body's result obeys
    the declared `retTy` (range + failure set), faulting otherwise. -/
def evalFnChecked (oracle : CallOracle) (sigs : SigTable) (fn : FnDef) (arg : Int) :
    EvalOutcome :=
  match eval oracle sigs (fun y => if y == fn.paramVar then some arg else none) fn.body with
  | .fault f => .fault f
  | .val (.ok n) =>
    if decide (fn.sig.retTy.range.lo ≤ n) && decide (n ≤ fn.sig.retTy.range.hi) then
      .val (.ok n)
    else
      .fault .rangeViolationFault
  | .val (.fail a) =>
    if fn.sig.retTy.fails.mem a then .val (.fail a)
    else .fault (.unhandledReturnFailure a)

/-! ## 4. Executable `v21` Strict Range & Unhandled-Failure Static Checker -/

/-- Conservative safe integer quotient range when dividing `r1` by `r2` (truncating division):
    for all `a ∈ r1`, `|Int.tdiv a b| ≤ max |r1.lo| |r1.hi|`. -/
def divResultRange (r1 : IntRange) : IntRange :=
  let bound : Int := (max r1.lo.natAbs r1.hi.natAbs : Nat)
  ⟨-bound, bound⟩

theorem int_tdiv_abs_le (a b : Int) :
    -((a.natAbs : Nat) : Int) ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ ((a.natAbs : Nat) : Int) := by
  have hnat : (Int.tdiv a b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tdiv]
    exact Nat.div_le_self a.natAbs b.natAbs
  omega

theorem divResultRange_sound {r1 : IntRange} {a b : Int} (ha : r1.mem a) :
    (divResultRange r1).mem (Int.tdiv a b) := by
  unfold divResultRange IntRange.mem at *
  dsimp only
  have hdiv := int_tdiv_abs_le a b
  omega

/-- Executable fail-closed static checker for self-hosted compiler expressions. -/
def checkExpr (sigs : SigTable) (tenv : TyEnv) : Expr → Option StrictTy
  | .lit k => some (StrictTy.pure (IntRange.singleton k))
  | .var x =>
    match tenv x with
    | some r => some (StrictTy.pure r)
    | none   => none
  | .add e1 e2 =>
    match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
    | some t1, some t2 =>
      if t1.fails.isEmpty && t2.fails.isEmpty then
        some (StrictTy.pure (t1.range.addRange t2.range))
      else none
    | _, _ => none
  | .sub e1 e2 =>
    match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
    | some t1, some t2 =>
      if t1.fails.isEmpty && t2.fails.isEmpty then
        some (StrictTy.pure (t1.range.subRangeOp t2.range))
      else none
    | _, _ => none
  | .neg e =>
    match checkExpr sigs tenv e with
    | some t =>
      if t.fails.isEmpty then some (StrictTy.pure t.range.negRange)
      else none
    | none => none
  | .div e1 e2 =>
    match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
    | some t1, some t2 =>
      if t1.fails.isEmpty && t2.fails.isEmpty then
        let fset := if t2.range.isNonZeroBool then FailSet.empty
                    else FailSet.singleton .divByZero
        some ⟨divResultRange t1.range, fset⟩
      else none
    | _, _ => none
  | .arrIdx idx len =>
    match checkExpr sigs tenv idx with
    | some ti =>
      if ti.fails.isEmpty && decide (0 ≤ len) then
        if ti.range.isSafeIndexBool len then
          some (StrictTy.pure ti.range)
        else
          let safeRange : IntRange := ⟨max ti.range.lo 0, min ti.range.hi (len - 1)⟩
          some ⟨safeRange, FailSet.singleton .outOfBounds⟩
      else none
    | none => none
  | .raise a => some ⟨⟨0, 0⟩, FailSet.singleton a⟩
  | .discard e1 e2 =>
    match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
    | some t1, some t2 =>
      -- S85 strict gate (`E_UNHANDLED_FAILURE`): discarded expression MUST have empty FailSet
      if t1.fails.isEmpty then some t2 else none
    | _, _ => none
  | .handleElse e caught handler =>
    match checkExpr sigs tenv e, checkExpr sigs tenv handler with
    | some te, some th =>
      let remFails := te.fails.diff caught
      some ⟨te.range.join th.range, remFails.union th.fails⟩
    | _, _ => none
  | .ifLe x k tB fB =>
    match tenv x with
    | none => none
    | some rx =>
      match checkExpr sigs (tenv.update x (rx.narrowLe k)) tB,
            checkExpr sigs (tenv.update x (rx.narrowGt k)) fB with
      | some tt, some tf => some (tt.join tf)
      | _, _ => none
  | .ifNeZero x nzB zB =>
    match tenv x with
    | none => none
    | some rx =>
      match checkExpr sigs (tenv.update x rx.narrowNeZero) nzB,
            checkExpr sigs (tenv.update x (IntRange.singleton 0)) zB with
      | some tnz, some tz => some (tnz.join tz)
      | _, _ => none
  | .call callee arg =>
    match sigs callee, checkExpr sigs tenv arg with
    | some sig, some targ =>
      -- Strict cross-module range check (no opaque imported range bypass) + pure argument gate
      if targ.fails.isEmpty && targ.range.subRangeBool sig.paramRange then
        some sig.retTy
      else none
    | _, _ => none

/-- Static check of a single function definition against its declared signature. -/
def checkFn (sigs : SigTable) (fn : FnDef) : Bool :=
  match checkExpr sigs (fun y => if y == fn.paramVar then some fn.sig.paramRange else none) fn.body with
  | some inferred => inferred.subTyBool fn.sig.retTy
  | none => false

/-- Static check of an entire self-hosted compiler module (fail-closed over all functions). -/
def checkModule (sigs : SigTable) (m : ModuleDef) : Bool :=
  m.fns.all (checkFn sigs)

/-- Static check of the full self-hosted compiler workspace (`v21` self-check gate). -/
def checkWorkspace (sigs : SigTable) (mods : List ModuleDef) : Bool :=
  mods.all (checkModule sigs)

/-! ## 5. Main Preservation & Soundness Theorem Suite -/

/-- Core expression soundness theorem: every statically accepted expression evaluates
    without ANY `SafetyFault` and produces a `Val` satisfying the inferred `StrictTy`. -/
theorem checkExpr_sound (oracle : CallOracle) (sigs : SigTable)
    (horacle : OracleSound oracle sigs) :
    ∀ (e : Expr) (tenv : TyEnv) (env : Env) (ty : StrictTy),
      EnvSatisfies env tenv →
      checkExpr sigs tenv e = some ty →
      ∃ v, eval oracle sigs env e = .val v ∧ v.satisfies ty := by
  intro e
  induction e with
  | lit k =>
    intro tenv env ty _ hck
    simp only [checkExpr, Option.some.injEq] at hck
    subst hck
    exact ⟨.ok k, rfl, by simp [Val.satisfies, StrictTy.pure, IntRange.singleton, IntRange.mem]⟩
  | var x =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases hx : tenv x with
    | none => simp [hx] at hck
    | some r =>
      simp [hx] at hck
      subst hck
      obtain ⟨n, hn, hmem⟩ := henv x r hx
      exact ⟨.ok n, by simp [eval, hn], hmem⟩
  | add e1 e2 ih1 ih2 =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e1 with
    | none => simp [h1] at hck
    | some t1 =>
      cases h2 : checkExpr sigs tenv e2 with
      | none => simp [h1, h2] at hck
      | some t2 =>
        simp only [h1, h2] at hck
        split at hck
        · rename_i hempty
          simp only [Option.some.injEq] at hck
          subst hck
          simp only [Bool.and_eq_true] at hempty
          obtain ⟨v1, hev1, hsat1⟩ := ih1 tenv env t1 henv h1
          obtain ⟨v2, hev2, hsat2⟩ := ih2 tenv env t2 henv h2
          cases v1 with
          | fail a =>
            have hf := FailSet.isEmpty_no_mem hempty.1 a
            simp [Val.satisfies, hf] at hsat1
          | ok n1 =>
            cases v2 with
            | fail a =>
              have hf := FailSet.isEmpty_no_mem hempty.2 a
              simp [Val.satisfies, hf] at hsat2
            | ok n2 =>
              refine ⟨.ok (n1 + n2), ?_, IntRange.addRange_sound hsat1 hsat2⟩
              simp [eval, hev1, hev2]
        · simp at hck
  | sub e1 e2 ih1 ih2 =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e1 with
    | none => simp [h1] at hck
    | some t1 =>
      cases h2 : checkExpr sigs tenv e2 with
      | none => simp [h1, h2] at hck
      | some t2 =>
        simp only [h1, h2] at hck
        split at hck
        · rename_i hempty
          simp only [Option.some.injEq] at hck
          subst hck
          simp only [Bool.and_eq_true] at hempty
          obtain ⟨v1, hev1, hsat1⟩ := ih1 tenv env t1 henv h1
          obtain ⟨v2, hev2, hsat2⟩ := ih2 tenv env t2 henv h2
          cases v1 with
          | fail a =>
            have hf := FailSet.isEmpty_no_mem hempty.1 a
            simp [Val.satisfies, hf] at hsat1
          | ok n1 =>
            cases v2 with
            | fail a =>
              have hf := FailSet.isEmpty_no_mem hempty.2 a
              simp [Val.satisfies, hf] at hsat2
            | ok n2 =>
              refine ⟨.ok (n1 - n2), ?_, IntRange.subRangeOp_sound hsat1 hsat2⟩
              simp [eval, hev1, hev2]
        · simp at hck
  | neg e ih =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e with
    | none => simp [h1] at hck
    | some t =>
      simp only [h1] at hck
      split at hck
      · rename_i hempty
        simp only [Option.some.injEq] at hck
        subst hck
        obtain ⟨v, hev, hsat⟩ := ih tenv env t henv h1
        cases v with
        | fail a =>
          have hf := FailSet.isEmpty_no_mem hempty a
          simp [Val.satisfies, hf] at hsat
        | ok n =>
          refine ⟨.ok (-n), ?_, IntRange.negRange_sound hsat⟩
          simp [eval, hev]
      · simp at hck
  | div e1 e2 ih1 ih2 =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e1 with
    | none => simp [h1] at hck
    | some t1 =>
      cases h2 : checkExpr sigs tenv e2 with
      | none => simp [h1, h2] at hck
      | some t2 =>
        simp only [h1, h2] at hck
        split at hck
        · rename_i hempty
          simp only [Option.some.injEq] at hck
          subst hck
          simp only [Bool.and_eq_true] at hempty
          obtain ⟨v1, hev1, hsat1⟩ := ih1 tenv env t1 henv h1
          obtain ⟨v2, hev2, hsat2⟩ := ih2 tenv env t2 henv h2
          cases v1 with
          | fail a =>
            have hf := FailSet.isEmpty_no_mem hempty.1 a
            simp [Val.satisfies, hf] at hsat1
          | ok n1 =>
            cases v2 with
            | fail a =>
              have hf := FailSet.isEmpty_no_mem hempty.2 a
              simp [Val.satisfies, hf] at hsat2
            | ok n2 =>
              by_cases hzero : n2 = 0
              · subst hzero
                by_cases hnz : t2.range.isNonZeroBool = true
                · exfalso
                  exact IntRange.isNonZeroBool_sound hnz 0 hsat2 rfl
                · have hnzf : t2.range.isNonZeroBool = false := by
                    cases h : t2.range.isNonZeroBool
                    · rfl
                    · exact absurd h hnz
                  refine ⟨.fail .divByZero, ?_, ?_⟩
                  · simp [eval, hev1, hev2]
                  · simp [Val.satisfies, hnzf, FailSet.mem_singleton_self]
              · have hzb : (n2 == 0) = false := by
                  simp [hzero]
                refine ⟨.ok (Int.tdiv n1 n2), ?_, divResultRange_sound hsat1⟩
                simp [eval, hev1, hev2, hzb]
        · simp at hck
  | arrIdx idx len ih =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv idx with
    | none => simp [h1] at hck
    | some ti =>
      simp only [h1] at hck
      split at hck
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨v, hev, hsat⟩ := ih tenv env ti henv h1
        cases v with
        | fail a =>
          have hf := FailSet.isEmpty_no_mem hcond.1 a
          simp [Val.satisfies, hf] at hsat
        | ok i =>
          split at hck
          · rename_i hsafe
            simp only [Option.some.injEq] at hck
            subst hck
            have hbounds := IntRange.isSafeIndexBool_sound hsafe hsat
            have hgb : (decide (0 ≤ i) && decide (i < len)) = true := by
              simp [hbounds.1, hbounds.2]
            refine ⟨.ok i, ?_, hsat⟩
            simp [eval, hev, hgb]
          · simp only [Option.some.injEq] at hck
            subst hck
            by_cases hbounds : 0 ≤ i ∧ i < len
            · have hgb : (decide (0 ≤ i) && decide (i < len)) = true := by
                simp [hbounds.1, hbounds.2]
              refine ⟨.ok i, ?_, ?_⟩
              · simp [eval, hev, hgb]
              · simp only [Val.satisfies, IntRange.mem] at *
                omega
            · have hgb : (decide (0 ≤ i) && decide (i < len)) = false := by
                by_cases h0 : 0 ≤ i
                · have hlt : ¬ (i < len) := fun h => hbounds ⟨h0, h⟩
                  simp [h0, hlt]
                · simp [h0]
              refine ⟨.fail .outOfBounds, ?_, ?_⟩
              · simp [eval, hev, hgb]
              · simp [Val.satisfies, FailSet.mem_singleton_self]
      · simp at hck
  | raise a =>
    intro tenv env ty _ hck
    simp only [checkExpr, Option.some.injEq] at hck
    subst hck
    exact ⟨.fail a, rfl, FailSet.mem_singleton_self a⟩
  | discard e1 e2 ih1 ih2 =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e1 with
    | none => simp [h1] at hck
    | some t1 =>
      cases h2 : checkExpr sigs tenv e2 with
      | none => simp [h1, h2] at hck
      | some t2 =>
        simp only [h1, h2] at hck
        split at hck
        · rename_i hempty
          simp only [Option.some.injEq] at hck
          subst hck
          obtain ⟨v1, hev1, hsat1⟩ := ih1 tenv env t1 henv h1
          cases v1 with
          | fail a =>
            have hf := FailSet.isEmpty_no_mem hempty a
            simp [Val.satisfies, hf] at hsat1
          | ok n1 =>
            obtain ⟨v2, hev2, hsat2⟩ := ih2 tenv env t2 henv h2
            refine ⟨v2, ?_, hsat2⟩
            simp [eval, hev1, hev2]
        · simp at hck
  | handleElse e caught handler ihe ihh =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases h1 : checkExpr sigs tenv e with
    | none => simp [h1] at hck
    | some te =>
      cases h2 : checkExpr sigs tenv handler with
      | none => simp [h1, h2] at hck
      | some th =>
        simp only [h1, h2, Option.some.injEq] at hck
        subst hck
        obtain ⟨ve, heve, hsate⟩ := ihe tenv env te henv h1
        cases ve with
        | ok n =>
          refine ⟨.ok n, ?_, IntRange.mem_join_left hsate⟩
          simp [eval, heve]
        | fail a =>
          by_cases hc : caught.mem a = true
          · obtain ⟨vh, hevh, hsath⟩ := ihh tenv env th henv h2
            refine ⟨vh, ?_, ?_⟩
            · simp [eval, heve, hc, hevh]
            · cases vh with
              | ok n => exact IntRange.mem_join_right hsath
              | fail b =>
                simp only [Val.satisfies] at *
                rw [FailSet.mem_union, hsath]
                simp
          · have hcf : caught.mem a = false := by
              cases h : caught.mem a
              · rfl
              · exact absurd h hc
            refine ⟨.fail a, ?_, ?_⟩
            · simp [eval, heve, hcf]
            · simp only [Val.satisfies] at *
              rw [FailSet.mem_union, FailSet.mem_diff, hsate, hcf]
              rfl
  | ifLe x k tB fB iht ihf =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases hx : tenv x with
    | none => simp [hx] at hck
    | some rx =>
      simp only [hx] at hck
      cases ht : checkExpr sigs (tenv.update x (rx.narrowLe k)) tB with
      | none => simp [ht] at hck
      | some tt =>
        cases hf : checkExpr sigs (tenv.update x (rx.narrowGt k)) fB with
        | none => simp [ht, hf] at hck
        | some tf =>
          simp only [ht, hf, Option.some.injEq] at hck
          subst hck
          obtain ⟨n, hval, hmem⟩ := henv x rx hx
          by_cases hle : n ≤ k
          · have henvT := envSatisfies_update henv hval (IntRange.narrowLe_sound hmem hle)
            obtain ⟨v, hev, hsat⟩ := iht _ env tt henvT ht
            refine ⟨v, ?_, Val.satisfies_join_left hsat⟩
            simp [eval, hval, hle, hev]
          · have henvF := envSatisfies_update henv hval (IntRange.narrowGt_sound hmem hle)
            obtain ⟨v, hev, hsat⟩ := ihf _ env tf henvF hf
            refine ⟨v, ?_, Val.satisfies_join_right hsat⟩
            simp [eval, hval, hle, hev]
  | ifNeZero x nzB zB ihnz ihz =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases hx : tenv x with
    | none => simp [hx] at hck
    | some rx =>
      simp only [hx] at hck
      cases hnz : checkExpr sigs (tenv.update x rx.narrowNeZero) nzB with
      | none => simp [hnz] at hck
      | some tnz =>
        cases hz : checkExpr sigs (tenv.update x (IntRange.singleton 0)) zB with
        | none => simp [hnz, hz] at hck
        | some tz =>
          simp only [hnz, hz, Option.some.injEq] at hck
          subst hck
          obtain ⟨n, hval, hmem⟩ := henv x rx hx
          by_cases hzero : n = 0
          · subst hzero
            have hmem0 : (IntRange.singleton 0).mem 0 := by
              simp [IntRange.singleton, IntRange.mem]
            have henvZ := envSatisfies_update henv hval hmem0
            obtain ⟨v, hev, hsat⟩ := ihz _ env tz henvZ hz
            refine ⟨v, ?_, Val.satisfies_join_right hsat⟩
            simp [eval, hval, hev]
          · have hzb : (n == 0) = false := by simp [hzero]
            have henvNZ := envSatisfies_update henv hval (IntRange.narrowNeZero_sound hmem hzero)
            obtain ⟨v, hev, hsat⟩ := ihnz _ env tnz henvNZ hnz
            refine ⟨v, ?_, Val.satisfies_join_left hsat⟩
            simp [eval, hval, hzb, hev]
  | call callee arg ih =>
    intro tenv env ty henv hck
    simp only [checkExpr] at hck
    cases hsig : sigs callee with
    | none => simp [hsig] at hck
    | some sig =>
      cases harg : checkExpr sigs tenv arg with
      | none => simp [hsig, harg] at hck
      | some targ =>
        simp only [hsig, harg] at hck
        split at hck
        · rename_i hcond
          simp only [Option.some.injEq] at hck
          subst hck
          simp only [Bool.and_eq_true, IntRange.subRangeBool_iff] at hcond
          obtain ⟨varg, hevarg, hsatarg⟩ := ih tenv env targ henv harg
          cases varg with
          | fail a =>
            have hf := FailSet.isEmpty_no_mem hcond.1 a
            simp [Val.satisfies, hf] at hsatarg
          | ok n =>
            have hparam : sig.paramRange.mem n := IntRange.subRange_mem hcond.2 hsatarg
            have hgb : (decide (sig.paramRange.lo ≤ n) && decide (n ≤ sig.paramRange.hi)) = true := by
              simp [hparam.1, hparam.2]
            obtain ⟨vres, hevres, hsatres⟩ := horacle callee sig n hsig hparam
            refine ⟨vres, ?_, hsatres⟩
            simp [eval, hsig, hevarg, hgb, hevres]
        · simp at hck

/-- Fault-freedom corollary: no statically accepted expression can ever produce a `SafetyFault`. -/
theorem checkExpr_no_fault {oracle : CallOracle} {sigs : SigTable}
    {tenv : TyEnv} {env : Env} {e : Expr} {ty : StrictTy}
    (horacle : OracleSound oracle sigs) (henv : EnvSatisfies env tenv)
    (hck : checkExpr sigs tenv e = some ty) (f : SafetyFault) :
    eval oracle sigs env e ≠ .fault f := by
  obtain ⟨v, hev, _⟩ := checkExpr_sound oracle sigs horacle e tenv env ty henv hck
  rw [hev]
  intro hcontra
  cases hcontra

/-- Pure-result soundness: if the inferred `FailSet` is empty, evaluation strictly produces
    `Val.ok n` within the inferred `IntRange` (never any `Val.fail` atom). -/
theorem checkExpr_pure_is_ok {oracle : CallOracle} {sigs : SigTable}
    {tenv : TyEnv} {env : Env} {e : Expr} {ty : StrictTy}
    (horacle : OracleSound oracle sigs) (henv : EnvSatisfies env tenv)
    (hck : checkExpr sigs tenv e = some ty) (hpure : ty.fails.isEmpty = true) :
    ∃ n, eval oracle sigs env e = .val (.ok n) ∧ ty.range.mem n := by
  obtain ⟨v, hev, hsat⟩ := checkExpr_sound oracle sigs horacle e tenv env ty henv hck
  cases v with
  | ok n => exact ⟨n, hev, hsat⟩
  | fail a =>
    have hf := FailSet.isEmpty_no_mem hpure a
    simp [Val.satisfies, hf] at hsat

/-- `S85` wildcard-discard soundness: any expression whose inferred `FailSet` contains
    at least one failure atom is rejected by `checkExpr` in a `discard` position. -/
theorem s85_discard_rejects_fallible {sigs : SigTable} {tenv : TyEnv}
    {e1 e2 : Expr} {t1 : StrictTy} {a : FailAtom}
    (h1 : checkExpr sigs tenv e1 = some t1) (hmem : t1.fails.mem a = true) :
    checkExpr sigs tenv (.discard e1 e2) = none := by
  simp only [checkExpr, h1]
  cases h2 : checkExpr sigs tenv e2 with
  | none => rfl
  | some t2 =>
    have hne : t1.fails.isEmpty = false := by
      cases he : t1.fails.isEmpty
      · rfl
      · have hf := FailSet.isEmpty_no_mem he a
        rw [hmem] at hf
        cases hf
    simp [hne]

/-- Full `else` discharge soundness: catching all failures of `e` with a pure handler
    yields a completely failure-free `StrictTy`. -/
theorem handleElse_full_discharge_pure {sigs : SigTable} {tenv : TyEnv}
    {e handler : Expr} {te th : StrictTy}
    (he : checkExpr sigs tenv e = some te)
    (hh : checkExpr sigs tenv handler = some th)
    (hpure : th.fails.isEmpty = true) :
    ∃ ty, checkExpr sigs tenv (.handleElse e te.fails handler) = some ty ∧
          ty.fails.isEmpty = true := by
  refine ⟨⟨te.range.join th.range, (te.fails.diff te.fails).union th.fails⟩, ?_, ?_⟩
  · simp [checkExpr, he, hh]
  · have hdiff := (FailSet.isEmpty_iff_eq_empty _).mp (FailSet.diff_self_empty te.fails)
    have hth := (FailSet.isEmpty_iff_eq_empty _).mp hpure
    rw [hdiff, hth, FailSet.union_empty_left]
    rfl

/-- Function-level preservation: every statically checked function (`checkFn = true`)
    evaluates fault-free at its return boundary for every in-range argument, preserving
    both its declared `IntRange` and its declared `FailSet`. -/
theorem checkFn_sound {oracle : CallOracle} {sigs : SigTable} {fn : FnDef}
    (horacle : OracleSound oracle sigs) (hfn : checkFn sigs fn = true)
    {arg : Int} (harg : fn.sig.paramRange.mem arg) :
    ∃ v, evalFnChecked oracle sigs fn arg = .val v ∧ v.satisfies fn.sig.retTy := by
  unfold checkFn at hfn
  cases hck : checkExpr sigs (fun y => if y == fn.paramVar then some fn.sig.paramRange else none) fn.body with
  | none =>
    rw [hck] at hfn
    cases hfn
  | some inferred =>
    rw [hck] at hfn
    rw [StrictTy.subTyBool_iff] at hfn
    have henv : EnvSatisfies (fun y => if y == fn.paramVar then some arg else none)
                             (fun y => if y == fn.paramVar then some fn.sig.paramRange else none) := by
      intro x r hx
      by_cases hxv : x == fn.paramVar
      · simp [hxv] at hx
        subst hx
        exact ⟨arg, by simp [hxv], harg⟩
      · simp [hxv] at hx
    obtain ⟨v, hev, hsat⟩ := checkExpr_sound oracle sigs horacle fn.body _ _ inferred henv hck
    have hsatRet : v.satisfies fn.sig.retTy := Val.satisfies_subTy hsat hfn
    unfold evalFnChecked
    rw [hev]
    cases v with
    | ok n =>
      have hgb : (decide (fn.sig.retTy.range.lo ≤ n) && decide (n ≤ fn.sig.retTy.range.hi)) = true := by
        simp [hsatRet.1, hsatRet.2]
      exact ⟨.ok n, by simp [hgb], hsatRet⟩
    | fail a =>
      have hmem : fn.sig.retTy.fails.mem a = true := hsatRet
      exact ⟨.fail a, by simp [hmem], hsatRet⟩

/-- Non-failure return guarantee: if a checked function declares `retTy.fails = empty`,
    it can NEVER return a failure atom or fault with `unhandledReturnFailure`. -/
theorem checkFn_pure_no_failure_return {oracle : CallOracle} {sigs : SigTable} {fn : FnDef}
    (horacle : OracleSound oracle sigs) (hfn : checkFn sigs fn = true)
    (hpure : fn.sig.retTy.fails.isEmpty = true)
    {arg : Int} (harg : fn.sig.paramRange.mem arg) :
    ∃ n, evalFnChecked oracle sigs fn arg = .val (.ok n) ∧ fn.sig.retTy.range.mem n := by
  obtain ⟨v, hev, hsat⟩ := checkFn_sound horacle hfn harg
  cases v with
  | ok n => exact ⟨n, hev, hsat⟩
  | fail a =>
    have hf := FailSet.isEmpty_no_mem hpure a
    simp [Val.satisfies, hf] at hsat

/-- Module-level preservation: every function in a statically checked module satisfies
    strict range-refinement and unhandled-failure preservation. -/
theorem checkModule_sound {oracle : CallOracle} {sigs : SigTable} {m : ModuleDef}
    (horacle : OracleSound oracle sigs) (hmod : checkModule sigs m = true)
    {fn : FnDef} (hmem : fn ∈ m.fns) {arg : Int} (harg : fn.sig.paramRange.mem arg) :
    ∃ v, evalFnChecked oracle sigs fn arg = .val v ∧ v.satisfies fn.sig.retTy := by
  unfold checkModule at hmod
  have hfn : checkFn sigs fn = true := List.all_eq_true.mp hmod fn hmem
  exact checkFn_sound horacle hfn harg

/-- Workspace-level `v21` self-check preservation theorem: if `checkWorkspace` passes across
    all self-hosted compiler modules, then EVERY function in EVERY module preserves strict
    range refinement and unignorable failure-atom containment with zero safety faults. -/
theorem checkWorkspace_sound {oracle : CallOracle} {sigs : SigTable} {mods : List ModuleDef}
    (horacle : OracleSound oracle sigs) (hws : checkWorkspace sigs mods = true)
    {m : ModuleDef} (hm : m ∈ mods) {fn : FnDef} (hfn : fn ∈ m.fns)
    {arg : Int} (harg : fn.sig.paramRange.mem arg) :
    ∃ v, evalFnChecked oracle sigs fn arg = .val v ∧ v.satisfies fn.sig.retTy := by
  unfold checkWorkspace at hws
  have hmod : checkModule sigs m = true := List.all_eq_true.mp hws m hm
  exact checkModule_sound horacle hmod hfn harg

/-- Workspace self-check compositional law: checking `mods1 ++ mods2` is exact conjunction. -/
theorem checkWorkspace_append (sigs : SigTable) (mods1 mods2 : List ModuleDef) :
    checkWorkspace sigs (mods1 ++ mods2) =
      (checkWorkspace sigs mods1 && checkWorkspace sigs mods2) := by
  unfold checkWorkspace
  simp [List.all_append]

/-- Fail-closed workspace gate: a single ill-typed function in any module rejects the
    entire workspace self-check. -/
theorem checkWorkspace_fail_closed {sigs : SigTable} {mods : List ModuleDef}
    {m : ModuleDef} {fn : FnDef}
    (hm : m ∈ mods) (hfn : fn ∈ m.fns) (hbad : checkFn sigs fn = false) :
    checkWorkspace sigs mods = false := by
  cases hws : checkWorkspace sigs mods
  · rfl
  · unfold checkWorkspace at hws
    have hmod : checkModule sigs m = true := List.all_eq_true.mp hws m hm
    unfold checkModule at hmod
    have hok : checkFn sigs fn = true := List.all_eq_true.mp hmod fn hfn
    rw [hbad] at hok
    cases hok

/-- Cross-module call-chain preservation: if `f1` in module `m1` calls `f2` in module `m2`
    and both pass `checkWorkspace`, chaining `f2` then `f1` preserves strict range & failure
    contracts end-to-end. -/
theorem cross_module_call_chain_sound {oracle : CallOracle} {sigs : SigTable}
    {mods : List ModuleDef} (horacle : OracleSound oracle sigs)
    (hws : checkWorkspace sigs mods = true)
    {m1 m2 : ModuleDef} {f1 f2 : FnDef}
    (hm1 : m1 ∈ mods) (hf1 : f1 ∈ m1.fns)
    (hm2 : m2 ∈ mods) (hf2 : f2 ∈ m2.fns)
    (hpure2 : f2.sig.retTy.fails.isEmpty = true)
    (hlink : f2.sig.retTy.range.SubRange f1.sig.paramRange)
    {x : Int} (hx : f2.sig.paramRange.mem x) :
    ∃ mid v,
      evalFnChecked oracle sigs f2 x = .val (.ok mid) ∧
      evalFnChecked oracle sigs f1 mid = .val v ∧
      v.satisfies f1.sig.retTy := by
  have hmod2 : checkModule sigs m2 = true := List.all_eq_true.mp hws m2 hm2
  have hfn2 : checkFn sigs f2 = true := List.all_eq_true.mp hmod2 f2 hf2
  obtain ⟨mid, hev2, hmid⟩ := checkFn_pure_no_failure_return horacle hfn2 hpure2 hx
  have harg1 : f1.sig.paramRange.mem mid := IntRange.subRange_mem hlink hmid
  obtain ⟨v, hev1, hv⟩ := checkWorkspace_sound horacle hws hm1 hf1 harg1
  exact ⟨mid, v, hev2, hev1, hv⟩

/-! ## 6. Negative-Control Refutation Theorems (`¬ ...`) -/

/-- Buggy checker #1: omits `S85` `t1.fails.isEmpty` check on `discard`. -/
def buggyCheckDiscardNoS85 (sigs : SigTable) (tenv : TyEnv) (e1 e2 : Expr) : Option StrictTy :=
  match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
  | some _, some t2 => some t2
  | _, _ => none

/-- Negative control 1: omitting the `S85` discard check breaks fault-freedom. -/
theorem neg_ctrl_buggy_discard_allows_s85_leak :
    ¬ (∀ (sigs : SigTable) (tenv : TyEnv) (env : Env) (e1 e2 : Expr) (ty : StrictTy),
        EnvSatisfies env tenv →
        buggyCheckDiscardNoS85 sigs tenv e1 e2 = some ty →
        ∃ v, eval (fun _ _ => .fault .missingCallee) sigs env (.discard e1 e2) = .val v) := by
  intro h
  have hck : buggyCheckDiscardNoS85 (fun _ => none) (fun _ => none)
      (.raise .outOfBounds) (.lit 0) = some (StrictTy.pure (IntRange.singleton 0)) := rfl
  have henv : EnvSatisfies (fun _ => none) (fun _ => none) := by
    intro x r hx; cases hx
  obtain ⟨v, hev⟩ := h (fun _ => none) (fun _ => none) (fun _ => none)
    (.raise .outOfBounds) (.lit 0) (StrictTy.pure (IntRange.singleton 0)) henv hck
  simp [eval] at hev

/-- Buggy checker #2: omits `subRangeBool` on cross-module calls (opaque imported range bypass). -/
def buggyCheckCallOpaqueBypass (sigs : SigTable) (tenv : TyEnv) (callee : FnId) (arg : Expr) :
    Option StrictTy :=
  match sigs callee, checkExpr sigs tenv arg with
  | some sig, some targ =>
    if targ.fails.isEmpty then some sig.retTy else none
  | _, _ => none

/-- Negative control 2: skipping imported parameter-range subtyping causes `rangeViolationFault`. -/
theorem neg_ctrl_buggy_imported_range_bypass :
    ¬ (∀ (sigs : SigTable) (tenv : TyEnv) (env : Env) (cid : FnId) (arg : Expr) (ty : StrictTy),
        EnvSatisfies env tenv →
        buggyCheckCallOpaqueBypass sigs tenv cid arg = some ty →
        ∃ v, eval (fun _ n => .val (.ok n)) sigs env (.call cid arg) = .val v) := by
  intro h
  let sig : FnSig := ⟨1, 0, ⟨0, 10⟩, StrictTy.pure ⟨0, 10⟩⟩
  let sigs : SigTable := fun id => if id == 0 then some sig else none
  let tenv : TyEnv := fun x => if x == 0 then some ⟨-1, 10⟩ else none
  let env : Env := fun x => if x == 0 then some (-1) else none
  have henv : EnvSatisfies env tenv := by
    intro x r hx
    simp only [tenv] at hx
    split at hx
    · rename_i hx0
      simp only [Option.some.injEq] at hx
      subst hx
      have hx0' : x = 0 := by simpa using hx0
      subst hx0'
      exact ⟨-1, by simp [env], by simp [IntRange.mem]⟩
    · cases hx
  have hck : buggyCheckCallOpaqueBypass sigs tenv 0 (.var 0) = some sig.retTy := rfl
  obtain ⟨v, hev⟩ := h sigs tenv env 0 (.var 0) sig.retTy henv hck
  simp [eval, sigs, env, sig] at hev

/-- Buggy checker #3: omits `#divByZero` when divisor range contains `0`. -/
def buggyCheckDivNoZeroTrack (sigs : SigTable) (tenv : TyEnv) (e1 e2 : Expr) : Option StrictTy :=
  match checkExpr sigs tenv e1, checkExpr sigs tenv e2 with
  | some t1, some t2 =>
    if t1.fails.isEmpty && t2.fails.isEmpty then some (StrictTy.pure (divResultRange t1.range))
    else none
  | _, _ => none

/-- Negative control 3: ignoring `#divByZero` on `int[0..=5]` breaks `Val.satisfies`. -/
theorem neg_ctrl_buggy_div_omits_divByZero :
    ¬ (∀ (sigs : SigTable) (tenv : TyEnv) (env : Env) (e1 e2 : Expr) (ty : StrictTy),
        EnvSatisfies env tenv →
        buggyCheckDivNoZeroTrack sigs tenv e1 e2 = some ty →
        ∃ v, eval (fun _ _ => .fault .missingCallee) sigs env (.div e1 e2) = .val v ∧
             v.satisfies ty) := by
  intro h
  let tenv : TyEnv := fun x => if x == 0 then some ⟨0, 5⟩ else none
  let env : Env := fun x => if x == 0 then some 0 else none
  have henv : EnvSatisfies env tenv := by
    intro x r hx
    simp only [tenv] at hx
    split at hx
    · rename_i hx0
      simp only [Option.some.injEq] at hx
      subst hx
      have hx0' : x = 0 := by simpa using hx0
      subst hx0'
      exact ⟨0, by simp [env], by simp [IntRange.mem]⟩
    · cases hx
  have hck : buggyCheckDivNoZeroTrack (fun _ => none) tenv (.lit 10) (.var 0) =
      some (StrictTy.pure (divResultRange (IntRange.singleton 10))) := rfl
  obtain ⟨v, hev, hsat⟩ := h (fun _ => none) tenv env (.lit 10) (.var 0) _ henv hck
  simp [eval, env] at hev
  subst hev
  simp [Val.satisfies, StrictTy.pure, FailSet.empty, FailSet.mem] at hsat

/-- Buggy checker #4: off-by-one array bounds check (`hi ≤ len` instead of `hi < len`). -/
def buggyCheckArrIdxOffByOne (sigs : SigTable) (tenv : TyEnv) (idx : Expr) (len : Int) :
    Option StrictTy :=
  match checkExpr sigs tenv idx with
  | some ti =>
    if ti.fails.isEmpty && decide (0 ≤ ti.range.lo) && decide (ti.range.hi ≤ len) then
      some (StrictTy.pure ti.range)
    else none
  | none => none

/-- Negative control 4: off-by-one `hi ≤ len` allows `#outOfBounds` under pure `FailSet.empty`. -/
theorem neg_ctrl_buggy_arrIdx_off_by_one :
    ¬ (∀ (sigs : SigTable) (tenv : TyEnv) (env : Env) (idx : Expr) (len : Int) (ty : StrictTy),
        EnvSatisfies env tenv →
        buggyCheckArrIdxOffByOne sigs tenv idx len = some ty →
        ∃ v, eval (fun _ _ => .fault .missingCallee) sigs env (.arrIdx idx len) = .val v ∧
             v.satisfies ty) := by
  intro h
  let tenv : TyEnv := fun x => if x == 0 then some ⟨0, 4⟩ else none
  let env : Env := fun x => if x == 0 then some 4 else none
  have henv : EnvSatisfies env tenv := by
    intro x r hx
    simp only [tenv] at hx
    split at hx
    · rename_i hx0
      simp only [Option.some.injEq] at hx
      subst hx
      have hx0' : x = 0 := by simpa using hx0
      subst hx0'
      exact ⟨4, by simp [env], by simp [IntRange.mem]⟩
    · cases hx
  have hck : buggyCheckArrIdxOffByOne (fun _ => none) tenv (.var 0) 4 =
      some (StrictTy.pure ⟨0, 4⟩) := rfl
  obtain ⟨v, hev, hsat⟩ := h (fun _ => none) tenv env (.var 0) 4 (StrictTy.pure ⟨0, 4⟩) henv hck
  simp [eval, env] at hev
  subst hev
  simp [Val.satisfies, StrictTy.pure, FailSet.empty, FailSet.mem] at hsat

/-- Buggy checker #5: `else` handler clears ALL failures regardless of `caught`. -/
def buggyCheckHandleElseOverDischarge (sigs : SigTable) (tenv : TyEnv)
    (e : Expr) (_caught : FailSet) (handler : Expr) : Option StrictTy :=
  match checkExpr sigs tenv e, checkExpr sigs tenv handler with
  | some te, some th => some ⟨te.range.join th.range, th.fails⟩
  | _, _ => none

/-- Negative control 5: over-discharging uncaught failure atoms breaks failure containment. -/
theorem neg_ctrl_buggy_else_over_discharge :
    ¬ (∀ (sigs : SigTable) (tenv : TyEnv) (env : Env)
         (e handler : Expr) (caught : FailSet) (ty : StrictTy),
        EnvSatisfies env tenv →
        buggyCheckHandleElseOverDischarge sigs tenv e caught handler = some ty →
        ∃ v, eval (fun _ _ => .fault .missingCallee) sigs env (.handleElse e caught handler) = .val v ∧
             v.satisfies ty) := by
  intro h
  have henv : EnvSatisfies (fun _ => none) (fun _ => none) := by
    intro x r hx; cases hx
  have hck : buggyCheckHandleElseOverDischarge (fun _ => none) (fun _ => none)
      (.raise .outOfBounds) (FailSet.singleton .divByZero) (.lit 0) =
      some ⟨⟨0, 0⟩, FailSet.empty⟩ := rfl
  obtain ⟨v, hev, hsat⟩ := h (fun _ => none) (fun _ => none) (fun _ => none)
    (.raise .outOfBounds) (.lit 0) (FailSet.singleton .divByZero) ⟨⟨0, 0⟩, FailSet.empty⟩ henv hck
  simp [eval, FailSet.singleton, FailSet.mem] at hev
  subst hev
  simp [Val.satisfies, FailSet.empty, FailSet.mem] at hsat

/-- Buggy workspace checker #6: uses `List.any` instead of `List.all`. -/
def buggyCheckWorkspaceAny (sigs : SigTable) (mods : List ModuleDef) : Bool :=
  mods.any (checkModule sigs)

/-- Negative control 6: non-fail-closed `any` workspace gate accepts a workspace with a bad module. -/
theorem neg_ctrl_buggy_workspace_any_not_fail_closed :
    ¬ (∀ (sigs : SigTable) (mods : List ModuleDef),
        buggyCheckWorkspaceAny sigs mods = true →
        ∀ m ∈ mods, checkModule sigs m = true) := by
  intro h
  let goodFn : FnDef := ⟨⟨0, 0, ⟨0, 5⟩, StrictTy.pure ⟨0, 5⟩⟩, 0, .var 0⟩
  let badFn  : FnDef := ⟨⟨1, 1, ⟨0, 5⟩, StrictTy.pure ⟨0, 5⟩⟩, 0, .discard (.raise .err) (.lit 0)⟩
  let mGood : ModuleDef := ⟨0, [goodFn]⟩
  let mBad  : ModuleDef := ⟨1, [badFn]⟩
  have hbug : buggyCheckWorkspaceAny (fun _ => none) [mGood, mBad] = true := rfl
  have hbadOk := h (fun _ => none) [mGood, mBad] hbug mBad (by simp)
  have hbadFalse : checkModule (fun _ => none) mBad = false := rfl
  rw [hbadFalse] at hbadOk
  cases hbadOk

/-! ## 7. Executable `rfl` / `decide` Witnesses -/

/-- Witness 1: strict range subtyping accepts `[0..=5] <: [0..=10]`. -/
theorem witness_strict_subrange_accepts :
    IntRange.subRangeBool ⟨0, 5⟩ ⟨0, 10⟩ = true := rfl

/-- Witness 2: strict range subtyping rejects `[-1..=5] <: [0..=10]`. -/
theorem witness_strict_subrange_rejects :
    IntRange.subRangeBool ⟨-1, 5⟩ ⟨0, 10⟩ = false := rfl

/-- Witness 3: guard-narrowed array indexing (`if x <= 3 then arr[x] else 0`) on `x ∈ [0..=10]`
    is statically proven `#outOfBounds`-free (`FailSet.empty`). -/
theorem witness_guarded_arrIdx_pure :
    checkExpr (fun _ => none) (fun x => if x == 0 then some ⟨0, 10⟩ else none)
      (.ifLe 0 3 (.arrIdx (.var 0) 4) (.lit 0)) =
      some (StrictTy.pure ⟨0, 3⟩) := rfl

/-- Witness 4: unguarded division by `x ∈ [0..=5]` tracks unignorable `#divByZero`. -/
theorem witness_unguarded_div_tracks_divByZero :
    checkExpr (fun _ => none) (fun x => if x == 0 then some ⟨0, 5⟩ else none)
      (.div (.lit 10) (.var 0)) =
      some ⟨⟨-10, 10⟩, FailSet.singleton .divByZero⟩ := rfl

/-- Witness 5: `else #divByZero -> 0` discharges `#divByZero` completely to `FailSet.empty`. -/
theorem witness_handled_div_discharges_divByZero :
    checkExpr (fun _ => none) (fun x => if x == 0 then some ⟨0, 5⟩ else none)
      (.handleElse (.div (.lit 10) (.var 0)) (FailSet.singleton .divByZero) (.lit 0)) =
      some (StrictTy.pure ⟨-10, 10⟩) := rfl

/-- Witness 6: `S85` rejects discarding a fallible division (`_ = 10 / x; 1`). -/
theorem witness_s85_discard_rejects_fallible :
    checkExpr (fun _ => none) (fun x => if x == 0 then some ⟨0, 5⟩ else none)
      (.discard (.div (.lit 10) (.var 0)) (.lit 1)) = none := rfl

/-- Concrete two-module `v21` self-hosted compiler workspace fixture. -/
def v21CalleeSig : FnSig :=
  ⟨0, 0, ⟨1, 10⟩, StrictTy.pure ⟨1, 10⟩⟩

def v21CallerSig : FnSig :=
  ⟨1, 1, ⟨0, 10⟩, StrictTy.pure ⟨0, 10⟩⟩

def v21Sigs : SigTable :=
  fun id => if id == 0 then some v21CalleeSig
            else if id == 1 then some v21CallerSig
            else none

def v21Mod0 : ModuleDef :=
  ⟨0, [⟨v21CalleeSig, 0, .var 0⟩]⟩

def v21Mod1 : ModuleDef :=
  ⟨1, [⟨v21CallerSig, 0, .ifNeZero 0 (.call 0 (.var 0)) (.lit 0)⟩]⟩

def v21BadMod2 : ModuleDef :=
  ⟨2, [⟨⟨2, 2, ⟨0, 10⟩, StrictTy.pure ⟨0, 10⟩⟩, 0,
        .discard (.arrIdx (.var 0) 4) (.lit 0)⟩]⟩

/-- Witness 7: two-module `v21` self-check workspace with `ifNeZero`-narrowed cross-module call
    passes `checkWorkspace` cleanly. -/
theorem witness_v21_two_module_selfcheck_passes :
    checkWorkspace v21Sigs [v21Mod0, v21Mod1] = true := by decide

/-- Witness 8: adding a third module with an unhandled `#outOfBounds` discard fails closed. -/
theorem witness_v21_workspace_fail_closed_rejects_bad_module :
    checkWorkspace v21Sigs [v21Mod0, v21Mod1, v21BadMod2] = false := by decide

end ZedVerify.StrictRangeAndFailureSelfCheckPreservation
