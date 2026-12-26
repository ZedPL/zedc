/-
  Stage1DivModNonzeroGuardSound.lean
  CLAUDE S54 Static Division & Modulo `#divByZero` Nonzero Proof Obligation Soundness.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Extended integer interval domains `IntDomain` (`int`, `int[lo..=hi]`, `int[1..]`,
       `int[0..]`, `int[..=-1]`, singleton constants, and `d != 0` exclusion), interval
       arithmetic (`add`, `sub`), and decidable `provesNonZero` / `provesPos` obligations.
    2. Branch guard narrowing (`d != 0`, `d == 0`, `d > k`, `d >= k`, `d < k`, `d <= k`)
       for both `then` and `else` branches, proving semantic soundness, refinement, and
       endpoint tightening (`int[0..]` narrowed by `d != 0` yields `int[1..]`).
    3. S54 interval-guarded `div`/`mod` typing returning `int | #divByZero` whenever `0` is
       in the divisor interval (for `div`) or the divisor can be `≤ 0` (for `mod`), alongside
       Euclidean runtime semantics (`Int.ediv` / `Int.emod`).
    4. Core Stage 1 expression language with guarded `if`, arithmetic, `div`/`mod`, and
       `catchDivByZero`, proving full type soundness (`typeExpr_sound`), trap-freedom for
       `pureInt`, and safe `#divByZero` elimination under `if d != 0`, `if d == 0 ... else`,
       `if d > 0`, `int[1..]`, and shifted positive divisors (`x + 1` with `x : int[0..]`).
    5. Negative counterexample & S54 rejection theorems: zero-containing intervals,
       insufficiency of `d != 0` for `mod` (witness `d = -1`), negative intervals safe for
       `div` yet unsafe for `mod`, constant `0` / `-3` divisors, static rejection of
       unhandled `#divByZero` in arithmetic, off-by-one `d >= 0` guard failure, and
       inverted `d == 0` guard failure.
-/

namespace Stage1DivModNonzeroGuardSound

/-! ## 1. Extended Integer Interval Domains and Nonzero / Positive Obligations -/

/-- Extended integer interval domain with optional lower/upper bounds and an explicit
    nonzero refinement bit (`excludesZero`) established by `d != 0` branch guards. -/
structure IntDomain where
  lo : Option Int
  hi : Option Int
  excludesZero : Bool
  deriving DecidableEq, Repr

namespace IntDomain

def anyInt : IntDomain := ⟨none, none, false⟩
def posInt : IntDomain := ⟨some 1, none, false⟩
def nonNegInt : IntDomain := ⟨some 0, none, false⟩
def negInt : IntDomain := ⟨none, some (-1), false⟩
def closed (a b : Int) : IntDomain := ⟨some a, some b, false⟩
def singleton (k : Int) : IntDomain := ⟨some k, some k, decide (k ≠ 0)⟩
def nonZeroInt : IntDomain := ⟨none, none, true⟩

def loMem (o : Option Int) (x : Int) : Prop :=
  match o with | none => True | some a => a ≤ x

def hiMem (o : Option Int) (x : Int) : Prop :=
  match o with | none => True | some b => x ≤ b

def mem (d : IntDomain) (x : Int) : Prop :=
  loMem d.lo x ∧ hiMem d.hi x ∧ (d.excludesZero = true → x ≠ 0)

def provesNonZero (d : IntDomain) : Bool :=
  d.excludesZero ||
  (match d.lo with | some a => decide (0 < a) | none => false) ||
  (match d.hi with | some b => decide (b < 0) | none => false)

def provesPos (d : IntDomain) : Bool :=
  match d.lo with | some a => decide (0 < a) | none => false

def addOpt (o1 o2 : Option Int) : Option Int :=
  match o1, o2 with | some a, some b => some (a + b) | _, _ => none

def negOpt (o : Option Int) : Option Int :=
  match o with | some a => some (-a) | none => none

def add (d1 d2 : IntDomain) : IntDomain :=
  ⟨addOpt d1.lo d2.lo, addOpt d1.hi d2.hi, false⟩

def sub (d1 d2 : IntDomain) : IntDomain :=
  ⟨addOpt d1.lo (negOpt d2.hi), addOpt d1.hi (negOpt d2.lo), false⟩

def maxLo (o1 o2 : Option Int) : Option Int :=
  match o1, o2 with | none, o => o | o, none => o | some a, some b => some (max a b)

def minHi (o1 o2 : Option Int) : Option Int :=
  match o1, o2 with | none, o => o | o, none => o | some a, some b => some (min a b)

/-- Theorem 1 (Nonzero Proof Obligation Soundness):
    If `d.provesNonZero = true`, no member of `d` can be `0`. -/
theorem provesNonZero_sound {d : IntDomain} {x : Int}
    (hp : d.provesNonZero = true) (hx : d.mem x) : x ≠ 0 := by
  rcases hx with ⟨hlo, hhi, hnz⟩
  unfold provesNonZero at hp
  simp only [Bool.or_eq_true] at hp
  rcases hp with (hex | hpos) | hneg
  · exact hnz hex
  · cases hdl : d.lo with
    | none => simp [hdl] at hpos
    | some a => simp [hdl, loMem] at hpos hlo; omega
  · cases hdh : d.hi with
    | none => simp [hdh] at hneg
    | some b => simp [hdh, hiMem] at hneg hhi; omega

/-- Theorem 2 (Positive Proof Obligation Soundness):
    If `d.provesPos = true`, every member of `d` is strictly positive (`0 < x`). -/
theorem provesPos_sound {d : IntDomain} {x : Int}
    (hp : d.provesPos = true) (hx : d.mem x) : 0 < x := by
  rcases hx with ⟨hlo, _, _⟩
  unfold provesPos at hp
  cases hdl : d.lo with
  | none => simp [hdl] at hp
  | some a => simp [hdl, loMem] at hp hlo; omega

/-- Theorem 3 (Positivity Implies Nonzero):
    Any domain satisfying `provesPos` (for `mod`) also satisfies `provesNonZero` (for `div`). -/
theorem provesPos_implies_provesNonZero {d : IntDomain}
    (hp : d.provesPos = true) : d.provesNonZero = true := by
  unfold provesPos at hp
  unfold provesNonZero
  cases hdl : d.lo with
  | none => simp [hdl] at hp
  | some a => simp [hdl] at hp ⊢; exact Or.inl (Or.inr hp)

/-- Theorem 4 (Singleton Membership Characterization):
    `x ∈ singleton k` if and only if `x = k`. -/
theorem mem_singleton_iff (k x : Int) :
    (singleton k).mem x ↔ x = k := by
  unfold singleton mem loMem hiMem
  constructor
  · rintro ⟨h1, h2, _⟩; omega
  · intro h; subst h; exact ⟨Int.le_refl x, Int.le_refl x, fun hne => of_decide_eq_true hne⟩

/-- Theorem 5 (Interval Addition Soundness):
    If `x ∈ d1` and `y ∈ d2`, then `x + y ∈ d1.add d2`. -/
theorem domainAdd_sound {d1 d2 : IntDomain} {x y : Int}
    (hx : d1.mem x) (hy : d2.mem y) : (d1.add d2).mem (x + y) := by
  rcases hx with ⟨hlo1, hhi1, _⟩; rcases hy with ⟨hlo2, hhi2, _⟩
  refine ⟨?_, ?_, by intro h; cases h⟩
  · cases h1 : d1.lo <;> cases h2 : d2.lo <;> simp [add, addOpt, loMem, h1, h2] at hlo1 hlo2 ⊢; omega
  · cases h1 : d1.hi <;> cases h2 : d2.hi <;> simp [add, addOpt, hiMem, h1, h2] at hhi1 hhi2 ⊢; omega

/-- Theorem 6 (Interval Subtraction Soundness):
    If `x ∈ d1` and `y ∈ d2`, then `x - y ∈ d1.sub d2`. -/
theorem domainSub_sound {d1 d2 : IntDomain} {x y : Int}
    (hx : d1.mem x) (hy : d2.mem y) : (d1.sub d2).mem (x - y) := by
  rcases hx with ⟨hlo1, hhi1, _⟩; rcases hy with ⟨hlo2, hhi2, _⟩
  refine ⟨?_, ?_, by intro h; cases h⟩
  · cases h1 : d1.lo <;> cases h2 : d2.hi <;>
      simp [sub, addOpt, negOpt, loMem, hiMem, h1, h2] at hlo1 hhi2 ⊢; omega
  · cases h1 : d1.hi <;> cases h2 : d2.lo <;>
      simp [sub, addOpt, negOpt, loMem, hiMem, h1, h2] at hhi1 hlo2 ⊢; omega

end IntDomain

/-! ## 2. Branch Guard Narrowing (`if d != 0`, `if d > 0`, `if d >= 1`, ...) -/

/-- Relational guards on an integer variable used for path-sensitive refinement. -/
inductive Guard where
  | neqZero | eqZero | gt (k : Int) | ge (k : Int) | lt (k : Int) | le (k : Int)
  deriving DecidableEq, Repr

def evalGuard (g : Guard) (x : Int) : Bool :=
  match g with
  | .neqZero => decide (x ≠ 0)
  | .eqZero  => decide (x = 0)
  | .gt k    => decide (k < x)
  | .ge k    => decide (k ≤ x)
  | .lt k    => decide (x < k)
  | .le k    => decide (x ≤ k)

def negGuard (g : Guard) : Guard :=
  match g with
  | .neqZero => .eqZero | .eqZero => .neqZero
  | .gt k => .le k | .ge k => .lt k | .lt k => .ge k | .le k => .gt k

/-- Path-sensitive domain narrowing when guard `g` holds (`then` branch).
    For `neqZero`, boundary zeros tighten (`lo = some 0 ↦ some 1`, `hi = some 0 ↦ some (-1)`),
    so narrowing `int[0..]` by `d != 0` yields `int[1..]`. -/
def narrowTrue (d : IntDomain) (g : Guard) : IntDomain :=
  match g with
  | .neqZero =>
    let lo' := match d.lo with | some 0 => some 1 | other => other
    let hi' := match d.hi with | some 0 => some (-1) | other => other
    ⟨lo', hi', true⟩
  | .eqZero => ⟨IntDomain.maxLo d.lo (some 0), IntDomain.minHi d.hi (some 0), d.excludesZero⟩
  | .gt k   => ⟨IntDomain.maxLo d.lo (some (k + 1)), d.hi, d.excludesZero⟩
  | .ge k   => ⟨IntDomain.maxLo d.lo (some k), d.hi, d.excludesZero⟩
  | .lt k   => ⟨d.lo, IntDomain.minHi d.hi (some (k - 1)), d.excludesZero⟩
  | .le k   => ⟨d.lo, IntDomain.minHi d.hi (some k), d.excludesZero⟩

def narrowFalse (d : IntDomain) (g : Guard) : IntDomain :=
  narrowTrue d (negGuard g)

/-- Theorem 7 (Guard Negation Exactness):
    `evalGuard (negGuard g) x` is always the exact boolean negation of `evalGuard g x`. -/
theorem evalGuard_negGuard (g : Guard) (x : Int) :
    evalGuard (negGuard g) x = !evalGuard g x := by
  cases g with
  | neqZero => by_cases h : x = 0 <;> simp [negGuard, evalGuard, h]
  | eqZero  => by_cases h : x = 0 <;> simp [negGuard, evalGuard, h]
  | gt k    => by_cases h : k < x <;> simp [negGuard, evalGuard, h] <;> omega
  | ge k    => by_cases h : k ≤ x <;> simp [negGuard, evalGuard, h] <;> omega
  | lt k    => by_cases h : x < k <;> simp [negGuard, evalGuard, h] <;> omega
  | le k    => by_cases h : x ≤ k <;> simp [negGuard, evalGuard, h] <;> omega

private theorem maxLo_mem {o : Option Int} {b x : Int}
    (ho : IntDomain.loMem o x) (hb : b ≤ x) :
    IntDomain.loMem (IntDomain.maxLo o (some b)) x := by
  cases o with | none => exact hb | some a => simp only [IntDomain.maxLo, IntDomain.loMem] at ho ⊢; omega

private theorem minHi_mem {o : Option Int} {b x : Int}
    (ho : IntDomain.hiMem o x) (hb : x ≤ b) :
    IntDomain.hiMem (IntDomain.minHi o (some b)) x := by
  cases o with | none => exact hb | some a => simp only [IntDomain.minHi, IntDomain.hiMem] at ho ⊢; omega

private theorem maxLo_refines {o : Option Int} {b x : Int}
    (hm : IntDomain.loMem (IntDomain.maxLo o (some b)) x) : IntDomain.loMem o x := by
  cases o with | none => trivial | some a => simp only [IntDomain.maxLo, IntDomain.loMem] at hm ⊢; omega

private theorem minHi_refines {o : Option Int} {b x : Int}
    (hm : IntDomain.hiMem (IntDomain.minHi o (some b)) x) : IntDomain.hiMem o x := by
  cases o with | none => trivial | some a => simp only [IntDomain.minHi, IntDomain.hiMem] at hm ⊢; omega

/-- Theorem 8 (`then`-Branch Narrowing Soundness):
    If `x ∈ d` and `evalGuard g x = true`, then `x ∈ narrowTrue d g`. -/
theorem narrowTrue_sound {d : IntDomain} {g : Guard} {x : Int}
    (hx : d.mem x) (hg : evalGuard g x = true) : (narrowTrue d g).mem x := by
  rcases hx with ⟨hlo, hhi, hnz⟩
  cases g with
  | neqZero =>
    have hne : x ≠ 0 := by simpa [evalGuard] using hg
    refine ⟨?_, ?_, fun _ => hne⟩
    · cases hdl : d.lo with
      | none => simp [narrowTrue, hdl, IntDomain.loMem]
      | some a =>
        simp only [hdl, IntDomain.loMem] at hlo
        by_cases ha : a = 0
        · subst ha; simp [narrowTrue, hdl, IntDomain.loMem]; omega
        · simp [narrowTrue, hdl, ha, IntDomain.loMem]; exact hlo
    · cases hdh : d.hi with
      | none => simp [narrowTrue, hdh, IntDomain.hiMem]
      | some b =>
        simp only [hdh, IntDomain.hiMem] at hhi
        by_cases hb : b = 0
        · subst hb; simp [narrowTrue, hdh, IntDomain.hiMem]; omega
        · simp [narrowTrue, hdh, hb, IntDomain.hiMem]; exact hhi
  | eqZero =>
    have heq : x = 0 := by simpa [evalGuard] using hg
    exact ⟨maxLo_mem hlo (by omega), minHi_mem hhi (by omega), hnz⟩
  | gt k =>
    have hgt : k < x := by simpa [evalGuard] using hg
    exact ⟨maxLo_mem hlo (by omega), hhi, hnz⟩
  | ge k =>
    have hge : k ≤ x := by simpa [evalGuard] using hg
    exact ⟨maxLo_mem hlo hge, hhi, hnz⟩
  | lt k =>
    have hlt : x < k := by simpa [evalGuard] using hg
    exact ⟨hlo, minHi_mem hhi (by omega), hnz⟩
  | le k =>
    have hle : x ≤ k := by simpa [evalGuard] using hg
    exact ⟨hlo, minHi_mem hhi hle, hnz⟩

/-- Theorem 9 (`else`-Branch Narrowing Soundness):
    If `x ∈ d` and `evalGuard g x = false`, then `x ∈ narrowFalse d g`. -/
theorem narrowFalse_sound {d : IntDomain} {g : Guard} {x : Int}
    (hx : d.mem x) (hg : evalGuard g x = false) : (narrowFalse d g).mem x := by
  unfold narrowFalse
  apply narrowTrue_sound hx
  rw [evalGuard_negGuard, hg]; rfl

/-- Theorem 10 (Narrowing Always Refines Original Domain):
    Every value in `narrowTrue d g` is already in `d`. -/
theorem narrowTrue_refines {d : IntDomain} {g : Guard} {x : Int}
    (hx : (narrowTrue d g).mem x) : d.mem x := by
  rcases hx with ⟨hlo, hhi, hnz⟩
  cases g with
  | neqZero =>
    refine ⟨?_, ?_, fun _ => hnz rfl⟩
    · cases hdl : d.lo with
      | none => simp [IntDomain.loMem]
      | some a =>
        simp only [narrowTrue, hdl] at hlo
        by_cases ha : a = 0
        · subst ha; simp [IntDomain.loMem] at hlo ⊢; omega
        · simp [ha, IntDomain.loMem] at hlo ⊢; exact hlo
    · cases hdh : d.hi with
      | none => simp [IntDomain.hiMem]
      | some b =>
        simp only [narrowTrue, hdh] at hhi
        by_cases hb : b = 0
        · subst hb; simp [IntDomain.hiMem] at hhi ⊢; omega
        · simp [hb, IntDomain.hiMem] at hhi ⊢; exact hhi
  | eqZero => exact ⟨maxLo_refines hlo, minHi_refines hhi, hnz⟩
  | gt k   => exact ⟨maxLo_refines hlo, hhi, hnz⟩
  | ge k   => exact ⟨maxLo_refines hlo, hhi, hnz⟩
  | lt k   => exact ⟨hlo, minHi_refines hhi, hnz⟩
  | le k   => exact ⟨hlo, minHi_refines hhi, hnz⟩

/-- Theorem 11 (`if d != 0` Establishes Nonzero Obligation): -/
theorem narrowTrue_neqZero_provesNonZero (d : IntDomain) :
    (narrowTrue d .neqZero).provesNonZero = true := by
  simp [narrowTrue, IntDomain.provesNonZero]

/-- Theorem 12 (`if d > 0` Establishes Positive Obligation): -/
theorem narrowTrue_gtZero_provesPos (d : IntDomain) :
    (narrowTrue d (.gt 0)).provesPos = true := by
  cases hdl : d.lo with
  | none => simp [narrowTrue, IntDomain.provesPos, IntDomain.maxLo, hdl]
  | some a => simp only [narrowTrue, IntDomain.provesPos, IntDomain.maxLo, hdl, decide_eq_true_eq]; omega

/-- Theorem 13 (`if d >= 1` Establishes Positive Obligation): -/
theorem narrowTrue_geOne_provesPos (d : IntDomain) :
    (narrowTrue d (.ge 1)).provesPos = true := by
  cases hdl : d.lo with
  | none => simp [narrowTrue, IntDomain.provesPos, IntDomain.maxLo, hdl]
  | some a => simp only [narrowTrue, IntDomain.provesPos, IntDomain.maxLo, hdl, decide_eq_true_eq]; omega

/-- Theorem 14 (`int[0..]` Narrowed by `d != 0` Tightens to `int[1..]`): -/
theorem narrowTrue_nonNeg_neqZero_provesPos :
    (narrowTrue IntDomain.nonNegInt .neqZero).provesPos = true := by
  decide

/-! ## 3. S54 `div`/`mod` Typing (`int` vs `int | #divByZero`) and Runtime Semantics -/

inductive DivModOp where
  | opDiv | opMod
  deriving DecidableEq, Repr

inductive ResultTy where
  | pureInt | intOrDivByZero
  deriving DecidableEq, Repr

def ResultTy.join (t1 t2 : ResultTy) : ResultTy :=
  match t1, t2 with | .pureInt, .pureInt => .pureInt | _, _ => .intOrDivByZero

inductive EvalResult where
  | ok (n : Int) | divByZero
  deriving DecidableEq, Repr

def valMatchesTy : EvalResult → ResultTy → Prop
  | .ok _, .pureInt => True
  | .divByZero, .pureInt => False
  | _, .intOrDivByZero => True

def divisorSafe (op : DivModOp) (d : IntDomain) : Bool :=
  match op with | .opDiv => d.provesNonZero | .opMod => d.provesPos

def typeDivMod (op : DivModOp) (d : IntDomain) : ResultTy :=
  if divisorSafe op d then .pureInt else .intOrDivByZero

def evalDivMod (op : DivModOp) (a b : Int) : EvalResult :=
  match op with
  | .opDiv => if b = 0 then .divByZero else .ok (Int.ediv a b)
  | .opMod => if b ≤ 0 then .divByZero else .ok (Int.emod a b)

/-- Theorem 15 (`div` Divisor Safety Implies No Zero Runtime Value): -/
theorem divisorSafe_sound_div {d : IntDomain} {b : Int}
    (hs : divisorSafe .opDiv d = true) (hb : d.mem b) : b ≠ 0 :=
  IntDomain.provesNonZero_sound hs hb

/-- Theorem 16 (`mod` Divisor Safety Implies Strictly Positive Runtime Value): -/
theorem divisorSafe_sound_mod {d : IntDomain} {b : Int}
    (hs : divisorSafe .opMod d = true) (hb : d.mem b) : 0 < b :=
  IntDomain.provesPos_sound hs hb

/-- Theorem 17 (Interval-Guarded `div`/`mod` Typing Soundness): -/
theorem typeDivMod_sound (op : DivModOp) (d : IntDomain) (a b : Int) (hb : d.mem b) :
    valMatchesTy (evalDivMod op a b) (typeDivMod op d) := by
  unfold typeDivMod
  cases hs : divisorSafe op d with
  | false => simp [valMatchesTy]
  | true =>
    simp only [ite_true]
    cases op with
    | opDiv =>
      have hne : b ≠ 0 := divisorSafe_sound_div hs hb
      simp [evalDivMod, hne, valMatchesTy]
    | opMod =>
      have hpos : 0 < b := divisorSafe_sound_mod hs hb
      have hnotle : ¬ (b ≤ 0) := by omega
      simp [evalDivMod, hnotle, valMatchesTy]

/-- Theorem 18 (Exact Characterization of `pureInt` Elimination): -/
theorem typeDivMod_pureInt_iff (op : DivModOp) (d : IntDomain) :
    typeDivMod op d = .pureInt ↔ divisorSafe op d = true := by
  unfold typeDivMod; cases divisorSafe op d <;> simp

/-- Theorem 19 (Euclidean Division Identity for Safe `div`): -/
theorem evalDivMod_div_euclidean {d : IntDomain} {a b : Int}
    (hs : divisorSafe .opDiv d = true) (hb : d.mem b) :
    ∃ q : Int, evalDivMod .opDiv a b = .ok q ∧ b * q + Int.emod a b = a := by
  have hne : b ≠ 0 := divisorSafe_sound_div hs hb
  exact ⟨Int.ediv a b, by simp [evalDivMod, hne], Int.mul_ediv_add_emod a b⟩

/-- Theorem 20 (Euclidean Remainder Bounds for Safe `mod`): -/
theorem evalDivMod_mod_range {d : IntDomain} {a b : Int}
    (hs : divisorSafe .opMod d = true) (hb : d.mem b) :
    ∃ r : Int, evalDivMod .opMod a b = .ok r ∧ 0 ≤ r ∧ r < b ∧ b * Int.ediv a b + r = a := by
  have hpos : 0 < b := divisorSafe_sound_mod hs hb
  have hne : b ≠ 0 := by omega
  have hnotle : ¬ (b ≤ 0) := by omega
  refine ⟨Int.emod a b, by simp [evalDivMod, hnotle], Int.emod_nonneg a hne, ?_, Int.mul_ediv_add_emod a b⟩
  have hlt : Int.emod a b < (b.natAbs : Int) := Int.emod_lt a hne
  have habs : (b.natAbs : Int) = b := by omega
  omega

/-! ## 4. Stage 1 Core Expression Language, Type Checker, and Guard-Narrowing Soundness -/

abbrev Env := String → Int
abbrev TyEnv := String → IntDomain

def updateTyEnv (Γ : TyEnv) (x : String) (d : IntDomain) : TyEnv :=
  fun y => if y = x then d else Γ y

def envConforms (env : Env) (Γ : TyEnv) : Prop :=
  ∀ x, (Γ x).mem (env x)

inductive ArithOp where
  | opAdd | opSub
  deriving DecidableEq, Repr

/-- Core Stage 1 expression AST covering literals, variables, arithmetic, interval-guarded
    `div`/`mod`, path-sensitive `if` guards, and `#divByZero` recovery (`catchDivByZero`). -/
inductive Expr where
  | lit (n : Int)
  | var (name : String)
  | arith (op : ArithOp) (e1 e2 : Expr)
  | divMod (op : DivModOp) (lhs rhs : Expr)
  | ifGuard (varName : String) (g : Guard) (thenBr elseBr : Expr)
  | catchDivByZero (body fallback : Expr)
  deriving DecidableEq, Repr

def evalArith (op : ArithOp) (a b : Int) : Int :=
  match op with | .opAdd => a + b | .opSub => a - b

def domainArith (op : ArithOp) (d1 d2 : IntDomain) : IntDomain :=
  match op with | .opAdd => d1.add d2 | .opSub => d1.sub d2

def synthDom (Γ : TyEnv) : Expr → IntDomain
  | .lit n => IntDomain.singleton n
  | .var x => Γ x
  | .arith op e1 e2 => domainArith op (synthDom Γ e1) (synthDom Γ e2)
  | _ => IntDomain.anyInt

/-- S54 failure-aware static type checker (`none` = `E_UNHANDLED_FAILURE`). -/
def typeExpr (Γ : TyEnv) : Expr → Option ResultTy
  | .lit _ => some .pureInt
  | .var _ => some .pureInt
  | .arith _ e1 e2 =>
    match typeExpr Γ e1, typeExpr Γ e2 with
    | some .pureInt, some .pureInt => some .pureInt
    | _, _ => none
  | .divMod op lhs rhs =>
    match typeExpr Γ lhs, typeExpr Γ rhs with
    | some .pureInt, some .pureInt => some (typeDivMod op (synthDom Γ rhs))
    | _, _ => none
  | .ifGuard x g thenBr elseBr =>
    match typeExpr (updateTyEnv Γ x (narrowTrue (Γ x) g)) thenBr,
          typeExpr (updateTyEnv Γ x (narrowFalse (Γ x) g)) elseBr with
    | some t1, some t2 => some (ResultTy.join t1 t2)
    | _, _ => none
  | .catchDivByZero body fallback =>
    match typeExpr Γ body, typeExpr Γ fallback with
    | some _, some .pureInt => some .pureInt
    | _, _ => none

/-- Big-step operational semantics for `Expr` (`none` = stuck/type error). -/
def evalExpr (env : Env) : Expr → Option EvalResult
  | .lit n => some (.ok n)
  | .var x => some (.ok (env x))
  | .arith op e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | some (.ok n1), some (.ok n2) => some (.ok (evalArith op n1 n2))
    | _, _ => none
  | .divMod op lhs rhs =>
    match evalExpr env lhs, evalExpr env rhs with
    | some (.ok n1), some (.ok n2) => some (evalDivMod op n1 n2)
    | _, _ => none
  | .ifGuard x g thenBr elseBr =>
    if evalGuard g (env x) then evalExpr env thenBr else evalExpr env elseBr
  | .catchDivByZero body fallback =>
    match evalExpr env body with
    | some (.ok n) => some (.ok n)
    | some .divByZero => evalExpr env fallback
    | none => none

private theorem envConforms_updateTrue {env : Env} {Γ : TyEnv} {x : String} {g : Guard}
    (hconf : envConforms env Γ) (hg : evalGuard g (env x) = true) :
    envConforms env (updateTyEnv Γ x (narrowTrue (Γ x) g)) := by
  intro y; unfold updateTyEnv
  by_cases hy : y = x
  · subst hy; simp only [ite_true]; exact narrowTrue_sound (hconf y) hg
  · simp only [hy, ite_false]; exact hconf y

private theorem envConforms_updateFalse {env : Env} {Γ : TyEnv} {x : String} {g : Guard}
    (hconf : envConforms env Γ) (hg : evalGuard g (env x) = false) :
    envConforms env (updateTyEnv Γ x (narrowFalse (Γ x) g)) := by
  intro y; unfold updateTyEnv
  by_cases hy : y = x
  · subst hy; simp only [ite_true]; exact narrowFalse_sound (hconf y) hg
  · simp only [hy, ite_false]; exact hconf y

private theorem valMatchesTy_join_left {r : EvalResult} {t1 t2 : ResultTy}
    (h : valMatchesTy r t1) : valMatchesTy r (ResultTy.join t1 t2) := by
  cases t1 <;> cases t2 <;> cases r <;> simp_all [ResultTy.join, valMatchesTy]

private theorem valMatchesTy_join_right {r : EvalResult} {t1 t2 : ResultTy}
    (h : valMatchesTy r t2) : valMatchesTy r (ResultTy.join t1 t2) := by
  cases t1 <;> cases t2 <;> cases r <;> simp_all [ResultTy.join, valMatchesTy]

/-- Theorem 21 (Interval Domain Synthesizer Soundness):
    Whenever `env` conforms to `Γ` and `evalExpr env e = some (.ok n)`, `n ∈ synthDom Γ e`. -/
theorem synthDom_sound {env : Env} {Γ : TyEnv} {e : Expr} {n : Int}
    (hconf : envConforms env Γ) (heval : evalExpr env e = some (.ok n)) :
    (synthDom Γ e).mem n := by
  induction e generalizing n with
  | lit k =>
    simp only [evalExpr, Option.some.injEq, EvalResult.ok.injEq] at heval; subst heval
    exact (IntDomain.mem_singleton_iff k k).mpr rfl
  | var x =>
    simp only [evalExpr, Option.some.injEq, EvalResult.ok.injEq] at heval; subst heval
    exact hconf x
  | arith op e1 e2 ih1 ih2 =>
    simp only [evalExpr] at heval
    cases h1 : evalExpr env e1 with
    | none => simp [h1] at heval
    | some r1 =>
      cases r1 with
      | divByZero => simp [h1] at heval
      | ok n1 =>
        cases h2 : evalExpr env e2 with
        | none => simp [h1, h2] at heval
        | some r2 =>
          cases r2 with
          | divByZero => simp [h1, h2] at heval
          | ok n2 =>
            simp [h1, h2] at heval; subst heval
            cases op with
            | opAdd => exact IntDomain.domainAdd_sound (ih1 h1) (ih2 h2)
            | opSub => exact IntDomain.domainSub_sound (ih1 h1) (ih2 h2)
  | divMod _ _ _ => exact ⟨trivial, trivial, by intro h; cases h⟩
  | ifGuard _ _ _ _ => exact ⟨trivial, trivial, by intro h; cases h⟩
  | catchDivByZero _ _ => exact ⟨trivial, trivial, by intro h; cases h⟩

/-- Theorem 22 (Main S54 Static-Dynamic Type Soundness — Progress + Preservation):
    If `env` conforms to `Γ` and `typeExpr Γ e = some ty`, then `evalExpr env e`
    succeeds (never gets stuck) and its result conforms to `ty`. -/
theorem typeExpr_sound {env : Env} {Γ : TyEnv} {e : Expr} {ty : ResultTy}
    (hconf : envConforms env Γ) (ht : typeExpr Γ e = some ty) :
    ∃ r : EvalResult, evalExpr env e = some r ∧ valMatchesTy r ty := by
  induction e generalizing Γ ty with
  | lit k => simp only [typeExpr, Option.some.injEq] at ht; subst ht; exact ⟨.ok k, rfl, trivial⟩
  | var x => simp only [typeExpr, Option.some.injEq] at ht; subst ht; exact ⟨.ok (env x), rfl, trivial⟩
  | arith op e1 e2 ih1 ih2 =>
    simp only [typeExpr] at ht
    cases h1 : typeExpr Γ e1 with
    | none => simp [h1] at ht
    | some t1 =>
      cases t1 with
      | intOrDivByZero => simp [h1] at ht
      | pureInt =>
        cases h2 : typeExpr Γ e2 with
        | none => simp [h1, h2] at ht
        | some t2 =>
          cases t2 with
          | intOrDivByZero => simp [h1, h2] at ht
          | pureInt =>
            simp [h1, h2] at ht; subst ht
            rcases ih1 hconf h1 with ⟨r1, he1, hm1⟩; rcases ih2 hconf h2 with ⟨r2, he2, hm2⟩
            cases r1 with
            | divByZero => exact False.elim hm1
            | ok n1 =>
              cases r2 with
              | divByZero => exact False.elim hm2
              | ok n2 => exact ⟨.ok (evalArith op n1 n2), by simp [evalExpr, he1, he2], trivial⟩
  | divMod op lhs rhs ihl ihr =>
    simp only [typeExpr] at ht
    cases h1 : typeExpr Γ lhs with
    | none => simp [h1] at ht
    | some t1 =>
      cases t1 with
      | intOrDivByZero => simp [h1] at ht
      | pureInt =>
        cases h2 : typeExpr Γ rhs with
        | none => simp [h1, h2] at ht
        | some t2 =>
          cases t2 with
          | intOrDivByZero => simp [h1, h2] at ht
          | pureInt =>
            simp [h1, h2] at ht; subst ht
            rcases ihl hconf h1 with ⟨r1, he1, hm1⟩; rcases ihr hconf h2 with ⟨r2, he2, hm2⟩
            cases r1 with
            | divByZero => exact False.elim hm1
            | ok n1 =>
              cases r2 with
              | divByZero => exact False.elim hm2
              | ok n2 =>
                have hmem : (synthDom Γ rhs).mem n2 := synthDom_sound hconf he2
                exact ⟨evalDivMod op n1 n2, by simp [evalExpr, he1, he2],
                       typeDivMod_sound op (synthDom Γ rhs) n1 n2 hmem⟩
  | ifGuard x g thenBr elseBr iht ihe =>
    simp only [typeExpr] at ht
    cases h1 : typeExpr (updateTyEnv Γ x (narrowTrue (Γ x) g)) thenBr with
    | none => simp [h1] at ht
    | some t1 =>
      cases h2 : typeExpr (updateTyEnv Γ x (narrowFalse (Γ x) g)) elseBr with
      | none => simp [h1, h2] at ht
      | some t2 =>
        simp [h1, h2] at ht; subst ht
        cases hg : evalGuard g (env x) with
        | true =>
          rcases iht (envConforms_updateTrue hconf hg) h1 with ⟨r, hr, hmt⟩
          exact ⟨r, by simp [evalExpr, hg, hr], valMatchesTy_join_left hmt⟩
        | false =>
          rcases ihe (envConforms_updateFalse hconf hg) h2 with ⟨r, hr, hmf⟩
          exact ⟨r, by simp [evalExpr, hg, hr], valMatchesTy_join_right hmf⟩
  | catchDivByZero body fallback ihb ihf =>
    simp only [typeExpr] at ht
    cases hb : typeExpr Γ body with
    | none => simp [hb] at ht
    | some tb =>
      cases hf : typeExpr Γ fallback with
      | none => simp [hb, hf] at ht
      | some tf =>
        cases tf with
        | intOrDivByZero => simp [hb, hf] at ht
        | pureInt =>
          simp [hb, hf] at ht; subst ht
          rcases ihb hconf hb with ⟨rb, hrb, _⟩
          cases rb with
          | ok n => exact ⟨.ok n, by simp [evalExpr, hrb], trivial⟩
          | divByZero =>
            rcases ihf hconf hf with ⟨rf, hrf, hmf⟩
            exact ⟨rf, by simp [evalExpr, hrb, hrf], hmf⟩

/-- Theorem 23 (Zero Runtime Trap Guarantee for `pureInt`): -/
theorem pureInt_no_divByZero_trap {env : Env} {Γ : TyEnv} {e : Expr}
    (hconf : envConforms env Γ) (ht : typeExpr Γ e = some .pureInt) :
    ∃ n : Int, evalExpr env e = some (.ok n) := by
  rcases typeExpr_sound hconf ht with ⟨r, hr, hm⟩
  cases r with
  | ok n => exact ⟨n, hr⟩
  | divByZero => exact False.elim hm

/-- Theorem 24 (Safe `if d != 0` Guard Eliminates `#divByZero` for `div`): -/
theorem guarded_div_neqZero_eliminates_divByZero
    (Γ : TyEnv) (env : Env) (aVar dVar : String) (k : Int) (hconf : envConforms env Γ) :
    let e := Expr.ifGuard dVar .neqZero (.divMod .opDiv (.var aVar) (.var dVar)) (.lit k)
    typeExpr Γ e = some .pureInt ∧ ∃ n : Int, evalExpr env e = some (.ok n) := by
  intro e
  have ht : typeExpr Γ e = some .pureInt := by
    simp [e, typeExpr, synthDom, updateTyEnv, typeDivMod, divisorSafe,
          narrowTrue_neqZero_provesNonZero, ResultTy.join]
  exact ⟨ht, pureInt_no_divByZero_trap hconf ht⟩

/-- Theorem 25 (Safe `if d == 0` Else-Branch Narrowing Eliminates `#divByZero` for `div`): -/
theorem guarded_div_eqZero_else_eliminates_divByZero
    (Γ : TyEnv) (env : Env) (aVar dVar : String) (k : Int) (hconf : envConforms env Γ) :
    let e := Expr.ifGuard dVar .eqZero (.lit k) (.divMod .opDiv (.var aVar) (.var dVar))
    typeExpr Γ e = some .pureInt ∧ ∃ n : Int, evalExpr env e = some (.ok n) := by
  intro e
  have ht : typeExpr Γ e = some .pureInt := by
    simp [e, typeExpr, synthDom, updateTyEnv, typeDivMod, divisorSafe,
          narrowFalse, negGuard, narrowTrue_neqZero_provesNonZero, ResultTy.join]
  exact ⟨ht, pureInt_no_divByZero_trap hconf ht⟩

/-- Theorem 26 (Safe `if d > 0` Guard Eliminates `#divByZero` for `mod`): -/
theorem guarded_mod_pos_eliminates_divByZero
    (Γ : TyEnv) (env : Env) (aVar dVar : String) (k : Int) (hconf : envConforms env Γ) :
    let e := Expr.ifGuard dVar (.gt 0) (.divMod .opMod (.var aVar) (.var dVar)) (.lit k)
    typeExpr Γ e = some .pureInt ∧ ∃ n : Int, evalExpr env e = some (.ok n) := by
  intro e
  have ht : typeExpr Γ e = some .pureInt := by
    simp [e, typeExpr, synthDom, updateTyEnv, typeDivMod, divisorSafe,
          narrowTrue_gtZero_provesPos, ResultTy.join]
  exact ⟨ht, pureInt_no_divByZero_trap hconf ht⟩

/-- Theorem 27 (`int[0..]` + `if d != 0` Eliminates `#divByZero` for `mod`): -/
theorem guarded_mod_nonNeg_neqZero_eliminates_divByZero
    (Γ : TyEnv) (env : Env) (aVar dVar : String) (k : Int)
    (hd : Γ dVar = IntDomain.nonNegInt) (hconf : envConforms env Γ) :
    let e := Expr.ifGuard dVar .neqZero (.divMod .opMod (.var aVar) (.var dVar)) (.lit k)
    typeExpr Γ e = some .pureInt ∧ ∃ n : Int, evalExpr env e = some (.ok n) := by
  intro e
  have ht : typeExpr Γ e = some .pureInt := by
    simp [e, typeExpr, synthDom, updateTyEnv, hd, typeDivMod, divisorSafe,
          narrowTrue_nonNeg_neqZero_provesPos, ResultTy.join]
  exact ⟨ht, pureInt_no_divByZero_trap hconf ht⟩

/-- Theorem 28 (`int[1..]` Direct Divisor and Shifted `x + 1` Positive Divisor Are Trap-Free): -/
theorem posInt_and_shifted_divisor_no_trap
    (Γ : TyEnv) (env : Env) (aVar dVar xVar : String)
    (hd : Γ dVar = IntDomain.posInt) (hx : Γ xVar = IntDomain.nonNegInt)
    (hconf : envConforms env Γ) :
    (typeExpr Γ (.divMod .opDiv (.var aVar) (.var dVar)) = some .pureInt ∧
     ∃ q : Int, evalExpr env (.divMod .opDiv (.var aVar) (.var dVar)) = some (.ok q)) ∧
    (typeExpr Γ (.divMod .opMod (.var aVar) (.var dVar)) = some .pureInt ∧
     ∃ r : Int, evalExpr env (.divMod .opMod (.var aVar) (.var dVar)) = some (.ok r)) ∧
    (typeExpr Γ (.divMod .opMod (.var aVar) (.arith .opAdd (.var xVar) (.lit 1))) = some .pureInt ∧
     ∃ r : Int, evalExpr env (.divMod .opMod (.var aVar) (.arith .opAdd (.var xVar) (.lit 1))) = some (.ok r)) := by
  have ht1 : typeExpr Γ (.divMod .opDiv (.var aVar) (.var dVar)) = some .pureInt := by
    simp [typeExpr, synthDom, hd, IntDomain.posInt, typeDivMod, divisorSafe, IntDomain.provesNonZero]
  have ht2 : typeExpr Γ (.divMod .opMod (.var aVar) (.var dVar)) = some .pureInt := by
    simp [typeExpr, synthDom, hd, IntDomain.posInt, typeDivMod, divisorSafe, IntDomain.provesPos]
  have ht3 : typeExpr Γ (.divMod .opMod (.var aVar) (.arith .opAdd (.var xVar) (.lit 1))) = some .pureInt := by
    simp [typeExpr, synthDom, domainArith, hx, IntDomain.nonNegInt, IntDomain.singleton,
          IntDomain.add, IntDomain.addOpt, typeDivMod, divisorSafe, IntDomain.provesPos]
  exact ⟨⟨ht1, pureInt_no_divByZero_trap hconf ht1⟩,
         ⟨ht2, pureInt_no_divByZero_trap hconf ht2⟩,
         ⟨ht3, pureInt_no_divByZero_trap hconf ht3⟩⟩

/-! ## 5. Negative Counterexamples and S54 Rejection Properties -/

/-- Theorem 29 (Zero-Containing Intervals Must Return `int | #divByZero`): -/
theorem div_zero_in_interval_requires_divByZero (a : Int) :
    typeDivMod .opDiv (IntDomain.closed (-5) 5) = .intOrDivByZero ∧
    typeDivMod .opDiv IntDomain.nonNegInt = .intOrDivByZero ∧
    (IntDomain.closed (-5) 5).mem 0 ∧
    IntDomain.nonNegInt.mem 0 ∧
    evalDivMod .opDiv a 0 = .divByZero := by
  refine ⟨by decide, by decide, ?_, ?_, rfl⟩
  · unfold IntDomain.closed IntDomain.mem IntDomain.loMem IntDomain.hiMem
    exact ⟨by omega, by omega, by intro h; cases h⟩
  · unfold IntDomain.nonNegInt IntDomain.mem IntDomain.loMem IntDomain.hiMem
    exact ⟨by omega, trivial, by intro h; cases h⟩

/-- Theorem 30 (Negative Counterexample: `if d != 0` Is Insufficient for `mod`): -/
theorem mod_neqZero_insufficient_counterexample (a : Int) :
    let Γ : TyEnv := fun _ => IntDomain.anyInt
    let env : Env := fun x => if x = "d" then (-1) else a
    let e := Expr.ifGuard "d" .neqZero (.divMod .opMod (.var "a") (.var "d")) (.lit 0)
    typeExpr Γ e = some .intOrDivByZero ∧ evalExpr env e = some .divByZero := by
  refine ⟨by decide, ?_⟩; simp [evalExpr, evalGuard, evalDivMod]

/-- Theorem 31 (Operator Asymmetry on Negative Intervals `int[-10..=-1]`): -/
theorem mod_negative_interval_requires_divByZero (a : Int) :
    typeDivMod .opDiv (IntDomain.closed (-10) (-1)) = .pureInt ∧
    typeDivMod .opMod (IntDomain.closed (-10) (-1)) = .intOrDivByZero ∧
    (IntDomain.closed (-10) (-1)).mem (-3) ∧
    evalDivMod .opMod a (-3) = .divByZero := by
  refine ⟨by decide, by decide, ?_, by simp [evalDivMod]⟩
  unfold IntDomain.closed IntDomain.mem IntDomain.loMem IntDomain.hiMem
  exact ⟨by omega, by omega, by intro h; cases h⟩

/-- Theorem 32 (Constant Zero and Negative Literal Divisors Trap): -/
theorem const_zero_and_neg_divisor_trap (Γ : TyEnv) (env : Env) (a : Int) :
    typeExpr Γ (.divMod .opDiv (.lit a) (.lit 0)) = some .intOrDivByZero ∧
    evalExpr env (.divMod .opDiv (.lit a) (.lit 0)) = some .divByZero ∧
    typeExpr Γ (.divMod .opMod (.lit a) (.lit 0)) = some .intOrDivByZero ∧
    evalExpr env (.divMod .opMod (.lit a) (.lit 0)) = some .divByZero ∧
    typeExpr Γ (.divMod .opMod (.lit a) (.lit (-3))) = some .intOrDivByZero ∧
    evalExpr env (.divMod .opMod (.lit a) (.lit (-3))) = some .divByZero := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [evalExpr, evalDivMod]⟩

/-- Theorem 33 (S54 Static Rejection of Unhandled `#divByZero` in Arithmetic vs Guarded Acceptance): -/
theorem unhandled_divByZero_in_arith_rejected :
    let Γ : TyEnv := fun _ => IntDomain.anyInt
    let unguarded := Expr.arith .opAdd (.divMod .opDiv (.var "a") (.var "d")) (.lit 1)
    let guarded := Expr.ifGuard "d" .neqZero unguarded (.lit 0)
    let caught := Expr.arith .opAdd (.catchDivByZero (.divMod .opDiv (.var "a") (.var "d")) (.lit 0)) (.lit 1)
    typeExpr Γ unguarded = none ∧
    typeExpr Γ guarded = some .pureInt ∧
    typeExpr Γ caught = some .pureInt := by
  exact ⟨by decide, by decide, by decide⟩

/-- Theorem 34 (Off-by-One Guard Counterexample: `if d >= 0` Does Not Eliminate `#divByZero`): -/
theorem off_by_one_geZero_guard_counterexample (a : Int) :
    let Γ : TyEnv := fun _ => IntDomain.anyInt
    let env : Env := fun x => if x = "d" then 0 else a
    let e := Expr.ifGuard "d" (.ge 0) (.divMod .opDiv (.var "a") (.var "d")) (.lit 0)
    typeExpr Γ e = some .intOrDivByZero ∧ evalExpr env e = some .divByZero := by
  refine ⟨by decide, ?_⟩; simp [evalExpr, evalGuard, evalDivMod]

/-- Theorem 35 (Inverted Guard Counterexample: `if d == 0 then a div d else 0` Traps): -/
theorem inverted_eqZero_guard_counterexample (a : Int) :
    let Γ : TyEnv := fun _ => IntDomain.anyInt
    let env : Env := fun x => if x = "d" then 0 else a
    let e := Expr.ifGuard "d" .eqZero (.divMod .opDiv (.var "a") (.var "d")) (.lit 0)
    typeExpr Γ e = some .intOrDivByZero ∧ evalExpr env e = some .divByZero := by
  refine ⟨by decide, ?_⟩; simp [evalExpr, evalGuard, evalDivMod]

end Stage1DivModNonzeroGuardSound
