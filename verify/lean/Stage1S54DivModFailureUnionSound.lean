/-
  Stage 1 CLAUDE_AUDIT S54: `div`/`mod` Failure-Union Typing (`int | #divByZero`)
  with Exact Divisor Non-Zero / Strictly-Positive Guard Elimination Soundness.

  Formalizes and mechanically proves:
  1. Exact Divisor Knowledge Domain (`DivisorFact`):
     - Models `unknown`, `nonZero`, `pos`, `neg`, `exact k`, and closed intervals `range lo hi`.
     - Exact boolean predicates `provesNonZero` (for Euclidean `div`) and `provesPos`
       (for strictly-positive `mod`), with soundness proofs and strict separation between
       `≠ 0` and `> 0`.
     - Sound path-sensitive branch refinements (`assumeNeZero`, `assumeGtZero`,
       `assumeLtZero`, `assumeEqZero`) and sound control-flow join (`join`).
  2. Exact Euclidean `div` and Strictly-Positive `mod` Mathematical Semantics:
     - `zedDiv a b = none ↔ b = 0`; `zedMod a b = none ↔ b ≤ 0`.
     - Totality of `zedDiv` under `b ≠ 0`, totality and canonical bounds `0 ≤ r < b` of
       `zedMod` under `b > 0`, and the Euclidean identity `b * q + r = a`.
  3. Failure-Union Types (`FailAtom`, `FailSet`, `BaseTy`, `Ty`) and Value Inhabitation:
     - First-class failure atoms (`#divByZero`, `#outOfBounds`, `#notFound`) tracked in
       `FailSet`, with pure-type non-failure guarantees (`Val.HasTy_pure_no_fail`).
  4. Surface Stage 1 AST (`Expr`), Lowered Guard-Elimination IR (`IrExpr`), Combined
     Type-Checker + Lowering Pass (`lower`), and Structural Big-Step Semantics
     (`evalExpr`, `evalIr`):
     - `div` lowers to `IrExpr.uncheckedDivMod` with pure `int` type iff the divisor's
       static `DivisorFact` satisfies `provesNonZero = true`; otherwise it lowers to
       `IrExpr.checkedDivMod` with `int | #divByZero`.
     - `mod` lowers to `IrExpr.uncheckedDivMod` with pure `int` type iff the divisor's
       static `DivisorFact` satisfies `provesPos = true`; otherwise it lowers to
       `IrExpr.checkedDivMod` with `int | #divByZero`.
     - `else #atom -> fallback` eliminates only `#atom` from the failure union.
     - Arithmetic and `div`/`mod` operands reject unhandled failure unions with
       `CheckErr.unhandledFailure`.
  5. Main Soundness, Preservation, Totality, and Exact Guard-Elimination Theorems:
     - `lower_sound`: every well-typed program evaluates without runtime faults
       (in particular, `uncheckedDivMod` NEVER traps with `Fault.uncheckedDivByZero`),
       `evalIr` is bit-exact with `evalExpr`, and the resulting value inhabits the
       static failure-union type.
     - `guarded_div_elides_check`, `guarded_mod_elides_check`,
       `unguarded_divMod_retains_check`, `else_divByZero_eliminates_failure`, and
       `pure_eval_never_divByZero`.
  6. Concrete Executable Counterexamples, Refutations, and Positive Witnesses via `decide`.

  Standalone zero-trust Lean 4.36 proof (zero imports, standard core axioms only,
  zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `partial`).
-/

namespace ZedVerify.Stage1S54DivModFailureUnionSound

/-! ============================================================================
    PART 1: EXACT DIVISOR KNOWLEDGE DOMAIN & PATH-SENSITIVE GUARD REFINEMENT
    ============================================================================ -/

/-- Static integer divisor knowledge tracked by Stage 1 path-sensitive analysis. -/
inductive DivisorFact where
  | unknown
  | nonZero
  | pos
  | neg
  | exact (k : Int)
  | range (lo hi : Int)
  deriving DecidableEq, Repr

namespace DivisorFact

/-- Concrete denotation of a `DivisorFact` as a predicate on integers. -/
def sat : DivisorFact → Int → Prop
  | .unknown, _       => True
  | .nonZero, z       => z ≠ 0
  | .pos, z           => 0 < z
  | .neg, z           => z < 0
  | .exact k, z       => z = k
  | .range lo hi, z   => lo ≤ z ∧ z ≤ hi

/-- Exact static predicate proving `z ≠ 0` (sufficient to eliminate `div` `#divByZero`). -/
def provesNonZero : DivisorFact → Bool
  | .unknown      => false
  | .nonZero      => true
  | .pos          => true
  | .neg          => true
  | .exact k      => decide (k ≠ 0)
  | .range lo hi  => decide (0 < lo) || decide (hi < 0)

/-- Exact static predicate proving `z > 0` (required to eliminate `mod` `#divByZero`). -/
def provesPos : DivisorFact → Bool
  | .unknown      => false
  | .nonZero      => false
  | .pos          => true
  | .neg          => false
  | .exact k      => decide (0 < k)
  | .range lo _   => decide (0 < lo)

/-- Soundness of `provesNonZero`: every integer satisfying `d` is strictly non-zero. -/
theorem provesNonZero_sound {d : DivisorFact} {z : Int}
    (hproof : d.provesNonZero = true) (hsat : d.sat z) : z ≠ 0 := by
  cases d with
  | unknown =>
      simp [provesNonZero] at hproof
  | nonZero =>
      exact hsat
  | pos =>
      exact Int.ne_of_gt hsat
  | neg =>
      exact Int.ne_of_lt hsat
  | exact k =>
      simp [provesNonZero] at hproof
      simp [sat] at hsat
      rw [hsat]
      exact hproof
  | range lo hi =>
      simp [provesNonZero] at hproof
      simp [sat] at hsat
      cases hproof with
      | inl hlo =>
          exact Int.ne_of_gt (Int.lt_of_lt_of_le hlo hsat.1)
      | inr hhi =>
          exact Int.ne_of_lt (Int.lt_of_le_of_lt hsat.2 hhi)

/-- Soundness of `provesPos`: every integer satisfying `d` is strictly positive. -/
theorem provesPos_sound {d : DivisorFact} {z : Int}
    (hproof : d.provesPos = true) (hsat : d.sat z) : 0 < z := by
  cases d with
  | unknown =>
      simp [provesPos] at hproof
  | nonZero =>
      simp [provesPos] at hproof
  | pos =>
      exact hsat
  | neg =>
      simp [provesPos] at hproof
  | exact k =>
      simp [provesPos] at hproof
      simp [sat] at hsat
      rw [hsat]
      exact hproof
  | range lo hi =>
      simp [provesPos] at hproof
      simp [sat] at hsat
      exact Int.lt_of_lt_of_le hproof hsat.1

/-- Strict hierarchy: `provesPos` implies `provesNonZero`. -/
theorem provesPos_implies_provesNonZero {d : DivisorFact}
    (h : d.provesPos = true) : d.provesNonZero = true := by
  cases d with
  | unknown => simp [provesPos] at h
  | nonZero => simp [provesPos] at h
  | pos => rfl
  | neg => simp [provesPos] at h
  | exact k =>
      simp [provesPos] at h
      simp [provesNonZero]
      exact Int.ne_of_gt h
  | range lo hi =>
      simp [provesPos] at h
      simp [provesNonZero, h]

/-- Path-sensitive narrowing when a branch guard establishes `x != 0`. -/
def assumeNeZero : DivisorFact → DivisorFact
  | .pos         => .pos
  | .neg         => .neg
  | .exact k     => if k = 0 then .nonZero else .exact k
  | .range lo hi =>
      if 0 < lo || hi < 0 then .range lo hi else .nonZero
  | _            => .nonZero

/-- Path-sensitive narrowing when a branch guard establishes `x > 0`. -/
def assumeGtZero : DivisorFact → DivisorFact
  | .exact k     => if 0 < k then .exact k else .pos
  | .range lo hi => if 0 < lo then .range lo hi else .pos
  | _            => .pos

/-- Path-sensitive narrowing when a branch guard establishes `x < 0`. -/
def assumeLtZero : DivisorFact → DivisorFact
  | .exact k     => if k < 0 then .exact k else .neg
  | .range lo hi => if hi < 0 then .range lo hi else .neg
  | _            => .neg

/-- Path-sensitive narrowing when a branch guard establishes `x == 0`. -/
def assumeEqZero (_ : DivisorFact) : DivisorFact :=
  .exact 0

/-- Sound join of two divisor facts across control-flow merge points. -/
def join (d1 d2 : DivisorFact) : DivisorFact :=
  if d1 = d2 then d1
  else if d1.provesPos && d2.provesPos then .pos
  else if d1.provesNonZero && d2.provesNonZero then .nonZero
  else .unknown

theorem assumeNeZero_sound {d : DivisorFact} {z : Int}
    (hsat : d.sat z) (hne : z ≠ 0) : (d.assumeNeZero).sat z := by
  cases d with
  | unknown => exact hne
  | nonZero => exact hne
  | pos => exact hsat
  | neg => exact hsat
  | exact k =>
      simp only [assumeNeZero]
      split
      · exact hne
      · exact hsat
  | range lo hi =>
      simp only [assumeNeZero]
      split
      · exact hsat
      · exact hne

theorem assumeGtZero_sound {d : DivisorFact} {z : Int}
    (hsat : d.sat z) (hgt : 0 < z) : (d.assumeGtZero).sat z := by
  cases d with
  | unknown => exact hgt
  | nonZero => exact hgt
  | pos => exact hgt
  | neg => exact hgt
  | exact k =>
      simp only [assumeGtZero]
      split
      · exact hsat
      · exact hgt
  | range lo hi =>
      simp only [assumeGtZero]
      split
      · exact hsat
      · exact hgt

theorem assumeLtZero_sound {d : DivisorFact} {z : Int}
    (hsat : d.sat z) (hlt : z < 0) : (d.assumeLtZero).sat z := by
  cases d with
  | unknown => exact hlt
  | nonZero => exact hlt
  | pos => exact hlt
  | neg => exact hlt
  | exact k =>
      simp only [assumeLtZero]
      split
      · exact hsat
      · exact hlt
  | range lo hi =>
      simp only [assumeLtZero]
      split
      · exact hsat
      · exact hlt

theorem assumeEqZero_sound {d : DivisorFact} {z : Int}
    (heq : z = 0) : (d.assumeEqZero).sat z := by
  exact heq

theorem assumeNeZero_provesNonZero (d : DivisorFact) :
    (d.assumeNeZero).provesNonZero = true := by
  cases d with
  | unknown => rfl
  | nonZero => rfl
  | pos => rfl
  | neg => rfl
  | exact k =>
      simp only [assumeNeZero]
      split
      · rfl
      · rename_i hne
        simp [provesNonZero, hne]
  | range lo hi =>
      simp only [assumeNeZero]
      split
      · rename_i h
        simp only [provesNonZero]
        exact h
      · rfl

theorem assumeGtZero_provesPos (d : DivisorFact) :
    (d.assumeGtZero).provesPos = true := by
  cases d with
  | unknown => rfl
  | nonZero => rfl
  | pos => rfl
  | neg => rfl
  | exact k =>
      simp only [assumeGtZero]
      split
      · rename_i h
        simp [provesPos, h]
      · rfl
  | range lo hi =>
      simp only [assumeGtZero]
      split
      · rename_i h
        simp [provesPos, h]
      · rfl

theorem assumeGtZero_provesNonZero (d : DivisorFact) :
    (d.assumeGtZero).provesNonZero = true :=
  provesPos_implies_provesNonZero (assumeGtZero_provesPos d)

theorem assumeLtZero_provesNonZero (d : DivisorFact) :
    (d.assumeLtZero).provesNonZero = true := by
  cases d with
  | unknown => rfl
  | nonZero => rfl
  | pos => rfl
  | neg => rfl
  | exact k =>
      simp only [assumeLtZero]
      split
      · rename_i h
        simp [provesNonZero]
        exact Int.ne_of_lt h
      · rfl
  | range lo hi =>
      simp only [assumeLtZero]
      split
      · rename_i h
        simp [provesNonZero, h]
      · rfl

theorem join_sound_left {d1 d2 : DivisorFact} {z : Int}
    (h1 : d1.sat z) : (join d1 d2).sat z := by
  unfold join
  split
  · exact h1
  · split
    · rename_i hpos
      simp at hpos
      exact provesPos_sound hpos.1 h1
    · split
      · rename_i hnz
        simp at hnz
        exact provesNonZero_sound hnz.1 h1
      · trivial

theorem join_sound_right {d1 d2 : DivisorFact} {z : Int}
    (h2 : d2.sat z) : (join d1 d2).sat z := by
  unfold join
  split
  · rename_i heq
    rw [heq]
    exact h2
  · split
    · rename_i hpos
      simp at hpos
      exact provesPos_sound hpos.2 h2
    · split
      · rename_i hnz
        simp at hnz
        exact provesNonZero_sound hnz.2 h2
      · trivial

end DivisorFact

/-! ============================================================================
    PART 2: EUCLIDEAN `div` AND STRICTLY-POSITIVE `mod` SEMANTICS
    ============================================================================ -/

/-- Exact Zed Euclidean integer division: `#divByZero` (`none`) iff `b = 0`. -/
def zedDiv (a b : Int) : Option Int :=
  if b = 0 then none else some (Int.ediv a b)

/-- Exact Zed strictly-positive modulo: `#divByZero` (`none`) iff `b ≤ 0`. -/
def zedMod (a b : Int) : Option Int :=
  if b ≤ 0 then none else some (Int.emod a b)

theorem zedDiv_eq_none_iff (a b : Int) : zedDiv a b = none ↔ b = 0 := by
  unfold zedDiv
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hnone => (by cases hnone), fun hb => absurd hb h⟩

theorem zedMod_eq_none_iff (a b : Int) : zedMod a b = none ↔ b ≤ 0 := by
  unfold zedMod
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun hnone => (by cases hnone), fun hb => absurd hb h⟩

theorem zedDiv_total_of_ne_zero (a b : Int) (hne : b ≠ 0) :
    ∃ q, zedDiv a b = some q := by
  refine ⟨Int.ediv a b, ?_⟩
  unfold zedDiv
  simp [hne]

theorem zedMod_total_of_pos (a b : Int) (hpos : 0 < b) :
    ∃ r, zedMod a b = some r ∧ 0 ≤ r ∧ r < b := by
  have hnotle : ¬ (b ≤ 0) := Int.not_le.mpr hpos
  have hne : b ≠ 0 := Int.ne_of_gt hpos
  refine ⟨Int.emod a b, ?_, Int.emod_nonneg a hne, Int.emod_lt_of_pos a hpos⟩
  unfold zedMod
  simp [hnotle]

theorem zedDivMod_euclid_identity (a b : Int) (hpos : 0 < b) :
    ∃ q r, zedDiv a b = some q ∧ zedMod a b = some r ∧
      b * q + r = a ∧ 0 ≤ r ∧ r < b := by
  have hnotle : ¬ (b ≤ 0) := Int.not_le.mpr hpos
  have hne : b ≠ 0 := Int.ne_of_gt hpos
  refine ⟨Int.ediv a b, Int.emod a b, ?_, ?_, Int.mul_ediv_add_emod a b,
          Int.emod_nonneg a hne, Int.emod_lt_of_pos a hpos⟩
  · unfold zedDiv; simp [hne]
  · unfold zedMod; simp [hnotle]

/-! ============================================================================
    PART 3: FAILURE-UNION TYPES, RUNTIME VALUES, AND TYPE INHABITATION
    ============================================================================ -/

/-- Stage 1 loose failure atoms. -/
inductive FailAtom where
  | divByZero
  | outOfBounds
  | notFound
  deriving DecidableEq, Repr

/-- Finite decidable set of failure atoms carried by a Stage 1 union type. -/
structure FailSet where
  divByZero   : Bool := false
  outOfBounds : Bool := false
  notFound    : Bool := false
  deriving DecidableEq, Repr

namespace FailSet

def empty : FailSet := {}

def singleton : FailAtom → FailSet
  | .divByZero   => { divByZero := true }
  | .outOfBounds => { outOfBounds := true }
  | .notFound    => { notFound := true }

def contains (fs : FailSet) : FailAtom → Bool
  | .divByZero   => fs.divByZero
  | .outOfBounds => fs.outOfBounds
  | .notFound    => fs.notFound

def union (a b : FailSet) : FailSet :=
  { divByZero   := a.divByZero || b.divByZero
    outOfBounds := a.outOfBounds || b.outOfBounds
    notFound    := a.notFound || b.notFound }

def remove (fs : FailSet) : FailAtom → FailSet
  | .divByZero   => { fs with divByZero := false }
  | .outOfBounds => { fs with outOfBounds := false }
  | .notFound    => { fs with notFound := false }

def isEmpty (fs : FailSet) : Bool :=
  !fs.divByZero && !fs.outOfBounds && !fs.notFound

def firstAtom? (fs : FailSet) : Option FailAtom :=
  if fs.divByZero then some .divByZero
  else if fs.outOfBounds then some .outOfBounds
  else if fs.notFound then some .notFound
  else none

theorem contains_empty (a : FailAtom) : empty.contains a = false := by
  cases a <;> rfl

theorem contains_singleton_self (a : FailAtom) : (singleton a).contains a = true := by
  cases a <;> rfl

theorem contains_union_left {s1 s2 : FailSet} {a : FailAtom}
    (h : s1.contains a = true) : (s1.union s2).contains a = true := by
  cases a <;> simp [contains, union] at h ⊢ <;> simp [h]

theorem contains_union_right {s1 s2 : FailSet} {a : FailAtom}
    (h : s2.contains a = true) : (s1.union s2).contains a = true := by
  cases a <;> simp [contains, union] at h ⊢ <;> simp [h]

theorem contains_remove_self (fs : FailSet) (a : FailAtom) :
    (fs.remove a).contains a = false := by
  cases a <;> rfl

theorem contains_remove_of_ne {fs : FailSet} {a b : FailAtom}
    (hne : a ≠ b) (h : fs.contains b = true) : (fs.remove a).contains b = true := by
  cases a <;> cases b <;> first | exact absurd rfl hne | exact h

theorem isEmpty_implies_not_contains {fs : FailSet} (he : fs.isEmpty = true) (a : FailAtom) :
    fs.contains a = false := by
  cases fs with
  | mk d o n =>
      simp [isEmpty] at he
      cases a <;> simp [contains, he]

end FailSet

/-- Base value types with integer divisor refinement. -/
inductive BaseTy where
  | int (fact : DivisorFact)
  | bool
  deriving DecidableEq, Repr

namespace BaseTy

def join : BaseTy → BaseTy → Option BaseTy
  | .int d1, .int d2 => some (.int (DivisorFact.join d1 d2))
  | .bool, .bool     => some .bool
  | _, _             => none

end BaseTy

/-- Stage 1 failure-union type: a base value type unioned with a set of failure atoms. -/
structure Ty where
  base  : BaseTy
  fails : FailSet := FailSet.empty
  deriving DecidableEq, Repr

namespace Ty

def intPure (fact : DivisorFact) : Ty :=
  { base := .int fact, fails := FailSet.empty }

def intOrDivByZero : Ty :=
  { base := .int .unknown, fails := FailSet.singleton .divByZero }

def boolPure : Ty :=
  { base := .bool, fails := FailSet.empty }

def join (t1 t2 : Ty) : Option Ty :=
  match BaseTy.join t1.base t2.base with
  | some b => some { base := b, fails := FailSet.union t1.fails t2.fails }
  | none   => none

end Ty

/-- Runtime values in Stage 1 operational semantics (failures are first-class values). -/
inductive Val where
  | vInt (z : Int)
  | vBool (b : Bool)
  | vFail (a : FailAtom)
  deriving DecidableEq, Repr

/-- Explicit runtime faults that well-typed, properly lowered programs MUST NEVER reach. -/
inductive Fault where
  | unboundVar
  | typeError
  | uncheckedDivByZero
  deriving DecidableEq, Repr

/-- Outcome of evaluating a surface expression or lowered IR expression. -/
inductive EvalResult where
  | val (v : Val)
  | fault (f : Fault)
  deriving DecidableEq, Repr

/-- Static-dynamic value inhabitation relation `v : t`. -/
def Val.HasTy : Val → Ty → Prop
  | .vInt z, t  => ∃ d, t.base = .int d ∧ d.sat z
  | .vBool _, t => t.base = .bool
  | .vFail a, t => t.fails.contains a = true

theorem Val.HasTy_pure_no_fail {v : Val} {t : Ty}
    (ht : v.HasTy t) (hpure : t.fails.isEmpty = true) (a : FailAtom) :
    v ≠ .vFail a := by
  intro heq
  rw [heq] at ht
  simp [Val.HasTy] at ht
  have hfalse := FailSet.isEmpty_implies_not_contains hpure a
  rw [hfalse] at ht
  exact Bool.noConfusion ht

theorem Val.HasTy_no_divByZero {v : Val} {t : Ty}
    (ht : v.HasTy t) (hno : t.fails.divByZero = false) :
    v ≠ .vFail .divByZero := by
  intro heq
  rw [heq] at ht
  simp [Val.HasTy, FailSet.contains, hno] at ht

theorem Val.HasTy_join_left {v : Val} {t1 t2 t : Ty}
    (h1 : v.HasTy t1) (hj : Ty.join t1 t2 = some t) : v.HasTy t := by
  unfold Ty.join at hj
  cases hbj : BaseTy.join t1.base t2.base with
  | none => simp [hbj] at hj
  | some b =>
      simp [hbj] at hj
      subst hj
      cases v with
      | vInt z =>
          rcases h1 with ⟨d1, hb1, hsat1⟩
          cases hb2 : t2.base with
          | bool => simp [hb1, hb2, BaseTy.join] at hbj
          | int d2 =>
              simp [hb1, hb2, BaseTy.join] at hbj
              subst hbj
              exact ⟨DivisorFact.join d1 d2, rfl, DivisorFact.join_sound_left hsat1⟩
      | vBool bv =>
          simp only [Val.HasTy] at h1
          cases hb2 : t2.base with
          | int _ => simp [h1, hb2, BaseTy.join] at hbj
          | bool =>
              simp [h1, hb2, BaseTy.join] at hbj
              subst hbj
              rfl
      | vFail a =>
          exact FailSet.contains_union_left h1

theorem Val.HasTy_join_right {v : Val} {t1 t2 t : Ty}
    (h2 : v.HasTy t2) (hj : Ty.join t1 t2 = some t) : v.HasTy t := by
  unfold Ty.join at hj
  cases hbj : BaseTy.join t1.base t2.base with
  | none => simp [hbj] at hj
  | some b =>
      simp [hbj] at hj
      subst hj
      cases v with
      | vInt z =>
          rcases h2 with ⟨d2, hb2, hsat2⟩
          cases hb1 : t1.base with
          | bool => simp [hb1, hb2, BaseTy.join] at hbj
          | int d1 =>
              simp [hb1, hb2, BaseTy.join] at hbj
              subst hbj
              exact ⟨DivisorFact.join d1 d2, rfl, DivisorFact.join_sound_right hsat2⟩
      | vBool bv =>
          simp only [Val.HasTy] at h2
          cases hb1 : t1.base with
          | int _ => simp [hb1, h2, BaseTy.join] at hbj
          | bool =>
              simp [hb1, h2, BaseTy.join] at hbj
              subst hbj
              rfl
      | vFail a =>
          exact FailSet.contains_union_right h2

/-! ============================================================================
    PART 4: SURFACE STAGE 1 AST, LOWERED GUARD-ELIMINATION IR & CHECK ERRORS
    ============================================================================ -/

abbrev VarId := Nat

inductive ArithOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

inductive DivOp where
  | zdiv
  | zmod
  deriving DecidableEq, Repr

/-- Path-sensitive divisor branch guards recognized by Stage 1 narrowing. -/
inductive GuardCond where
  | neZero (x : VarId)
  | gtZero (x : VarId)
  | ltZero (x : VarId)
  | eqZero (x : VarId)
  | lit (b : Bool)
  deriving DecidableEq, Repr

/-- Surface Stage 1 core expression language for S54 `div`/`mod` failure unions. -/
inductive Expr where
  | intLit (z : Int)
  | boolLit (b : Bool)
  | var (x : VarId)
  | arith (op : ArithOp) (e1 e2 : Expr)
  | divMod (op : DivOp) (e1 e2 : Expr)
  | elseHandle (e : Expr) (atom : FailAtom) (fallback : Expr)
  | letIn (x : VarId) (rhs body : Expr)
  | ifGuard (cond : GuardCond) (thenBr elseBr : Expr)
  deriving DecidableEq, Repr

/-- Lowered Stage 1 IR separating runtime-checked `div`/`mod` from guard-eliminated
    unchecked `div`/`mod` (which traps with `Fault.uncheckedDivByZero` if miscompiled). -/
inductive IrExpr where
  | intLit (z : Int)
  | boolLit (b : Bool)
  | var (x : VarId)
  | arith (op : ArithOp) (e1 e2 : IrExpr)
  | checkedDivMod (op : DivOp) (e1 e2 : IrExpr)
  | uncheckedDivMod (op : DivOp) (e1 e2 : IrExpr)
  | elseHandle (e : IrExpr) (atom : FailAtom) (fallback : IrExpr)
  | letIn (x : VarId) (rhs body : IrExpr)
  | ifGuard (cond : GuardCond) (thenBr elseBr : IrExpr)
  deriving DecidableEq, Repr

/-- Static type-checker / lowering diagnostics (`E_UNHANDLED_FAILURE`, etc.). -/
inductive CheckErr where
  | unboundVar (x : VarId)
  | expectedInt
  | unhandledFailure (atom : FailAtom)
  | branchTypeMismatch
  deriving DecidableEq, Repr

/-- Decidable result type for static checking and lowering (supports `decide`). -/
inductive CheckRes (α : Type) where
  | ok (val : α)
  | error (err : CheckErr)
  deriving DecidableEq, Repr

/-- Static type environment mapping `VarId` to failure-union types. -/
abbrev TEnv := List (VarId × Ty)

/-- Runtime value environment mapping `VarId` to values. -/
abbrev VEnv := List (VarId × Val)

def lookupTEnv (Γ : TEnv) (x : VarId) : Option Ty :=
  match Γ with
  | [] => none
  | (y, t) :: rest => if y = x then some t else lookupTEnv rest x

def lookupVEnv (ρ : VEnv) (x : VarId) : Option Val :=
  match ρ with
  | [] => none
  | (y, v) :: rest => if y = x then some v else lookupVEnv rest x

/-- Static-dynamic environment consistency invariant. -/
def EnvMatch (Γ : TEnv) (ρ : VEnv) : Prop :=
  ∀ x t, lookupTEnv Γ x = some t → ∃ v, lookupVEnv ρ x = some v ∧ v.HasTy t

theorem envMatch_cons {Γ : TEnv} {ρ : VEnv} {x : VarId} {t : Ty} {v : Val}
    (hm : EnvMatch Γ ρ) (hv : v.HasTy t) :
    EnvMatch ((x, t) :: Γ) ((x, v) :: ρ) := by
  intro y ty hlookup
  simp only [lookupTEnv] at hlookup
  split at hlookup
  · rename_i hxy
    injection hlookup with hty
    subst hty
    refine ⟨v, ?_, hv⟩
    simp [lookupVEnv, hxy]
  · rename_i hne
    rcases hm y ty hlookup with ⟨vy, hvy, hvyty⟩
    refine ⟨vy, ?_, hvyty⟩
    simp [lookupVEnv, hne, hvy]

theorem envMatch_refine_var {Γ : TEnv} {ρ : VEnv} {x : VarId} {d' : DivisorFact} {z : Int}
    (hm : EnvMatch Γ ρ) (hval : lookupVEnv ρ x = some (.vInt z)) (hsat : d'.sat z) :
    EnvMatch ((x, Ty.intPure d') :: Γ) ρ := by
  intro y ty hlookup
  simp only [lookupTEnv] at hlookup
  split at hlookup
  · rename_i hxy
    injection hlookup with hty
    subst hty
    rw [← hxy]
    exact ⟨.vInt z, hval, ⟨d', rfl, hsat⟩⟩
  · exact hm y ty hlookup

/-! ============================================================================
    PART 5: OPERATIONAL SEMANTICS (`evalExpr`, `evalIr`) AND `lower` PASS
    ============================================================================ -/

def evalArithOp : ArithOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

def evalDivOpChecked (op : DivOp) (a b : Int) : Val :=
  match op with
  | .zdiv => match zedDiv a b with
             | some q => .vInt q
             | none   => .vFail .divByZero
  | .zmod => match zedMod a b with
             | some r => .vInt r
             | none   => .vFail .divByZero

def evalDivOpUnchecked (op : DivOp) (a b : Int) : EvalResult :=
  match op with
  | .zdiv => match zedDiv a b with
             | some q => .val (.vInt q)
             | none   => .fault .uncheckedDivByZero
  | .zmod => match zedMod a b with
             | some r => .val (.vInt r)
             | none   => .fault .uncheckedDivByZero

def evalGuardCond (ρ : VEnv) : GuardCond → Option Bool
  | .lit b => some b
  | .neZero x =>
      match lookupVEnv ρ x with
      | some (.vInt z) => some (decide (z ≠ 0))
      | _              => none
  | .gtZero x =>
      match lookupVEnv ρ x with
      | some (.vInt z) => some (decide (0 < z))
      | _              => none
  | .ltZero x =>
      match lookupVEnv ρ x with
      | some (.vInt z) => some (decide (z < 0))
      | _              => none
  | .eqZero x =>
      match lookupVEnv ρ x with
      | some (.vInt z) => some (decide (z = 0))
      | _              => none

/-- Surface big-step operational semantics (structural recursion, totally terminating). -/
def evalExpr (ρ : VEnv) : Expr → EvalResult
  | .intLit z  => .val (.vInt z)
  | .boolLit b => .val (.vBool b)
  | .var x =>
      match lookupVEnv ρ x with
      | some v => .val v
      | none   => .fault .unboundVar
  | .arith op e1 e2 =>
      match evalExpr ρ e1 with
      | .fault f => .fault f
      | .val (.vInt a) =>
          match evalExpr ρ e2 with
          | .fault f => .fault f
          | .val (.vInt b) => .val (.vInt (evalArithOp op a b))
          | .val _ => .fault .typeError
      | .val _ => .fault .typeError
  | .divMod op e1 e2 =>
      match evalExpr ρ e1 with
      | .fault f => .fault f
      | .val (.vInt a) =>
          match evalExpr ρ e2 with
          | .fault f => .fault f
          | .val (.vInt b) => .val (evalDivOpChecked op a b)
          | .val _ => .fault .typeError
      | .val _ => .fault .typeError
  | .elseHandle e atom fallback =>
      match evalExpr ρ e with
      | .fault f => .fault f
      | .val (.vFail a) =>
          if a = atom then evalExpr ρ fallback else .val (.vFail a)
      | .val v => .val v
  | .letIn x rhs body =>
      match evalExpr ρ rhs with
      | .fault f => .fault f
      | .val v   => evalExpr ((x, v) :: ρ) body
  | .ifGuard cond thenBr elseBr =>
      match evalGuardCond ρ cond with
      | some true  => evalExpr ρ thenBr
      | some false => evalExpr ρ elseBr
      | none       => .fault .typeError

/-- Lowered IR big-step operational semantics (structural recursion, totally terminating). -/
def evalIr (ρ : VEnv) : IrExpr → EvalResult
  | .intLit z  => .val (.vInt z)
  | .boolLit b => .val (.vBool b)
  | .var x =>
      match lookupVEnv ρ x with
      | some v => .val v
      | none   => .fault .unboundVar
  | .arith op e1 e2 =>
      match evalIr ρ e1 with
      | .fault f => .fault f
      | .val (.vInt a) =>
          match evalIr ρ e2 with
          | .fault f => .fault f
          | .val (.vInt b) => .val (.vInt (evalArithOp op a b))
          | .val _ => .fault .typeError
      | .val _ => .fault .typeError
  | .checkedDivMod op e1 e2 =>
      match evalIr ρ e1 with
      | .fault f => .fault f
      | .val (.vInt a) =>
          match evalIr ρ e2 with
          | .fault f => .fault f
          | .val (.vInt b) => .val (evalDivOpChecked op a b)
          | .val _ => .fault .typeError
      | .val _ => .fault .typeError
  | .uncheckedDivMod op e1 e2 =>
      match evalIr ρ e1 with
      | .fault f => .fault f
      | .val (.vInt a) =>
          match evalIr ρ e2 with
          | .fault f => .fault f
          | .val (.vInt b) => evalDivOpUnchecked op a b
          | .val _ => .fault .typeError
      | .val _ => .fault .typeError
  | .elseHandle e atom fallback =>
      match evalIr ρ e with
      | .fault f => .fault f
      | .val (.vFail a) =>
          if a = atom then evalIr ρ fallback else .val (.vFail a)
      | .val v => .val v
  | .letIn x rhs body =>
      match evalIr ρ rhs with
      | .fault f => .fault f
      | .val v   => evalIr ((x, v) :: ρ) body
  | .ifGuard cond thenBr elseBr =>
      match evalGuardCond ρ cond with
      | some true  => evalIr ρ thenBr
      | some false => evalIr ρ elseBr
      | none       => .fault .typeError

/-- Helper requiring a pure `int` type (rejecting any unhandled failure atom). -/
def requirePureInt (t : Ty) : CheckRes DivisorFact :=
  match t.fails.firstAtom? with
  | some a => .error (.unhandledFailure a)
  | none =>
      match t.base with
      | .int fact => .ok fact
      | .bool     => .error .expectedInt

theorem requirePureInt_ok {t : Ty} {fact : DivisorFact}
    (h : requirePureInt t = .ok fact) :
    t.base = .int fact ∧ t.fails.isEmpty = true := by
  unfold requirePureInt at h
  cases hfa : t.fails.firstAtom? with
  | some a => simp [hfa] at h
  | none =>
      simp [hfa] at h
      cases hb : t.base with
      | bool => simp [hb] at h
      | int d =>
          simp [hb] at h
          subst h
          refine ⟨rfl, ?_⟩
          cases hf : t.fails with
          | mk dv oo nf =>
              rw [hf] at hfa
              cases dv <;> cases oo <;> cases nf <;>
                simp [FailSet.firstAtom?, FailSet.isEmpty] at hfa ⊢

/-- Exact S54 divisor safety predicate for `div` vs `mod`. -/
def divisorSafe (op : DivOp) (fact : DivisorFact) : Bool :=
  match op with
  | .zdiv => fact.provesNonZero
  | .zmod => fact.provesPos

/-- Path-sensitive branch environment refinement for `ifGuard`. -/
def refineGuard (Γ : TEnv) (cond : GuardCond) : CheckRes (TEnv × TEnv) :=
  match cond with
  | .lit _ => .ok (Γ, Γ)
  | .neZero x =>
      match lookupTEnv Γ x with
      | none => .error (.unboundVar x)
      | some tx =>
          match requirePureInt tx with
          | .error e => .error e
          | .ok d =>
              .ok (((x, Ty.intPure d.assumeNeZero) :: Γ),
                   ((x, Ty.intPure d.assumeEqZero) :: Γ))
  | .gtZero x =>
      match lookupTEnv Γ x with
      | none => .error (.unboundVar x)
      | some tx =>
          match requirePureInt tx with
          | .error e => .error e
          | .ok d =>
              .ok (((x, Ty.intPure d.assumeGtZero) :: Γ), Γ)
  | .ltZero x =>
      match lookupTEnv Γ x with
      | none => .error (.unboundVar x)
      | some tx =>
          match requirePureInt tx with
          | .error e => .error e
          | .ok d =>
              .ok (((x, Ty.intPure d.assumeLtZero) :: Γ), Γ)
  | .eqZero x =>
      match lookupTEnv Γ x with
      | none => .error (.unboundVar x)
      | some tx =>
          match requirePureInt tx with
          | .error e => .error e
          | .ok d =>
              .ok (((x, Ty.intPure d.assumeEqZero) :: Γ),
                   ((x, Ty.intPure d.assumeNeZero) :: Γ))

/-- Combined S54 failure-union type checker and exact guard-elimination lowering pass. -/
def lower (Γ : TEnv) : Expr → CheckRes (IrExpr × Ty)
  | .intLit z =>
      .ok (.intLit z, Ty.intPure (.exact z))
  | .boolLit b =>
      .ok (.boolLit b, Ty.boolPure)
  | .var x =>
      match lookupTEnv Γ x with
      | some t => .ok (.var x, t)
      | none   => .error (.unboundVar x)
  | .arith op e1 e2 =>
      match lower Γ e1 with
      | .error err => .error err
      | .ok (ir1, t1) =>
          match requirePureInt t1 with
          | .error err => .error err
          | .ok _ =>
              match lower Γ e2 with
              | .error err => .error err
              | .ok (ir2, t2) =>
                  match requirePureInt t2 with
                  | .error err => .error err
                  | .ok _ =>
                      .ok (.arith op ir1 ir2, Ty.intPure .unknown)
  | .divMod op e1 e2 =>
      match lower Γ e1 with
      | .error err => .error err
      | .ok (ir1, t1) =>
          match requirePureInt t1 with
          | .error err => .error err
          | .ok _ =>
              match lower Γ e2 with
              | .error err => .error err
              | .ok (ir2, t2) =>
                  match requirePureInt t2 with
                  | .error err => .error err
                  | .ok d2 =>
                      if divisorSafe op d2 then
                        .ok (.uncheckedDivMod op ir1 ir2, Ty.intPure .unknown)
                      else
                        .ok (.checkedDivMod op ir1 ir2, Ty.intOrDivByZero)
  | .elseHandle e atom fallback =>
      match lower Γ e with
      | .error err => .error err
      | .ok (irE, tE) =>
          match lower Γ fallback with
          | .error err => .error err
          | .ok (irF, tF) =>
              let tRem : Ty := { base := tE.base, fails := tE.fails.remove atom }
              match Ty.join tRem tF with
              | some tOut => .ok (.elseHandle irE atom irF, tOut)
              | none      => .error .branchTypeMismatch
  | .letIn x rhs body =>
      match lower Γ rhs with
      | .error err => .error err
      | .ok (irRhs, tRhs) =>
          match lower ((x, tRhs) :: Γ) body with
          | .error err => .error err
          | .ok (irBody, tBody) =>
              .ok (.letIn x irRhs irBody, tBody)
  | .ifGuard cond thenBr elseBr =>
      match refineGuard Γ cond with
      | .error err => .error err
      | .ok (Γthen, Γelse) =>
          match lower Γthen thenBr with
          | .error err => .error err
          | .ok (irThen, tThen) =>
              match lower Γelse elseBr with
              | .error err => .error err
              | .ok (irElse, tElse) =>
                  match Ty.join tThen tElse with
                  | some tOut => .ok (.ifGuard cond irThen irElse, tOut)
                  | none      => .error .branchTypeMismatch

/-! ============================================================================
    PART 6: SOUNDNESS, PRESERVATION, TOTALITY & EXACT GUARD-ELIMINATION PROOFS
    ============================================================================ -/

/-- Helper: a value inhabiting a pure `int` type is guaranteed to be `.vInt z`
    satisfying the divisor fact. -/
theorem val_of_pure_int {v : Val} {t : Ty} {d : DivisorFact}
    (hv : v.HasTy t) (hreq : requirePureInt t = .ok d) :
    ∃ z, v = .vInt z ∧ d.sat z := by
  have ⟨hb, hpure⟩ := requirePureInt_ok hreq
  cases v with
  | vInt z =>
      rcases hv with ⟨d', hb', hsat⟩
      rw [hb] at hb'
      injection hb' with hd
      subst hd
      exact ⟨z, rfl, hsat⟩
  | vBool b =>
      simp [Val.HasTy, hb] at hv
  | vFail a =>
      exact absurd rfl (Val.HasTy_pure_no_fail hv hpure a)

/-- Soundness of guard evaluation and path-sensitive environment refinement. -/
theorem refineGuard_sound {Γ Γthen Γelse : TEnv} {ρ : VEnv} {cond : GuardCond}
    (href : refineGuard Γ cond = .ok (Γthen, Γelse)) (hm : EnvMatch Γ ρ) :
    ∃ b, evalGuardCond ρ cond = some b ∧
      (b = true → EnvMatch Γthen ρ) ∧
      (b = false → EnvMatch Γelse ρ) := by
  cases cond with
  | lit b =>
      simp [refineGuard] at href
      rcases href with ⟨rfl, rfl⟩
      exact ⟨b, rfl, fun _ => hm, fun _ => hm⟩
  | neZero x =>
      unfold refineGuard at href
      cases hl : lookupTEnv Γ x with
      | none => simp [hl] at href
      | some tx =>
          simp [hl] at href
          cases hr : requirePureInt tx with
          | error e => simp [hr] at href
          | ok d =>
              simp [hr] at href
              rcases href with ⟨rfl, rfl⟩
              rcases hm x tx hl with ⟨v, hv, hvty⟩
              rcases val_of_pure_int hvty hr with ⟨z, rfl, hsat⟩
              refine ⟨decide (z ≠ 0), ?_, ?_, ?_⟩
              · simp [evalGuardCond, hv]
              · intro ht
                have hne : z ≠ 0 := of_decide_eq_true ht
                exact envMatch_refine_var hm hv (DivisorFact.assumeNeZero_sound hsat hne)
              · intro hf
                have heq : z = 0 := by
                  have hnn : ¬ (z ≠ 0) := of_decide_eq_false hf
                  exact Decidable.byContradiction hnn
                exact envMatch_refine_var hm hv (DivisorFact.assumeEqZero_sound heq)
  | gtZero x =>
      unfold refineGuard at href
      cases hl : lookupTEnv Γ x with
      | none => simp [hl] at href
      | some tx =>
          simp [hl] at href
          cases hr : requirePureInt tx with
          | error e => simp [hr] at href
          | ok d =>
              simp [hr] at href
              rcases href with ⟨rfl, rfl⟩
              rcases hm x tx hl with ⟨v, hv, hvty⟩
              rcases val_of_pure_int hvty hr with ⟨z, rfl, hsat⟩
              refine ⟨decide (0 < z), ?_, ?_, ?_⟩
              · simp [evalGuardCond, hv]
              · intro ht
                have hgt : 0 < z := of_decide_eq_true ht
                exact envMatch_refine_var hm hv (DivisorFact.assumeGtZero_sound hsat hgt)
              · intro _
                exact hm
  | ltZero x =>
      unfold refineGuard at href
      cases hl : lookupTEnv Γ x with
      | none => simp [hl] at href
      | some tx =>
          simp [hl] at href
          cases hr : requirePureInt tx with
          | error e => simp [hr] at href
          | ok d =>
              simp [hr] at href
              rcases href with ⟨rfl, rfl⟩
              rcases hm x tx hl with ⟨v, hv, hvty⟩
              rcases val_of_pure_int hvty hr with ⟨z, rfl, hsat⟩
              refine ⟨decide (z < 0), ?_, ?_, ?_⟩
              · simp [evalGuardCond, hv]
              · intro ht
                have hlt : z < 0 := of_decide_eq_true ht
                exact envMatch_refine_var hm hv (DivisorFact.assumeLtZero_sound hsat hlt)
              · intro _
                exact hm
  | eqZero x =>
      unfold refineGuard at href
      cases hl : lookupTEnv Γ x with
      | none => simp [hl] at href
      | some tx =>
          simp [hl] at href
          cases hr : requirePureInt tx with
          | error e => simp [hr] at href
          | ok d =>
              simp [hr] at href
              rcases href with ⟨rfl, rfl⟩
              rcases hm x tx hl with ⟨v, hv, hvty⟩
              rcases val_of_pure_int hvty hr with ⟨z, rfl, hsat⟩
              refine ⟨decide (z = 0), ?_, ?_, ?_⟩
              · simp [evalGuardCond, hv]
              · intro ht
                have heq : z = 0 := of_decide_eq_true ht
                exact envMatch_refine_var hm hv (DivisorFact.assumeEqZero_sound heq)
              · intro hf
                have hne : z ≠ 0 := of_decide_eq_false hf
                exact envMatch_refine_var hm hv (DivisorFact.assumeNeZero_sound hsat hne)

/-- Exact guard-elimination lemma for `divMod`:
    When `divisorSafe op d2 = true` and `d2.sat b`, unchecked `evalDivOpUnchecked op a b`
    never traps, produces a pure integer value, and equals `evalDivOpChecked op a b`. -/
theorem uncheckedDivMod_sound {op : DivOp} {d2 : DivisorFact} {a b : Int}
    (hsafe : divisorSafe op d2 = true) (hsat : d2.sat b) :
    ∃ z, evalDivOpUnchecked op a b = .val (.vInt z) ∧
      evalDivOpChecked op a b = .vInt z := by
  cases op with
  | zdiv =>
      have hne : b ≠ 0 := DivisorFact.provesNonZero_sound hsafe hsat
      rcases zedDiv_total_of_ne_zero a b hne with ⟨q, hq⟩
      exact ⟨q, by simp [evalDivOpUnchecked, hq], by simp [evalDivOpChecked, hq]⟩
  | zmod =>
      have hpos : 0 < b := DivisorFact.provesPos_sound hsafe hsat
      rcases zedMod_total_of_pos a b hpos with ⟨r, hr, _, _⟩
      exact ⟨r, by simp [evalDivOpUnchecked, hr], by simp [evalDivOpChecked, hr]⟩

/-- Checked `div`/`mod` always produces a value inhabiting `int | #divByZero`. -/
theorem checkedDivMod_hasTy (op : DivOp) (a b : Int) :
    (evalDivOpChecked op a b).HasTy Ty.intOrDivByZero := by
  cases op with
  | zdiv =>
      unfold evalDivOpChecked
      cases zedDiv a b with
      | none   => exact FailSet.contains_singleton_self .divByZero
      | some q => exact ⟨.unknown, rfl, trivial⟩
  | zmod =>
      unfold evalDivOpChecked
      cases zedMod a b with
      | none   => exact FailSet.contains_singleton_self .divByZero
      | some r => exact ⟨.unknown, rfl, trivial⟩

/-- **MAIN S54 SOUNDNESS, PRESERVATION, TOTALITY & GUARD-ELIMINATION THEOREM**:
    For every expression `e` accepted and lowered by `lower Γ e = .ok (ir, ty)`, and
    every runtime environment `ρ` consistent with `Γ`:
    1. Both surface evaluation `evalExpr ρ e` and lowered evaluation `evalIr ρ ir`
       succeed without any runtime fault (`unboundVar`, `typeError`, or
       `uncheckedDivByZero`).
    2. Lowered IR execution is bit-exact with surface execution (`evalIr ρ ir = evalExpr ρ e`).
    3. The produced runtime value `v` inhabits the static failure-union type `ty`. -/
theorem lower_sound : ∀ {Γ : TEnv} {ρ : VEnv} {e : Expr} {ir : IrExpr} {ty : Ty},
    lower Γ e = .ok (ir, ty) →
    EnvMatch Γ ρ →
    ∃ v, evalExpr ρ e = .val v ∧ evalIr ρ ir = .val v ∧ v.HasTy ty := by
  intro Γ ρ e
  induction e generalizing Γ ρ with
  | intLit z =>
      intro ir ty hl _
      simp [lower] at hl
      rcases hl with ⟨rfl, rfl⟩
      exact ⟨.vInt z, rfl, rfl, ⟨.exact z, rfl, rfl⟩⟩
  | boolLit b =>
      intro ir ty hl _
      simp [lower] at hl
      rcases hl with ⟨rfl, rfl⟩
      exact ⟨.vBool b, rfl, rfl, rfl⟩
  | var x =>
      intro ir ty hl hm
      unfold lower at hl
      cases hlu : lookupTEnv Γ x with
      | none => simp [hlu] at hl
      | some tx =>
          simp [hlu] at hl
          rcases hl with ⟨rfl, rfl⟩
          rcases hm x tx hlu with ⟨v, hv, hvty⟩
          exact ⟨v, by simp [evalExpr, hv], by simp [evalIr, hv], hvty⟩
  | arith op e1 e2 ih1 ih2 =>
      intro ir ty hl hm
      unfold lower at hl
      cases hl1 : lower Γ e1 with
      | error err => simp [hl1] at hl
      | ok p1 =>
          rcases p1 with ⟨ir1, t1⟩
          simp [hl1] at hl
          cases hr1 : requirePureInt t1 with
          | error err => simp [hr1] at hl
          | ok d1 =>
              simp [hr1] at hl
              cases hl2 : lower Γ e2 with
              | error err => simp [hl2] at hl
              | ok p2 =>
                  rcases p2 with ⟨ir2, t2⟩
                  simp [hl2] at hl
                  cases hr2 : requirePureInt t2 with
                  | error err => simp [hr2] at hl
                  | ok d2 =>
                      simp [hr2] at hl
                      rcases hl with ⟨rfl, rfl⟩
                      rcases ih1 hl1 hm with ⟨v1, he1, hir1, hty1⟩
                      rcases ih2 hl2 hm with ⟨v2, he2, hir2, hty2⟩
                      rcases val_of_pure_int hty1 hr1 with ⟨a, rfl, _⟩
                      rcases val_of_pure_int hty2 hr2 with ⟨b, rfl, _⟩
                      refine ⟨.vInt (evalArithOp op a b), ?_, ?_, ⟨.unknown, rfl, trivial⟩⟩
                      · simp [evalExpr, he1, he2]
                      · simp [evalIr, hir1, hir2]
  | divMod op e1 e2 ih1 ih2 =>
      intro ir ty hl hm
      unfold lower at hl
      cases hl1 : lower Γ e1 with
      | error err => simp [hl1] at hl
      | ok p1 =>
          rcases p1 with ⟨ir1, t1⟩
          simp [hl1] at hl
          cases hr1 : requirePureInt t1 with
          | error err => simp [hr1] at hl
          | ok d1 =>
              simp [hr1] at hl
              cases hl2 : lower Γ e2 with
              | error err => simp [hl2] at hl
              | ok p2 =>
                  rcases p2 with ⟨ir2, t2⟩
                  simp [hl2] at hl
                  cases hr2 : requirePureInt t2 with
                  | error err => simp [hr2] at hl
                  | ok d2 =>
                      simp [hr2] at hl
                      rcases ih1 hl1 hm with ⟨v1, he1, hir1, hty1⟩
                      rcases ih2 hl2 hm with ⟨v2, he2, hir2, hty2⟩
                      rcases val_of_pure_int hty1 hr1 with ⟨a, rfl, _⟩
                      rcases val_of_pure_int hty2 hr2 with ⟨b, rfl, hsat2⟩
                      cases hsafe : divisorSafe op d2 with
                      | true =>
                          simp [hsafe] at hl
                          rcases hl with ⟨rfl, rfl⟩
                          rcases uncheckedDivMod_sound (a := a) hsafe hsat2 with ⟨z, hun, hch⟩
                          refine ⟨.vInt z, ?_, ?_, ⟨.unknown, rfl, trivial⟩⟩
                          · simp [evalExpr, he1, he2, hch]
                          · simp [evalIr, hir1, hir2, hun]
                      | false =>
                          simp [hsafe] at hl
                          rcases hl with ⟨rfl, rfl⟩
                          refine ⟨evalDivOpChecked op a b, ?_, ?_, checkedDivMod_hasTy op a b⟩
                          · simp [evalExpr, he1, he2]
                          · simp [evalIr, hir1, hir2]
  | elseHandle e atom fallback ihE ihF =>
      intro ir ty hl hm
      unfold lower at hl
      cases hlE : lower Γ e with
      | error err => simp [hlE] at hl
      | ok pE =>
          rcases pE with ⟨irE, tE⟩
          simp [hlE] at hl
          cases hlF : lower Γ fallback with
          | error err => simp [hlF] at hl
          | ok pF =>
              rcases pF with ⟨irF, tF⟩
              simp [hlF] at hl
              cases hj : Ty.join { base := tE.base, fails := tE.fails.remove atom } tF with
              | none => simp [hj] at hl
              | some tOut =>
                  simp [hj] at hl
                  rcases hl with ⟨rfl, rfl⟩
                  rcases ihE hlE hm with ⟨vE, heE, hirE, htyE⟩
                  cases vE with
                  | vInt z =>
                      have hrem : (Val.vInt z).HasTy { base := tE.base, fails := tE.fails.remove atom } := htyE
                      refine ⟨.vInt z, ?_, ?_, Val.HasTy_join_left hrem hj⟩
                      · simp [evalExpr, heE]
                      · simp [evalIr, hirE]
                  | vBool bv =>
                      have hrem : (Val.vBool bv).HasTy { base := tE.base, fails := tE.fails.remove atom } := htyE
                      refine ⟨.vBool bv, ?_, ?_, Val.HasTy_join_left hrem hj⟩
                      · simp [evalExpr, heE]
                      · simp [evalIr, hirE]
                  | vFail a =>
                      by_cases ha : a = atom
                      · rcases ihF hlF hm with ⟨vF, heF, hirF, htyF⟩
                        refine ⟨vF, ?_, ?_, Val.HasTy_join_right htyF hj⟩
                        · simp [evalExpr, heE, ha, heF]
                        · simp [evalIr, hirE, ha, hirF]
                      · have hne : atom ≠ a := fun h => ha h.symm
                        have hrem : (Val.vFail a).HasTy { base := tE.base, fails := tE.fails.remove atom } :=
                          FailSet.contains_remove_of_ne hne htyE
                        refine ⟨.vFail a, ?_, ?_, Val.HasTy_join_left hrem hj⟩
                        · simp [evalExpr, heE, ha]
                        · simp [evalIr, hirE, ha]
  | letIn x rhs body ihRhs ihBody =>
      intro ir ty hl hm
      unfold lower at hl
      cases hlR : lower Γ rhs with
      | error err => simp [hlR] at hl
      | ok pR =>
          rcases pR with ⟨irR, tR⟩
          simp [hlR] at hl
          cases hlB : lower ((x, tR) :: Γ) body with
          | error err => simp [hlB] at hl
          | ok pB =>
              rcases pB with ⟨irB, tB⟩
              simp [hlB] at hl
              rcases hl with ⟨rfl, rfl⟩
              rcases ihRhs hlR hm with ⟨vR, heR, hirR, htyR⟩
              have hm' : EnvMatch ((x, tR) :: Γ) ((x, vR) :: ρ) := envMatch_cons hm htyR
              rcases ihBody hlB hm' with ⟨vB, heB, hirB, htyB⟩
              refine ⟨vB, ?_, ?_, htyB⟩
              · simp [evalExpr, heR, heB]
              · simp [evalIr, hirR, hirB]
  | ifGuard cond thenBr elseBr ihT ihE =>
      intro ir ty hl hm
      unfold lower at hl
      cases href : refineGuard Γ cond with
      | error err => simp [href] at hl
      | ok envs =>
          rcases envs with ⟨Γthen, Γelse⟩
          simp [href] at hl
          cases hlT : lower Γthen thenBr with
          | error err => simp [hlT] at hl
          | ok pT =>
              rcases pT with ⟨irT, tT⟩
              simp [hlT] at hl
              cases hlE : lower Γelse elseBr with
              | error err => simp [hlE] at hl
              | ok pE =>
                  rcases pE with ⟨irE, tE⟩
                  simp [hlE] at hl
                  cases hj : Ty.join tT tE with
                  | none => simp [hj] at hl
                  | some tOut =>
                      simp [hj] at hl
                      rcases hl with ⟨rfl, rfl⟩
                      rcases refineGuard_sound href hm with ⟨b, hcond, hmt, hme⟩
                      cases b with
                      | true =>
                          rcases ihT hlT (hmt rfl) with ⟨vT, heT, hirT, htyT⟩
                          refine ⟨vT, ?_, ?_, Val.HasTy_join_left htyT hj⟩
                          · simp [evalExpr, hcond, heT]
                          · simp [evalIr, hcond, hirT]
                      | false =>
                          rcases ihE hlE (hme rfl) with ⟨vE, heE, hirE, htyE⟩
                          refine ⟨vE, ?_, ?_, Val.HasTy_join_right htyE hj⟩
                          · simp [evalExpr, hcond, heE]
                          · simp [evalIr, hcond, hirE]

/-- Corollary 1 (Exact Semantic Equivalence of Lowered IR):
    Guard elimination preserves exact operational semantics on every valid input. -/
theorem lower_semantic_equiv {Γ : TEnv} {ρ : VEnv} {e : Expr} {ir : IrExpr} {ty : Ty}
    (hl : lower Γ e = .ok (ir, ty)) (hm : EnvMatch Γ ρ) :
    evalIr ρ ir = evalExpr ρ e := by
  rcases lower_sound hl hm with ⟨v, he, hir, _⟩
  rw [he, hir]

/-- Corollary 2 (Zero Unchecked Div-By-Zero Faults):
    No lowered program accepted by `lower` can ever trap with `Fault.uncheckedDivByZero`. -/
theorem lower_never_unchecked_div_fault {Γ : TEnv} {ρ : VEnv} {e : Expr} {ir : IrExpr} {ty : Ty}
    (hl : lower Γ e = .ok (ir, ty)) (hm : EnvMatch Γ ρ) :
    evalIr ρ ir ≠ .fault .uncheckedDivByZero := by
  rcases lower_sound hl hm with ⟨v, _, hir, _⟩
  rw [hir]
  intro h
  exact EvalResult.noConfusion h

/-- Corollary 3 (Pure Type Never Produces `#divByZero`):
    Whenever `ty.fails.divByZero = false`, neither surface nor lowered execution can
    produce `#divByZero`. -/
theorem pure_eval_never_divByZero {Γ : TEnv} {ρ : VEnv} {e : Expr} {ir : IrExpr} {ty : Ty}
    (hl : lower Γ e = .ok (ir, ty)) (hm : EnvMatch Γ ρ)
    (hno : ty.fails.divByZero = false) :
    evalExpr ρ e ≠ .val (.vFail .divByZero) ∧ evalIr ρ ir ≠ .val (.vFail .divByZero) := by
  rcases lower_sound hl hm with ⟨v, he, hir, hvty⟩
  have hne : v ≠ .vFail .divByZero := Val.HasTy_no_divByZero hvty hno
  constructor
  · rw [he]; intro h; injection h with hv; exact hne hv
  · rw [hir]; intro h; injection h with hv; exact hne hv

/-- Corollary 4 (Exact `div` Guard Elimination Under `x != 0`):
    Inside the `then` branch of `if x != 0`, `a div x` lowers strictly to
    `IrExpr.uncheckedDivMod .zdiv` with pure `int` type (zero `#divByZero` union). -/
theorem guarded_div_elides_check {Γ : TEnv} {x : VarId} {d : DivisorFact}
    {a : Expr} {irA : IrExpr} {tA : Ty} {dA : DivisorFact}
    (ha : lower ((x, Ty.intPure d.assumeNeZero) :: Γ) a = .ok (irA, tA))
    (hra : requirePureInt tA = .ok dA) :
    lower ((x, Ty.intPure d.assumeNeZero) :: Γ) (.divMod .zdiv a (.var x)) =
      .ok (.uncheckedDivMod .zdiv irA (.var x), Ty.intPure .unknown) := by
  unfold lower
  rw [ha]
  dsimp only
  rw [hra]
  simp [lower, lookupTEnv, requirePureInt, Ty.intPure, FailSet.firstAtom?, FailSet.empty,
        divisorSafe, DivisorFact.assumeNeZero_provesNonZero]

/-- Corollary 5 (Exact `mod` Guard Elimination Under `x > 0`):
    Inside the `then` branch of `if x > 0`, `a mod x` lowers strictly to
    `IrExpr.uncheckedDivMod .zmod` with pure `int` type (zero `#divByZero` union). -/
theorem guarded_mod_elides_check {Γ : TEnv} {x : VarId} {d : DivisorFact}
    {a : Expr} {irA : IrExpr} {tA : Ty} {dA : DivisorFact}
    (ha : lower ((x, Ty.intPure d.assumeGtZero) :: Γ) a = .ok (irA, tA))
    (hra : requirePureInt tA = .ok dA) :
    lower ((x, Ty.intPure d.assumeGtZero) :: Γ) (.divMod .zmod a (.var x)) =
      .ok (.uncheckedDivMod .zmod irA (.var x), Ty.intPure .unknown) := by
  unfold lower
  rw [ha]
  dsimp only
  rw [hra]
  simp [lower, lookupTEnv, requirePureInt, Ty.intPure, FailSet.firstAtom?, FailSet.empty,
        divisorSafe, DivisorFact.assumeGtZero_provesPos]

/-- Corollary 6 (Unguarded `div`/`mod` Retains `int | #divByZero` and Runtime Check):
    Whenever `divisorSafe op d2 = false`, `lower` MUST emit `checkedDivMod` with
    `Ty.intOrDivByZero`. -/
theorem unguarded_divMod_retains_check {Γ : TEnv} {op : DivOp} {e1 e2 : Expr}
    {ir1 ir2 : IrExpr} {t1 t2 : Ty} {d1 d2 : DivisorFact}
    (hl1 : lower Γ e1 = .ok (ir1, t1)) (hr1 : requirePureInt t1 = .ok d1)
    (hl2 : lower Γ e2 = .ok (ir2, t2)) (hr2 : requirePureInt t2 = .ok d2)
    (hunsafe : divisorSafe op d2 = false) :
    lower Γ (.divMod op e1 e2) = .ok (.checkedDivMod op ir1 ir2, Ty.intOrDivByZero) := by
  unfold lower
  simp [hl1, hr1, hl2, hr2, hunsafe]

/-- Corollary 7 (`else #divByZero -> fallback` Eliminates `#divByZero` from Failure Union):
    Handling `#divByZero` with a pure integer fallback yields a pure `int` type. -/
theorem else_divByZero_eliminates_failure {Γ : TEnv} {e fallback : Expr}
    {irE irF : IrExpr} {dE dF : DivisorFact}
    (hlE : lower Γ e = .ok (irE, { base := .int dE, fails := FailSet.singleton .divByZero }))
    (hlF : lower Γ fallback = .ok (irF, Ty.intPure dF)) :
    lower Γ (.elseHandle e .divByZero fallback) =
      .ok (.elseHandle irE .divByZero irF, Ty.intPure (DivisorFact.join dE dF)) := by
  unfold lower
  simp [hlE, hlF, Ty.join, BaseTy.join, Ty.intPure, FailSet.remove, FailSet.singleton,
        FailSet.union, FailSet.empty]

/-! ============================================================================
    PART 7: CONCRETE EXECUTABLE COUNTEREXAMPLES, REFUTATIONS & WITNESSES (`decide`)
    ============================================================================ -/

/-- Counterexample 1 (Refutation of Unchecked `div` Without Non-Zero Proof):
    Executing an unchecked `div` when `x = 0` traps with `Fault.uncheckedDivByZero`. -/
theorem counterexample_unchecked_div_zero_traps :
    evalIr [(0, .vInt 0)] (.uncheckedDivMod .zdiv (.intLit 10) (.var 0)) =
      .fault .uncheckedDivByZero := by
  decide

/-- Counterexample 2 (Refutation of Unchecked `mod` Under Mere `x != 0` Proof):
    Even when `x = -3 ≠ 0`, Zed `mod` requires `x > 0`; unchecked `mod` traps! -/
theorem counterexample_unchecked_mod_neg_traps :
    evalIr [(0, .vInt (-3))] (.uncheckedDivMod .zmod (.intLit 10) (.var 0)) =
      .fault .uncheckedDivByZero := by
  decide

/-- Counterexample 3 (S54 Exactness: `x != 0` Does NOT Elide `mod` Check):
    Under `nonZero`, `div` elides its check (`provesNonZero = true`) while `mod`
    strictly retains `checkedDivMod` and `int | #divByZero` (`provesPos = false`). -/
theorem counterexample_neZero_insufficient_for_mod :
    lower [(0, Ty.intPure .nonZero)] (.divMod .zmod (.intLit 10) (.var 0)) =
      .ok (.checkedDivMod .zmod (.intLit 10) (.var 0), Ty.intOrDivByZero) := by
  decide

/-- Counterexample 4 (S54 Rejection: Unhandled `#divByZero` in Arithmetic):
    `(10 div x) + 1` with `x : int[unknown]` is statically rejected with
    `CheckErr.unhandledFailure .divByZero`. -/
theorem counterexample_unhandled_div_in_arith_rejected :
    lower [(0, Ty.intPure .unknown)]
      (.arith .add (.divMod .zdiv (.intLit 10) (.var 0)) (.intLit 1)) =
      .error (.unhandledFailure .divByZero) := by
  decide

/-- Counterexample 5 (S54 Rejection: Mismatched `else #outOfBounds` Handler):
    Handling `#outOfBounds` does NOT eliminate `#divByZero`, so subsequent arithmetic
    is still rejected with `CheckErr.unhandledFailure .divByZero`. -/
theorem counterexample_mismatched_else_handler_rejected :
    lower [(0, Ty.intPure .unknown)]
      (.arith .add
        (.elseHandle (.divMod .zdiv (.intLit 10) (.var 0)) .outOfBounds (.intLit 0))
        (.intLit 1)) =
      .error (.unhandledFailure .divByZero) := by
  decide

/-- Counterexample 6 (Zero-Containing Interval Retains Runtime Check):
    Divisor `x : int[-2..5]` contains `0`, so `div` retains `checkedDivMod` and
    `int | #divByZero`. -/
theorem counterexample_zero_containing_range_not_elided :
    lower [(0, Ty.intPure (.range (-2) 5))] (.divMod .zdiv (.intLit 10) (.var 0)) =
      .ok (.checkedDivMod .zdiv (.intLit 10) (.var 0), Ty.intOrDivByZero) := by
  decide

/-- Counterexample 7 (Negative Interval Elides `div` Check, Retains `mod` Check):
    Divisor `x : int[-5..-1]` proves `x ≠ 0` (eliding `div`) but NOT `x > 0`
    (retaining `mod` check and `#divByZero`). -/
theorem counterexample_neg_range_div_vs_mod_separation :
    lower [(0, Ty.intPure (.range (-5) (-1)))] (.divMod .zdiv (.intLit 10) (.var 0)) =
      .ok (.uncheckedDivMod .zdiv (.intLit 10) (.var 0), Ty.intPure .unknown) ∧
    lower [(0, Ty.intPure (.range (-5) (-1)))] (.divMod .zmod (.intLit 10) (.var 0)) =
      .ok (.checkedDivMod .zmod (.intLit 10) (.var 0), Ty.intOrDivByZero) := by
  decide

/-- Positive Witness 1 (End-to-End `if x != 0` Guard Elimination for `div`):
    `if x != 0 { (10 div x) + 1 } else { 0 }` lowers to `uncheckedDivMod`, types as
    pure `int`, and evaluates cleanly on both `x = 2` (`6`) and `x = 0` (`0`). -/
theorem witness_guarded_div_neZero_elided_and_eval :
    let prog : Expr :=
      .ifGuard (.neZero 0)
        (.arith .add (.divMod .zdiv (.intLit 10) (.var 0)) (.intLit 1))
        (.intLit 0)
    let expectedIr : IrExpr :=
      .ifGuard (.neZero 0)
        (.arith .add (.uncheckedDivMod .zdiv (.intLit 10) (.var 0)) (.intLit 1))
        (.intLit 0)
    lower [(0, Ty.intPure .unknown)] prog = .ok (expectedIr, Ty.intPure .unknown) ∧
    evalIr [(0, .vInt 2)] expectedIr = .val (.vInt 6) ∧
    evalIr [(0, .vInt 0)] expectedIr = .val (.vInt 0) := by
  decide

/-- Positive Witness 2 (End-to-End `if x > 0` Guard Elimination for `mod`):
    `if x > 0 { (-7) mod x } else { 0 }` lowers to `uncheckedDivMod`, types as pure
    `int`, and evaluates to Euclidean remainder `2` for `x = 3` and `0` for `x = -3`. -/
theorem witness_guarded_mod_gtZero_elided_and_eval :
    let prog : Expr :=
      .ifGuard (.gtZero 0)
        (.divMod .zmod (.intLit (-7)) (.var 0))
        (.intLit 0)
    let expectedIr : IrExpr :=
      .ifGuard (.gtZero 0)
        (.uncheckedDivMod .zmod (.intLit (-7)) (.var 0))
        (.intLit 0)
    lower [(0, Ty.intPure .unknown)] prog = .ok (expectedIr, Ty.intPure .unknown) ∧
    evalIr [(0, .vInt 3)] expectedIr = .val (.vInt 2) ∧
    evalIr [(0, .vInt (-3))] expectedIr = .val (.vInt 0) := by
  decide

/-- Positive Witness 3 (End-to-End `else #divByZero -> 0` Recovery):
    `(10 div x else #divByZero -> 0) + 1` retains `checkedDivMod` inside the handler,
    recovers pure `int`, and evaluates to `1` when `x = 0` and `3` when `x = 5`. -/
theorem witness_else_divByZero_recovers_pure_int :
    let prog : Expr :=
      .arith .add
        (.elseHandle (.divMod .zdiv (.intLit 10) (.var 0)) .divByZero (.intLit 0))
        (.intLit 1)
    let expectedIr : IrExpr :=
      .arith .add
        (.elseHandle (.checkedDivMod .zdiv (.intLit 10) (.var 0)) .divByZero (.intLit 0))
        (.intLit 1)
    lower [(0, Ty.intPure .unknown)] prog = .ok (expectedIr, Ty.intPure .unknown) ∧
    evalIr [(0, .vInt 0)] expectedIr = .val (.vInt 1) ∧
    evalIr [(0, .vInt 5)] expectedIr = .val (.vInt 3) := by
  decide

/-- Positive Witness 4 (Non-Zero Constant Literal Divisor Elides Check Directly):
    `42 div (-7)` lowers directly to `uncheckedDivMod` with pure `int` type and yields `-6`. -/
theorem witness_exact_nonzero_literal_elided :
    let prog : Expr := .divMod .zdiv (.intLit 42) (.intLit (-7))
    let expectedIr : IrExpr := .uncheckedDivMod .zdiv (.intLit 42) (.intLit (-7))
    lower [] prog = .ok (expectedIr, Ty.intPure .unknown) ∧
    evalIr [] expectedIr = .val (.vInt (-6)) := by
  decide

end ZedVerify.Stage1S54DivModFailureUnionSound
