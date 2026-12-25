/-
  Wave 54 — Stage 1 CLAUDE_AUDIT S54 Formal Soundness Proof
  (`w54_lean_stage1_s54_div_mod_type_sound`).

  Formalizes and proves CLAUDE_AUDIT S54:
  1. Sound Integer Range Domain (`IntRange`) and Divisor Safety Predicates:
     - `IntRange.excludesZero` (provably `z ≠ 0` for all `z ∈ r`) for Euclidean `div`.
     - `IntRange.strictlyPositive` (provably `z > 0` for all `z ∈ r`) for Zed `mod`.
     - Strict separation theorems: `strictlyPositive → excludesZero`, while `excludesZero`
       does NOT imply `strictlyPositive` (witnessed by negative intervals `[-5, -1]` and
       `nonZero`), matching the exact Zed specification where `div` accepts `d ≠ 0`
       while `mod` requires `m > 0`.
     - Sound interval operations: `singleton`, `sub`, `join`, `add`, `neg`, and branch
       narrowing (`narrowNeZero`, `narrowGtZero`, `narrowLtZero`).
  2. Euclidean `div` and Strictly-Positive `mod` Mathematical Semantics:
     - `zedDiv a b = none ↔ b = 0`, `zedMod a b = none ↔ b ≤ 0`.
     - Totality of `zedDiv` under `excludesZero` and totality + canonical bounds
       `0 ≤ r < b` + Euclidean identity `b * q + r = a` of `zedMod` under `strictlyPositive`.
  3. Set-Theoretic Failure-Union Types, Semantic Subtyping & `E_UNHANDLED_FAILURE`:
     - Failure atoms (`#divByZero`, `#outOfBounds`, `#notFound`, custom atoms), failure
       sets, range-refined types (`int[r]`, `bool`, records, functions), semantic
       subtyping (`BaseTy.semSub`), and structured `CheckErr.unhandledFailure atom ctx`
       diagnostics across every S54 context.
  4. Full Stage 1 Core AST & S54 Failure-Aware Type Checker (`typecheck`, `checkFnDecl`):
     - Every `div` is typed as `int | #divByZero` unless the divisor's static range
       provably satisfies `excludesZero = true`.
     - Every `mod` is typed as `int | #divByZero` unless the divisor's static range
       provably satisfies `strictlyPositive = true`.
     - Covers nested expressions (`neg`, `binArith`, nested `div`/`mod`, comparisons),
       bindings (`letBind`, including discarded bindings), calls (`app`), fields
       (`mkRec`, `getField`), loops (`whileLoop`), lambdas (`lam`), branches
       (`ifThenElse` with `!= 0` and `> 0` guard narrowing), matches (`matchInt`
       with `0`, `> 0`, `< 0` arms), explicit `else #atom -> fallback` handlers,
       and function return checking.
  5. Operational Semantics & Static-Dynamic Type Soundness:
     - Fuel-indexed big-step evaluator `eval` with explicit runtime faults.
     - Structural soundness (`eval_type_sound`): every well-typed expression never faults
       at runtime and every produced value inhabits its static type (including range
       refinements and declared failure atoms).
     - Zero-crash elision soundness (`div_elision_sound`, `mod_elision_sound`) and
       pure-expression non-failure theorem (`pure_eval_never_fails`).
  6. Uniform `E_UNHANDLED_FAILURE` Rejection Theorems Across All S54 Contexts:
     - Proves uniform `CheckErr.unhandledFailure` rejection across nested expressions,
       bindings (both discarded and used), calls (callee and argument), fields (record
       construction and field access), loops (init, condition, body), lambdas (body vs
       declared return type), branches (condition and arm propagation), matches
       (scrutinee and arm propagation), and function returns, plus handler precision
       (mismatched `else` preserves `#divByZero`; matching `else #divByZero` eliminates it).
  7. Constructive Negative Controls & Positive End-to-End Witnesses:
     - Formalizes the buggy pre-S54 top-level-only `has_unhandled_div` heuristic and
       proves 10 constructive counterexamples where the old heuristic silently passes
       while S54 rejects with `E_UNHANDLED_FAILURE`, plus positive end-to-end witnesses.

  Standalone zero-trust Lean 4.36 proof (zero imports, standard core axioms only).
-/

namespace ZedVerify.Stage1S54DivModFailureTypeSound

/-! ============================================================================
    PART 1: INTEGER RANGE DOMAIN & DIVISOR SAFETY PREDICATES
    ============================================================================ -/

/-- Abstract integer range domain for Stage 1 static divisor and value refinement. -/
inductive IntRange where
  | unbounded
  | atLeast (lo : Int)
  | atMost (hi : Int)
  | closed (lo hi : Int)
  | nonZero
  | empty
  deriving DecidableEq, Repr

/-- Exact mathematical membership semantics of an `IntRange`. -/
def IntRange.contains : IntRange → Int → Prop
  | .unbounded,    _ => True
  | .atLeast lo,   z => lo ≤ z
  | .atMost hi,    z => z ≤ hi
  | .closed lo hi, z => lo ≤ z ∧ z ≤ hi
  | .nonZero,      z => z ≠ 0
  | .empty,        _ => False

/-- Decidable boolean membership test matching `IntRange.contains`. -/
def IntRange.mem : IntRange → Int → Bool
  | .unbounded,    _ => true
  | .atLeast lo,   z => decide (lo ≤ z)
  | .atMost hi,    z => decide (z ≤ hi)
  | .closed lo hi, z => decide (lo ≤ z) && decide (z ≤ hi)
  | .nonZero,      z => decide (z ≠ 0)
  | .empty,        _ => false

theorem IntRange.mem_iff_contains (r : IntRange) (z : Int) :
    r.mem z = true ↔ r.contains z := by
  cases r with
  | unbounded => simp [IntRange.mem, IntRange.contains]
  | atLeast lo => simp [IntRange.mem, IntRange.contains]
  | atMost hi => simp [IntRange.mem, IntRange.contains]
  | closed lo hi => simp [IntRange.mem, IntRange.contains]
  | nonZero => simp [IntRange.mem, IntRange.contains]
  | empty => simp [IntRange.mem, IntRange.contains]

/-- Singleton integer interval `[k, k]`. -/
def IntRange.singleton (k : Int) : IntRange := .closed k k

/-- Static check that an `IntRange` provably excludes `0` (sufficient for total `div`). -/
def IntRange.excludesZero : IntRange → Bool
  | .unbounded    => false
  | .atLeast lo   => decide (0 < lo)
  | .atMost hi    => decide (hi < 0)
  | .closed lo hi => decide (0 < lo) || decide (hi < 0) || decide (hi < lo)
  | .nonZero      => true
  | .empty        => true

/-- Static check that an `IntRange` provably satisfies `> 0` (required for total `mod`). -/
def IntRange.strictlyPositive : IntRange → Bool
  | .unbounded    => false
  | .atLeast lo   => decide (0 < lo)
  | .atMost _     => false
  | .closed lo hi => decide (0 < lo) || decide (hi < lo)
  | .nonZero      => false
  | .empty        => true

theorem IntRange.excludesZero_sound {r : IntRange} {z : Int}
    (hex : r.excludesZero = true) (hmem : r.contains z) : z ≠ 0 := by
  cases r with
  | unbounded => simp [IntRange.excludesZero] at hex
  | atLeast lo =>
    simp [IntRange.excludesZero] at hex
    simp [IntRange.contains] at hmem
    omega
  | atMost hi =>
    simp [IntRange.excludesZero] at hex
    simp [IntRange.contains] at hmem
    omega
  | closed lo hi =>
    simp [IntRange.excludesZero] at hex
    simp [IntRange.contains] at hmem
    rcases hmem with ⟨h1, h2⟩
    rcases hex with (hpos | hneg) | hempty <;> omega
  | nonZero =>
    exact hmem
  | empty =>
    exact False.elim hmem

theorem IntRange.strictlyPositive_sound {r : IntRange} {z : Int}
    (hpos : r.strictlyPositive = true) (hmem : r.contains z) : 0 < z := by
  cases r with
  | unbounded => simp [IntRange.strictlyPositive] at hpos
  | atLeast lo =>
    simp [IntRange.strictlyPositive] at hpos
    simp [IntRange.contains] at hmem
    omega
  | atMost hi => simp [IntRange.strictlyPositive] at hpos
  | closed lo hi =>
    simp [IntRange.strictlyPositive] at hpos
    simp [IntRange.contains] at hmem
    rcases hmem with ⟨h1, h2⟩
    rcases hpos with hgt | hempty <;> omega
  | nonZero => simp [IntRange.strictlyPositive] at hpos
  | empty => exact False.elim hmem

theorem IntRange.strictlyPositive_implies_excludesZero (r : IntRange)
    (hpos : r.strictlyPositive = true) : r.excludesZero = true := by
  cases r with
  | unbounded => simp [IntRange.strictlyPositive] at hpos
  | atLeast lo => simpa [IntRange.excludesZero, IntRange.strictlyPositive] using hpos
  | atMost hi => simp [IntRange.strictlyPositive] at hpos
  | closed lo hi =>
    simp [IntRange.strictlyPositive] at hpos
    simp [IntRange.excludesZero]
    rcases hpos with hgt | hempty
    · exact Or.inl (Or.inl hgt)
    · exact Or.inr hempty
  | nonZero => simp [IntRange.excludesZero]
  | empty => simp [IntRange.excludesZero]

/-- S54 core separation: `excludesZero` does NOT imply `strictlyPositive` (negative range). -/
theorem IntRange.excludesZero_not_implies_strictlyPositive_neg :
    (IntRange.closed (-5) (-1)).excludesZero = true ∧
    (IntRange.closed (-5) (-1)).strictlyPositive = false := by
  decide

/-- S54 core separation: `nonZero` excludes `0` for `div` but is NOT strictly positive for `mod`. -/
theorem IntRange.excludesZero_not_implies_strictlyPositive_nonZero :
    IntRange.nonZero.excludesZero = true ∧
    IntRange.nonZero.strictlyPositive = false := by
  decide

theorem IntRange.singleton_contains_self (k : Int) :
    (IntRange.singleton k).contains k := by
  simp [IntRange.singleton, IntRange.contains]

theorem IntRange.singleton_excludesZero_iff (k : Int) :
    (IntRange.singleton k).excludesZero = true ↔ k ≠ 0 := by
  simp [IntRange.singleton, IntRange.excludesZero]
  omega

theorem IntRange.singleton_strictlyPositive_iff (k : Int) :
    (IntRange.singleton k).strictlyPositive = true ↔ 0 < k := by
  simp [IntRange.singleton, IntRange.strictlyPositive]

/-- Decidable sound subrange check (`r1 ⊆ r2`). -/
def IntRange.sub : IntRange → IntRange → Bool
  | .empty,          _               => true
  | _,               .unbounded      => true
  | .atLeast lo1,    .atLeast lo2    => decide (lo2 ≤ lo1)
  | .atMost hi1,     .atMost hi2     => decide (hi1 ≤ hi2)
  | .closed lo1 hi1, .atLeast lo2    => decide (hi1 < lo1) || decide (lo2 ≤ lo1)
  | .closed lo1 hi1, .atMost hi2     => decide (hi1 < lo1) || decide (hi1 ≤ hi2)
  | .closed lo1 hi1, .closed lo2 hi2 => decide (hi1 < lo1) || (decide (lo2 ≤ lo1) && decide (hi1 ≤ hi2))
  | r1,              .nonZero        => r1.excludesZero
  | _,               _               => false

theorem IntRange.sub_refl (r : IntRange) : r.sub r = true := by
  cases r with
  | unbounded => rfl
  | atLeast lo => simp [IntRange.sub]
  | atMost hi => simp [IntRange.sub]
  | closed lo hi => simp [IntRange.sub]
  | nonZero => rfl
  | empty => rfl

theorem IntRange.sub_sound {r1 r2 : IntRange} {z : Int}
    (hsub : r1.sub r2 = true) (h1 : r1.contains z) : r2.contains z := by
  cases r1 with
  | empty => exact False.elim h1
  | unbounded =>
    cases r2 with
    | unbounded => trivial
    | atLeast _ => simp [IntRange.sub] at hsub
    | atMost _ => simp [IntRange.sub] at hsub
    | closed _ _ => simp [IntRange.sub] at hsub
    | nonZero => simp [IntRange.sub, IntRange.excludesZero] at hsub
    | empty => simp [IntRange.sub] at hsub
  | atLeast lo1 =>
    cases r2 with
    | unbounded => trivial
    | atLeast lo2 =>
      simp [IntRange.sub] at hsub
      simp [IntRange.contains] at h1 ⊢
      omega
    | atMost _ => simp [IntRange.sub] at hsub
    | closed _ _ => simp [IntRange.sub] at hsub
    | nonZero => simp [IntRange.sub] at hsub; exact IntRange.excludesZero_sound hsub h1
    | empty => simp [IntRange.sub] at hsub
  | atMost hi1 =>
    cases r2 with
    | unbounded => trivial
    | atLeast _ => simp [IntRange.sub] at hsub
    | atMost hi2 =>
      simp [IntRange.sub] at hsub
      simp [IntRange.contains] at h1 ⊢
      omega
    | closed _ _ => simp [IntRange.sub] at hsub
    | nonZero => simp [IntRange.sub] at hsub; exact IntRange.excludesZero_sound hsub h1
    | empty => simp [IntRange.sub] at hsub
  | closed lo1 hi1 =>
    cases r2 with
    | unbounded => trivial
    | atLeast lo2 =>
      simp [IntRange.sub] at hsub
      simp [IntRange.contains] at h1 ⊢
      rcases h1 with ⟨ha, hb⟩
      rcases hsub with hemp | hle <;> omega
    | atMost hi2 =>
      simp [IntRange.sub] at hsub
      simp [IntRange.contains] at h1 ⊢
      rcases h1 with ⟨ha, hb⟩
      rcases hsub with hemp | hle <;> omega
    | closed lo2 hi2 =>
      simp [IntRange.sub] at hsub
      simp [IntRange.contains] at h1 ⊢
      rcases h1 with ⟨ha, hb⟩
      rcases hsub with hemp | ⟨hle1, hle2⟩ <;> omega
    | nonZero => simp [IntRange.sub] at hsub; exact IntRange.excludesZero_sound hsub h1
    | empty => simp [IntRange.sub] at hsub
  | nonZero =>
    cases r2 with
    | unbounded => trivial
    | atLeast _ => simp [IntRange.sub] at hsub
    | atMost _ => simp [IntRange.sub] at hsub
    | closed _ _ => simp [IntRange.sub] at hsub
    | nonZero => exact h1
    | empty => simp [IntRange.sub] at hsub

/-- Sound upper-bound join of two integer ranges (used at branches, loops, matches). -/
def IntRange.join : IntRange → IntRange → IntRange
  | .empty, r => r
  | r, .empty => r
  | .atLeast l1, .atLeast l2 => .atLeast (min l1 l2)
  | .atMost h1, .atMost h2 => .atMost (max h1 h2)
  | .closed l1 h1, .closed l2 h2 =>
    if h1 < l1 then .closed l2 h2
    else if h2 < l2 then .closed l1 h1
    else .closed (min l1 l2) (max h1 h2)
  | .closed l1 h1, .atLeast l2 =>
    if h1 < l1 then .atLeast l2 else .atLeast (min l1 l2)
  | .atLeast l1, .closed l2 h2 =>
    if h2 < l2 then .atLeast l1 else .atLeast (min l1 l2)
  | .closed l1 h1, .atMost h2 =>
    if h1 < l1 then .atMost h2 else .atMost (max h1 h2)
  | .atMost h1, .closed l2 h2 =>
    if h2 < l2 then .atMost h1 else .atMost (max h1 h2)
  | r1, r2 =>
    if r1.excludesZero && r2.excludesZero then .nonZero else .unbounded

theorem IntRange.contains_join_left (r1 r2 : IntRange) {z : Int}
    (h1 : r1.contains z) : (r1.join r2).contains z := by
  cases r1 with
  | empty => exact False.elim h1
  | unbounded =>
    cases r2 <;> simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
  | atLeast l1 =>
    cases r2 with
    | empty => exact h1
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l2 =>
      simp [IntRange.join, IntRange.contains] at h1 ⊢
      omega
    | atMost h2 =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.1 h1
      · trivial
    | closed l2 h2 =>
      simp [IntRange.join]
      split
      · exact h1
      · simp [IntRange.contains] at h1 ⊢
        omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.1 h1
      · trivial
  | atMost h1_v =>
    cases r2 with
    | empty => exact h1
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l2 =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.1 h1
      · trivial
    | atMost h2 =>
      simp [IntRange.join, IntRange.contains] at h1 ⊢
      omega
    | closed l2 h2 =>
      simp [IntRange.join]
      split
      · exact h1
      · simp [IntRange.contains] at h1 ⊢
        omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.1 h1
      · trivial
  | closed l1 h1_v =>
    cases r2 with
    | empty => exact h1
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l2 =>
      simp [IntRange.join]
      split
      · simp [IntRange.contains] at h1; omega
      · simp [IntRange.contains] at h1 ⊢; omega
    | atMost h2 =>
      simp [IntRange.join]
      split
      · simp [IntRange.contains] at h1; omega
      · simp [IntRange.contains] at h1 ⊢; omega
    | closed l2 h2 =>
      simp [IntRange.join]
      split
      · simp [IntRange.contains] at h1; omega
      · split
        · exact h1
        · simp [IntRange.contains] at h1 ⊢; omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.1 h1
      · trivial
  | nonZero =>
    cases r2 with
    | empty => exact h1
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l2 =>
      simp [IntRange.join]; split <;> first | exact h1 | trivial
    | atMost h2 =>
      simp [IntRange.join]; split <;> first | exact h1 | trivial
    | closed l2 h2 =>
      simp [IntRange.join]; split <;> first | exact h1 | trivial
    | nonZero =>
      simp [IntRange.join, IntRange.excludesZero]; exact h1

theorem IntRange.contains_join_right (r1 r2 : IntRange) {z : Int}
    (h2 : r2.contains z) : (r1.join r2).contains z := by
  cases r2 with
  | empty => exact False.elim h2
  | unbounded =>
    cases r1 <;> simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
  | atLeast l2 =>
    cases r1 with
    | empty => exact h2
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l1 =>
      simp [IntRange.join, IntRange.contains] at h2 ⊢; omega
    | atMost h1 =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.2 h2
      · trivial
    | closed l1 h1 =>
      simp [IntRange.join]
      split
      · exact h2
      · simp [IntRange.contains] at h2 ⊢; omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.2 h2
      · trivial
  | atMost h2_v =>
    cases r1 with
    | empty => exact h2
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l1 =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.2 h2
      · trivial
    | atMost h1 =>
      simp [IntRange.join, IntRange.contains] at h2 ⊢; omega
    | closed l1 h1 =>
      simp [IntRange.join]
      split
      · exact h2
      · simp [IntRange.contains] at h2 ⊢; omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.2 h2
      · trivial
  | closed l2 h2_v =>
    cases r1 with
    | empty => exact h2
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l1 =>
      simp [IntRange.join]
      split
      · simp [IntRange.contains] at h2; omega
      · simp [IntRange.contains] at h2 ⊢; omega
    | atMost h1 =>
      simp [IntRange.join]
      split
      · simp [IntRange.contains] at h2; omega
      · simp [IntRange.contains] at h2 ⊢; omega
    | closed l1 h1 =>
      simp [IntRange.join]
      split
      · exact h2
      · split
        · simp [IntRange.contains] at h2; omega
        · simp [IntRange.contains] at h2 ⊢; omega
    | nonZero =>
      simp [IntRange.join]
      split
      · rename_i hex
        exact IntRange.excludesZero_sound hex.2 h2
      · trivial
  | nonZero =>
    cases r1 with
    | empty => exact h2
    | unbounded => simp [IntRange.join, IntRange.contains, IntRange.excludesZero]
    | atLeast l1 =>
      simp [IntRange.join]; split <;> first | exact h2 | trivial
    | atMost h1 =>
      simp [IntRange.join]; split <;> first | exact h2 | trivial
    | closed l1 h1 =>
      simp [IntRange.join]; split <;> first | exact h2 | trivial
    | nonZero =>
      simp [IntRange.join, IntRange.excludesZero]; exact h2

/-- Branch narrowing when `x != 0` holds. -/
def IntRange.narrowNeZero (r : IntRange) : IntRange :=
  if r.excludesZero then r else .nonZero

/-- Branch narrowing when `x > 0` holds. -/
def IntRange.narrowGtZero : IntRange → IntRange
  | .unbounded   => .atLeast 1
  | .atLeast lo  => .atLeast (max lo 1)
  | .atMost hi   => if hi < 1 then .empty else .closed 1 hi
  | .closed l h  => if h < max l 1 then .empty else .closed (max l 1) h
  | .nonZero     => .atLeast 1
  | .empty       => .empty

/-- Branch narrowing when `x < 0` holds. -/
def IntRange.narrowLtZero : IntRange → IntRange
  | .unbounded   => .atMost (-1)
  | .atLeast lo  => if lo > -1 then .empty else .closed lo (-1)
  | .atMost hi   => .atMost (min hi (-1))
  | .closed l h  => if min h (-1) < l then .empty else .closed l (min h (-1))
  | .nonZero     => .atMost (-1)
  | .empty       => .empty

theorem IntRange.narrowNeZero_sound {r : IntRange} {z : Int}
    (hr : r.contains z) (hnz : z ≠ 0) : r.narrowNeZero.contains z := by
  unfold IntRange.narrowNeZero
  split
  · exact hr
  · exact hnz

theorem IntRange.narrowNeZero_excludesZero (r : IntRange) :
    r.narrowNeZero.excludesZero = true := by
  unfold IntRange.narrowNeZero
  split
  · assumption
  · rfl

theorem IntRange.narrowGtZero_sound {r : IntRange} {z : Int}
    (hr : r.contains z) (hgt : 0 < z) : r.narrowGtZero.contains z := by
  cases r with
  | unbounded => simp [IntRange.narrowGtZero, IntRange.contains]; omega
  | atLeast lo =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowGtZero, IntRange.contains]; omega
  | atMost hi =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowGtZero]
    split
    · omega
    · simp [IntRange.contains]; omega
  | closed l h =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowGtZero]
    split
    · omega
    · simp [IntRange.contains]; omega
  | nonZero => simp [IntRange.narrowGtZero, IntRange.contains]; omega
  | empty => exact False.elim hr

theorem IntRange.narrowGtZero_strictlyPositive (r : IntRange) :
    r.narrowGtZero.strictlyPositive = true := by
  cases r with
  | unbounded => rfl
  | atLeast lo =>
    simp [IntRange.narrowGtZero, IntRange.strictlyPositive]; omega
  | atMost hi =>
    simp [IntRange.narrowGtZero]
    split
    · rfl
    · simp [IntRange.strictlyPositive]
  | closed l h =>
    simp [IntRange.narrowGtZero]
    split
    · rfl
    · simp [IntRange.strictlyPositive]; omega
  | nonZero => rfl
  | empty => rfl

theorem IntRange.narrowLtZero_sound {r : IntRange} {z : Int}
    (hr : r.contains z) (hlt : z < 0) : r.narrowLtZero.contains z := by
  cases r with
  | unbounded => simp [IntRange.narrowLtZero, IntRange.contains]; omega
  | atLeast lo =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowLtZero]
    split
    · omega
    · simp [IntRange.contains]; omega
  | atMost hi =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowLtZero, IntRange.contains]; omega
  | closed l h =>
    simp [IntRange.contains] at hr
    simp [IntRange.narrowLtZero]
    split
    · omega
    · simp [IntRange.contains]; omega
  | nonZero => simp [IntRange.narrowLtZero, IntRange.contains]; omega
  | empty => exact False.elim hr

theorem IntRange.narrowLtZero_excludesZero (r : IntRange) :
    r.narrowLtZero.excludesZero = true := by
  cases r with
  | unbounded => rfl
  | atLeast lo =>
    simp [IntRange.narrowLtZero]
    split
    · rfl
    · simp [IntRange.excludesZero]
  | atMost hi =>
    simp [IntRange.narrowLtZero, IntRange.excludesZero]; omega
  | closed l h =>
    simp [IntRange.narrowLtZero]
    split
    · rfl
    · simp [IntRange.excludesZero]; omega
  | nonZero => rfl
  | empty => rfl

/-- Sound interval negation. -/
def IntRange.neg : IntRange → IntRange
  | .unbounded   => .unbounded
  | .atLeast lo  => .atMost (-lo)
  | .atMost hi   => .atLeast (-hi)
  | .closed l h  => .closed (-h) (-l)
  | .nonZero     => .nonZero
  | .empty       => .empty

theorem IntRange.neg_sound {r : IntRange} {z : Int}
    (hr : r.contains z) : r.neg.contains (-z) := by
  cases r with
  | unbounded => trivial
  | atLeast lo => simp [IntRange.contains, IntRange.neg] at hr ⊢; omega
  | atMost hi => simp [IntRange.contains, IntRange.neg] at hr ⊢; omega
  | closed l h => simp [IntRange.contains, IntRange.neg] at hr ⊢; omega
  | nonZero => simp [IntRange.contains, IntRange.neg] at hr ⊢; omega
  | empty => exact False.elim hr

/-- Sound interval addition (enables proving e.g. `x + 1 > 0` when `x >= 0`). -/
def IntRange.add : IntRange → IntRange → IntRange
  | .empty, _ => .empty
  | _, .empty => .empty
  | .atLeast l1, .atLeast l2 => .atLeast (l1 + l2)
  | .atMost h1, .atMost h2 => .atMost (h1 + h2)
  | .closed l1 h1, .closed l2 h2 =>
    if h1 < l1 || h2 < l2 then .empty else .closed (l1 + l2) (h1 + h2)
  | .closed l1 h1, .atLeast l2 =>
    if h1 < l1 then .empty else .atLeast (l1 + l2)
  | .atLeast l1, .closed l2 h2 =>
    if h2 < l2 then .empty else .atLeast (l1 + l2)
  | .closed l1 h1, .atMost h2 =>
    if h1 < l1 then .empty else .atMost (h1 + h2)
  | .atMost h1, .closed l2 h2 =>
    if h2 < l2 then .empty else .atMost (h1 + h2)
  | _, _ => .unbounded

theorem IntRange.add_sound {r1 r2 : IntRange} {a b : Int}
    (h1 : r1.contains a) (h2 : r2.contains b) : (r1.add r2).contains (a + b) := by
  cases r1 with
  | empty => exact False.elim h1
  | unbounded => cases r2 <;> first | exact False.elim h2 | trivial
  | nonZero => cases r2 <;> first | exact False.elim h2 | trivial
  | atLeast l1 =>
    cases r2 with
    | empty => exact False.elim h2
    | unbounded => trivial
    | nonZero => trivial
    | atMost _ => trivial
    | atLeast l2 =>
      simp [IntRange.contains, IntRange.add] at h1 h2 ⊢; omega
    | closed l2 h2_v =>
      simp [IntRange.contains] at h1 h2
      simp [IntRange.add]
      split
      · omega
      · simp [IntRange.contains]; omega
  | atMost h1_v =>
    cases r2 with
    | empty => exact False.elim h2
    | unbounded => trivial
    | nonZero => trivial
    | atLeast _ => trivial
    | atMost h2_v =>
      simp [IntRange.contains, IntRange.add] at h1 h2 ⊢; omega
    | closed l2 h2_v =>
      simp [IntRange.contains] at h1 h2
      simp [IntRange.add]
      split
      · omega
      · simp [IntRange.contains]; omega
  | closed l1 h1_v =>
    cases r2 with
    | empty => exact False.elim h2
    | unbounded => trivial
    | nonZero => trivial
    | atLeast l2 =>
      simp [IntRange.contains] at h1 h2
      simp [IntRange.add]
      split
      · omega
      · simp [IntRange.contains]; omega
    | atMost h2_v =>
      simp [IntRange.contains] at h1 h2
      simp [IntRange.add]
      split
      · omega
      · simp [IntRange.contains]; omega
    | closed l2 h2_v =>
      simp [IntRange.contains] at h1 h2
      simp [IntRange.add]
      split
      · omega
      · simp [IntRange.contains]; omega

/-! ============================================================================
    PART 2: EUCLIDEAN `div` AND STRICTLY-POSITIVE `mod` SEMANTICS
    ============================================================================ -/

/-- Zed Euclidean integer division: defined for all `b ≠ 0`, fails (`#divByZero`) on `b = 0`. -/
def zedDiv (a b : Int) : Option Int :=
  if b = 0 then none else some (Int.ediv a b)

/-- Zed strictly-positive modulo: defined for all `b > 0`, fails (`#divByZero`) on `b ≤ 0`. -/
def zedMod (a b : Int) : Option Int :=
  if b ≤ 0 then none else some (Int.emod a b)

theorem zedDiv_eq_none_iff (a b : Int) : zedDiv a b = none ↔ b = 0 := by
  unfold zedDiv
  split <;> simp [*]

theorem zedMod_eq_none_iff (a b : Int) : zedMod a b = none ↔ b ≤ 0 := by
  unfold zedMod
  split <;> simp [*]

theorem zedDiv_total_of_excludesZero {r : IntRange} {a b : Int}
    (hex : r.excludesZero = true) (hmem : r.contains b) :
    ∃ q, zedDiv a b = some q := by
  have hne : b ≠ 0 := IntRange.excludesZero_sound hex hmem
  exact ⟨Int.ediv a b, by simp [zedDiv, hne]⟩

theorem zedMod_total_of_strictlyPositive {r : IntRange} {a b : Int}
    (hpos : r.strictlyPositive = true) (hmem : r.contains b) :
    ∃ rem, zedMod a b = some rem ∧ 0 ≤ rem ∧ rem < b := by
  have hgt : 0 < b := IntRange.strictlyPositive_sound hpos hmem
  have hnotle : ¬ (b ≤ 0) := by omega
  refine ⟨Int.emod a b, by simp [zedMod, hnotle], ?_, ?_⟩
  · exact Int.emod_nonneg a (by omega)
  · exact Int.emod_lt_of_pos a hgt

theorem zedMod_fails_on_negative_divisor (a b : Int) (hneg : b < 0) :
    zedMod a b = none ∧ ∃ q, zedDiv a b = some q := by
  have hle : b ≤ 0 := by omega
  have hne : b ≠ 0 := by omega
  exact ⟨by simp [zedMod, hle], Int.ediv a b, by simp [zedDiv, hne]⟩

theorem zedDiv_mod_euclid_identity {a b q rem : Int}
    (hgt : 0 < b) (hq : zedDiv a b = some q) (hr : zedMod a b = some rem) :
    b * q + rem = a := by
  have hne : b ≠ 0 := by omega
  have hnotle : ¬ (b ≤ 0) := by omega
  simp [zedDiv, hne] at hq
  simp [zedMod, hnotle] at hr
  subst hq
  subst hr
  exact Int.mul_ediv_add_emod a b

/-! ============================================================================
    PART 3: FAILURE ATOMS, FAILURE SETS, TYPES, SUBTYPING & DIAGNOSTICS
    ============================================================================ -/

/-- Zed failure atoms relevant to S54 failure-union typing. -/
inductive FailAtom where
  | divByZero
  | outOfBounds
  | notFound
  | custom (id : Nat)
  deriving DecidableEq, Repr

/-- Finite set of failure atoms represented as a list. -/
abbrev FailSet := List FailAtom

/-- Insert a failure atom without introducing duplicates. -/
def fsInsert (a : FailAtom) (fs : FailSet) : FailSet :=
  if a ∈ fs then fs else a :: fs

/-- Union of two failure sets. -/
def fsUnion (fs1 fs2 : FailSet) : FailSet :=
  fs1.foldr fsInsert fs2

/-- Remove a handled failure atom from a failure set. -/
def fsRemove (a : FailAtom) (fs : FailSet) : FailSet :=
  fs.filter (fun x => decide (x ≠ a))

/-- Decidable subset test `fs1 ⊆ fs2`. -/
def fsSubset (fs1 fs2 : FailSet) : Bool :=
  fs1.all (fun a => fs2.contains a)

/-- Find the first failure atom in `fs1` that is NOT permitted by `allowed`. -/
def fsFirstDisallowed (fs1 allowed : FailSet) : Option FailAtom :=
  fs1.find? (fun a => !allowed.contains a)

theorem mem_fsInsert_iff (a x : FailAtom) (fs : FailSet) :
    x ∈ fsInsert a fs ↔ x = a ∨ x ∈ fs := by
  unfold fsInsert
  split
  · rename_i hmem
    constructor
    · intro hx; exact Or.inr hx
    · intro hx; rcases hx with rfl | hx <;> assumption
  · simp

theorem mem_fsUnion_iff (x : FailAtom) (fs1 fs2 : FailSet) :
    x ∈ fsUnion fs1 fs2 ↔ x ∈ fs1 ∨ x ∈ fs2 := by
  induction fs1 with
  | nil => simp [fsUnion]
  | cons a rest ih =>
    simp [fsUnion, List.foldr, mem_fsInsert_iff]
    rw [← fsUnion, ih]
    constructor
    · intro h
      rcases h with rfl | hrest | h2
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hrest)
      · exact Or.inr h2
    · intro h
      rcases h with (rfl | hrest) | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hrest)
      · exact Or.inr (Or.inr h2)

theorem mem_fsRemove_iff (a x : FailAtom) (fs : FailSet) :
    x ∈ fsRemove a fs ↔ x ∈ fs ∧ x ≠ a := by
  simp [fsRemove, List.mem_filter]

theorem fsRemove_self_not_mem (a : FailAtom) (fs : FailSet) :
    a ∉ fsRemove a fs := by
  rw [mem_fsRemove_iff]
  intro h
  exact h.2 rfl

theorem fsRemove_other_mem {a b : FailAtom} {fs : FailSet}
    (hmem : b ∈ fs) (hne : b ≠ a) : b ∈ fsRemove a fs := by
  rw [mem_fsRemove_iff]
  exact ⟨hmem, hne⟩

theorem fsSubset_iff (fs1 fs2 : FailSet) :
    fsSubset fs1 fs2 = true ↔ ∀ a, a ∈ fs1 → a ∈ fs2 := by
  simp [fsSubset, List.all_eq_true, List.contains_eq_mem]

theorem fsFirstDisallowed_none_iff (fs1 allowed : FailSet) :
    fsFirstDisallowed fs1 allowed = none ↔ ∀ a, a ∈ fs1 → a ∈ allowed := by
  unfold fsFirstDisallowed
  rw [List.find?_eq_none]
  constructor
  · intro h a ha
    have hnot := h a ha
    simp [List.contains_eq_mem] at hnot
    exact hnot
  · intro h a ha
    have hal := h a ha
    simp [List.contains_eq_mem, hal]

theorem fsFirstDisallowed_some_spec {fs1 allowed : FailSet} {a : FailAtom}
    (h : fsFirstDisallowed fs1 allowed = some a) :
    a ∈ fs1 ∧ a ∉ allowed := by
  unfold fsFirstDisallowed at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp [List.contains_eq_mem] at hpred
  exact ⟨hmem, hpred⟩

theorem fsFirstDisallowed_exists_of_not_mem {fs1 allowed : FailSet} {a : FailAtom}
    (hmem : a ∈ fs1) (hnot : a ∉ allowed) :
    ∃ b, fsFirstDisallowed fs1 allowed = some b ∧ b ∈ fs1 ∧ b ∉ allowed := by
  cases h : fsFirstDisallowed fs1 allowed with
  | none =>
    have hall := (fsFirstDisallowed_none_iff fs1 allowed).mp h
    exact False.elim (hnot (hall a hmem))
  | some b =>
    have hspec := fsFirstDisallowed_some_spec h
    exact ⟨b, rfl, hspec.1, hspec.2⟩

/-- Base value types in the Stage 1 S54 core calculus. -/
inductive BaseTy where
  | tInt (r : IntRange)
  | tBool
  | tRec (f0 f1 : BaseTy)
  | tFun (argR : IntRange) (retBase : BaseTy) (retFails : FailSet)
  deriving DecidableEq, Repr

/-- Set-theoretic union type: a base value type plus a set of possible failure atoms. -/
structure Ty where
  base  : BaseTy
  fails : FailSet
  deriving DecidableEq, Repr

/-- Pure integer type with range `r` and no failure atoms. -/
def Ty.pureInt (r : IntRange := .unbounded) : Ty :=
  { base := .tInt r, fails := [] }

/-- Integer type with `#divByZero` failure atom (`int | #divByZero`). -/
def Ty.intOrDivByZero (r : IntRange := .unbounded) : Ty :=
  { base := .tInt r, fails := [.divByZero] }

/-- Pure boolean type. -/
def Ty.pureBool : Ty :=
  { base := .tBool, fails := [] }

/-- Decidable subtyping on base types (covariant in ranges/records/returns, contravariant in arg ranges). -/
def BaseTy.sub : BaseTy → BaseTy → Bool
  | .tInt r1,            .tInt r2            => r1.sub r2
  | .tBool,              .tBool              => true
  | .tRec a0 a1,         .tRec b0 b1         => a0.sub b0 && a1.sub b1
  | .tFun p1 r1 f1,      .tFun p2 r2 f2      => p2.sub p1 && r1.sub r2 && fsSubset f1 f2
  | _,                   _                   => false

/-- Semantic subtyping relation on `BaseTy` (provably reflexive, transitive, and implied by `BaseTy.sub`). -/
def BaseTy.semSub : BaseTy → BaseTy → Prop
  | .tInt r1,       .tInt r2       => ∀ z, r1.contains z → r2.contains z
  | .tBool,         .tBool         => True
  | .tRec a0 a1,    .tRec b0 b1    => a0.semSub b0 ∧ a1.semSub b1
  | .tFun p1 r1 f1, .tFun p2 r2 f2 =>
    (∀ z, p2.contains z → p1.contains z) ∧ r1.semSub r2 ∧ (∀ a, a ∈ f1 → a ∈ f2)
  | _,              _              => False

theorem BaseTy.semSub_refl (b : BaseTy) : b.semSub b := by
  induction b with
  | tInt _ => intro _ h; exact h
  | tBool => trivial
  | tRec _ _ ih0 ih1 => exact ⟨ih0, ih1⟩
  | tFun _ _ _ ihr => exact ⟨fun _ h => h, ihr, fun _ h => h⟩

theorem BaseTy.semSub_trans {b1 b2 b3 : BaseTy}
    (h12 : b1.semSub b2) (h23 : b2.semSub b3) : b1.semSub b3 := by
  induction b1 generalizing b2 b3 with
  | tInt r1 =>
    cases b2 with
    | tInt r2 =>
      cases b3 with
      | tInt r3 => intro z hz; exact h23 z (h12 z hz)
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | tBool =>
    cases b2 with
    | tBool =>
      cases b3 with
      | tBool => trivial
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | tRec a0 a1 ih0 ih1 =>
    cases b2 with
    | tRec c0 c1 =>
      cases b3 with
      | tRec d0 d1 => exact ⟨ih0 h12.1 h23.1, ih1 h12.2 h23.2⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12
  | tFun p1 r1 f1 ihr =>
    cases b2 with
    | tFun p2 r2 f2 =>
      cases b3 with
      | tFun p3 r3 f3 =>
        refine ⟨fun z hz => h12.1 z (h23.1 z hz), ihr h12.2.1 h23.2.1, fun a ha => h23.2.2 a (h12.2.2 a ha)⟩
      | _ => exact False.elim h23
    | _ => exact False.elim h12

theorem BaseTy.sub_implies_semSub {b1 b2 : BaseTy} (h : b1.sub b2 = true) : b1.semSub b2 := by
  induction b1 generalizing b2 with
  | tInt r1 =>
    cases b2 with
    | tInt r2 => intro z hz; exact IntRange.sub_sound h hz
    | _ => simp [BaseTy.sub] at h
  | tBool =>
    cases b2 with
    | tBool => trivial
    | _ => simp [BaseTy.sub] at h
  | tRec a0 a1 ih0 ih1 =>
    cases b2 with
    | tRec c0 c1 =>
      simp [BaseTy.sub] at h
      exact ⟨ih0 h.1, ih1 h.2⟩
    | _ => simp [BaseTy.sub] at h
  | tFun p1 r1 f1 ihr =>
    cases b2 with
    | tFun p2 r2 f2 =>
      simp [BaseTy.sub] at h
      refine ⟨fun z hz => IntRange.sub_sound h.1.1 hz, ihr h.1.2, ?_⟩
      exact (fsSubset_iff f1 f2).mp h.2
    | _ => simp [BaseTy.sub] at h

/-- Join two base types if compatible (used across branches, matches, and `else` handlers). -/
def BaseTy.join? : BaseTy → BaseTy → Option BaseTy
  | .tInt r1,       .tInt r2       => some (.tInt (r1.join r2))
  | .tBool,         .tBool         => some .tBool
  | .tRec a0 a1,    .tRec b0 b1    =>
    match a0.join? b0, a1.join? b1 with
    | some c0, some c1 => some (.tRec c0 c1)
    | _,       _       => none
  | .tFun p1 r1 f1, .tFun p2 r2 f2 =>
    if p1 = p2 then
      match r1.join? r2 with
      | some rj => some (.tFun p1 rj (fsUnion f1 f2))
      | none    => none
    else none
  | _,              _              => none

theorem BaseTy.join?_semSub {b1 b2 bj : BaseTy} (h : b1.join? b2 = some bj) :
    b1.semSub bj ∧ b2.semSub bj := by
  induction b1 generalizing b2 bj with
  | tInt r1 =>
    cases b2 with
    | tInt r2 =>
      simp [BaseTy.join?] at h
      subst h
      exact ⟨fun z hz => IntRange.contains_join_left r1 r2 hz,
             fun z hz => IntRange.contains_join_right r1 r2 hz⟩
    | _ => simp [BaseTy.join?] at h
  | tBool =>
    cases b2 with
    | tBool =>
      simp [BaseTy.join?] at h
      subst h
      exact ⟨trivial, trivial⟩
    | _ => simp [BaseTy.join?] at h
  | tRec a0 a1 ih0 ih1 =>
    cases b2 with
    | tRec c0 c1 =>
      simp [BaseTy.join?] at h
      cases h0 : a0.join? c0 with
      | none => simp [h0] at h
      | some d0 =>
        cases h1 : a1.join? c1 with
        | none => simp [h0, h1] at h
        | some d1 =>
          simp [h0, h1] at h
          subst h
          have s0 := ih0 h0
          have s1 := ih1 h1
          exact ⟨⟨s0.1, s1.1⟩, ⟨s0.2, s1.2⟩⟩
    | _ => simp [BaseTy.join?] at h
  | tFun p1 r1 f1 ihr =>
    cases b2 with
    | tFun p2 r2 f2 =>
      unfold BaseTy.join? at h
      split at h
      · rename_i hp
        subst hp
        cases hr : r1.join? r2 with
        | none => simp [hr] at h
        | some rj =>
          simp [hr] at h
          subst h
          have sr := ihr hr
          exact ⟨⟨fun _ hz => hz, sr.1, fun a ha => (mem_fsUnion_iff a f1 f2).mpr (Or.inl ha)⟩,
                 ⟨fun _ hz => hz, sr.2, fun a ha => (mem_fsUnion_iff a f1 f2).mpr (Or.inr ha)⟩⟩
      · simp at h
    | _ => simp [BaseTy.join?] at h

/-- Every S54 syntactic/semantic context where `E_UNHANDLED_FAILURE` must be enforced. -/
inductive ContextKind where
  | nestedArith
  | binding
  | callArg
  | callCallee
  | recordField
  | fieldAccess
  | loopInit
  | loopCond
  | loopBody
  | lambdaBody
  | branchCond
  | matchScrutinee
  | fnReturn
  deriving DecidableEq, Repr

/-- Stage 1 static checking errors (with explicit `E_UNHANDLED_FAILURE` variant). -/
inductive CheckErr where
  | unhandledFailure (atom : FailAtom) (ctx : ContextKind)
  | typeMismatch (ctx : ContextKind)
  | unboundVar (x : Nat)
  deriving DecidableEq, Repr

/-- Require a type to carry zero unhandled failure atoms, failing closed with `E_UNHANDLED_FAILURE`. -/
def requirePure (ty : Ty) (ctx : ContextKind) : Except CheckErr BaseTy :=
  match fsFirstDisallowed ty.fails [] with
  | some a => .error (.unhandledFailure a ctx)
  | none   => .ok ty.base

/-- Require `found <: expected`, emitting `E_UNHANDLED_FAILURE` whenever disallowed failure atoms exist. -/
def requireSubtype (found expected : Ty) (ctx : ContextKind) : Except CheckErr Unit :=
  match fsFirstDisallowed found.fails expected.fails with
  | some a => .error (.unhandledFailure a ctx)
  | none   =>
    if found.base.sub expected.base then .ok ()
    else .error (.typeMismatch ctx)

theorem requirePure_ok_iff (ty : Ty) (ctx : ContextKind) (b : BaseTy) :
    requirePure ty ctx = .ok b ↔ ty.fails = [] ∧ ty.base = b := by
  unfold requirePure
  cases h : fsFirstDisallowed ty.fails [] with
  | some a =>
    have hspec := fsFirstDisallowed_some_spec h
    constructor
    · intro heq; cases heq
    · intro ⟨hnil, _⟩; rw [hnil] at hspec; cases hspec.1
  | none =>
    have hall := (fsFirstDisallowed_none_iff ty.fails []).mp h
    have hnil : ty.fails = [] := by
      cases hfs : ty.fails with
      | nil => rfl
      | cons a rest =>
        have : a ∈ ([] : FailSet) := hall a (by simp [hfs])
        cases this
    simp [hnil]

theorem requirePure_err_of_mem {ty : Ty} {ctx : ContextKind} {a : FailAtom}
    (hmem : a ∈ ty.fails) :
    ∃ b, requirePure ty ctx = .error (.unhandledFailure b ctx) ∧ b ∈ ty.fails := by
  unfold requirePure
  have ⟨b, hb, hbm, _⟩ := fsFirstDisallowed_exists_of_not_mem (allowed := []) hmem (by simp)
  exact ⟨b, by simp [hb], hbm⟩

theorem requireSubtype_ok_spec {found expected : Ty} {ctx : ContextKind}
    (h : requireSubtype found expected ctx = .ok ()) :
    found.base.semSub expected.base ∧ (∀ a, a ∈ found.fails → a ∈ expected.fails) := by
  unfold requireSubtype at h
  cases hf : fsFirstDisallowed found.fails expected.fails with
  | some a => simp [hf] at h
  | none =>
    simp [hf] at h
    exact ⟨BaseTy.sub_implies_semSub h, (fsFirstDisallowed_none_iff found.fails expected.fails).mp hf⟩

theorem requireSubtype_err_of_disallowed {found expected : Ty} {ctx : ContextKind} {a : FailAtom}
    (hmem : a ∈ found.fails) (hnot : a ∉ expected.fails) :
    ∃ b, requireSubtype found expected ctx = .error (.unhandledFailure b ctx) ∧
         b ∈ found.fails ∧ b ∉ expected.fails := by
  unfold requireSubtype
  have ⟨b, hb, hbm, hbn⟩ := fsFirstDisallowed_exists_of_not_mem hmem hnot
  exact ⟨b, by simp [hb], hbm, hbn⟩

/-! ============================================================================
    PART 4: STAGE 1 CORE AST & S54 FAILURE-AWARE TYPE CHECKER
    ============================================================================ -/

/-- Division or modulo operator. -/
inductive DivModOp where
  | div
  | mod
  deriving DecidableEq, Repr

/-- Total integer binary arithmetic operators (`+`, `-`, `*`). -/
inductive PureBinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Record field selector (`f0` or `f1`). -/
inductive FieldIdx where
  | f0
  | f1
  deriving DecidableEq, Repr

/-- Stage 1 core expression language covering every CLAUDE_AUDIT S54 construct:
    nested expressions, bindings, calls, fields, loops, lambdas, branches, matches,
    and explicit `else #atom -> fallback` failure handlers. -/
inductive Expr where
  | intLit (n : Int)
  | boolLit (b : Bool)
  | var (x : Nat)
  | neg (e : Expr)
  | binArith (op : PureBinOp) (e1 e2 : Expr)
  | divMod (op : DivModOp) (e1 e2 : Expr)
  | cmpGtZero (e : Expr)
  | cmpNeZero (e : Expr)
  | letBind (x : Nat) (e1 e2 : Expr)
  | mkRec (e0 e1 : Expr)
  | getField (e : Expr) (f : FieldIdx)
  | lam (x : Nat) (paramR : IntRange) (retTy : Ty) (body : Expr)
  | app (fnExpr argExpr : Expr)
  | ifThenElse (cond eThen eElse : Expr)
  | whileLoop (x : Nat) (initExpr : Expr) (fuel : Nat) (condExpr bodyExpr : Expr)
  | matchInt (scrut zeroArm : Expr) (posVar : Nat) (posArm : Expr) (negVar : Nat) (negArm : Expr)
  | handleElse (e : Expr) (handled : FailAtom) (fallback : Expr)
  deriving Repr

/-- Checks whether variable `v` occurs free in expression `e`. -/
def Expr.hasFreeVar (v : Nat) : Expr → Bool
  | .intLit _ => false
  | .boolLit _ => false
  | .var x => decide (x = v)
  | .neg e => e.hasFreeVar v
  | .binArith _ e1 e2 => e1.hasFreeVar v || e2.hasFreeVar v
  | .divMod _ e1 e2 => e1.hasFreeVar v || e2.hasFreeVar v
  | .cmpGtZero e => e.hasFreeVar v
  | .cmpNeZero e => e.hasFreeVar v
  | .letBind x e1 e2 => e1.hasFreeVar v || (if x = v then false else e2.hasFreeVar v)
  | .mkRec e0 e1 => e0.hasFreeVar v || e1.hasFreeVar v
  | .getField e _ => e.hasFreeVar v
  | .lam x _ _ body => if x = v then false else body.hasFreeVar v
  | .app f a => f.hasFreeVar v || a.hasFreeVar v
  | .ifThenElse c t e => c.hasFreeVar v || t.hasFreeVar v || e.hasFreeVar v
  | .whileLoop x init _ cond body =>
    init.hasFreeVar v || (if x = v then false else cond.hasFreeVar v || body.hasFreeVar v)
  | .matchInt s z pv pa nv na =>
    s.hasFreeVar v || z.hasFreeVar v ||
    (if pv = v then false else pa.hasFreeVar v) ||
    (if nv = v then false else na.hasFreeVar v)
  | .handleElse e _ fb => e.hasFreeVar v || fb.hasFreeVar v

/-- Typing environment mapping variable IDs to their static `Ty`. -/
abbrev TyEnv := List (Nat × Ty)

def TyEnv.lookup (env : TyEnv) (x : Nat) : Option Ty :=
  match env with
  | [] => none
  | (y, ty) :: rest => if y = x then some ty else TyEnv.lookup rest x

def TyEnv.extend (env : TyEnv) (x : Nat) (ty : Ty) : TyEnv :=
  (x, ty) :: env

/-- Refines a variable's range in `tenv` when its current binding is a pure `tInt`. -/
def TyEnv.narrowIntVar (tenv : TyEnv) (x : Nat) (f : IntRange → IntRange) : TyEnv :=
  match TyEnv.lookup tenv x with
  | some { base := .tInt r, fails := [] } =>
    TyEnv.extend tenv x (Ty.pureInt (f r))
  | _ => tenv

/-- Helper: require an expression to have pure integer type, returning its static `IntRange`. -/
def requirePureInt (ty : Ty) (ctx : ContextKind) : Except CheckErr IntRange :=
  match requirePure ty ctx with
  | .error e => .error e
  | .ok (.tInt r) => .ok r
  | .ok _ => .error (.typeMismatch ctx)

/-- Helper: require an expression to have pure boolean type. -/
def requirePureBool (ty : Ty) (ctx : ContextKind) : Except CheckErr Unit :=
  match requirePure ty ctx with
  | .error e => .error e
  | .ok .tBool => .ok ()
  | .ok _ => .error (.typeMismatch ctx)

theorem requirePureInt_ok_iff (ty : Ty) (ctx : ContextKind) (r : IntRange) :
    requirePureInt ty ctx = .ok r ↔ ty.fails = [] ∧ ty.base = .tInt r := by
  unfold requirePureInt
  cases h : requirePure ty ctx with
  | error e =>
    constructor
    · intro heq; cases heq
    · intro ⟨hnil, hbase⟩
      have hok : requirePure ty ctx = .ok (.tInt r) :=
        (requirePure_ok_iff ty ctx (.tInt r)).mpr ⟨hnil, hbase⟩
      rw [hok] at h; cases h
  | ok b =>
    have ⟨hnil, hbase⟩ := (requirePure_ok_iff ty ctx b).mp h
    cases b with
    | tInt r' =>
      simp [hnil, hbase]
    | _ =>
      simp [hnil, hbase]

theorem requirePureInt_err_of_mem {ty : Ty} {ctx : ContextKind} {a : FailAtom}
    (hmem : a ∈ ty.fails) :
    ∃ b, requirePureInt ty ctx = .error (.unhandledFailure b ctx) ∧ b ∈ ty.fails := by
  have ⟨b, hb, hbm⟩ := requirePure_err_of_mem (ctx := ctx) hmem
  exact ⟨b, by simp [requirePureInt, hb], hbm⟩

theorem requirePureBool_ok_iff (ty : Ty) (ctx : ContextKind) :
    requirePureBool ty ctx = .ok () ↔ ty.fails = [] ∧ ty.base = .tBool := by
  unfold requirePureBool
  cases h : requirePure ty ctx with
  | error e =>
    constructor
    · intro heq; cases heq
    · intro ⟨hnil, hbase⟩
      have hok : requirePure ty ctx = .ok .tBool :=
        (requirePure_ok_iff ty ctx .tBool).mpr ⟨hnil, hbase⟩
      rw [hok] at h; cases h
  | ok b =>
    have ⟨hnil, hbase⟩ := (requirePure_ok_iff ty ctx b).mp h
    cases b with
    | tBool => simp [hnil, hbase]
    | _ => simp [hnil, hbase]

theorem requirePureBool_err_of_mem {ty : Ty} {ctx : ContextKind} {a : FailAtom}
    (hmem : a ∈ ty.fails) :
    ∃ b, requirePureBool ty ctx = .error (.unhandledFailure b ctx) ∧ b ∈ ty.fails := by
  have ⟨b, hb, hbm⟩ := requirePure_err_of_mem (ctx := ctx) hmem
  exact ⟨b, by simp [requirePureBool, hb], hbm⟩

/-- S54 divisor safety predicate:
    - `div` requires `r.excludesZero = true` (`d ≠ 0`).
    - `mod` requires `r.strictlyPositive = true` (`m > 0`). -/
def DivModOp.divisorSafe (op : DivModOp) (r : IntRange) : Bool :=
  match op with
  | .div => r.excludesZero
  | .mod => r.strictlyPositive

/-- Branch-narrowed typing environment for the `then` arm of `ifThenElse`. -/
def narrowThenEnv (tenv : TyEnv) (cond : Expr) : TyEnv :=
  match cond with
  | .cmpNeZero (.var x) => TyEnv.narrowIntVar tenv x IntRange.narrowNeZero
  | .cmpGtZero (.var x) => TyEnv.narrowIntVar tenv x IntRange.narrowGtZero
  | _ => tenv

/-- S54 Stage 1 type checker:
    - Every `div` returns `int | #divByZero` unless divisor range provably excludes `0`.
    - Every `mod` returns `int | #divByZero` unless divisor range provably satisfies `> 0`.
    - Uniformly enforces `E_UNHANDLED_FAILURE` across nested expressions, bindings, calls,
      fields, loops, lambdas, branches, and matches. -/
def typecheck (tenv : TyEnv) : Expr → Except CheckErr Ty
  | .intLit n =>
    .ok (Ty.pureInt (IntRange.singleton n))
  | .boolLit _ =>
    .ok Ty.pureBool
  | .var x =>
    match TyEnv.lookup tenv x with
    | some ty => .ok ty
    | none    => .error (.unboundVar x)
  | .neg e => do
    let ty ← typecheck tenv e
    let r ← requirePureInt ty .nestedArith
    .ok (Ty.pureInt r.neg)
  | .binArith op e1 e2 => do
    let ty1 ← typecheck tenv e1
    let r1 ← requirePureInt ty1 .nestedArith
    let ty2 ← typecheck tenv e2
    let r2 ← requirePureInt ty2 .nestedArith
    let resR := match op with
      | .add => r1.add r2
      | .sub => r1.add r2.neg
      | .mul => .unbounded
    .ok (Ty.pureInt resR)
  | .divMod op e1 e2 => do
    let ty1 ← typecheck tenv e1
    let _ ← requirePureInt ty1 .nestedArith
    let ty2 ← typecheck tenv e2
    let r2 ← requirePureInt ty2 .nestedArith
    if op.divisorSafe r2 then
      .ok (Ty.pureInt .unbounded)
    else
      .ok (Ty.intOrDivByZero .unbounded)
  | .cmpGtZero e => do
    let ty ← typecheck tenv e
    let _ ← requirePureInt ty .nestedArith
    .ok Ty.pureBool
  | .cmpNeZero e => do
    let ty ← typecheck tenv e
    let _ ← requirePureInt ty .nestedArith
    .ok Ty.pureBool
  | .letBind x e1 e2 => do
    let ty1 ← typecheck tenv e1
    if !e2.hasFreeVar x then
      let _ ← requirePure ty1 .binding
      typecheck (TyEnv.extend tenv x ty1) e2
    else
      typecheck (TyEnv.extend tenv x ty1) e2
  | .mkRec e0 e1 => do
    let ty0 ← typecheck tenv e0
    let b0 ← requirePure ty0 .recordField
    let ty1 ← typecheck tenv e1
    let b1 ← requirePure ty1 .recordField
    .ok { base := .tRec b0 b1, fails := [] }
  | .getField e f => do
    let ty ← typecheck tenv e
    let b ← requirePure ty .fieldAccess
    match b with
    | .tRec b0 b1 =>
      match f with
      | .f0 => .ok { base := b0, fails := [] }
      | .f1 => .ok { base := b1, fails := [] }
    | _ => .error (.typeMismatch .fieldAccess)
  | .lam x paramR retTy body => do
    let bodyTy ← typecheck (TyEnv.extend tenv x (Ty.pureInt paramR)) body
    let _ ← requireSubtype bodyTy retTy .lambdaBody
    .ok { base := .tFun paramR retTy.base retTy.fails, fails := [] }
  | .app fnExpr argExpr => do
    let fnTy ← typecheck tenv fnExpr
    let fnBase ← requirePure fnTy .callCallee
    match fnBase with
    | .tFun paramR retBase retFails =>
      let argTy ← typecheck tenv argExpr
      let argR ← requirePureInt argTy .callArg
      if argR.sub paramR then
        .ok { base := retBase, fails := retFails }
      else
        .error (.typeMismatch .callArg)
    | _ => .error (.typeMismatch .callCallee)
  | .ifThenElse cond eThen eElse => do
    let cTy ← typecheck tenv cond
    let _ ← requirePureBool cTy .branchCond
    let tyThen ← typecheck (narrowThenEnv tenv cond) eThen
    let tyElse ← typecheck tenv eElse
    match tyThen.base.join? tyElse.base with
    | some bJoin => .ok { base := bJoin, fails := fsUnion tyThen.fails tyElse.fails }
    | none       => .error (.typeMismatch .branchCond)
  | .whileLoop x initExpr _ condExpr bodyExpr => do
    let initTy ← typecheck tenv initExpr
    let _ ← requirePureInt initTy .loopInit
    let loopEnv := TyEnv.extend tenv x (Ty.pureInt .unbounded)
    let condTy ← typecheck loopEnv condExpr
    let _ ← requirePureBool condTy .loopCond
    let bodyTy ← typecheck loopEnv bodyExpr
    let _ ← requirePureInt bodyTy .loopBody
    .ok (Ty.pureInt .unbounded)
  | .matchInt scrut zeroArm posVar posArm negVar negArm => do
    let sTy ← typecheck tenv scrut
    let _ ← requirePureInt sTy .matchScrutinee
    let tyZ ← typecheck tenv zeroArm
    let tyP ← typecheck (TyEnv.extend tenv posVar (Ty.pureInt (.atLeast 1))) posArm
    let tyN ← typecheck (TyEnv.extend tenv negVar (Ty.pureInt (.atMost (-1)))) negArm
    match tyZ.base.join? tyP.base with
    | none => .error (.typeMismatch .matchScrutinee)
    | some bZP =>
      match bZP.join? tyN.base with
      | none => .error (.typeMismatch .matchScrutinee)
      | some bAll =>
        .ok { base := bAll, fails := fsUnion tyZ.fails (fsUnion tyP.fails tyN.fails) }
  | .handleElse e handled fallback => do
    let tyE ← typecheck tenv e
    let tyFb ← typecheck tenv fallback
    match tyE.base.join? tyFb.base with
    | some bJoin =>
      .ok { base := bJoin, fails := fsUnion (fsRemove handled tyE.fails) tyFb.fails }
    | none => .error (.typeMismatch .nestedArith)

/-- Function declaration with typed integer parameter ranges and declared return type. -/
structure FnDecl where
  params : List (Nat × IntRange)
  retTy  : Ty
  body   : Expr
  deriving Repr

/-- Build the initial typing environment for a `FnDecl`. -/
def FnDecl.initEnv (fn : FnDecl) : TyEnv :=
  fn.params.map (fun (x, r) => (x, Ty.pureInt r))

/-- Top-level Stage 1 function checker enforcing `bodyTy <: fn.retTy` (`E_UNHANDLED_FAILURE`). -/
def checkFnDecl (fn : FnDecl) : Except CheckErr Ty := do
  let bodyTy ← typecheck fn.initEnv fn.body
  let _ ← requireSubtype bodyTy fn.retTy .fnReturn
  .ok fn.retTy

/-! ============================================================================
    PART 5: OPERATIONAL SEMANTICS & STATIC-DYNAMIC TYPE SOUNDNESS
    ============================================================================ -/

/-- Explicit runtime fault categories that a well-typed S54 program must NEVER reach. -/
inductive RuntimeFault where
  | divByZeroCrash
  | modNonPosCrash
  | typeCrash
  | unboundVarCrash
  deriving DecidableEq, Repr

mutual
  /-- Runtime values in the Stage 1 S54 semantics (failures are explicit first-class data). -/
  inductive Val where
    | vInt (n : Int)
    | vBool (b : Bool)
    | vRec (v0 v1 : Val)
    | vClos (x : Nat) (paramR : IntRange) (retTy : Ty) (body : Expr) (env : ValEnv)
    | vFail (a : FailAtom)

  /-- Runtime value environment. -/
  inductive ValEnv where
    | nil
    | cons (x : Nat) (v : Val) (rest : ValEnv)
end

def ValEnv.lookup : ValEnv → Nat → Option Val
  | .nil, _ => none
  | .cons y v rest, x => if y = x then some v else ValEnv.lookup rest x

/-- Result of fuel-bounded evaluation. -/
inductive EvalRes where
  | ok (v : Val)
  | fault (f : RuntimeFault)
  | outOfFuel

/-- Pure integer binary operation semantics. -/
def evalPureBinOp : PureBinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Helper to evaluate `whileLoop` iterations with explicit fuel. -/
def evalLoop (evalFn : ValEnv → Expr → EvalRes)
    (env : ValEnv) (x : Nat) (condExpr bodyExpr : Expr) : Nat → Int → EvalRes
  | 0, acc => .ok (.vInt acc)
  | iter + 1, acc =>
    let lenv := ValEnv.cons x (.vInt acc) env
    match evalFn lenv condExpr with
    | .ok (.vBool false) => .ok (.vInt acc)
    | .ok (.vBool true) =>
      match evalFn lenv bodyExpr with
      | .ok (.vInt nextAcc) => evalLoop evalFn env x condExpr bodyExpr iter nextAcc
      | .ok _ => .fault .typeCrash
      | .fault f => .fault f
      | .outOfFuel => .outOfFuel
    | .ok _ => .fault .typeCrash
    | .fault f => .fault f
    | .outOfFuel => .outOfFuel

/-- Fuel-indexed big-step operational semantics for the Stage 1 S54 expression language.
    Any unhandled `vFail` arriving in a pure consumer triggers `.fault .typeCrash`,
    ensuring that our type soundness theorem proves NO unhandled failure can EVER
    reach a pure operation at runtime. -/
def eval : Nat → ValEnv → Expr → EvalRes
  | 0, _, _ => .outOfFuel
  | fuel + 1, env, e =>
    match e with
    | .intLit n => .ok (.vInt n)
    | .boolLit b => .ok (.vBool b)
    | .var x =>
      match env.lookup x with
      | some v => .ok v
      | none   => .fault .unboundVarCrash
    | .neg e1 =>
      match eval fuel env e1 with
      | .ok (.vInt n) => .ok (.vInt (-n))
      | .ok _ => .fault .typeCrash
      | r => r
    | .binArith op e1 e2 =>
      match eval fuel env e1 with
      | .ok (.vInt n1) =>
        match eval fuel env e2 with
        | .ok (.vInt n2) => .ok (.vInt (evalPureBinOp op n1 n2))
        | .ok _ => .fault .typeCrash
        | r => r
      | .ok _ => .fault .typeCrash
      | r => r
    | .divMod op e1 e2 =>
      match eval fuel env e1 with
      | .ok (.vInt n1) =>
        match eval fuel env e2 with
        | .ok (.vInt n2) =>
          match op with
          | .div =>
            match zedDiv n1 n2 with
            | some q => .ok (.vInt q)
            | none   => .ok (.vFail .divByZero)
          | .mod =>
            match zedMod n1 n2 with
            | some rem => .ok (.vInt rem)
            | none     => .ok (.vFail .divByZero)
        | .ok _ => .fault .typeCrash
        | r => r
      | .ok _ => .fault .typeCrash
      | r => r
    | .cmpGtZero e1 =>
      match eval fuel env e1 with
      | .ok (.vInt n) => .ok (.vBool (decide (0 < n)))
      | .ok _ => .fault .typeCrash
      | r => r
    | .cmpNeZero e1 =>
      match eval fuel env e1 with
      | .ok (.vInt n) => .ok (.vBool (decide (n ≠ 0)))
      | .ok _ => .fault .typeCrash
      | r => r
    | .letBind x e1 e2 =>
      match eval fuel env e1 with
      | .ok v1 => eval fuel (ValEnv.cons x v1 env) e2
      | r => r
    | .mkRec e0 e1 =>
      match eval fuel env e0 with
      | .ok v0 =>
        match v0 with
        | .vFail _ => .fault .typeCrash
        | _ =>
          match eval fuel env e1 with
          | .ok v1 =>
            match v1 with
            | .vFail _ => .fault .typeCrash
            | _ => .ok (.vRec v0 v1)
          | r => r
      | r => r
    | .getField e1 f =>
      match eval fuel env e1 with
      | .ok (.vRec v0 v1) =>
        match f with
        | .f0 => .ok v0
        | .f1 => .ok v1
      | .ok _ => .fault .typeCrash
      | r => r
    | .lam x paramR retTy body =>
      .ok (.vClos x paramR retTy body env)
    | .app fnExpr argExpr =>
      match eval fuel env fnExpr with
      | .ok (.vClos x _ _ body cenv) =>
        match eval fuel env argExpr with
        | .ok (.vInt argVal) => eval fuel (ValEnv.cons x (.vInt argVal) cenv) body
        | .ok _ => .fault .typeCrash
        | r => r
      | .ok _ => .fault .typeCrash
      | r => r
    | .ifThenElse cond eThen eElse =>
      match eval fuel env cond with
      | .ok (.vBool true)  => eval fuel env eThen
      | .ok (.vBool false) => eval fuel env eElse
      | .ok _ => .fault .typeCrash
      | r => r
    | .whileLoop x initExpr loopFuel condExpr bodyExpr =>
      match eval fuel env initExpr with
      | .ok (.vInt initVal) =>
        evalLoop (eval fuel) env x condExpr bodyExpr loopFuel initVal
      | .ok _ => .fault .typeCrash
      | r => r
    | .matchInt scrut zeroArm posVar posArm negVar negArm =>
      match eval fuel env scrut with
      | .ok (.vInt n) =>
        if n = 0 then eval fuel env zeroArm
        else if 0 < n then eval fuel (ValEnv.cons posVar (.vInt n) env) posArm
        else eval fuel (ValEnv.cons negVar (.vInt n) env) negArm
      | .ok _ => .fault .typeCrash
      | r => r
    | .handleElse e1 handled fallback =>
      match eval fuel env e1 with
      | .ok (.vFail a) =>
        if a = handled then eval fuel env fallback
        else .ok (.vFail a)
      | .ok v => .ok v
      | r => r

/- Semantic value-typing relation (`ValHasBase`, `ValHasTy`, `EnvHasTy`), mutually inductive
   so closures carry well-typed captured environments without positivity issues. -/
mutual
  inductive ValHasBase : Val → BaseTy → Prop where
    | vInt {n : Int} {r : IntRange} (hr : r.contains n) :
        ValHasBase (.vInt n) (.tInt r)
    | vBool (b : Bool) :
        ValHasBase (.vBool b) .tBool
    | vRec {v0 v1 : Val} {b0 b1 : BaseTy}
        (h0 : ValHasBase v0 b0) (h1 : ValHasBase v1 b1) :
        ValHasBase (.vRec v0 v1) (.tRec b0 b1)
    | vClos {x : Nat} {paramR argR : IntRange} {retTy : Ty} {retBase : BaseTy}
        {retFails : FailSet} {body : Expr} {cenv : ValEnv} {ctenv : TyEnv} {bodyTy : Ty}
        (henv : EnvHasTy cenv ctenv)
        (hbody : typecheck (TyEnv.extend ctenv x (Ty.pureInt paramR)) body = .ok bodyTy)
        (hsubBody : requireSubtype bodyTy retTy .lambdaBody = .ok ())
        (harg : ∀ z, argR.contains z → paramR.contains z)
        (hretBase : retTy.base.semSub retBase)
        (hretFails : ∀ a, a ∈ retTy.fails → a ∈ retFails) :
        ValHasBase (.vClos x paramR retTy body cenv) (.tFun argR retBase retFails)

  inductive ValHasTy : Val → Ty → Prop where
    | okVal {v : Val} {ty : Ty} (hb : ValHasBase v ty.base) :
        ValHasTy v ty
    | failVal {a : FailAtom} {ty : Ty} (ha : a ∈ ty.fails) :
        ValHasTy (.vFail a) ty

  inductive EnvHasTy : ValEnv → TyEnv → Prop where
    | nil : EnvHasTy .nil []
    | cons {x : Nat} {v : Val} {ty : Ty} {env : ValEnv} {tenv : TyEnv}
        (hv : ValHasTy v ty) (hrest : EnvHasTy env tenv) :
        EnvHasTy (.cons x v env) ((x, ty) :: tenv)
    | refine {x : Nat} {v : Val} {ty : Ty} {env : ValEnv} {tenv : TyEnv}
        (hlook : env.lookup x = some v) (hv : ValHasTy v ty) (hrest : EnvHasTy env tenv) :
        EnvHasTy env ((x, ty) :: tenv)
end

theorem ValHasBase.not_vFail {a : FailAtom} {b : BaseTy} (h : ValHasBase (.vFail a) b) :
    False := by
  cases h

theorem ValHasBase.semSub_sound : ∀ {v : Val} {b1 b2 : BaseTy},
    ValHasBase v b1 → b1.semSub b2 → ValHasBase v b2
  | _, _, .tInt _, .vInt hr, hsub => .vInt (hsub _ hr)
  | _, _, .tBool, .vBool b, _ => .vBool b
  | _, _, .tRec _ _, .vRec h0 h1, hsub =>
    .vRec (ValHasBase.semSub_sound h0 hsub.1) (ValHasBase.semSub_sound h1 hsub.2)
  | _, _, .tFun _ _ _, .vClos henv hbody hsubBody harg hretBase hretFails, hsub =>
    .vClos henv hbody hsubBody
      (fun z hz => harg z (hsub.1 z hz))
      (BaseTy.semSub_trans hretBase hsub.2.1)
      (fun a ha => hsub.2.2 a (hretFails a ha))
  | _, _, .tBool, .vInt _, hsub => False.elim hsub
  | _, _, .tRec _ _, .vInt _, hsub => False.elim hsub
  | _, _, .tFun _ _ _, .vInt _, hsub => False.elim hsub
  | _, _, .tInt _, .vBool _, hsub => False.elim hsub
  | _, _, .tRec _ _, .vBool _, hsub => False.elim hsub
  | _, _, .tFun _ _ _, .vBool _, hsub => False.elim hsub
  | _, _, .tInt _, .vRec _ _, hsub => False.elim hsub
  | _, _, .tBool, .vRec _ _, hsub => False.elim hsub
  | _, _, .tFun _ _ _, .vRec _ _, hsub => False.elim hsub
  | _, _, .tInt _, .vClos _ _ _ _ _ _, hsub => False.elim hsub
  | _, _, .tBool, .vClos _ _ _ _ _ _, hsub => False.elim hsub
  | _, _, .tRec _ _, .vClos _ _ _ _ _ _, hsub => False.elim hsub

theorem ValHasTy.weaken {v : Val} {ty1 ty2 : Ty}
    (hv : ValHasTy v ty1)
    (hbase : ty1.base.semSub ty2.base)
    (hfails : ∀ a, a ∈ ty1.fails → a ∈ ty2.fails) :
    ValHasTy v ty2 := by
  cases hv with
  | okVal hb => exact .okVal (hb.semSub_sound hbase)
  | failVal ha => exact .failVal (hfails _ ha)

theorem ValHasTy.pure_base {v : Val} {ty : Ty}
    (hv : ValHasTy v ty) (hpure : ty.fails = []) : ValHasBase v ty.base := by
  cases hv with
  | okVal hb => exact hb
  | failVal ha => rw [hpure] at ha; cases ha

theorem ValHasTy.pure_int {v : Val} {ty : Ty} {r : IntRange}
    (hv : ValHasTy v ty) (hpure : ty.fails = []) (hbase : ty.base = .tInt r) :
    ∃ n, v = .vInt n ∧ r.contains n := by
  have hb := hv.pure_base hpure
  rw [hbase] at hb
  cases hb with
  | vInt hr => exact ⟨_, rfl, hr⟩

theorem ValHasTy.pure_bool {v : Val} {ty : Ty}
    (hv : ValHasTy v ty) (hpure : ty.fails = []) (hbase : ty.base = .tBool) :
    ∃ b, v = .vBool b := by
  have hb := hv.pure_base hpure
  rw [hbase] at hb
  cases hb with
  | vBool b => exact ⟨b, rfl⟩

theorem EnvHasTy.lookup_sound : ∀ {env : ValEnv} {tenv : TyEnv} {x : Nat} {ty : Ty},
    EnvHasTy env tenv → TyEnv.lookup tenv x = some ty →
    ∃ v, env.lookup x = some v ∧ ValHasTy v ty
  | _, _, _, _, .nil, hlook => by simp [TyEnv.lookup] at hlook
  | _, _, _, _, .cons hv hrest, hlook => by
    simp [TyEnv.lookup] at hlook
    split at hlook
    · rename_i heq
      cases hlook
      exact ⟨_, by simp [ValEnv.lookup, heq], hv⟩
    · rename_i hne
      have ⟨v, hlv, hvt⟩ := EnvHasTy.lookup_sound hrest hlook
      exact ⟨v, by simp [ValEnv.lookup, hne, hlv], hvt⟩
  | _, _, _, _, .refine hlv hv hrest, hlook => by
    simp [TyEnv.lookup] at hlook
    split at hlook
    · rename_i heq
      subst heq
      cases hlook
      exact ⟨_, hlv, hv⟩
    · exact EnvHasTy.lookup_sound hrest hlook

/-- Semantic soundness predicate for `EvalRes`: never faults, and any `ok v` inhabits `ty`. -/
def EvalRes.SafeFor (res : EvalRes) (ty : Ty) : Prop :=
  match res with
  | .ok v      => ValHasTy v ty
  | .fault _   => False
  | .outOfFuel => True

/-- Helper: `evalLoop` preserves type safety when `condExpr` is pure `bool` and `bodyExpr` is pure `int`. -/
theorem evalLoop_sound {evalFn : ValEnv → Expr → EvalRes}
    {env : ValEnv} {x : Nat} {condExpr bodyExpr : Expr}
    (hcond : ∀ acc, (evalFn (.cons x (.vInt acc) env) condExpr).SafeFor Ty.pureBool)
    (hbody : ∀ acc, (evalFn (.cons x (.vInt acc) env) bodyExpr).SafeFor (Ty.pureInt .unbounded)) :
    ∀ (iters : Nat) (acc : Int),
      (evalLoop evalFn env x condExpr bodyExpr iters acc).SafeFor (Ty.pureInt .unbounded) := by
  intro iters
  induction iters with
  | zero =>
    intro acc
    exact .okVal (.vInt trivial)
  | succ it ih =>
    intro acc
    unfold evalLoop
    dsimp only
    have hc := hcond acc
    cases hce : evalFn (.cons x (.vInt acc) env) condExpr with
    | outOfFuel => simp [EvalRes.SafeFor]
    | fault f => rw [hce] at hc; exact False.elim hc
    | ok vc =>
      rw [hce] at hc
      have ⟨b, hvb⟩ := hc.pure_bool rfl rfl
      subst hvb
      cases b with
      | false =>
        simp [EvalRes.SafeFor]
        exact .okVal (.vInt trivial)
      | true =>
        have hb := hbody acc
        cases hbe : evalFn (.cons x (.vInt acc) env) bodyExpr with
        | outOfFuel => simp [EvalRes.SafeFor]
        | fault f => rw [hbe] at hb; exact False.elim hb
        | ok vb =>
          rw [hbe] at hb
          have ⟨n, hvn, _⟩ := hb.pure_int rfl rfl
          subst hvn
          exact ih n

/-- Helper: `EnvHasTy` for an extended environment when `x` is already bound in `env` with value `v`. -/
theorem eval_narrow_lookup {env : ValEnv} {tenv : TyEnv} {x : Nat} {r : IntRange}
    (henv : EnvHasTy env tenv)
    (hlook : TyEnv.lookup tenv x = some { base := .tInt r, fails := [] }) :
    ∃ n, env.lookup x = some (.vInt n) ∧ r.contains n := by
  have ⟨v, hlv, hvt⟩ := henv.lookup_sound hlook
  have ⟨n, hvn, hr⟩ := hvt.pure_int rfl rfl
  subst hvn
  exact ⟨n, hlv, hr⟩

/-- Main Static-Dynamic Type Soundness Theorem (Progress + Preservation) for Stage 1 S54:
    Every expression accepted by `typecheck tenv e = .ok ty` NEVER faults at runtime
    (no `divByZeroCrash`, `modNonPosCrash`, `typeCrash`, or `unboundVarCrash`), and
    every value it produces satisfies `ValHasTy v ty` (exact range + failure-atom bound). -/
theorem eval_type_sound (fuel : Nat) :
    ∀ {env : ValEnv} {tenv : TyEnv} {e : Expr} {ty : Ty},
      EnvHasTy env tenv →
      typecheck tenv e = .ok ty →
      (eval fuel env e).SafeFor ty := by
  induction fuel with
  | zero =>
    intro env tenv e ty _ _
    trivial
  | succ fuel ih =>
    intro env tenv e ty henv htc
    cases e with
    | intLit n =>
      simp [typecheck] at htc
      subst htc
      exact .okVal (.vInt (IntRange.singleton_contains_self n))
    | boolLit b =>
      simp [typecheck] at htc
      subst htc
      exact .okVal (.vBool b)
    | var x =>
      simp [typecheck] at htc
      cases hl : TyEnv.lookup tenv x with
      | none => simp [hl] at htc
      | some ty' =>
        simp [hl] at htc
        subst htc
        have ⟨v, hlv, hvt⟩ := henv.lookup_sound hl
        simp [eval, hlv, EvalRes.SafeFor]
        exact hvt
    | neg e1 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hr1 : requirePureInt ty1 .nestedArith with
        | error err => simp [hr1] at htc
        | ok r1 =>
          simp [hr1] at htc
          subst htc
          have ⟨hp1, hb1⟩ := (requirePureInt_ok_iff ty1 .nestedArith r1).mp hr1
          have hs1 := ih henv h1
          simp [eval]
          cases he1 : eval fuel env e1 with
          | outOfFuel => trivial
          | fault f => rw [he1] at hs1; exact False.elim hs1
          | ok v1 =>
            rw [he1] at hs1
            have ⟨n1, hv1, hrn1⟩ := hs1.pure_int hp1 hb1
            subst hv1
            exact .okVal (.vInt (IntRange.neg_sound hrn1))
    | binArith op e1 e2 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hr1 : requirePureInt ty1 .nestedArith with
        | error err => simp [hr1] at htc
        | ok r1 =>
          simp [hr1] at htc
          cases h2 : typecheck tenv e2 with
          | error err => simp [h2] at htc
          | ok ty2 =>
            simp [h2] at htc
            cases hr2 : requirePureInt ty2 .nestedArith with
            | error err => simp [hr2] at htc
            | ok r2 =>
              simp [hr2] at htc
              subst htc
              have ⟨hp1, hb1⟩ := (requirePureInt_ok_iff ty1 .nestedArith r1).mp hr1
              have ⟨hp2, hb2⟩ := (requirePureInt_ok_iff ty2 .nestedArith r2).mp hr2
              have hs1 := ih henv h1
              have hs2 := ih henv h2
              simp [eval]
              cases he1 : eval fuel env e1 with
              | outOfFuel => trivial
              | fault f => rw [he1] at hs1; exact False.elim hs1
              | ok v1 =>
                rw [he1] at hs1
                have ⟨n1, hv1, hrn1⟩ := hs1.pure_int hp1 hb1
                subst hv1
                cases he2 : eval fuel env e2 with
                | outOfFuel => trivial
                | fault f => rw [he2] at hs2; exact False.elim hs2
                | ok v2 =>
                  rw [he2] at hs2
                  have ⟨n2, hv2, hrn2⟩ := hs2.pure_int hp2 hb2
                  subst hv2
                  cases op with
                  | add =>
                    exact .okVal (.vInt (IntRange.add_sound hrn1 hrn2))
                  | sub =>
                    have hsub : n1 - n2 = n1 + (-n2) := by omega
                    simp [evalPureBinOp, hsub]
                    exact .okVal (.vInt (IntRange.add_sound hrn1 (IntRange.neg_sound hrn2)))
                  | mul =>
                    exact .okVal (.vInt trivial)
    | divMod op e1 e2 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hr1 : requirePureInt ty1 .nestedArith with
        | error err => simp [hr1] at htc
        | ok r1 =>
          simp [hr1] at htc
          cases h2 : typecheck tenv e2 with
          | error err => simp [h2] at htc
          | ok ty2 =>
            simp [h2] at htc
            cases hr2 : requirePureInt ty2 .nestedArith with
            | error err => simp [hr2] at htc
            | ok r2 =>
              simp [hr2] at htc
              have ⟨hp1, hb1⟩ := (requirePureInt_ok_iff ty1 .nestedArith r1).mp hr1
              have ⟨hp2, hb2⟩ := (requirePureInt_ok_iff ty2 .nestedArith r2).mp hr2
              have hs1 := ih henv h1
              have hs2 := ih henv h2
              simp [eval]
              cases he1 : eval fuel env e1 with
              | outOfFuel => trivial
              | fault f => rw [he1] at hs1; exact False.elim hs1
              | ok v1 =>
                rw [he1] at hs1
                have ⟨n1, hv1, _⟩ := hs1.pure_int hp1 hb1
                subst hv1
                cases he2 : eval fuel env e2 with
                | outOfFuel => trivial
                | fault f => rw [he2] at hs2; exact False.elim hs2
                | ok v2 =>
                  rw [he2] at hs2
                  have ⟨n2, hv2, hrn2⟩ := hs2.pure_int hp2 hb2
                  subst hv2
                  cases hsafe : op.divisorSafe r2 with
                  | true =>
                    simp [hsafe] at htc
                    subst htc
                    cases op with
                    | div =>
                      have ⟨q, hq⟩ := zedDiv_total_of_excludesZero (a := n1) hsafe hrn2
                      simp [hq, EvalRes.SafeFor]
                      exact .okVal (.vInt trivial)
                    | mod =>
                      have ⟨rem, hrem, _, _⟩ := zedMod_total_of_strictlyPositive (a := n1) hsafe hrn2
                      simp [hrem, EvalRes.SafeFor]
                      exact .okVal (.vInt trivial)
                  | false =>
                    simp [hsafe] at htc
                    subst htc
                    cases op with
                    | div =>
                      cases hzd : zedDiv n1 n2 with
                      | some q =>
                        simp [hzd, EvalRes.SafeFor]
                        exact .okVal (.vInt trivial)
                      | none =>
                        simp [hzd, EvalRes.SafeFor]
                        exact .failVal (by simp [Ty.intOrDivByZero])
                    | mod =>
                      cases hzm : zedMod n1 n2 with
                      | some rem =>
                        simp [hzm, EvalRes.SafeFor]
                        exact .okVal (.vInt trivial)
                      | none =>
                        simp [hzm, EvalRes.SafeFor]
                        exact .failVal (by simp [Ty.intOrDivByZero])
    | cmpGtZero e1 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hr1 : requirePureInt ty1 .nestedArith with
        | error err => simp [hr1] at htc
        | ok r1 =>
          simp [hr1] at htc
          subst htc
          have ⟨hp1, hb1⟩ := (requirePureInt_ok_iff ty1 .nestedArith r1).mp hr1
          have hs1 := ih henv h1
          simp [eval]
          cases he1 : eval fuel env e1 with
          | outOfFuel => trivial
          | fault f => rw [he1] at hs1; exact False.elim hs1
          | ok v1 =>
            rw [he1] at hs1
            have ⟨n1, hv1, _⟩ := hs1.pure_int hp1 hb1
            subst hv1
            exact .okVal (.vBool _)
    | cmpNeZero e1 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hr1 : requirePureInt ty1 .nestedArith with
        | error err => simp [hr1] at htc
        | ok r1 =>
          simp [hr1] at htc
          subst htc
          have ⟨hp1, hb1⟩ := (requirePureInt_ok_iff ty1 .nestedArith r1).mp hr1
          have hs1 := ih henv h1
          simp [eval]
          cases he1 : eval fuel env e1 with
          | outOfFuel => trivial
          | fault f => rw [he1] at hs1; exact False.elim hs1
          | ok v1 =>
            rw [he1] at hs1
            have ⟨n1, hv1, _⟩ := hs1.pure_int hp1 hb1
            subst hv1
            exact .okVal (.vBool _)
    | letBind x e1 e2 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        have hs1 := ih henv h1
        have h2 : typecheck (TyEnv.extend tenv x ty1) e2 = .ok ty := by
          split at htc
          · cases hrp : requirePure ty1 .binding with
            | error err => simp [hrp] at htc
            | ok _ => simp [hrp] at htc; exact htc
          · exact htc
        simp [eval]
        cases he1 : eval fuel env e1 with
        | outOfFuel => trivial
        | fault f => rw [he1] at hs1; exact False.elim hs1
        | ok v1 =>
          rw [he1] at hs1
          exact ih (.cons hs1 henv) h2
    | mkRec e0 e1 =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h0 : typecheck tenv e0 with
      | error err => simp [h0] at htc
      | ok ty0 =>
        simp [h0] at htc
        cases hp0 : requirePure ty0 .recordField with
        | error err => simp [hp0] at htc
        | ok b0 =>
          simp [hp0] at htc
          cases h1 : typecheck tenv e1 with
          | error err => simp [h1] at htc
          | ok ty1 =>
            simp [h1] at htc
            cases hp1 : requirePure ty1 .recordField with
            | error err => simp [hp1] at htc
            | ok b1 =>
              simp [hp1] at htc
              subst htc
              have ⟨hf0, hbt0⟩ := (requirePure_ok_iff ty0 .recordField b0).mp hp0
              have ⟨hf1, hbt1⟩ := (requirePure_ok_iff ty1 .recordField b1).mp hp1
              have hs0 := ih henv h0
              have hs1 := ih henv h1
              simp [eval]
              cases he0 : eval fuel env e0 with
              | outOfFuel => trivial
              | fault f => rw [he0] at hs0; exact False.elim hs0
              | ok v0 =>
                rw [he0] at hs0
                have hvb0 := hs0.pure_base hf0
                rw [hbt0] at hvb0
                cases v0 with
                | vFail a => exact False.elim (hvb0.not_vFail)
                | _ =>
                  cases he1 : eval fuel env e1 with
                  | outOfFuel => trivial
                  | fault f => rw [he1] at hs1; exact False.elim hs1
                  | ok v1 =>
                    rw [he1] at hs1
                    have hvb1 := hs1.pure_base hf1
                    rw [hbt1] at hvb1
                    cases v1 with
                    | vFail a => exact False.elim (hvb1.not_vFail)
                    | _ => exact .okVal (.vRec hvb0 hvb1)
    | getField e1 f =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok ty1 =>
        simp [h1] at htc
        cases hp1 : requirePure ty1 .fieldAccess with
        | error err => simp [hp1] at htc
        | ok b1 =>
          simp [hp1] at htc
          cases b1 with
          | tRec b0 b2 =>
            have ⟨hf1, hbt1⟩ := (requirePure_ok_iff ty1 .fieldAccess (.tRec b0 b2)).mp hp1
            have hs1 := ih henv h1
            simp [eval]
            cases he1 : eval fuel env e1 with
            | outOfFuel => trivial
            | fault flt => rw [he1] at hs1; exact False.elim hs1
            | ok v1 =>
              rw [he1] at hs1
              have hvb1 := hs1.pure_base hf1
              rw [hbt1] at hvb1
              cases hvb1 with
              | vRec hv0 hv2 =>
                cases f with
                | f0 => simp at htc; subst htc; exact .okVal hv0
                | f1 => simp at htc; subst htc; exact .okVal hv2
          | _ => simp at htc
    | lam x paramR retTy body =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases hb : typecheck (TyEnv.extend tenv x (Ty.pureInt paramR)) body with
      | error err => simp [hb] at htc
      | ok bodyTy =>
        simp [hb] at htc
        cases hsub : requireSubtype bodyTy retTy .lambdaBody with
        | error err => simp [hsub] at htc
        | ok u =>
          simp [hsub] at htc
          subst htc
          exact .okVal (.vClos henv hb hsub (fun _ hz => hz) (BaseTy.semSub_refl _) (fun _ ha => ha))
    | app fnExpr argExpr =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases hf : typecheck tenv fnExpr with
      | error err => simp [hf] at htc
      | ok fnTy =>
        simp [hf] at htc
        cases hpf : requirePure fnTy .callCallee with
        | error err => simp [hpf] at htc
        | ok fnBase =>
          simp [hpf] at htc
          cases fnBase with
          | tFun paramR retBase retFails =>
            simp at htc
            cases ha : typecheck tenv argExpr with
            | error err => simp [ha] at htc
            | ok argTy =>
              simp [ha] at htc
              cases hpa : requirePureInt argTy .callArg with
              | error err => simp [hpa] at htc
              | ok argR =>
                simp [hpa] at htc
                split at htc
                · rename_i hsubArg
                  simp at htc
                  subst htc
                  have ⟨hff, hfb⟩ := (requirePure_ok_iff fnTy .callCallee _).mp hpf
                  have ⟨haf, hab⟩ := (requirePureInt_ok_iff argTy .callArg argR).mp hpa
                  have hsf := ih henv hf
                  have hsa := ih henv ha
                  simp [eval]
                  cases hef : eval fuel env fnExpr with
                  | outOfFuel => trivial
                  | fault flt => rw [hef] at hsf; exact False.elim hsf
                  | ok vf =>
                    rw [hef] at hsf
                    have hvbf := hsf.pure_base hff
                    rw [hfb] at hvbf
                    cases hvbf with
                    | @vClos xc _ _ _ _ _ bodyc cenvc _ _ hcenv hbody hsubBody harg hretBase hretFails =>
                      cases hea : eval fuel env argExpr with
                      | outOfFuel => simp [EvalRes.SafeFor]
                      | fault flt => rw [hea] at hsa; exact False.elim hsa
                      | ok va =>
                        rw [hea] at hsa
                        have ⟨n, hvn, hrn⟩ := hsa.pure_int haf hab
                        subst hvn
                        have hparam := harg n (IntRange.sub_sound hsubArg hrn)
                        have hsBody := ih (.cons (.okVal (.vInt hparam)) hcenv) hbody
                        have ⟨hsubB, hsubF⟩ := requireSubtype_ok_spec hsubBody
                        cases heb : eval fuel (.cons xc (.vInt n) cenvc) bodyc with
                        | outOfFuel => simp [heb, EvalRes.SafeFor]
                        | fault flt => rw [heb] at hsBody; exact False.elim hsBody
                        | ok vres =>
                          rw [heb] at hsBody
                          simp [heb, EvalRes.SafeFor]
                          exact hsBody.weaken (ty2 := { base := retBase, fails := retFails })
                            (BaseTy.semSub_trans hsubB hretBase)
                            (fun a ha' => hretFails a (hsubF a ha'))
                · simp at htc
          | _ => simp at htc
    | ifThenElse cond eThen eElse =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases hc : typecheck tenv cond with
      | error err => simp [hc] at htc
      | ok cTy =>
        simp [hc] at htc
        cases hpc : requirePureBool cTy .branchCond with
        | error err => simp [hpc] at htc
        | ok u =>
          simp [hpc] at htc
          have ⟨hcf, hcb⟩ := (requirePureBool_ok_iff cTy .branchCond).mp hpc
          have hsc := ih henv hc
          cases ht : typecheck (narrowThenEnv tenv cond) eThen with
          | error err => simp [ht] at htc
          | ok tyThen =>
            simp [ht] at htc
            cases he : typecheck tenv eElse with
            | error err => simp [he] at htc
            | ok tyElse =>
              simp [he] at htc
              cases hj : tyThen.base.join? tyElse.base with
              | none => simp [hj] at htc
              | some bJoin =>
                simp [hj] at htc
                subst htc
                have ⟨hsubT, hsubE⟩ := BaseTy.join?_semSub hj
                simp [eval]
                cases hec : eval fuel env cond with
                | outOfFuel => trivial
                | fault flt => rw [hec] at hsc; exact False.elim hsc
                | ok vc =>
                  rw [hec] at hsc
                  have ⟨b, hvb⟩ := hsc.pure_bool hcf hcb
                  subst hvb
                  cases b with
                  | false =>
                    have hsE := ih henv he
                    cases hee : eval fuel env eElse with
                    | outOfFuel => trivial
                    | fault flt => rw [hee] at hsE; exact False.elim hsE
                    | ok ve =>
                      rw [hee] at hsE
                      exact hsE.weaken hsubE (fun a ha => (mem_fsUnion_iff a _ _).mpr (Or.inr ha))
                  | true =>
                    have henvThen : EnvHasTy env (narrowThenEnv tenv cond) := by
                      cases cond with
                      | cmpNeZero inner =>
                        cases inner with
                        | var x =>
                          simp [narrowThenEnv, TyEnv.narrowIntVar]
                          cases hlk : TyEnv.lookup tenv x with
                          | none => exact henv
                          | some tyx =>
                            cases tyx with
                            | mk bx fx =>
                              cases bx with
                              | tInt rx =>
                                cases fx with
                                | nil =>
                                  have ⟨n, hlv, hrn⟩ := eval_narrow_lookup henv hlk
                                  cases fuel with
                                  | zero => simp [eval] at hec
                                  | succ fuel' =>
                                    cases fuel' with
                                    | zero =>
                                      simp [eval] at hec
                                    | succ fuel'' =>
                                      simp [eval, hlv] at hec
                                      have hnz : n ≠ 0 := hec
                                      exact .refine hlv (.okVal (ty := Ty.pureInt rx.narrowNeZero) (.vInt (IntRange.narrowNeZero_sound hrn hnz))) henv
                                | cons _ _ => exact henv
                              | _ => exact henv
                        | _ => exact henv
                      | cmpGtZero inner =>
                        cases inner with
                        | var x =>
                          simp [narrowThenEnv, TyEnv.narrowIntVar]
                          cases hlk : TyEnv.lookup tenv x with
                          | none => exact henv
                          | some tyx =>
                            cases tyx with
                            | mk bx fx =>
                              cases bx with
                              | tInt rx =>
                                cases fx with
                                | nil =>
                                  have ⟨n, hlv, hrn⟩ := eval_narrow_lookup henv hlk
                                  cases fuel with
                                  | zero => simp [eval] at hec
                                  | succ fuel' =>
                                    cases fuel' with
                                    | zero => simp [eval] at hec
                                    | succ fuel'' =>
                                      simp [eval, hlv] at hec
                                      have hgt : 0 < n := hec
                                      exact .refine hlv (.okVal (ty := Ty.pureInt rx.narrowGtZero) (.vInt (IntRange.narrowGtZero_sound hrn hgt))) henv
                                | cons _ _ => exact henv
                              | _ => exact henv
                        | _ => exact henv
                      | _ => exact henv
                    have hsT := ih henvThen ht
                    cases het : eval fuel env eThen with
                    | outOfFuel => trivial
                    | fault flt => rw [het] at hsT; exact False.elim hsT
                    | ok vt =>
                      rw [het] at hsT
                      exact hsT.weaken hsubT (fun a ha => (mem_fsUnion_iff a _ _).mpr (Or.inl ha))
    | whileLoop x initExpr loopFuel condExpr bodyExpr =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases hi : typecheck tenv initExpr with
      | error err => simp [hi] at htc
      | ok initTy =>
        simp [hi] at htc
        cases hpi : requirePureInt initTy .loopInit with
        | error err => simp [hpi] at htc
        | ok rInit =>
          simp [hpi] at htc
          cases hc : typecheck (TyEnv.extend tenv x (Ty.pureInt .unbounded)) condExpr with
          | error err => simp [hc] at htc
          | ok condTy =>
            simp [hc] at htc
            cases hpc : requirePureBool condTy .loopCond with
            | error err => simp [hpc] at htc
            | ok u =>
              simp [hpc] at htc
              cases hb : typecheck (TyEnv.extend tenv x (Ty.pureInt .unbounded)) bodyExpr with
              | error err => simp [hb] at htc
              | ok bodyTy =>
                simp [hb] at htc
                cases hpb : requirePureInt bodyTy .loopBody with
                | error err => simp [hpb] at htc
                | ok rBody =>
                  simp [hpb] at htc
                  subst htc
                  have ⟨hif, hib⟩ := (requirePureInt_ok_iff initTy .loopInit rInit).mp hpi
                  have ⟨hcf, hcb⟩ := (requirePureBool_ok_iff condTy .loopCond).mp hpc
                  have ⟨hbf, hbb⟩ := (requirePureInt_ok_iff bodyTy .loopBody rBody).mp hpb
                  have hsi := ih henv hi
                  simp [eval]
                  cases hei : eval fuel env initExpr with
                  | outOfFuel => trivial
                  | fault flt => rw [hei] at hsi; exact False.elim hsi
                  | ok vi =>
                    rw [hei] at hsi
                    have ⟨initVal, hvi, _⟩ := hsi.pure_int hif hib
                    subst hvi
                    apply evalLoop_sound
                    · intro acc
                      have hsc := ih (.cons (.okVal (.vInt (n := acc) (r := .unbounded) trivial)) henv) hc
                      cases hce : eval fuel (.cons x (.vInt acc) env) condExpr with
                      | outOfFuel => trivial
                      | fault flt => rw [hce] at hsc; exact False.elim hsc
                      | ok vc =>
                        rw [hce] at hsc
                        have ⟨b, hvb⟩ := hsc.pure_bool hcf hcb
                        subst hvb
                        exact .okVal (.vBool b)
                    · intro acc
                      have hsb := ih (.cons (.okVal (.vInt (n := acc) (r := .unbounded) trivial)) henv) hb
                      cases hbe : eval fuel (.cons x (.vInt acc) env) bodyExpr with
                      | outOfFuel => trivial
                      | fault flt => rw [hbe] at hsb; exact False.elim hsb
                      | ok vb =>
                        rw [hbe] at hsb
                        have ⟨n, hvn, _⟩ := hsb.pure_int hbf hbb
                        subst hvn
                        exact .okVal (.vInt trivial)
    | matchInt scrut zeroArm posVar posArm negVar negArm =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases hs : typecheck tenv scrut with
      | error err => simp [hs] at htc
      | ok sTy =>
        simp [hs] at htc
        cases hps : requirePureInt sTy .matchScrutinee with
        | error err => simp [hps] at htc
        | ok rS =>
          simp [hps] at htc
          cases hz : typecheck tenv zeroArm with
          | error err => simp [hz] at htc
          | ok tyZ =>
            simp [hz] at htc
            cases hp : typecheck (TyEnv.extend tenv posVar (Ty.pureInt (.atLeast 1))) posArm with
            | error err => simp [hp] at htc
            | ok tyP =>
              simp [hp] at htc
              cases hn : typecheck (TyEnv.extend tenv negVar (Ty.pureInt (.atMost (-1)))) negArm with
              | error err => simp [hn] at htc
              | ok tyN =>
                simp [hn] at htc
                cases hj1 : tyZ.base.join? tyP.base with
                | none => simp [hj1] at htc
                | some bZP =>
                  simp [hj1] at htc
                  cases hj2 : bZP.join? tyN.base with
                  | none => simp [hj2] at htc
                  | some bAll =>
                    simp [hj2] at htc
                    subst htc
                    have ⟨hsf, hsb⟩ := (requirePureInt_ok_iff sTy .matchScrutinee rS).mp hps
                    have ⟨hsubZ, hsubP⟩ := BaseTy.join?_semSub hj1
                    have ⟨hsubZP, hsubN⟩ := BaseTy.join?_semSub hj2
                    have hss := ih henv hs
                    simp [eval]
                    cases hes : eval fuel env scrut with
                    | outOfFuel => trivial
                    | fault flt => rw [hes] at hss; exact False.elim hss
                    | ok vs =>
                      rw [hes] at hss
                      have ⟨n, hvn, _⟩ := hss.pure_int hsf hsb
                      subst hvn
                      dsimp only
                      split
                      · have hsZ := ih henv hz
                        cases hez : eval fuel env zeroArm with
                        | outOfFuel => trivial
                        | fault flt => rw [hez] at hsZ; exact False.elim hsZ
                        | ok vz =>
                          rw [hez] at hsZ
                          exact hsZ.weaken (BaseTy.semSub_trans hsubZ hsubZP)
                            (fun a ha => (mem_fsUnion_iff a _ _).mpr (Or.inl ha))
                      · rename_i hnz
                        split
                        · rename_i hpos
                          have hge1 : (IntRange.atLeast 1).contains n := by
                            simp [IntRange.contains]; omega
                          have hsP := ih (.cons (.okVal (.vInt hge1)) henv) hp
                          cases hep : eval fuel (.cons posVar (.vInt n) env) posArm with
                          | outOfFuel => trivial
                          | fault flt => rw [hep] at hsP; exact False.elim hsP
                          | ok vp =>
                            rw [hep] at hsP
                            exact hsP.weaken (BaseTy.semSub_trans hsubP hsubZP)
                              (fun a ha => (mem_fsUnion_iff a _ _).mpr
                                (Or.inr ((mem_fsUnion_iff a _ _).mpr (Or.inl ha))))
                        · rename_i hnotpos
                          have hle1 : (IntRange.atMost (-1)).contains n := by
                            simp [IntRange.contains]; omega
                          have hsN := ih (.cons (.okVal (.vInt hle1)) henv) hn
                          cases hen : eval fuel (.cons negVar (.vInt n) env) negArm with
                          | outOfFuel => trivial
                          | fault flt => rw [hen] at hsN; exact False.elim hsN
                          | ok vn =>
                            rw [hen] at hsN
                            exact hsN.weaken hsubN
                              (fun a ha => (mem_fsUnion_iff a _ _).mpr
                                (Or.inr ((mem_fsUnion_iff a _ _).mpr (Or.inr ha))))
    | handleElse e1 handled fallback =>
      simp [typecheck, Bind.bind, Except.bind] at htc
      cases h1 : typecheck tenv e1 with
      | error err => simp [h1] at htc
      | ok tyE =>
        simp [h1] at htc
        cases h2 : typecheck tenv fallback with
        | error err => simp [h2] at htc
        | ok tyFb =>
          simp [h2] at htc
          cases hj : tyE.base.join? tyFb.base with
          | none => simp [hj] at htc
          | some bJoin =>
            simp [hj] at htc
            subst htc
            have ⟨hsubE, hsubFb⟩ := BaseTy.join?_semSub hj
            have hs1 := ih henv h1
            simp [eval]
            cases he1 : eval fuel env e1 with
            | outOfFuel => trivial
            | fault flt => rw [he1] at hs1; exact False.elim hs1
            | ok v1 =>
              rw [he1] at hs1
              cases v1 with
              | vFail a =>
                dsimp only
                split
                · rename_i haEq
                  have hs2 := ih henv h2
                  cases he2 : eval fuel env fallback with
                  | outOfFuel => trivial
                  | fault flt => rw [he2] at hs2; exact False.elim hs2
                  | ok v2 =>
                    rw [he2] at hs2
                    exact hs2.weaken hsubFb (fun b hb => (mem_fsUnion_iff b _ _).mpr (Or.inr hb))
                · rename_i haNe
                  cases hs1 with
                  | okVal hb => exact False.elim hb.not_vFail
                  | failVal hmem =>
                    exact .failVal ((mem_fsUnion_iff a _ _).mpr
                      (Or.inl (fsRemove_other_mem hmem haNe)))
              | _ =>
                cases hs1 with
                | okVal hb => exact .okVal (hb.semSub_sound hsubE)

/-- Corollary: Every expression typed with empty failure set (`ty.fails = []`) NEVER
    evaluates to `vFail a` and NEVER faults at runtime. -/
theorem pure_eval_never_fails {fuel : Nat} {env : ValEnv} {tenv : TyEnv} {e : Expr} {ty : Ty}
    (henv : EnvHasTy env tenv) (htc : typecheck tenv e = .ok ty) (hpure : ty.fails = []) :
    (∀ f, eval fuel env e ≠ .fault f) ∧ (∀ a, eval fuel env e ≠ .ok (.vFail a)) := by
  have hs := eval_type_sound fuel henv htc
  constructor
  · intro f heq
    rw [heq] at hs
    exact hs
  · intro a heq
    rw [heq] at hs
    have hb := hs.pure_base hpure
    exact hb.not_vFail

/-- Corollary (Zero-Crash `div` Elision Soundness): When `div` is typed without `#divByZero`,
    its divisor ALWAYS evaluates to a non-zero integer and `div` NEVER produces `#divByZero`. -/
theorem div_elision_sound {fuel : Nat} {env : ValEnv} {tenv : TyEnv} {e1 e2 : Expr} {ty : Ty}
    (henv : EnvHasTy env tenv)
    (htc : typecheck tenv (.divMod .div e1 e2) = .ok ty)
    (hno : .divByZero ∉ ty.fails) :
    ∀ a, eval fuel env (.divMod .div e1 e2) ≠ .ok (.vFail a) := by
  have hnil : ty.fails = [] := by
    simp [typecheck, Bind.bind, Except.bind] at htc
    cases h1 : typecheck tenv e1 with
    | error _ => simp [h1] at htc
    | ok ty1 =>
      simp [h1] at htc
      cases hr1 : requirePureInt ty1 .nestedArith with
      | error _ => simp [hr1] at htc
      | ok r1 =>
        simp [hr1] at htc
        cases h2 : typecheck tenv e2 with
        | error _ => simp [h2] at htc
        | ok ty2 =>
          simp [h2] at htc
          cases hr2 : requirePureInt ty2 .nestedArith with
          | error _ => simp [hr2] at htc
          | ok r2 =>
            simp [hr2] at htc
            split at htc
            · simp at htc; subst htc; rfl
            · simp at htc; subst htc; simp [Ty.intOrDivByZero] at hno
  exact (pure_eval_never_fails henv htc hnil).2

/-- Corollary (Zero-Crash `mod` Elision Soundness): When `mod` is typed without `#divByZero`,
    its divisor ALWAYS evaluates to a strictly positive integer and `mod` NEVER produces `#divByZero`. -/
theorem mod_elision_sound {fuel : Nat} {env : ValEnv} {tenv : TyEnv} {e1 e2 : Expr} {ty : Ty}
    (henv : EnvHasTy env tenv)
    (htc : typecheck tenv (.divMod .mod e1 e2) = .ok ty)
    (hno : .divByZero ∉ ty.fails) :
    ∀ a, eval fuel env (.divMod .mod e1 e2) ≠ .ok (.vFail a) := by
  have hnil : ty.fails = [] := by
    simp [typecheck, Bind.bind, Except.bind] at htc
    cases h1 : typecheck tenv e1 with
    | error _ => simp [h1] at htc
    | ok ty1 =>
      simp [h1] at htc
      cases hr1 : requirePureInt ty1 .nestedArith with
      | error _ => simp [hr1] at htc
      | ok r1 =>
        simp [hr1] at htc
        cases h2 : typecheck tenv e2 with
        | error _ => simp [h2] at htc
        | ok ty2 =>
          simp [h2] at htc
          cases hr2 : requirePureInt ty2 .nestedArith with
          | error _ => simp [hr2] at htc
          | ok r2 =>
            simp [hr2] at htc
            split at htc
            · simp at htc; subst htc; rfl
            · simp at htc; subst htc; simp [Ty.intOrDivByZero] at hno
  exact (pure_eval_never_fails henv htc hnil).2

/-! ============================================================================
    PART 6: UNIFORM `E_UNHANDLED_FAILURE` REJECTION ACROSS ALL S54 CONTEXTS
    ============================================================================ -/

/-- S54 Rule 1 (Unproved `div`): Every `div` whose divisor range does NOT exclude `0`
    is typed as `int | #divByZero`. -/
theorem div_unproved_typed_with_divByZero {tenv : TyEnv} {e1 e2 : Expr} {r1 r2 : IntRange}
    (h1 : typecheck tenv e1 = .ok (Ty.pureInt r1))
    (h2 : typecheck tenv e2 = .ok (Ty.pureInt r2))
    (hunsafe : r2.excludesZero = false) :
    typecheck tenv (.divMod .div e1 e2) = .ok (Ty.intOrDivByZero .unbounded) := by
  simp [typecheck, Bind.bind, Except.bind, h1, h2, requirePureInt, requirePure,
        Ty.pureInt, fsFirstDisallowed, DivModOp.divisorSafe, hunsafe]

/-- S54 Rule 2 (Unproved `mod`): Every `mod` whose divisor range does NOT satisfy `> 0`
    is typed as `int | #divByZero` (even if `excludesZero = true`!). -/
theorem mod_unproved_typed_with_divByZero {tenv : TyEnv} {e1 e2 : Expr} {r1 r2 : IntRange}
    (h1 : typecheck tenv e1 = .ok (Ty.pureInt r1))
    (h2 : typecheck tenv e2 = .ok (Ty.pureInt r2))
    (hunsafe : r2.strictlyPositive = false) :
    typecheck tenv (.divMod .mod e1 e2) = .ok (Ty.intOrDivByZero .unbounded) := by
  simp [typecheck, Bind.bind, Except.bind, h1, h2, requirePureInt, requirePure,
        Ty.pureInt, fsFirstDisallowed, DivModOp.divisorSafe, hunsafe]

/-- S54 Rule 3 (Proved `div`): When divisor range provably excludes `0`, `div` is pure `int`. -/
theorem div_proved_typed_pure {tenv : TyEnv} {e1 e2 : Expr} {r1 r2 : IntRange}
    (h1 : typecheck tenv e1 = .ok (Ty.pureInt r1))
    (h2 : typecheck tenv e2 = .ok (Ty.pureInt r2))
    (hsafe : r2.excludesZero = true) :
    typecheck tenv (.divMod .div e1 e2) = .ok (Ty.pureInt .unbounded) := by
  simp [typecheck, Bind.bind, Except.bind, h1, h2, requirePureInt, requirePure,
        Ty.pureInt, fsFirstDisallowed, DivModOp.divisorSafe, hsafe]

/-- S54 Rule 4 (Proved `mod`): When divisor range provably satisfies `> 0`, `mod` is pure `int`. -/
theorem mod_proved_typed_pure {tenv : TyEnv} {e1 e2 : Expr} {r1 r2 : IntRange}
    (h1 : typecheck tenv e1 = .ok (Ty.pureInt r1))
    (h2 : typecheck tenv e2 = .ok (Ty.pureInt r2))
    (hsafe : r2.strictlyPositive = true) :
    typecheck tenv (.divMod .mod e1 e2) = .ok (Ty.pureInt .unbounded) := by
  simp [typecheck, Bind.bind, Except.bind, h1, h2, requirePureInt, requirePure,
        Ty.pureInt, fsFirstDisallowed, DivModOp.divisorSafe, hsafe]

/-- S54 Context 1a (Nested unary expression): `-e` rejects unhandled `#divByZero`. -/
theorem reject_nested_neg_unhandled {tenv : TyEnv} {e : Expr} {ty : Ty}
    (he : typecheck tenv e = .ok ty) (hdbz : .divByZero ∈ ty.fails) :
    ∃ a, typecheck tenv (.neg e) = .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, he, ha]⟩

theorem requirePure_pure (b : BaseTy) (ctx : ContextKind) :
    requirePure { base := b, fails := [] } ctx = .ok b := rfl

theorem requirePureInt_pureInt (r : IntRange) (ctx : ContextKind) :
    requirePureInt (Ty.pureInt r) ctx = .ok r := rfl

theorem requirePureBool_pureBool (ctx : ContextKind) :
    requirePureBool Ty.pureBool ctx = .ok () := rfl

/-- S54 Context 1b (Nested binary arithmetic LHS): `e1 op e2` rejects unhandled `#divByZero` in `e1`. -/
theorem reject_nested_binArith_lhs_unhandled {tenv : TyEnv} {op : PureBinOp} {e1 e2 : Expr} {ty1 : Ty}
    (h1 : typecheck tenv e1 = .ok ty1) (hdbz : .divByZero ∈ ty1.fails) :
    ∃ a, typecheck tenv (.binArith op e1 e2) = .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h1, ha]⟩

/-- S54 Context 1c (Nested binary arithmetic RHS): `e1 op e2` rejects unhandled `#divByZero` in `e2`. -/
theorem reject_nested_binArith_rhs_unhandled {tenv : TyEnv} {op : PureBinOp} {e1 e2 : Expr}
    {r1 : IntRange} {ty2 : Ty}
    (h1 : typecheck tenv e1 = .ok (Ty.pureInt r1))
    (h2 : typecheck tenv e2 = .ok ty2) (hdbz : .divByZero ∈ ty2.fails) :
    ∃ a, typecheck tenv (.binArith op e1 e2) = .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h1, h2, requirePureInt_pureInt, ha]⟩

/-- S54 Context 1d (Nested `div`/`mod` operand): `(a div b) div c` rejects unhandled `#divByZero`. -/
theorem reject_nested_divMod_lhs_unhandled {tenv : TyEnv} {op : DivModOp} {e1 e2 : Expr} {ty1 : Ty}
    (h1 : typecheck tenv e1 = .ok ty1) (hdbz : .divByZero ∈ ty1.fails) :
    ∃ a, typecheck tenv (.divMod op e1 e2) = .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h1, ha]⟩

/-- S54 Context 1e (Nested comparison): `(a div b) > 0` rejects unhandled `#divByZero`. -/
theorem reject_nested_cmpGtZero_unhandled {tenv : TyEnv} {e : Expr} {ty : Ty}
    (he : typecheck tenv e = .ok ty) (hdbz : .divByZero ∈ ty.fails) :
    ∃ a, typecheck tenv (.cmpGtZero e) = .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, he, ha]⟩

/-- S54 Context 2a (Discarded binding): `_ = (a div b); e2` rejects with `E_UNHANDLED_FAILURE`. -/
theorem reject_discarded_binding_unhandled {tenv : TyEnv} {x : Nat} {e1 e2 : Expr} {ty1 : Ty}
    (h1 : typecheck tenv e1 = .ok ty1)
    (hunused : e2.hasFreeVar x = false)
    (hdbz : .divByZero ∈ ty1.fails) :
    ∃ a, typecheck tenv (.letBind x e1 e2) = .error (.unhandledFailure a .binding) := by
  have ⟨a, ha, _⟩ := requirePure_err_of_mem (ctx := .binding) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h1, hunused, ha]⟩

/-- S54 Context 2b (Used binding in pure consumer): `q = (a div b); q + 1` rejects with `E_UNHANDLED_FAILURE`. -/
theorem reject_used_binding_unhandled {tenv : TyEnv} {x : Nat} {e1 : Expr} {ty1 : Ty}
    (h1 : typecheck tenv e1 = .ok ty1)
    (hdbz : .divByZero ∈ ty1.fails) :
    ∃ a, typecheck tenv (.letBind x e1 (.binArith .add (.var x) (.intLit 1))) =
      .error (.unhandledFailure a .nestedArith) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .nestedArith) hdbz
  refine ⟨a, ?_⟩
  simp [typecheck, Bind.bind, Except.bind, Expr.hasFreeVar, TyEnv.extend, TyEnv.lookup, h1, ha]

/-- S54 Context 3a (Call callee): calling a failing expression rejects with `E_UNHANDLED_FAILURE`. -/
theorem reject_call_callee_unhandled {tenv : TyEnv} {fnExpr argExpr : Expr} {fnTy : Ty}
    (hf : typecheck tenv fnExpr = .ok fnTy) (hdbz : .divByZero ∈ fnTy.fails) :
    ∃ a, typecheck tenv (.app fnExpr argExpr) = .error (.unhandledFailure a .callCallee) := by
  have ⟨a, ha, _⟩ := requirePure_err_of_mem (ctx := .callCallee) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hf, ha]⟩

/-- S54 Context 3b (Call argument): `f(a div b)` rejects unhandled `#divByZero` at `.callArg`. -/
theorem reject_call_arg_unhandled {tenv : TyEnv} {fnExpr argExpr : Expr}
    {paramR : IntRange} {retBase : BaseTy} {retFails : FailSet} {argTy : Ty}
    (hf : typecheck tenv fnExpr = .ok { base := .tFun paramR retBase retFails, fails := [] })
    (ha : typecheck tenv argExpr = .ok argTy)
    (hdbz : .divByZero ∈ argTy.fails) :
    ∃ a, typecheck tenv (.app fnExpr argExpr) = .error (.unhandledFailure a .callArg) := by
  have ⟨a, herr, _⟩ := requirePureInt_err_of_mem (ctx := .callArg) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hf, ha, requirePure, fsFirstDisallowed, herr]⟩

/-- S54 Context 4a (Record field 0): `{ f0: a div b, f1: e1 }` rejects at `.recordField`. -/
theorem reject_record_field0_unhandled {tenv : TyEnv} {e0 e1 : Expr} {ty0 : Ty}
    (h0 : typecheck tenv e0 = .ok ty0) (hdbz : .divByZero ∈ ty0.fails) :
    ∃ a, typecheck tenv (.mkRec e0 e1) = .error (.unhandledFailure a .recordField) := by
  have ⟨a, ha, _⟩ := requirePure_err_of_mem (ctx := .recordField) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h0, ha]⟩

/-- S54 Context 4b (Record field 1): `{ f0: pure, f1: a div b }` rejects at `.recordField`. -/
theorem reject_record_field1_unhandled {tenv : TyEnv} {e0 e1 : Expr} {b0 : BaseTy} {ty1 : Ty}
    (h0 : typecheck tenv e0 = .ok { base := b0, fails := [] })
    (h1 : typecheck tenv e1 = .ok ty1) (hdbz : .divByZero ∈ ty1.fails) :
    ∃ a, typecheck tenv (.mkRec e0 e1) = .error (.unhandledFailure a .recordField) := by
  have ⟨a, ha, _⟩ := requirePure_err_of_mem (ctx := .recordField) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, h0, h1, requirePure_pure, ha]⟩

/-- S54 Context 4c (Field access): `e.f0` on a failing record expression rejects at `.fieldAccess`. -/
theorem reject_field_access_unhandled {tenv : TyEnv} {e : Expr} {f : FieldIdx} {ty : Ty}
    (he : typecheck tenv e = .ok ty) (hdbz : .divByZero ∈ ty.fails) :
    ∃ a, typecheck tenv (.getField e f) = .error (.unhandledFailure a .fieldAccess) := by
  have ⟨a, ha, _⟩ := requirePure_err_of_mem (ctx := .fieldAccess) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, he, ha]⟩

/-- S54 Context 5a (Loop init): failing loop initializer rejects at `.loopInit`. -/
theorem reject_loop_init_unhandled {tenv : TyEnv} {x loopFuel : Nat}
    {initExpr condExpr bodyExpr : Expr} {initTy : Ty}
    (hi : typecheck tenv initExpr = .ok initTy) (hdbz : .divByZero ∈ initTy.fails) :
    ∃ a, typecheck tenv (.whileLoop x initExpr loopFuel condExpr bodyExpr) =
      .error (.unhandledFailure a .loopInit) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .loopInit) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hi, ha]⟩

/-- S54 Context 5b (Loop condition): failing loop condition rejects at `.loopCond`. -/
theorem reject_loop_cond_unhandled {tenv : TyEnv} {x loopFuel : Nat}
    {initExpr condExpr bodyExpr : Expr} {rInit : IntRange} {condTy : Ty}
    (hi : typecheck tenv initExpr = .ok (Ty.pureInt rInit))
    (hc : typecheck (TyEnv.extend tenv x (Ty.pureInt .unbounded)) condExpr = .ok condTy)
    (hdbz : .divByZero ∈ condTy.fails) :
    ∃ a, typecheck tenv (.whileLoop x initExpr loopFuel condExpr bodyExpr) =
      .error (.unhandledFailure a .loopCond) := by
  have ⟨a, ha, _⟩ := requirePureBool_err_of_mem (ctx := .loopCond) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hi, hc, requirePureInt_pureInt, ha]⟩

/-- S54 Context 5c (Loop body): failing loop body rejects at `.loopBody`. -/
theorem reject_loop_body_unhandled {tenv : TyEnv} {x loopFuel : Nat}
    {initExpr condExpr bodyExpr : Expr} {rInit : IntRange} {bodyTy : Ty}
    (hi : typecheck tenv initExpr = .ok (Ty.pureInt rInit))
    (hc : typecheck (TyEnv.extend tenv x (Ty.pureInt .unbounded)) condExpr = .ok Ty.pureBool)
    (hb : typecheck (TyEnv.extend tenv x (Ty.pureInt .unbounded)) bodyExpr = .ok bodyTy)
    (hdbz : .divByZero ∈ bodyTy.fails) :
    ∃ a, typecheck tenv (.whileLoop x initExpr loopFuel condExpr bodyExpr) =
      .error (.unhandledFailure a .loopBody) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .loopBody) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hi, hc, hb, requirePureInt_pureInt,
                     requirePureBool_pureBool, ha]⟩

/-- S54 Context 6 (Lambda body): lambda returning `retTy` without `#divByZero` rejects at `.lambdaBody`. -/
theorem reject_lambda_body_unhandled {tenv : TyEnv} {x : Nat} {paramR : IntRange}
    {retTy bodyTy : Ty} {body : Expr}
    (hb : typecheck (TyEnv.extend tenv x (Ty.pureInt paramR)) body = .ok bodyTy)
    (hdbz : .divByZero ∈ bodyTy.fails)
    (hnot : .divByZero ∉ retTy.fails) :
    ∃ a, typecheck tenv (.lam x paramR retTy body) = .error (.unhandledFailure a .lambdaBody) := by
  have ⟨a, ha, _, _⟩ := requireSubtype_err_of_disallowed (ctx := .lambdaBody) hdbz hnot
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hb, ha]⟩

/-- S54 Context 7a (Branch condition): `if cond then ... else ...` rejects failing `cond` at `.branchCond`. -/
theorem reject_branch_cond_unhandled {tenv : TyEnv} {cond eThen eElse : Expr} {cTy : Ty}
    (hc : typecheck tenv cond = .ok cTy) (hdbz : .divByZero ∈ cTy.fails) :
    ∃ a, typecheck tenv (.ifThenElse cond eThen eElse) = .error (.unhandledFailure a .branchCond) := by
  have ⟨a, ha, _⟩ := requirePureBool_err_of_mem (ctx := .branchCond) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hc, ha]⟩

/-- S54 Context 7b (Branch arm propagation): `#divByZero` in EITHER `then` or `else` arm
    always propagates into the branch result's failure set. -/
theorem branch_arm_divByZero_propagates {tenv : TyEnv} {cond eThen eElse : Expr} {ty : Ty}
    (hif : typecheck tenv (.ifThenElse cond eThen eElse) = .ok ty)
    (hArm : ∀ tyT tyE,
      typecheck (narrowThenEnv tenv cond) eThen = .ok tyT →
      typecheck tenv eElse = .ok tyE →
      .divByZero ∈ tyT.fails ∨ .divByZero ∈ tyE.fails) :
    .divByZero ∈ ty.fails := by
  simp [typecheck, Bind.bind, Except.bind] at hif
  cases hc : typecheck tenv cond with
  | error _ => simp [hc] at hif
  | ok cTy =>
    simp [hc] at hif
    cases hpc : requirePureBool cTy .branchCond with
    | error _ => simp [hpc] at hif
    | ok _ =>
      simp [hpc] at hif
      cases ht : typecheck (narrowThenEnv tenv cond) eThen with
      | error _ => simp [ht] at hif
      | ok tyT =>
        simp [ht] at hif
        cases he : typecheck tenv eElse with
        | error _ => simp [he] at hif
        | ok tyE =>
          simp [he] at hif
          cases hj : tyT.base.join? tyE.base with
          | none => simp [hj] at hif
          | some bJoin =>
            simp [hj] at hif
            subst hif
            exact (mem_fsUnion_iff .divByZero tyT.fails tyE.fails).mpr (hArm tyT tyE ht he)

/-- S54 Context 8a (Match scrutinee): `match scrut { ... }` rejects failing `scrut` at `.matchScrutinee`. -/
theorem reject_match_scrutinee_unhandled {tenv : TyEnv} {scrut zeroArm posArm negArm : Expr}
    {posVar negVar : Nat} {sTy : Ty}
    (hs : typecheck tenv scrut = .ok sTy) (hdbz : .divByZero ∈ sTy.fails) :
    ∃ a, typecheck tenv (.matchInt scrut zeroArm posVar posArm negVar negArm) =
      .error (.unhandledFailure a .matchScrutinee) := by
  have ⟨a, ha, _⟩ := requirePureInt_err_of_mem (ctx := .matchScrutinee) hdbz
  exact ⟨a, by simp [typecheck, Bind.bind, Except.bind, hs, ha]⟩

/-- S54 Context 8b (Match arm propagation): `#divByZero` in ANY match arm (`zero`, `pos`, or `neg`)
    always propagates into the match result's failure set. -/
theorem match_arm_divByZero_propagates {tenv : TyEnv} {scrut zeroArm posArm negArm : Expr}
    {posVar negVar : Nat} {ty : Ty}
    (hm : typecheck tenv (.matchInt scrut zeroArm posVar posArm negVar negArm) = .ok ty)
    (hArm : ∀ tyZ tyP tyN,
      typecheck tenv zeroArm = .ok tyZ →
      typecheck (TyEnv.extend tenv posVar (Ty.pureInt (.atLeast 1))) posArm = .ok tyP →
      typecheck (TyEnv.extend tenv negVar (Ty.pureInt (.atMost (-1)))) negArm = .ok tyN →
      .divByZero ∈ tyZ.fails ∨ .divByZero ∈ tyP.fails ∨ .divByZero ∈ tyN.fails) :
    .divByZero ∈ ty.fails := by
  simp [typecheck, Bind.bind, Except.bind] at hm
  cases hs : typecheck tenv scrut with
  | error _ => simp [hs] at hm
  | ok sTy =>
    simp [hs] at hm
    cases hps : requirePureInt sTy .matchScrutinee with
    | error _ => simp [hps] at hm
    | ok _ =>
      simp [hps] at hm
      cases hz : typecheck tenv zeroArm with
      | error _ => simp [hz] at hm
      | ok tyZ =>
        simp [hz] at hm
        cases hp : typecheck (TyEnv.extend tenv posVar (Ty.pureInt (.atLeast 1))) posArm with
        | error _ => simp [hp] at hm
        | ok tyP =>
          simp [hp] at hm
          cases hn : typecheck (TyEnv.extend tenv negVar (Ty.pureInt (.atMost (-1)))) negArm with
          | error _ => simp [hn] at hm
          | ok tyN =>
            simp [hn] at hm
            cases hj1 : tyZ.base.join? tyP.base with
            | none => simp [hj1] at hm
            | some bZP =>
              simp [hj1] at hm
              cases hj2 : bZP.join? tyN.base with
              | none => simp [hj2] at hm
              | some bAll =>
                simp [hj2] at hm
                subst hm
                rcases hArm tyZ tyP tyN hz hp hn with h1 | h2 | h3
                · exact (mem_fsUnion_iff .divByZero _ _).mpr (Or.inl h1)
                · exact (mem_fsUnion_iff .divByZero _ _).mpr
                    (Or.inr ((mem_fsUnion_iff .divByZero _ _).mpr (Or.inl h2)))
                · exact (mem_fsUnion_iff .divByZero _ _).mpr
                    (Or.inr ((mem_fsUnion_iff .divByZero _ _).mpr (Or.inr h3)))

/-- S54 Context 9 (Function return): returning any expression carrying `#divByZero` from a
    function whose return type omits `#divByZero` uniformly rejects at `.fnReturn`. -/
theorem reject_fn_return_unhandled {fn : FnDecl} {bodyTy : Ty}
    (hb : typecheck fn.initEnv fn.body = .ok bodyTy)
    (hdbz : .divByZero ∈ bodyTy.fails)
    (hnot : .divByZero ∉ fn.retTy.fails) :
    ∃ a, checkFnDecl fn = .error (.unhandledFailure a .fnReturn) := by
  have ⟨a, ha, _, _⟩ := requireSubtype_err_of_disallowed (ctx := .fnReturn) hdbz hnot
  exact ⟨a, by simp [checkFnDecl, Bind.bind, Except.bind, hb, ha]⟩

/-- Handler precision (Mismatched `else`): handling an atom other than `#divByZero`
    strictly preserves `#divByZero` in the resulting failure set. -/
theorem mismatched_else_preserves_divByZero {tenv : TyEnv} {e fb : Expr}
    {handled : FailAtom} {tyE tyFb tyOut : Ty}
    (he : typecheck tenv e = .ok tyE)
    (hfb : typecheck tenv fb = .ok tyFb)
    (hout : typecheck tenv (.handleElse e handled fb) = .ok tyOut)
    (hdbz : .divByZero ∈ tyE.fails)
    (hne : handled ≠ .divByZero) :
    .divByZero ∈ tyOut.fails := by
  simp [typecheck, Bind.bind, Except.bind, he, hfb] at hout
  cases hj : tyE.base.join? tyFb.base with
  | none => simp [hj] at hout
  | some bJoin =>
    simp [hj] at hout
    subst hout
    exact (mem_fsUnion_iff .divByZero _ _).mpr (Or.inl (fsRemove_other_mem hdbz (Ne.symm hne)))

/-- Handler precision (Matching `else #divByZero -> fb`): eliminates `#divByZero` cleanly,
    yielding pure `int` when `fb` is pure `int`. -/
theorem matching_else_eliminates_divByZero {tenv : TyEnv} {e fb : Expr} {r1 r2 : IntRange}
    (he : typecheck tenv e = .ok (Ty.intOrDivByZero r1))
    (hfb : typecheck tenv fb = .ok (Ty.pureInt r2)) :
    typecheck tenv (.handleElse e .divByZero fb) = .ok (Ty.pureInt (r1.join r2)) := by
  simp [typecheck, Bind.bind, Except.bind, he, hfb, Ty.intOrDivByZero, Ty.pureInt,
        BaseTy.join?, fsRemove, fsUnion]

/-! ============================================================================
    PART 7: CONSTRUCTIVE NEGATIVE CONTROLS (PRE-S54 BUG REFUTATION) &
            POSITIVE END-TO-END WITNESSES
    ============================================================================ -/

/-- Exact formal model of the buggy pre-S54 heuristic in `static_ext_calls.zed`:
    only checked a top-level `div` whose `rhs` is a bare parameter variable,
    blindly ignoring `mod`, negative `mod` divisors, nested expressions, bindings,
    calls, fields, loops, lambdas, branches, and matches! -/
def buggyPreS54HasUnhandledDiv (fn : FnDecl) : Bool :=
  match fn.body with
  | .divMod .div _ (.var x) =>
    match fn.params.find? (fun p => p.1 == x) with
    | some (_, r) => !r.excludesZero
    | none        => false
  | _ => false

/-- Helper: concrete variable IDs used in end-to-end S54 witnesses. -/
private def vA : Nat := 0
private def vB : Nat := 1
private def vC : Nat := 2
private def vQ : Nat := 3
private def vF : Nat := 4
private def vI : Nat := 5

/-- Negative Control 1 (Unconstrained `mod`): buggy pre-S54 accepts `a mod b`,
    while S54 rejects with `E_UNHANDLED_FAILURE` at `.fnReturn`. -/
theorem neg_ctrl_01_unconstrained_mod :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .divMod .mod (.var vA) (.var vB)
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .fnReturn) := ⟨rfl, rfl⟩

/-- Negative Control 2 (Negative `mod` where `excludesZero = true`!):
    buggy pre-S54 accepts `a mod b` for `b : int[-5..-1]`, while S54 rejects with `E_UNHANDLED_FAILURE`. -/
theorem neg_ctrl_02_negative_range_mod :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .closed (-5) (-1))],
      retTy  := Ty.pureInt,
      body   := .divMod .mod (.var vA) (.var vB)
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .fnReturn) := ⟨rfl, rfl⟩

/-- Negative Control 3 (Nested arithmetic): `(a div b) + 1` bypassed buggy pre-S54,
    while S54 rejects at `.nestedArith`. -/
theorem neg_ctrl_03_nested_arith :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .binArith .add (.divMod .div (.var vA) (.var vB)) (.intLit 1)
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .nestedArith) := ⟨rfl, rfl⟩

/-- Negative Control 4 (Discarded binding): `q = a div b; 0` bypassed buggy pre-S54,
    while S54 rejects at `.binding`. -/
theorem neg_ctrl_04_discarded_binding :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .letBind vQ (.divMod .div (.var vA) (.var vB)) (.intLit 0)
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .binding) := ⟨rfl, rfl⟩

/-- Negative Control 5 (Call argument): `((x: int) -> x)(a div b)` bypassed buggy pre-S54,
    while S54 rejects at `.callArg`. -/
theorem neg_ctrl_05_call_arg :
    let idLam := Expr.lam vQ .unbounded Ty.pureInt (.var vQ)
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .app idLam (.divMod .div (.var vA) (.var vB))
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .callArg) := ⟨rfl, rfl⟩

/-- Negative Control 6 (Record field): `{ f0: a div b, f1: 0 }.f0` bypassed buggy pre-S54,
    while S54 rejects at `.recordField`. -/
theorem neg_ctrl_06_record_field :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .getField (.mkRec (.divMod .div (.var vA) (.var vB)) (.intLit 0)) .f0
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .recordField) := ⟨rfl, rfl⟩

/-- Negative Control 7 (Loop body): `while i > 0 { i = a div b }` bypassed buggy pre-S54,
    while S54 rejects at `.loopBody`. -/
theorem neg_ctrl_07_loop_body :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .whileLoop vI (.intLit 1) 4 (.cmpGtZero (.var vI)) (.divMod .div (.var vA) (.var vB))
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .loopBody) := ⟨rfl, rfl⟩

/-- Negative Control 8 (Lambda body): `(q: int) -> q div b` declared returning `int`
    bypassed buggy pre-S54, while S54 rejects at `.lambdaBody`. -/
theorem neg_ctrl_08_lambda_body :
    let fn : FnDecl := {
      params := [(vB, .unbounded)],
      retTy  := { base := .tFun .unbounded (.tInt .unbounded) [], fails := [] },
      body   := .lam vQ .unbounded Ty.pureInt (.divMod .div (.var vQ) (.var vB))
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .lambdaBody) := ⟨rfl, rfl⟩

/-- Negative Control 9 (Branch arm): `if (b != 0) then (a mod b) else 0` — `b != 0`
    only proves `nonZero`, NOT `> 0`, so `a mod b` STILL produces `#divByZero` and S54 rejects! -/
theorem neg_ctrl_09_branch_mod_under_ne_zero :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .ifThenElse (.cmpNeZero (.var vB)) (.divMod .mod (.var vA) (.var vB)) (.intLit 0)
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .fnReturn) := ⟨rfl, rfl⟩

/-- Negative Control 10 (Match negative arm): in `match b { 0 => 0, pos => a mod pos, neg => a mod neg }`,
    `neg` has range `atMost (-1)`, so `a mod neg` STILL produces `#divByZero` and S54 rejects! -/
theorem neg_ctrl_10_match_neg_arm_mod :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .matchInt (.var vB)
                  (.intLit 0)
                  vQ (.divMod .mod (.var vA) (.var vQ))
                  vF (.divMod .mod (.var vA) (.var vF))
    }
    buggyPreS54HasUnhandledDiv fn = false ∧
    checkFnDecl fn = .error (.unhandledFailure .divByZero .fnReturn) := ⟨rfl, rfl⟩

/-- Positive Witness 1: `div` with negative range `[-5, -1]` (provably excludes `0`) is pure `int`. -/
theorem pos_witness_01_div_neg_range_pure :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .closed (-5) (-1))],
      retTy  := Ty.pureInt,
      body   := .divMod .div (.var vA) (.var vB)
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 2: `mod` with strictly positive range `[1..]` is pure `int`. -/
theorem pos_witness_02_mod_pos_range_pure :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .atLeast 1)],
      retTy  := Ty.pureInt,
      body   := .divMod .mod (.var vA) (.var vB)
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 3: `if b != 0 then a div b else 0` is pure `int` via branch narrowing. -/
theorem pos_witness_03_branch_narrow_div :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .ifThenElse (.cmpNeZero (.var vB)) (.divMod .div (.var vA) (.var vB)) (.intLit 0)
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 4: `if b > 0 then a mod b else 0` is pure `int` via `> 0` branch narrowing. -/
theorem pos_witness_04_branch_narrow_mod :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .ifThenElse (.cmpGtZero (.var vB)) (.divMod .mod (.var vA) (.var vB)) (.intLit 0)
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 5: `match b { 0 => 0, pos => a mod pos, neg => a div neg }` is pure `int`
    (`pos > 0` proves `mod` safe; `neg < 0` proves `div` safe). -/
theorem pos_witness_05_match_pos_mod_neg_div :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .matchInt (.var vB)
                  (.intLit 0)
                  vQ (.divMod .mod (.var vA) (.var vQ))
                  vF (.divMod .div (.var vA) (.var vF))
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 6: Explicit `else #divByZero -> 0` handler eliminates `#divByZero` for both
    `div` and `mod`, allowing downstream pure arithmetic `(a div b else #divByZero -> 0) + 1`. -/
theorem pos_witness_06_explicit_else_handler :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.pureInt,
      body   := .binArith .add
                  (.handleElse (.divMod .mod (.var vA) (.var vB)) .divByZero (.intLit 0))
                  (.intLit 1)
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

/-- Positive Witness 7: Function explicitly declaring `-> int | #divByZero` accepts bubbling `div`/`mod`. -/
theorem pos_witness_07_bubbling_return_type :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .unbounded)],
      retTy  := Ty.intOrDivByZero,
      body   := .divMod .mod (.var vA) (.var vB)
    }
    checkFnDecl fn = .ok Ty.intOrDivByZero := rfl

/-- Positive Witness 8: Range arithmetic `a mod (b + 1)` with `b : int[0..]` proves `b + 1 >= 1 > 0`,
    so `mod` is pure `int` without needing an `else` handler! -/
theorem pos_witness_08_range_arith_mod :
    let fn : FnDecl := {
      params := [(vA, .unbounded), (vB, .atLeast 0)],
      retTy  := Ty.pureInt,
      body   := .divMod .mod (.var vA) (.binArith .add (.var vB) (.intLit 1))
    }
    checkFnDecl fn = .ok Ty.pureInt := rfl

end ZedVerify.Stage1S54DivModFailureTypeSound
