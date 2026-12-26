/-
  Wave 80 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/PillLoopRotateBottomTestSound.lean
  Pill #3 — Bottom-Tested Loop-Header Rotation Soundness:
    Transforms top-tested `while (cond) { body }` into bottom-tested
    `if (cond) { do { body } while (cond); }`.

  Proves:
    1. General operational model with observable event traces, normal completion,
       early `break`, runtime traps/faults, and potentially effectful/partial conditions,
       together with the purity & totality precondition `CondPureTotal`.
    2. Inductive big-step relational semantics (`WhileEval`, `DoWhileEval`, `RotatedEval`)
       with determinism and exact bidirectional trace, state, fault, and iteration-count
       equivalence (`whileEval_iff_rotatedEval`) when `cond` is pure and total.
    3. Fuel-indexed operational semantics (`evalWhileFuel`, `evalDoWhileFuel`,
       `evalRotatedFuel`) proving:
       - exact termination equivalence (normal and faulting)
       - tight fuel bounds (bottom-tested never needs more fuel; at most 1 step delta)
       - exact divergence equivalence (`divergesWhile_iff_divergesRotated`)
       - exact finite-prefix trace equality at every fuel step `n` for diverging loops
       - soundness of pure guarded-header duplication (`whileEval_iff_guardedWhileEval`).
    4. CFG block-level machine model & exact branch/jump accounting proving that
       bottom-tested rotation eliminates strictly `k` unconditional backedge jumps
       over `k` normally-terminating iterations (and `k - 1` over `k` break iterations)
       with zero overhead on 0-trip loops.
    5. Nontrivial inductive & arithmetic theorems:
       - loop-invariant preservation & rotated-body precondition (`Inv s ∧ p s = true`)
       - well-founded termination via strictly decreasing `Nat` variant measure
       - counted arithmetic loop closed-form iteration count & triangular-sum parity.
    6. Concrete positive witnesses (0-trip, multi-trip, early `break`, body trap) and
       6 explicit negative-control counterexample theorems proving soundness breaks
       when purity, totality, or the entry guard is violated.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/PillLoopRotateBottomTestSound.lean
-/

namespace ZedVerify.PillLoopRotateBottomTestSound

/-! ## Section 1: Outcomes, Conditions, Purity/Totality, and Trace Helpers -/

/-- Final outcome of executing a loop (or a finite prefix under fuel). -/
inductive Outcome (σ : Type) (Ev : Type) where
  | term (s : σ) (tr : List Ev)
  | fault (s : σ) (tr : List Ev) (code : Nat)
  | outOfFuel (s : σ) (tr : List Ev)
  deriving DecidableEq, Repr

/-- Outcome of a single execution of a loop body. -/
inductive BodyOutcome (σ : Type) (Ev : Type) where
  | cont (s : σ) (tr : List Ev)
  | brk (s : σ) (tr : List Ev)
  | trap (s : σ) (tr : List Ev) (code : Nat)
  deriving DecidableEq, Repr

/-- Outcome of evaluating a loop condition (possibly effectful or partial). -/
inductive CondOutcome (σ : Type) (Ev : Type) where
  | ok (b : Bool) (s : σ) (tr : List Ev)
  | fault (s : σ) (tr : List Ev) (code : Nat)
  deriving DecidableEq, Repr

/-- Prepend an event trace prefix to an `Outcome`. -/
def prependTrace {σ Ev : Type} (pfx : List Ev) : Outcome σ Ev → Outcome σ Ev
  | .term s tr        => .term s (pfx ++ tr)
  | .fault s tr code  => .fault s (pfx ++ tr) code
  | .outOfFuel s tr   => .outOfFuel s (pfx ++ tr)

theorem prependTrace_nil {σ Ev : Type} (out : Outcome σ Ev) :
    prependTrace [] out = out := by
  cases out <;> rfl

theorem prependTrace_append {σ Ev : Type} (p1 p2 : List Ev) (out : Outcome σ Ev) :
    prependTrace p1 (prependTrace p2 out) = prependTrace (p1 ++ p2) out := by
  cases out <;> simp [prependTrace, List.append_assoc]

/-- Lift a pure total Boolean predicate `p : σ → Bool` into `CondOutcome`. -/
def pureCond {σ Ev : Type} (p : σ → Bool) (s : σ) : CondOutcome σ Ev :=
  .ok (p s) s []

/-- Purity and totality precondition on a loop condition:
    evaluating `cond s` always succeeds without mutating state `s` or emitting events. -/
def CondPureTotal {σ Ev : Type} (cond : σ → CondOutcome σ Ev) : Prop :=
  ∀ s, ∃ b : Bool, cond s = .ok b s []

theorem pureCond_is_pureTotal {σ Ev : Type} (p : σ → Bool) :
    CondPureTotal (pureCond (Ev := Ev) p) := by
  intro s
  exact ⟨p s, rfl⟩

/-- Extract the underlying pure Boolean predicate from a `CondPureTotal` condition
    (without classical choice: `CondOutcome` is a concrete inductive value). -/
def condBool {σ Ev : Type} (cond : σ → CondOutcome σ Ev) (s : σ) : Bool :=
  match cond s with
  | .ok b _ _ => b
  | .fault _ _ _ => false

theorem condPureTotal_eq_pureCond {σ Ev : Type} {cond : σ → CondOutcome σ Ev}
    (hp : CondPureTotal cond) (s : σ) :
    cond s = pureCond (condBool cond) s := by
  obtain ⟨b, hb⟩ := hp s
  simp [pureCond, condBool, hb]

theorem condPureTotal_fn_eq {σ Ev : Type} {cond : σ → CondOutcome σ Ev}
    (hp : CondPureTotal cond) :
    cond = pureCond (condBool cond) := by
  funext s
  exact condPureTotal_eq_pureCond hp s

/-! ## Section 2: Inductive Big-Step Relational Semantics & Exact Equivalence -/

/-- Big-step semantics of top-tested `while (cond) { body }`,
    tracking exact body-execution iteration count `k` and full `Outcome`. -/
inductive WhileEval {σ Ev : Type}
    (cond : σ → CondOutcome σ Ev) (body : σ → BodyOutcome σ Ev) :
    σ → Nat → Outcome σ Ev → Prop where
  | condFault {s s' : σ} {trc : List Ev} {code : Nat}
      (hc : cond s = .fault s' trc code) :
      WhileEval cond body s 0 (.fault s' trc code)
  | condFalse {s s' : σ} {trc : List Ev}
      (hc : cond s = .ok false s' trc) :
      WhileEval cond body s 0 (.term s' trc)
  | bodyBreak {s s' s'' : σ} {trc trb : List Ev}
      (hc : cond s = .ok true s' trc)
      (hb : body s' = .brk s'' trb) :
      WhileEval cond body s 1 (.term s'' (trc ++ trb))
  | bodyTrap {s s' s'' : σ} {trc trb : List Ev} {code : Nat}
      (hc : cond s = .ok true s' trc)
      (hb : body s' = .trap s'' trb code) :
      WhileEval cond body s 1 (.fault s'' (trc ++ trb) code)
  | bodyCont {s s' s'' : σ} {trc trb : List Ev} {k : Nat} {out : Outcome σ Ev}
      (hc : cond s = .ok true s' trc)
      (hb : body s' = .cont s'' trb)
      (hrest : WhileEval cond body s'' k out) :
      WhileEval cond body s (k + 1) (prependTrace (trc ++ trb) out)

/-- Big-step semantics of bottom-tested `do { body } while (cond);`,
    tracking exact body-execution iteration count `k ≥ 1` and full `Outcome`. -/
inductive DoWhileEval {σ Ev : Type}
    (cond : σ → CondOutcome σ Ev) (body : σ → BodyOutcome σ Ev) :
    σ → Nat → Outcome σ Ev → Prop where
  | bodyBreak {s s' : σ} {trb : List Ev}
      (hb : body s = .brk s' trb) :
      DoWhileEval cond body s 1 (.term s' trb)
  | bodyTrap {s s' : σ} {trb : List Ev} {code : Nat}
      (hb : body s = .trap s' trb code) :
      DoWhileEval cond body s 1 (.fault s' trb code)
  | condFault {s s' s'' : σ} {trb trc : List Ev} {code : Nat}
      (hb : body s = .cont s' trb)
      (hc : cond s' = .fault s'' trc code) :
      DoWhileEval cond body s 1 (.fault s'' (trb ++ trc) code)
  | condFalse {s s' s'' : σ} {trb trc : List Ev}
      (hb : body s = .cont s' trb)
      (hc : cond s' = .ok false s'' trc) :
      DoWhileEval cond body s 1 (.term s'' (trb ++ trc))
  | condTrue {s s' s'' : σ} {trb trc : List Ev} {k : Nat} {out : Outcome σ Ev}
      (hb : body s = .cont s' trb)
      (hc : cond s' = .ok true s'' trc)
      (hrest : DoWhileEval cond body s'' k out) :
      DoWhileEval cond body s (k + 1) (prependTrace (trb ++ trc) out)

/-- Big-step semantics of bottom-tested loop-header rotation:
    `if (cond) { do { body } while (cond); }`. -/
inductive RotatedEval {σ Ev : Type}
    (cond : σ → CondOutcome σ Ev) (body : σ → BodyOutcome σ Ev) :
    σ → Nat → Outcome σ Ev → Prop where
  | guardFault {s s' : σ} {trc : List Ev} {code : Nat}
      (hc : cond s = .fault s' trc code) :
      RotatedEval cond body s 0 (.fault s' trc code)
  | guardFalse {s s' : σ} {trc : List Ev}
      (hc : cond s = .ok false s' trc) :
      RotatedEval cond body s 0 (.term s' trc)
  | guardTrue {s s' : σ} {trc : List Ev} {k : Nat} {out : Outcome σ Ev}
      (hc : cond s = .ok true s' trc)
      (hdo : DoWhileEval cond body s' k out) :
      RotatedEval cond body s k (prependTrace trc out)

/-- Big-step semantics of guarded-header duplication:
    `if (cond) { while (cond) { body } }`.
    Used to prove why pure-total `cond` permits header re-testing while effectful `cond` breaks it. -/
inductive GuardedWhileEval {σ Ev : Type}
    (cond : σ → CondOutcome σ Ev) (body : σ → BodyOutcome σ Ev) :
    σ → Nat → Outcome σ Ev → Prop where
  | guardFault {s s' : σ} {trc : List Ev} {code : Nat}
      (hc : cond s = .fault s' trc code) :
      GuardedWhileEval cond body s 0 (.fault s' trc code)
  | guardFalse {s s' : σ} {trc : List Ev}
      (hc : cond s = .ok false s' trc) :
      GuardedWhileEval cond body s 0 (.term s' trc)
  | guardTrue {s s' : σ} {trc : List Ev} {k : Nat} {out : Outcome σ Ev}
      (hc : cond s = .ok true s' trc)
      (hw : WhileEval cond body s' k out) :
      GuardedWhileEval cond body s k (prependTrace trc out)

/-- Determinism of `WhileEval`. -/
theorem whileEval_deterministic {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k1 k2 : Nat} {o1 o2 : Outcome σ Ev}
    (h1 : WhileEval cond body s k1 o1) (h2 : WhileEval cond body s k2 o2) :
    k1 = k2 ∧ o1 = o2 := by
  induction h1 generalizing k2 o2 with
  | condFault hc1 =>
      cases h2 with
      | condFault hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | condFalse hc2 => rw [hc1] at hc2; cases hc2
      | bodyBreak hc2 _ => rw [hc1] at hc2; cases hc2
      | bodyTrap hc2 _ => rw [hc1] at hc2; cases hc2
      | bodyCont hc2 _ _ => rw [hc1] at hc2; cases hc2
  | condFalse hc1 =>
      cases h2 with
      | condFault hc2 => rw [hc1] at hc2; cases hc2
      | condFalse hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | bodyBreak hc2 _ => rw [hc1] at hc2; cases hc2
      | bodyTrap hc2 _ => rw [hc1] at hc2; cases hc2
      | bodyCont hc2 _ _ => rw [hc1] at hc2; cases hc2
  | bodyBreak hc1 hb1 =>
      cases h2 with
      | condFault hc2 => rw [hc1] at hc2; cases hc2
      | condFalse hc2 => rw [hc1] at hc2; cases hc2
      | bodyBreak hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2; exact ⟨rfl, rfl⟩
      | bodyTrap hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
      | bodyCont hc2 hb2 _ =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
  | bodyTrap hc1 hb1 =>
      cases h2 with
      | condFault hc2 => rw [hc1] at hc2; cases hc2
      | condFalse hc2 => rw [hc1] at hc2; cases hc2
      | bodyBreak hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
      | bodyTrap hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2; exact ⟨rfl, rfl⟩
      | bodyCont hc2 hb2 _ =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
  | bodyCont hc1 hb1 _ ih =>
      cases h2 with
      | condFault hc2 => rw [hc1] at hc2; cases hc2
      | condFalse hc2 => rw [hc1] at hc2; cases hc2
      | bodyBreak hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
      | bodyTrap hc2 hb2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
      | bodyCont hc2 hb2 hrest2 =>
          rw [hc1] at hc2; cases hc2; rw [hb1] at hb2; cases hb2
          obtain ⟨hk, ho⟩ := ih hrest2
          exact ⟨congrArg (· + 1) hk, congrArg (prependTrace _) ho⟩

/-- Determinism of `DoWhileEval`. -/
theorem doWhileEval_deterministic {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k1 k2 : Nat} {o1 o2 : Outcome σ Ev}
    (h1 : DoWhileEval cond body s k1 o1) (h2 : DoWhileEval cond body s k2 o2) :
    k1 = k2 ∧ o1 = o2 := by
  induction h1 generalizing k2 o2 with
  | bodyBreak hb1 =>
      cases h2 with
      | bodyBreak hb2 => rw [hb1] at hb2; cases hb2; exact ⟨rfl, rfl⟩
      | bodyTrap hb2 => rw [hb1] at hb2; cases hb2
      | condFault hb2 _ => rw [hb1] at hb2; cases hb2
      | condFalse hb2 _ => rw [hb1] at hb2; cases hb2
      | condTrue hb2 _ _ => rw [hb1] at hb2; cases hb2
  | bodyTrap hb1 =>
      cases h2 with
      | bodyBreak hb2 => rw [hb1] at hb2; cases hb2
      | bodyTrap hb2 => rw [hb1] at hb2; cases hb2; exact ⟨rfl, rfl⟩
      | condFault hb2 _ => rw [hb1] at hb2; cases hb2
      | condFalse hb2 _ => rw [hb1] at hb2; cases hb2
      | condTrue hb2 _ _ => rw [hb1] at hb2; cases hb2
  | condFault hb1 hc1 =>
      cases h2 with
      | bodyBreak hb2 => rw [hb1] at hb2; cases hb2
      | bodyTrap hb2 => rw [hb1] at hb2; cases hb2
      | condFault hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | condFalse hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
      | condTrue hb2 hc2 _ =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
  | condFalse hb1 hc1 =>
      cases h2 with
      | bodyBreak hb2 => rw [hb1] at hb2; cases hb2
      | bodyTrap hb2 => rw [hb1] at hb2; cases hb2
      | condFault hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
      | condFalse hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | condTrue hb2 hc2 _ =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
  | condTrue hb1 hc1 _ ih =>
      cases h2 with
      | bodyBreak hb2 => rw [hb1] at hb2; cases hb2
      | bodyTrap hb2 => rw [hb1] at hb2; cases hb2
      | condFault hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
      | condFalse hb2 hc2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
      | condTrue hb2 hc2 hrest2 =>
          rw [hb1] at hb2; cases hb2; rw [hc1] at hc2; cases hc2
          obtain ⟨hk, ho⟩ := ih hrest2
          exact ⟨congrArg (· + 1) hk, congrArg (prependTrace _) ho⟩

/-- Determinism of `RotatedEval`. -/
theorem rotatedEval_deterministic {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k1 k2 : Nat} {o1 o2 : Outcome σ Ev}
    (h1 : RotatedEval cond body s k1 o1) (h2 : RotatedEval cond body s k2 o2) :
    k1 = k2 ∧ o1 = o2 := by
  cases h1 with
  | guardFault hc1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2
      | guardTrue hc2 _ => rw [hc1] at hc2; cases hc2
  | guardFalse hc1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | guardTrue hc2 _ => rw [hc1] at hc2; cases hc2
  | guardTrue hc1 hdo1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2
      | guardTrue hc2 hdo2 =>
          rw [hc1] at hc2; cases hc2
          obtain ⟨hk, ho⟩ := doWhileEval_deterministic hdo1 hdo2
          exact ⟨hk, congrArg (prependTrace _) ho⟩

/-- Determinism of `GuardedWhileEval`. -/
theorem guardedWhileEval_deterministic {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k1 k2 : Nat} {o1 o2 : Outcome σ Ev}
    (h1 : GuardedWhileEval cond body s k1 o1) (h2 : GuardedWhileEval cond body s k2 o2) :
    k1 = k2 ∧ o1 = o2 := by
  cases h1 with
  | guardFault hc1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2
      | guardTrue hc2 _ => rw [hc1] at hc2; cases hc2
  | guardFalse hc1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2; exact ⟨rfl, rfl⟩
      | guardTrue hc2 _ => rw [hc1] at hc2; cases hc2
  | guardTrue hc1 hw1 =>
      cases h2 with
      | guardFault hc2 => rw [hc1] at hc2; cases hc2
      | guardFalse hc2 => rw [hc1] at hc2; cases hc2
      | guardTrue hc2 hw2 =>
          rw [hc1] at hc2; cases hc2
          obtain ⟨hk, ho⟩ := whileEval_deterministic hw1 hw2
          exact ⟨hk, congrArg (prependTrace _) ho⟩

/-- Forward simulation: `WhileEval` implies `RotatedEval` (preserving exact iteration count,
    final state, fault code, and event trace). -/
theorem whileEval_to_rotatedEval {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k : Nat} {out : Outcome σ Ev}
    (hw : WhileEval cond body s k out) :
    RotatedEval cond body s k out := by
  induction hw with
  | condFault hc => exact .guardFault hc
  | condFalse hc => exact .guardFalse hc
  | bodyBreak hc hb =>
      exact .guardTrue hc (.bodyBreak hb)
  | bodyTrap hc hb =>
      exact .guardTrue hc (.bodyTrap hb)
  | bodyCont hc hb hrest ih =>
      cases ih with
      | guardFault hc' =>
          have h := RotatedEval.guardTrue hc (.condFault hb hc')
          simpa [prependTrace, List.append_assoc] using h
      | guardFalse hc' =>
          have h := RotatedEval.guardTrue hc (.condFalse hb hc')
          simpa [prependTrace, List.append_assoc] using h
      | guardTrue hc' hdo =>
          have h := RotatedEval.guardTrue hc (.condTrue hb hc' hdo)
          simpa [prependTrace_append, List.append_assoc] using h

/-- Helper: `DoWhileEval` entered under `cond s = .ok true s' trc` matches `WhileEval`. -/
theorem doWhileEval_to_whileEval {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s s' : σ} {trc : List Ev} {k : Nat} {out : Outcome σ Ev}
    (hc : cond s = .ok true s' trc)
    (hdo : DoWhileEval cond body s' k out) :
    WhileEval cond body s k (prependTrace trc out) := by
  induction hdo generalizing s trc with
  | bodyBreak hb =>
      exact .bodyBreak hc hb
  | bodyTrap hb =>
      exact .bodyTrap hc hb
  | condFault hb hc' =>
      have h := WhileEval.bodyCont hc hb (.condFault hc')
      simpa [prependTrace, List.append_assoc] using h
  | condFalse hb hc' =>
      have h := WhileEval.bodyCont hc hb (.condFalse hc')
      simpa [prependTrace, List.append_assoc] using h
  | condTrue hb hc' _ ih =>
      have hrest := ih hc'
      have h := WhileEval.bodyCont hc hb hrest
      simpa [prependTrace_append, List.append_assoc] using h

/-- Backward simulation: `RotatedEval` implies `WhileEval`. -/
theorem rotatedEval_to_whileEval {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    {s : σ} {k : Nat} {out : Outcome σ Ev}
    (hr : RotatedEval cond body s k out) :
    WhileEval cond body s k out := by
  cases hr with
  | guardFault hc => exact .condFault hc
  | guardFalse hc => exact .condFalse hc
  | guardTrue hc hdo => exact doWhileEval_to_whileEval hc hdo

/-- **Main Big-Step Soundness Theorem**:
    For any pure total condition `cond`, top-tested `while (cond) { body }` and
    bottom-tested rotated `if (cond) { do { body } while (cond); }` have identical
    big-step termination, fault, state, observable trace, and iteration-count semantics. -/
theorem whileEval_iff_rotatedEval {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    (_hp : CondPureTotal cond) (s : σ) (k : Nat) (out : Outcome σ Ev) :
    WhileEval cond body s k out ↔ RotatedEval cond body s k out :=
  ⟨whileEval_to_rotatedEval, rotatedEval_to_whileEval⟩

/-- Under `CondPureTotal`, guarded-header duplication `if (cond) { while (cond) { body } }`
    is also strictly equivalent to `while (cond) { body }`.
    (Contrast with Negative Control 2 below, where effectful `cond` breaks this equivalence!) -/
theorem whileEval_iff_guardedWhileEval {σ Ev : Type}
    {cond : σ → CondOutcome σ Ev} {body : σ → BodyOutcome σ Ev}
    (hp : CondPureTotal cond) (s : σ) (k : Nat) (out : Outcome σ Ev) :
    WhileEval cond body s k out ↔ GuardedWhileEval cond body s k out := by
  constructor
  · intro hw
    obtain ⟨b, hb⟩ := hp s
    cases b with
    | false =>
        cases hw with
        | condFault hc => rw [hb] at hc; cases hc
        | condFalse hc => rw [hb] at hc; cases hc; exact .guardFalse hb
        | bodyBreak hc _ => rw [hb] at hc; cases hc
        | bodyTrap hc _ => rw [hb] at hc; cases hc
        | bodyCont hc _ _ => rw [hb] at hc; cases hc
    | true =>
        have h := GuardedWhileEval.guardTrue hb hw
        simpa [prependTrace_nil] using h
  · intro hg
    obtain ⟨b, hb⟩ := hp s
    cases hg with
    | guardFault hc => rw [hb] at hc; cases hc
    | guardFalse hc => rw [hb] at hc; cases hc; exact .condFalse hb
    | guardTrue hc hw =>
        rw [hb] at hc; cases hc
        simpa [prependTrace_nil] using hw

/-! ## Section 3: Fuel-Indexed Operational Semantics, Termination & Divergence Equivalence -/

/-- Fuel-indexed evaluator for top-tested `while (p) { body }` (pure total `p`). -/
def evalWhileFuel {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev) :
    Nat → σ → Outcome σ Ev
  | 0, s => .outOfFuel s []
  | n + 1, s =>
      if p s then
        match body s with
        | .brk s' tr => .term s' tr
        | .trap s' tr code => .fault s' tr code
        | .cont s' tr => prependTrace tr (evalWhileFuel p body n s')
      else
        .term s []

/-- Fuel-indexed evaluator for bottom-tested `do { body } while (p);`. -/
def evalDoWhileFuel {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev) :
    Nat → σ → Outcome σ Ev
  | 0, s => .outOfFuel s []
  | n + 1, s =>
      match body s with
      | .brk s' tr => .term s' tr
      | .trap s' tr code => .fault s' tr code
      | .cont s' tr =>
          if p s' then
            prependTrace tr (evalDoWhileFuel p body n s')
          else
            .term s' tr

/-- Fuel-indexed evaluator for rotated `if (p) { do { body } while (p); }`. -/
def evalRotatedFuel {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev) :
    Nat → σ → Outcome σ Ev
  | 0, s => .outOfFuel s []
  | n + 1, s =>
      if p s then
        evalDoWhileFuel p body (n + 1) s
      else
        .term s []

/-- Monotonicity of `evalWhileFuel` for terminating outcomes. -/
theorem evalWhileFuel_term_mono {σ Ev : Type} {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n m : Nat} {s s' : σ} {tr : List Ev}
    (h : evalWhileFuel p body n s = .term s' tr) (hle : n ≤ m) :
    evalWhileFuel p body m s = .term s' tr := by
  induction n generalizing m s s' tr with
  | zero => cases h
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          cases hp : p s with
          | false =>
              simp only [evalWhileFuel, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact h
          | true =>
              simp only [evalWhileFuel, hp, ↓reduceIte] at h ⊢
              cases hb : body s with
              | brk s1 tr1 => rw [hb] at h; exact h
              | trap s1 tr1 c => rw [hb] at h; cases h
              | cont s1 tr1 =>
                  rw [hb] at h; dsimp only at h ⊢
                  cases hrec : evalWhileFuel p body n s1 with
                  | term sf trf =>
                      rw [hrec] at h; simp only [prependTrace] at h
                      have hm := ih (m := m) hrec (by omega)
                      rw [hm]; exact h
                  | fault sf trf c => rw [hrec] at h; cases h
                  | outOfFuel sf trf => rw [hrec] at h; cases h

/-- Monotonicity of `evalWhileFuel` for faulting outcomes. -/
theorem evalWhileFuel_fault_mono {σ Ev : Type} {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n m : Nat} {s s' : σ} {tr : List Ev} {code : Nat}
    (h : evalWhileFuel p body n s = .fault s' tr code) (hle : n ≤ m) :
    evalWhileFuel p body m s = .fault s' tr code := by
  induction n generalizing m s s' tr with
  | zero => cases h
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          cases hp : p s with
          | false =>
              simp only [evalWhileFuel, hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact h
          | true =>
              simp only [evalWhileFuel, hp, ↓reduceIte] at h ⊢
              cases hb : body s with
              | brk s1 tr1 => rw [hb] at h; cases h
              | trap s1 tr1 c => rw [hb] at h; exact h
              | cont s1 tr1 =>
                  rw [hb] at h; dsimp only at h ⊢
                  cases hrec : evalWhileFuel p body n s1 with
                  | term sf trf => rw [hrec] at h; cases h
                  | fault sf trf c =>
                      rw [hrec] at h; simp only [prependTrace] at h
                      cases h
                      have hm := ih (m := m) hrec (by omega)
                      rw [hm]; rfl
                  | outOfFuel sf trf => rw [hrec] at h; cases h

/-- Key inductive step connecting `evalWhileFuel` and `evalDoWhileFuel`:
    whenever `p s = true`, `evalWhileFuel` terminating in `n` steps implies
    `evalDoWhileFuel` terminates with the exact same outcome in `n` steps. -/
theorem evalWhileFuel_to_doWhileFuel_term {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev}
    (hp : p s = true) (h : evalWhileFuel p body n s = .term s' tr) :
    evalDoWhileFuel p body n s = .term s' tr := by
  induction n generalizing s s' tr with
  | zero => cases h
  | succ n ih =>
      simp only [evalWhileFuel, hp, ↓reduceIte] at h
      simp only [evalDoWhileFuel]
      cases hb : body s with
      | brk s1 tr1 => rw [hb] at h; exact h
      | trap s1 tr1 c => rw [hb] at h; cases h
      | cont s1 tr1 =>
          rw [hb] at h; dsimp only at h ⊢
          cases n with
          | zero =>
              simp [evalWhileFuel, prependTrace] at h
          | succ n' =>
              cases hp1 : p s1 with
              | false =>
                  simp [evalWhileFuel, hp1, prependTrace] at h
                  rcases h with ⟨rfl, rfl⟩
                  simp
              | true =>
                  simp only [↓reduceIte]
                  cases hrec : evalWhileFuel p body (n' + 1) s1 with
                  | term sf trf =>
                      rw [hrec] at h; simp only [prependTrace] at h
                      have hd := ih hp1 hrec
                      rw [hd]; exact h
                  | fault sf trf c => rw [hrec] at h; cases h
                  | outOfFuel sf trf => rw [hrec] at h; cases h

theorem evalWhileFuel_to_doWhileFuel_fault {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev} {code : Nat}
    (hp : p s = true) (h : evalWhileFuel p body n s = .fault s' tr code) :
    evalDoWhileFuel p body n s = .fault s' tr code := by
  induction n generalizing s s' tr with
  | zero => cases h
  | succ n ih =>
      simp only [evalWhileFuel, hp, ↓reduceIte] at h
      simp only [evalDoWhileFuel]
      cases hb : body s with
      | brk s1 tr1 => rw [hb] at h; cases h
      | trap s1 tr1 c => rw [hb] at h; exact h
      | cont s1 tr1 =>
          rw [hb] at h; dsimp only at h ⊢
          cases n with
          | zero => simp [evalWhileFuel, prependTrace] at h
          | succ n' =>
              cases hp1 : p s1 with
              | false =>
                  simp [evalWhileFuel, hp1, prependTrace] at h
              | true =>
                  simp only [↓reduceIte]
                  cases hrec : evalWhileFuel p body (n' + 1) s1 with
                  | term sf trf => rw [hrec] at h; cases h
                  | fault sf trf c =>
                      rw [hrec] at h; simp only [prependTrace] at h
                      cases h
                      have hd := ih hp1 hrec
                      rw [hd]; rfl
                  | outOfFuel sf trf => rw [hrec] at h; cases h

/-- Reverse fuel step: `evalDoWhileFuel n` terminating implies `evalWhileFuel (n + 1)`
    terminates with the exact same outcome whenever `p s = true`. -/
theorem evalDoWhileFuel_to_whileFuel_term {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev}
    (hp : p s = true) (h : evalDoWhileFuel p body n s = .term s' tr) :
    evalWhileFuel p body (n + 1) s = .term s' tr := by
  induction n generalizing s s' tr with
  | zero => cases h
  | succ n ih =>
      simp only [evalDoWhileFuel] at h
      conv => lhs; unfold evalWhileFuel
      simp only [hp, ↓reduceIte]
      cases hb : body s with
      | brk s1 tr1 => rw [hb] at h; exact h
      | trap s1 tr1 c => rw [hb] at h; cases h
      | cont s1 tr1 =>
          rw [hb] at h; dsimp only at h ⊢
          cases hp1 : p s1 with
          | false =>
              simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
              rcases h with ⟨rfl, rfl⟩
              simp [evalWhileFuel, hp1, prependTrace]
          | true =>
              simp only [hp1, ↓reduceIte] at h
              cases hrec : evalDoWhileFuel p body n s1 with
              | term sf trf =>
                  rw [hrec] at h; simp only [prependTrace] at h
                  have hw := ih hp1 hrec
                  rw [hw]; exact h
              | fault sf trf c => rw [hrec] at h; cases h
              | outOfFuel sf trf => rw [hrec] at h; cases h

theorem evalDoWhileFuel_to_whileFuel_fault {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev} {code : Nat}
    (hp : p s = true) (h : evalDoWhileFuel p body n s = .fault s' tr code) :
    evalWhileFuel p body (n + 1) s = .fault s' tr code := by
  induction n generalizing s s' tr with
  | zero => cases h
  | succ n ih =>
      simp only [evalDoWhileFuel] at h
      conv => lhs; unfold evalWhileFuel
      simp only [hp, ↓reduceIte]
      cases hb : body s with
      | brk s1 tr1 => rw [hb] at h; cases h
      | trap s1 tr1 c => rw [hb] at h; exact h
      | cont s1 tr1 =>
          rw [hb] at h; dsimp only at h ⊢
          cases hp1 : p s1 with
          | false =>
              simp only [hp1, Bool.false_eq_true, ↓reduceIte] at h
              cases h
          | true =>
              simp only [hp1, ↓reduceIte] at h
              cases hrec : evalDoWhileFuel p body n s1 with
              | term sf trf => rw [hrec] at h; cases h
              | fault sf trf c =>
                  rw [hrec] at h; simp only [prependTrace] at h
                  cases h
                  have hw := ih hp1 hrec
                  rw [hw]; rfl
              | outOfFuel sf trf => rw [hrec] at h; cases h

/-- Bottom-tested rotated loop never requires more fuel than top-tested `while`. -/
theorem evalWhileFuel_term_implies_rotated {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev}
    (h : evalWhileFuel p body n s = .term s' tr) :
    evalRotatedFuel p body n s = .term s' tr := by
  cases n with
  | zero => cases h
  | succ n =>
      cases hp : p s with
      | false =>
          simp only [evalWhileFuel, hp, Bool.false_eq_true, ↓reduceIte] at h
          simp [evalRotatedFuel, hp, h]
      | true =>
          simp only [evalRotatedFuel, hp, ↓reduceIte]
          exact evalWhileFuel_to_doWhileFuel_term hp h

theorem evalWhileFuel_fault_implies_rotated {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev} {code : Nat}
    (h : evalWhileFuel p body n s = .fault s' tr code) :
    evalRotatedFuel p body n s = .fault s' tr code := by
  cases n with
  | zero => cases h
  | succ n =>
      cases hp : p s with
      | false =>
          simp [evalWhileFuel, hp] at h
      | true =>
          simp only [evalRotatedFuel, hp, ↓reduceIte]
          exact evalWhileFuel_to_doWhileFuel_fault hp h

/-- Top-tested `while` terminates within `n + 1` fuel whenever rotated terminates in `n`. -/
theorem evalRotatedFuel_term_implies_while {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev}
    (h : evalRotatedFuel p body n s = .term s' tr) :
    evalWhileFuel p body (n + 1) s = .term s' tr := by
  cases n with
  | zero => cases h
  | succ n =>
      cases hp : p s with
      | false =>
          simp only [evalRotatedFuel, hp, Bool.false_eq_true, ↓reduceIte] at h
          simp [evalWhileFuel, hp, h]
      | true =>
          simp only [evalRotatedFuel, hp, ↓reduceIte] at h
          exact evalDoWhileFuel_to_whileFuel_term hp h

theorem evalRotatedFuel_fault_implies_while {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev} {code : Nat}
    (h : evalRotatedFuel p body n s = .fault s' tr code) :
    evalWhileFuel p body (n + 1) s = .fault s' tr code := by
  cases n with
  | zero => cases h
  | succ n =>
      cases hp : p s with
      | false =>
          simp [evalRotatedFuel, hp] at h
      | true =>
          simp only [evalRotatedFuel, hp, ↓reduceIte] at h
          exact evalDoWhileFuel_to_whileFuel_fault hp h

/-- **Exact Fuel Termination Equivalence (Normal Exit)**:
    Top-tested and bottom-tested loops terminate with the exact same final state and trace. -/
theorem term_equiv_while_rotated {σ Ev : Type}
    (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (s s' : σ) (tr : List Ev) :
    (∃ n, evalWhileFuel p body n s = .term s' tr) ↔
    (∃ n, evalRotatedFuel p body n s = .term s' tr) :=
  ⟨fun ⟨n, h⟩ => ⟨n, evalWhileFuel_term_implies_rotated h⟩,
   fun ⟨n, h⟩ => ⟨n + 1, evalRotatedFuel_term_implies_while h⟩⟩

/-- **Exact Fuel Fault Equivalence**:
    Top-tested and bottom-tested loops trap with the exact same state, prefix trace, and code. -/
theorem fault_equiv_while_rotated {σ Ev : Type}
    (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (s s' : σ) (tr : List Ev) (code : Nat) :
    (∃ n, evalWhileFuel p body n s = .fault s' tr code) ↔
    (∃ n, evalRotatedFuel p body n s = .fault s' tr code) :=
  ⟨fun ⟨n, h⟩ => ⟨n, evalWhileFuel_fault_implies_rotated h⟩,
   fun ⟨n, h⟩ => ⟨n + 1, evalRotatedFuel_fault_implies_while h⟩⟩

/-- Divergence predicate for top-tested `while`: never terminates or faults for any fuel `n`. -/
def DivergesWhile {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (s : σ) : Prop :=
  ∀ n, ∃ s' tr, evalWhileFuel p body n s = .outOfFuel s' tr

/-- Divergence predicate for rotated `if (p) { do { body } while (p); }`. -/
def DivergesRotated {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (s : σ) : Prop :=
  ∀ n, ∃ s' tr, evalRotatedFuel p body n s = .outOfFuel s' tr

/-- **Exact Divergence Equivalence**:
    Top-tested `while` diverges iff bottom-tested rotated loop diverges. -/
theorem divergesWhile_iff_divergesRotated {σ Ev : Type}
    (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (s : σ) :
    DivergesWhile p body s ↔ DivergesRotated p body s := by
  constructor
  · intro hdiv n
    cases h : evalRotatedFuel p body n s with
    | outOfFuel s' tr => exact ⟨s', tr, rfl⟩
    | term s' tr =>
        have hw := evalRotatedFuel_term_implies_while h
        obtain ⟨sf, trf, hout⟩ := hdiv (n + 1)
        rw [hw] at hout; cases hout
    | fault s' tr c =>
        have hw := evalRotatedFuel_fault_implies_while h
        obtain ⟨sf, trf, hout⟩ := hdiv (n + 1)
        rw [hw] at hout; cases hout
  · intro hdiv n
    cases h : evalWhileFuel p body n s with
    | outOfFuel s' tr => exact ⟨s', tr, rfl⟩
    | term s' tr =>
        have hr := evalWhileFuel_term_implies_rotated h
        obtain ⟨sf, trf, hout⟩ := hdiv n
        rw [hr] at hout; cases hout
    | fault s' tr c =>
        have hr := evalWhileFuel_fault_implies_rotated h
        obtain ⟨sf, trf, hout⟩ := hdiv n
        rw [hr] at hout; cases hout

/-- Helper: when `evalDoWhileFuel n` runs out of fuel, `evalWhileFuel n` hits the exact same
    intermediate state and finite prefix trace! -/
theorem doWhile_outOfFuel_eq_while {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    {n : Nat} {s s' : σ} {tr : List Ev}
    (hp : p s = true) (h : evalDoWhileFuel p body n s = .outOfFuel s' tr) :
    evalWhileFuel p body n s = .outOfFuel s' tr := by
  induction n generalizing s s' tr with
  | zero =>
      simp only [evalDoWhileFuel] at h
      exact h
  | succ n ih =>
      simp only [evalDoWhileFuel] at h
      simp only [evalWhileFuel, hp, ↓reduceIte]
      cases hb : body s with
      | brk s1 tr1 => rw [hb] at h; cases h
      | trap s1 tr1 c => rw [hb] at h; cases h
      | cont s1 tr1 =>
          rw [hb] at h; dsimp only at h ⊢
          cases hp1 : p s1 with
          | false =>
              simp [hp1] at h
          | true =>
              simp only [hp1, ↓reduceIte] at h
              cases hrec : evalDoWhileFuel p body n s1 with
              | term sf trf => rw [hrec] at h; cases h
              | fault sf trf c => rw [hrec] at h; cases h
              | outOfFuel sf trf =>
                  rw [hrec] at h; simp only [prependTrace] at h
                  have hw := ih hp1 hrec
                  rw [hw]; exact h

/-- **Exact Finite-Prefix Trace Equivalence Under Divergence**:
    If a loop diverges, then at EVERY finite fuel depth `n : Nat`, top-tested `while`
    and bottom-tested rotated loop produce the EXACT SAME intermediate state and finite
    observable event trace prefix! -/
theorem diverging_prefix_trace_eq {σ Ev : Type}
    {p : σ → Bool} {body : σ → BodyOutcome σ Ev} {s : σ}
    (hdiv : DivergesWhile p body s) (n : Nat) :
    evalWhileFuel p body n s = evalRotatedFuel p body n s := by
  have hdivR := (divergesWhile_iff_divergesRotated p body s).mp hdiv
  obtain ⟨s', tr, hr⟩ := hdivR n
  rw [hr]
  cases n with
  | zero => exact hr
  | succ n =>
      cases hp : p s with
      | false => simp [evalRotatedFuel, hp] at hr
      | true =>
          simp only [evalRotatedFuel, hp, ↓reduceIte] at hr
          exact doWhile_outOfFuel_eq_while hp hr

/-! ## Section 4: CFG Block-Level Machine & Exact Branch/Jump Reduction Theorem -/

/-- Control-flow transfer cost counts: conditional branches and unconditional backedge jumps. -/
structure CfgCost where
  condBranches : Nat
  uncondJumps  : Nat
  deriving DecidableEq, Repr

/-- Total dynamic control-flow transfers (branches + jumps). -/
def CfgCost.total (c : CfgCost) : Nat := c.condBranches + c.uncondJumps

/-- Dynamic CFG transfer cost of top-tested `while (cond) { body }` over `k` iterations
    ending in normal `cond = false` exit:
    - `k + 1` conditional header branches (`k` taken into body + `1` exit)
    - `k` unconditional backedge jumps from latch to header. -/
def topNormalCost (k : Nat) : CfgCost :=
  { condBranches := k + 1, uncondJumps := k }

/-- Dynamic CFG transfer cost of rotated `if (cond) { do { body } while (cond); }` over `k`
    iterations ending in normal `cond = false` exit:
    - `k = 0`: `1` entry guard branch, `0` unconditional jumps
    - `k ≥ 1`: `1` entry guard branch + `k` latch conditional branches (`k + 1` total), `0` jumps. -/
def rotNormalCost (k : Nat) : CfgCost :=
  { condBranches := k + 1, uncondJumps := 0 }

/-- Dynamic CFG transfer cost of top-tested `while` exiting via `break` on iteration `k ≥ 1`:
    `k` conditional header branches + `k - 1` unconditional backedge jumps. -/
def topBreakCost (k : Nat) : CfgCost :=
  { condBranches := k, uncondJumps := k - 1 }

/-- Dynamic CFG transfer cost of rotated loop exiting via `break` on iteration `k ≥ 1`:
    `k` conditional branches (`1` entry + `k - 1` latch) + `0` unconditional jumps. -/
def rotBreakCost (k : Nat) : CfgCost :=
  { condBranches := k, uncondJumps := 0 }

/-- Exact branch-count preservation: rotation never increases conditional branch executions. -/
theorem rotNormalCost_same_condBranches (k : Nat) :
    (rotNormalCost k).condBranches = (topNormalCost k).condBranches := rfl

/-- Exact unconditional jump elimination: rotation saves strictly `k` backedge jumps
    on every `k`-iteration normally-terminating loop. -/
theorem rotNormalCost_saves_k_jumps (k : Nat) :
    (topNormalCost k).total = (rotNormalCost k).total + k := by
  simp [topNormalCost, rotNormalCost, CfgCost.total]

/-- Strict improvement for all non-empty loops (`k ≥ 1`) and zero overhead for 0-trip loops. -/
theorem rotNormalCost_strictly_better {k : Nat} (hk : 1 ≤ k) :
    (rotNormalCost k).total < (topNormalCost k).total := by
  simp [topNormalCost, rotNormalCost, CfgCost.total]
  omega

theorem rotNormalCost_zero_trip_no_overhead :
    (rotNormalCost 0).total = (topNormalCost 0).total := rfl

/-- On `break`-exiting loops (`k ≥ 1`), rotation saves `k - 1` unconditional backedge jumps. -/
theorem rotBreakCost_saves_jumps (k : Nat) :
    (topBreakCost k).total = (rotBreakCost k).total + (k - 1) := by
  simp [topBreakCost, rotBreakCost, CfgCost.total]

/-! ## Section 5: Loop-Invariant Preservation, Termination Measure & Counted-Loop Arithmetic -/

/-- A predicate `Inv` is preserved by `body` whenever the loop guard `p` holds. -/
def BodyPreserves {σ Ev : Type} (Inv : σ → Prop) (p : σ → Bool)
    (body : σ → BodyOutcome σ Ev) : Prop :=
  ∀ s, Inv s → p s = true →
    match body s with
    | .cont s' _ => Inv s'
    | .brk s' _  => Inv s'
    | .trap _ _ _ => True

/-- **Loop-Invariant Preservation for `WhileEval`**:
    If `Inv` holds at entry and is preserved by `body` under `p`, then `Inv` holds at exit. -/
theorem whileEval_preserves_inv {σ Ev : Type}
    {Inv : σ → Prop} {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    (hpres : BodyPreserves Inv p body)
    {s s' : σ} {k : Nat} {tr : List Ev}
    (hw : WhileEval (pureCond p) body s k (.term s' tr)) (hinit : Inv s) :
    Inv s' := by
  generalize hout : Outcome.term s' tr = out at hw
  induction hw generalizing s' tr with
  | condFault hc => simp [pureCond] at hc
  | condFalse hc =>
      simp [pureCond] at hc
      rcases hc with ⟨_, rfl, rfl⟩
      cases hout
      exact hinit
  | bodyBreak hc hb =>
      simp [pureCond] at hc
      rcases hc with ⟨hp, rfl, rfl⟩
      cases hout
      have h := hpres _ hinit hp
      rw [hb] at h
      exact h
  | bodyTrap _ _ => cases hout
  | @bodyCont s0 s1 s2 trc trb k0 out0 hc hb _ ih =>
      simp [pureCond] at hc
      rcases hc with ⟨hp, rfl, rfl⟩
      have hnext := hpres _ hinit hp
      rw [hb] at hnext
      cases out0 with
      | term sf trf =>
          simp only [prependTrace] at hout
          cases hout
          exact ih hnext rfl
      | fault _ _ _ => simp [prependTrace] at hout
      | outOfFuel _ _ => simp [prependTrace] at hout

/-- **Loop-Invariant & Guarded-Entry Preservation for `RotatedEval`**:
    Every rotated execution preserves `Inv` identically to `WhileEval`. -/
theorem rotatedEval_preserves_inv {σ Ev : Type}
    {Inv : σ → Prop} {p : σ → Bool} {body : σ → BodyOutcome σ Ev}
    (hpres : BodyPreserves Inv p body)
    {s s' : σ} {k : Nat} {tr : List Ev}
    (hr : RotatedEval (pureCond p) body s k (.term s' tr)) (hinit : Inv s) :
    Inv s' :=
  whileEval_preserves_inv hpres (rotatedEval_to_whileEval hr) hinit

/-- **Well-Founded Termination Theorem**:
    If `measure : σ → Nat` strictly decreases on every `.cont` body step while `p s = true`,
    then BOTH `WhileEval` and `RotatedEval` terminate in at most `measure s + 1` iterations
    (allowing a final `break` or `trap` at `measure s = 0`) with identical final outcome. -/
theorem decreasing_measure_terminates_both {σ Ev : Type}
    (p : σ → Bool) (body : σ → BodyOutcome σ Ev) (measure : σ → Nat)
    (hdec : ∀ s s' tr, p s = true → body s = .cont s' tr → measure s' < measure s) :
    ∀ m s, measure s ≤ m →
      ∃ k out, k ≤ m + 1 ∧ WhileEval (pureCond p) body s k out ∧
                           RotatedEval (pureCond p) body s k out := by
  intro m
  induction m with
  | zero =>
      intro s hm
      cases hp : p s with
      | false =>
          have hw : WhileEval (pureCond p) body s 0 (.term s []) :=
            .condFalse (by simp [pureCond, hp])
          exact ⟨0, .term s [], Nat.zero_le 1, hw, whileEval_to_rotatedEval hw⟩
      | true =>
          cases hb : body s with
          | brk s' tr =>
              have hw : WhileEval (pureCond p) body s 1 (.term s' ([] ++ tr)) :=
                .bodyBreak (by simp [pureCond, hp]) hb
              exact ⟨1, _, Nat.le_refl 1, hw, whileEval_to_rotatedEval hw⟩
          | trap s' tr code =>
              have hw : WhileEval (pureCond p) body s 1 (.fault s' ([] ++ tr) code) :=
                .bodyTrap (by simp [pureCond, hp]) hb
              exact ⟨1, _, Nat.le_refl 1, hw, whileEval_to_rotatedEval hw⟩
          | cont s' tr =>
              have hlt := hdec s s' tr hp hb
              omega
  | succ m ih =>
      intro s hm
      cases hp : p s with
      | false =>
          have hw : WhileEval (pureCond p) body s 0 (.term s []) :=
            .condFalse (by simp [pureCond, hp])
          exact ⟨0, .term s [], Nat.zero_le _, hw, whileEval_to_rotatedEval hw⟩
      | true =>
          cases hb : body s with
          | brk s' tr =>
              have hw : WhileEval (pureCond p) body s 1 (.term s' ([] ++ tr)) :=
                .bodyBreak (by simp [pureCond, hp]) hb
              exact ⟨1, _, by omega, hw, whileEval_to_rotatedEval hw⟩
          | trap s' tr code =>
              have hw : WhileEval (pureCond p) body s 1 (.fault s' ([] ++ tr) code) :=
                .bodyTrap (by simp [pureCond, hp]) hb
              exact ⟨1, _, by omega, hw, whileEval_to_rotatedEval hw⟩
          | cont s' tr =>
              have hlt := hdec s s' tr hp hb
              obtain ⟨k, out, hk, hw', _⟩ := ih s' (by omega)
              have hw : WhileEval (pureCond p) body s (k + 1) (prependTrace ([] ++ tr) out) :=
                .bodyCont (by simp [pureCond, hp]) hb hw'
              exact ⟨k + 1, _, by omega, hw, whileEval_to_rotatedEval hw⟩

/-! ## Section 6: Counted Arithmetic Loop Closed-Form Parity -/

/-- State for a counted accumulation loop: `while (i < n) { acc += i; i += 1; }`. -/
structure CountState where
  i   : Nat
  n   : Nat
  acc : Nat
  deriving DecidableEq, Repr

def countCond (st : CountState) : Bool := decide (st.i < st.n)

def countBody (st : CountState) : BodyOutcome CountState Nat :=
  .cont { st with i := st.i + 1, acc := st.acc + st.i } [st.i]

/-- Closed-form sum of integers `[i, i + k)`. -/
def rangeSum : Nat → Nat → Nat
  | _, 0     => 0
  | i, k + 1 => i + rangeSum (i + 1) k

/-- Closed-form event trace `[i, i + 1, ..., i + k - 1]`. -/
def rangeTrace : Nat → Nat → List Nat
  | _, 0     => []
  | i, k + 1 => i :: rangeTrace (i + 1) k

/-- Closed-form arithmetic identity: `2 * rangeSum 0 n + n = n * n`. -/
theorem two_mul_rangeSum_zero (n : Nat) :
    2 * rangeSum 0 n + n = n * n := by
  have hgen : ∀ k i, 2 * rangeSum i k = k * (2 * i + k - 1) := by
    intro k
    induction k with
    | zero => intro i; simp [rangeSum]
    | succ k ih =>
        intro i
        simp only [rangeSum]
        have hk := ih (i + 1)
        cases k with
        | zero => simp [rangeSum]
        | succ k' =>
            have h1 : 2 * (i + 1) + (k' + 1) - 1 = 2 * i + k' + 2 := by omega
            have h2 : 2 * i + (k' + 1 + 1) - 1 = 2 * i + k' + 1 := by omega
            rw [h1] at hk
            rw [h2]
            have hmul1 : (k' + 1) * (2 * i + k' + 2) = (k' + 1) * (2 * i + k' + 1) + (k' + 1) := by
              rw [Nat.mul_succ]
            have hmul2 : (k' + 1 + 1) * (2 * i + k' + 1) = (k' + 1) * (2 * i + k' + 1) + (2 * i + k' + 1) := by
              rw [Nat.succ_mul]
            omega
  cases n with
  | zero => simp [rangeSum]
  | succ n' =>
      have h := hgen (n' + 1) 0
      have hsub : 2 * 0 + (n' + 1) - 1 = n' := by omega
      rw [hsub] at h
      have hmul : (n' + 1) * (n' + 1) = (n' + 1) * n' + (n' + 1) := by
        rw [Nat.mul_succ]
      omega

/-- Exact inductive closed-form execution of `countBody` for both `WhileEval` and `RotatedEval`. -/
theorem countLoop_closed_form (k i acc : Nat) :
    WhileEval (pureCond countCond) countBody ⟨i, i + k, acc⟩ k
      (.term ⟨i + k, i + k, acc + rangeSum i k⟩ (rangeTrace i k)) ∧
    RotatedEval (pureCond countCond) countBody ⟨i, i + k, acc⟩ k
      (.term ⟨i + k, i + k, acc + rangeSum i k⟩ (rangeTrace i k)) := by
  have hw : WhileEval (pureCond countCond) countBody ⟨i, i + k, acc⟩ k
      (.term ⟨i + k, i + k, acc + rangeSum i k⟩ (rangeTrace i k)) := by
    induction k generalizing i acc with
    | zero =>
        simp only [Nat.add_zero, rangeSum, rangeTrace]
        exact .condFalse (by simp [pureCond, countCond])
    | succ k ih =>
        have hlt : countCond ⟨i, i + (k + 1), acc⟩ = true := by
          simp [countCond]
        have heq1 : i + (k + 1) = (i + 1) + k := by omega
        have hsub := ih (i + 1) (acc + i)
        rw [← heq1] at hsub
        have hcond : pureCond (Ev := Nat) countCond ⟨i, i + (k + 1), acc⟩ =
            .ok true ⟨i, i + (k + 1), acc⟩ [] := by
          simp [pureCond, hlt]
        have hstep := WhileEval.bodyCont hcond (hb := rfl) hsub
        simpa [prependTrace, rangeSum, rangeTrace, Nat.add_assoc] using hstep
  exact ⟨hw, whileEval_to_rotatedEval hw⟩

/-! ## Section 7: Positive Witnesses & Negative-Control Counterexample Theorems -/

/-- Positive Witness 1: 0-trip counted loop (`i = 5, n = 5`) produces identical empty trace. -/
theorem pos_zero_trip_parity :
    WhileEval (pureCond countCond) countBody ⟨5, 5, 42⟩ 0 (.term ⟨5, 5, 42⟩ []) ∧
    RotatedEval (pureCond countCond) countBody ⟨5, 5, 42⟩ 0 (.term ⟨5, 5, 42⟩ []) := by
  simpa [rangeSum, rangeTrace] using countLoop_closed_form 0 5 42

/-- Positive Witness 2: 4-trip counted loop (`i = 0, n = 4`) sums `0 + 1 + 2 + 3 = 6`. -/
theorem pos_four_trip_parity :
    WhileEval (pureCond countCond) countBody ⟨0, 4, 0⟩ 4 (.term ⟨4, 4, 6⟩ [0, 1, 2, 3]) ∧
    RotatedEval (pureCond countCond) countBody ⟨0, 4, 0⟩ 4 (.term ⟨4, 4, 6⟩ [0, 1, 2, 3]) := by
  simpa [rangeSum, rangeTrace] using countLoop_closed_form 4 0 0

/-- Positive Witness 3: Early `break` on iteration 2 matches exactly between top & bottom test. -/
def brkBody (x : Nat) : BodyOutcome Nat Nat :=
  if x == 1 then .brk (x + 10) [x] else .cont (x + 1) [x]

theorem pos_early_break_parity :
    WhileEval (pureCond (fun x => decide (x < 5))) brkBody 0 2 (.term 11 [0, 1]) ∧
    RotatedEval (pureCond (fun x => decide (x < 5))) brkBody 0 2 (.term 11 [0, 1]) := by
  have hw : WhileEval (pureCond (fun x => decide (x < 5))) brkBody 0 2 (.term 11 [0, 1]) := by
    have hc1 : pureCond (Ev := Nat) (fun x => decide (x < 5)) 1 = .ok true 1 [] := rfl
    have hb1 : brkBody 1 = .brk 11 [1] := rfl
    have h1 : WhileEval (pureCond (fun x => decide (x < 5))) brkBody 1 1 (.term 11 ([] ++ [1])) :=
      .bodyBreak hc1 hb1
    have hc0 : pureCond (Ev := Nat) (fun x => decide (x < 5)) 0 = .ok true 0 [] := rfl
    have hb0 : brkBody 0 = .cont 1 [0] := rfl
    have h0 := WhileEval.bodyCont hc0 hb0 h1
    simpa [prependTrace] using h0
  exact ⟨hw, whileEval_to_rotatedEval hw⟩

/-- Positive Witness 4: Body trap on iteration 2 matches exactly between top & bottom test. -/
def trapBody (x : Nat) : BodyOutcome Nat Nat :=
  if x == 1 then .trap x [x] 77 else .cont (x + 1) [x]

theorem pos_body_trap_parity :
    WhileEval (pureCond (fun x => decide (x < 5))) trapBody 0 2 (.fault 1 [0, 1] 77) ∧
    RotatedEval (pureCond (fun x => decide (x < 5))) trapBody 0 2 (.fault 1 [0, 1] 77) := by
  have hw : WhileEval (pureCond (fun x => decide (x < 5))) trapBody 0 2 (.fault 1 [0, 1] 77) := by
    have hc1 : pureCond (Ev := Nat) (fun x => decide (x < 5)) 1 = .ok true 1 [] := rfl
    have hb1 : trapBody 1 = .trap 1 [1] 77 := rfl
    have h1 : WhileEval (pureCond (fun x => decide (x < 5))) trapBody 1 1 (.fault 1 ([] ++ [1]) 77) :=
      .bodyTrap hc1 hb1
    have hc0 : pureCond (Ev := Nat) (fun x => decide (x < 5)) 0 = .ok true 0 [] := rfl
    have hb0 : trapBody 0 = .cont 1 [0] := rfl
    have h0 := WhileEval.bodyCont hc0 hb0 h1
    simpa [prependTrace] using h0
  exact ⟨hw, whileEval_to_rotatedEval hw⟩

/-! ### Negative Controls: Soundness Breaks When Any Precondition Is Violated -/

/-- Events for effectful-condition counterexamples. -/
inductive EffEv where
  | condTick
  | bodyTick
  deriving DecidableEq, Repr

/-- Effectful condition: increments state `s` and emits `EffEv.condTick`;
    returns `true` iff `s == 0` before incrementing. -/
def effectfulCond (s : Nat) : CondOutcome Nat EffEv :=
  .ok (s == 0) (s + 1) [.condTick]

/-- Simple body: increments state by 10 and emits `EffEv.bodyTick`. -/
def effBody (s : Nat) : BodyOutcome Nat EffEv :=
  .cont (s + 10) [.bodyTick]

/-- **Negative Control 1**: `effectfulCond` violates `CondPureTotal` (both mutates state & logs). -/
theorem neg_effectfulCond_not_pureTotal : ¬ CondPureTotal effectfulCond := by
  intro hp
  obtain ⟨b, hb⟩ := hp 0
  simp [effectfulCond] at hb

/-- **Negative Control 2**: When `cond` has side effects, guarded-header duplication
    `if (cond) { while (cond) { body } }` (which `whileEval_iff_guardedWhileEval` proved sound
    for pure total `cond`) BREAKS both final state, iteration count, and observable trace!
    - `WhileEval` executes 1 body iteration -> `.term 12 [.condTick, .bodyTick, .condTick]`
    - `GuardedWhileEval` executes 0 body iterations -> `.term 2 [.condTick, .condTick]`. -/
theorem neg_effectfulCond_breaks_guarded_header :
    WhileEval effectfulCond effBody 0 1 (.term 12 [.condTick, .bodyTick, .condTick]) ∧
    GuardedWhileEval effectfulCond effBody 0 0 (.term 2 [.condTick, .condTick]) ∧
    ¬ GuardedWhileEval effectfulCond effBody 0 1 (.term 12 [.condTick, .bodyTick, .condTick]) := by
  have hw : WhileEval effectfulCond effBody 0 1 (.term 12 [.condTick, .bodyTick, .condTick]) := by
    have h1 : WhileEval effectfulCond effBody 11 0 (.term 12 [.condTick]) :=
      .condFalse (by rfl)
    have hc0 : effectfulCond 0 = .ok true 1 [.condTick] := rfl
    have hb0 : effBody 1 = .cont 11 [.bodyTick] := rfl
    have h0 := WhileEval.bodyCont hc0 hb0 h1
    simpa [prependTrace] using h0
  have hg : GuardedWhileEval effectfulCond effBody 0 0 (.term 2 [.condTick, .condTick]) := by
    have h1 : WhileEval effectfulCond effBody 1 0 (.term 2 [.condTick]) :=
      .condFalse (by rfl)
    have hc0 : effectfulCond 0 = .ok true 1 [.condTick] := rfl
    have h0 := GuardedWhileEval.guardTrue hc0 h1
    simpa [prependTrace] using h0
  have hneg : ¬ GuardedWhileEval effectfulCond effBody 0 1
      (.term 12 [.condTick, .bodyTick, .condTick]) := by
    intro hbad
    obtain ⟨hk, _⟩ := guardedWhileEval_deterministic hg hbad
    cases hk
  exact ⟨hw, hg, hneg⟩

/-- **Negative Control 3**: Hoisting/caching `cond` across loop rotation
    (`let c = cond(s); if c then do { body } while c`) diverges on a terminating loop
    whenever `body` mutates state read by `cond`! -/
def evalHoistedFlagFuel {σ Ev : Type} (p : σ → Bool) (body : σ → BodyOutcome σ Ev)
    (n : Nat) (s : σ) : Outcome σ Ev :=
  match n with
  | 0 => .outOfFuel s []
  | n' + 1 =>
      if p s then
        evalDoWhileFuel (fun _ => true) body (n' + 1) s
      else
        .term s []

theorem neg_hoisted_flag_diverges_on_terminating_loop :
    evalWhileFuel (fun x => decide (x == 0)) (fun x => BodyOutcome.cont (x + 1) [x]) 2 0 =
      .term 1 [0] ∧
    ∀ n, ∃ s' tr,
      evalHoistedFlagFuel (fun x => decide (x == 0)) (fun x => BodyOutcome.cont (x + 1) [x]) n 0 =
        .outOfFuel s' tr := by
  constructor
  · rfl
  · intro n
    cases n with
    | zero => exact ⟨0, [], rfl⟩
    | succ n =>
        simp only [evalHoistedFlagFuel, beq_self_eq_true, decide_true, ↓reduceIte]
        have hloop : ∀ m s, ∃ sf tr,
            evalDoWhileFuel (fun _ => true) (fun x => BodyOutcome.cont (x + 1) [x]) m s =
              .outOfFuel sf tr := by
          intro m
          induction m with
          | zero => intro s; exact ⟨s, [], rfl⟩
          | succ m ih =>
              intro s
              obtain ⟨sf, tr, hrec⟩ := ih (s + 1)
              exact ⟨sf, s :: tr, by simp [evalDoWhileFuel, hrec, prependTrace]⟩
        exact hloop (n + 1) 0

/-- **Negative Control 4**: Unguarded bottom-test rotation (`do { body } while (cond)` without
    entry guard `if (cond)`) is UNSOUND on 0-trip loops: `while` produces `.term 5 []`,
    whereas unguarded `do-while` executes `body` once and produces `.term 6 [5]`. -/
theorem neg_unguarded_doWhile_unsound_zero_trip :
    WhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x]) 5 0 (.term 5 []) ∧
    DoWhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x]) 5 1 (.term 6 [5]) ∧
    ¬ DoWhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x]) 5 0 (.term 5 []) := by
  have hw : WhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x])
      5 0 (.term 5 []) := .condFalse (by rfl)
  have hdo : DoWhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x])
      5 1 (.term 6 [5]) := by
    have h : DoWhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x])
        5 1 (.term 6 ([5] ++ [])) :=
      DoWhileEval.condFalse (s' := 6) (s'' := 6) (trb := [5]) (trc := []) rfl rfl
    simpa using h
  have hneg : ¬ DoWhileEval (pureCond (fun x => decide (x < 5))) (fun x => .cont (x + 1) [x])
      5 0 (.term 5 []) := by
    intro hbad
    cases hbad
  exact ⟨hw, hdo, hneg⟩

/-- **Negative Control 5**: Unguarded bottom-test rotation on a 0-trip loop whose body traps
    on the initial state converts safe normal termination into a runtime fault! -/
theorem neg_unguarded_doWhile_spurious_trap :
    WhileEval (pureCond (fun x => decide (x > 0)))
      (fun x => if x == 0 then .trap x [] 99 else .cont (x - 1) [x]) 0 0 (.term 0 []) ∧
    DoWhileEval (pureCond (fun x => decide (x > 0)))
      (fun x => if x == 0 then .trap x [] 99 else .cont (x - 1) [x]) 0 1 (.fault 0 [] 99) := by
  exact ⟨.condFalse (by rfl), .bodyTrap (by rfl)⟩

/-- **Negative Control 6**: Partial (trapping) condition evaluated at a broken latch that does
    not bypass `cond` after `break` converts normal `break` termination into a runtime fault! -/
def partialCond (x : Nat) : CondOutcome Nat Nat :=
  if x == 99 then .fault x [] 404 else .ok (x < 5) x []

/-- Broken latch semantics that mistakenly evaluates `cond` even after `body` returns `.brk`. -/
inductive BrokenLatchEval (cond : Nat → CondOutcome Nat Nat) (body : Nat → BodyOutcome Nat Nat) :
    Nat → Outcome Nat Nat → Prop where
  | breakChecksCond {s s' s'' : Nat} {trc trb trc2 : List Nat} {code : Nat}
      (hc1 : cond s = .ok true s' trc)
      (hb : body s' = .brk s'' trb)
      (hc2 : cond s'' = .fault s'' trc2 code) :
      BrokenLatchEval cond body s (.fault s'' (trc ++ trb ++ trc2) code)

theorem neg_partial_cond_not_pureTotal_and_spurious_fault :
    ¬ CondPureTotal partialCond ∧
    WhileEval partialCond (fun _ => .brk 99 [1]) 0 1 (.term 99 [1]) ∧
    BrokenLatchEval partialCond (fun _ => .brk 99 [1]) 0 (.fault 99 [1] 404) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    obtain ⟨b, hb⟩ := hp 99
    simp [partialCond] at hb
  · have h : WhileEval partialCond (fun _ => .brk 99 [1]) 0 1 (.term 99 ([] ++ [1])) :=
      WhileEval.bodyBreak (s' := 0) (s'' := 99) (trc := []) (trb := [1]) rfl rfl
    simpa using h
  · have h : BrokenLatchEval partialCond (fun _ => .brk 99 [1]) 0 (.fault 99 ([] ++ [1] ++ []) 404) :=
      BrokenLatchEval.breakChecksCond (s' := 0) (s'' := 99) (trc := []) (trb := [1]) (trc2 := []) rfl rfl rfl
    simpa using h

end ZedVerify.PillLoopRotateBottomTestSound
