/-
  Stage1S36S43LoopUpdateConstRangeSound.lean
  Zero-trust Lean 4.36.0 formal soundness proof for CLAUDE_AUDIT S36 and S43:

  Part 1: Exact 64-bit signed integer arithmetic (`I64_MIN`, `I64_MAX`, `inI64`),
          overflow-checked arithmetic (`checkedAdd`, `checkedSub`, `checkedNeg`,
          `checkedMul`, `checkedDiv`, `checkedMod`, `checkedPow`), and integer
          interval lattice (`Iv`, `mem`, `subsumed`, `join`, `isect`).
  Part 2: Overflow-safe expression & interval evaluation (`evalBinIvNoOverflow`,
          `evalExprIvNoOverflow`), exact rejection of `INT64_MAX + n` overflow,
          and condition narrowing (`narrowCond`).
  Part 3: CLAUDE_AUDIT S36 — Sound typed loop-variable range verification walking
          ALL nested primed updates across `if`, `match`, blocks, and tuple
          destructuring (`checkUpdStmts`, `verifyTypedLoopVar`), with multi-step
          inductive invariance and `INT64_MAX + n` overflow rejection.
  Part 4: CLAUDE_AUDIT S36 — Sound unannotated loop-variable monotone analysis
          walking all nested updates (`analyzeMonoStmts`, `loopVarMonotoneIv`),
          rejecting non-monotone jumps (mixed inc/dec, arbitrary resets, opaque
          updates) to `Iv.top`.
  Part 5: CLAUDE_AUDIT S43 — Cross-module compile-time constant range bound
          evaluation (`evalConstCrossMod`, `RangeBoundEval`, `resolveRangeMeta`),
          strict separation of `#unbounded` vs `#invalidBound`, cycle-safe fuel
          termination, and non-empty range enforcement.
  Part 6: CLAUDE_AUDIT S43 — Imported parameter bound preservation across module
          boundaries (`resolveImportedParamBounds`, `checkCrossModCall`), immune
          to caller-side constant shadowing or omission.
  Part 7: CLAUDE_AUDIT S43 — Canonical builtin contract name resolution
          (`ContractBuiltin`, `canonicalContractBuiltin`, `checkContractAnnotNames`)
          for `@require`/`@requires`/`@ensure`/`@ensures`.
  Part 8: Constructive negative-control counterexamples for buggy variants and
          the Master End-to-End S36 + S43 Soundness Theorem.

  Standalone zero-trust Lean 4.36.0 proof (Core Init only, zero imports, zero axioms).
-/

namespace ZedVerify.Stage1S36S43LoopUpdateConstRangeSound

/-! ============================================================================
    PART 1: EXACT 64-BIT SIGNED INTEGER ARITHMETIC & INTERVAL LATTICE
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Predicate stating that a mathematical integer fits in signed 64-bit range. -/
def inI64 (v : Int) : Prop := I64_MIN ≤ v ∧ v ≤ I64_MAX

/-- Decidable check for `inI64`. -/
def inI64Bool (v : Int) : Bool := decide (I64_MIN ≤ v) && decide (v ≤ I64_MAX)

theorem inI64Bool_iff (v : Int) : inI64Bool v = true ↔ inI64 v := by
  unfold inI64Bool inI64
  simp [Bool.and_eq_true, decide_eq_true_eq]

theorem i64_bounds_valid : I64_MIN < 0 ∧ 0 < I64_MAX ∧ I64_MIN < I64_MAX := by
  unfold I64_MIN I64_MAX
  omega

/-- Overflow-checked signed 64-bit addition (mirrors `checked_add` in `static_range_const.zed`). -/
def checkedAdd (a b : Int) : Option Int :=
  if inI64Bool (a + b) then some (a + b) else none

/-- Overflow-checked signed 64-bit subtraction. -/
def checkedSub (a b : Int) : Option Int :=
  if inI64Bool (a - b) then some (a - b) else none

/-- Overflow-checked signed 64-bit negation (rejects `-I64_MIN`). -/
def checkedNeg (a : Int) : Option Int :=
  if inI64Bool (-a) then some (-a) else none

/-- Overflow-checked signed 64-bit multiplication. -/
def checkedMul (a b : Int) : Option Int :=
  if inI64Bool (a * b) then some (a * b) else none

/-- Overflow-checked signed 64-bit truncated integer division (rejects `/ 0` and `I64_MIN / -1`). -/
def checkedDiv (a b : Int) : Option Int :=
  if b == 0 then none
  else if a == I64_MIN && b == -1 then none
  else if inI64Bool (a / b) then some (a / b) else none

/-- Overflow-checked signed 64-bit remainder (rejects `% 0` and `I64_MIN % -1`). -/
def checkedMod (a b : Int) : Option Int :=
  if b == 0 then none
  else if a == I64_MIN && b == -1 then none
  else if inI64Bool (a % b) then some (a % b) else none

/-- Fuel-bounded overflow-checked integer exponentiation (`exp ∈ [0, 63]`). -/
def checkedPowAux (base : Int) (acc : Int) : Nat → Option Int
  | 0 => if inI64Bool acc then some acc else none
  | k + 1 =>
    match checkedMul acc base with
    | none => none
    | some next => checkedPowAux base next k

def checkedPow (base exp : Int) : Option Int :=
  if exp < 0 || exp > 63 then none
  else checkedPowAux base 1 exp.toNat

theorem checkedAdd_sound {a b r : Int} (h : checkedAdd a b = some r) :
    r = a + b ∧ inI64 r := by
  unfold checkedAdd at h
  split at h
  · rename_i hok
    cases h
    exact ⟨rfl, (inI64Bool_iff _).mp hok⟩
  · cases h

theorem checkedAdd_complete {a b : Int} (h : inI64 (a + b)) :
    checkedAdd a b = some (a + b) := by
  unfold checkedAdd
  have hok : inI64Bool (a + b) = true := (inI64Bool_iff _).mpr h
  simp [hok]

/-- Exact S36 overflow witness: `I64_MAX + n` ALWAYS overflows signed 64-bit integer for any `n > 0`. -/
theorem checkedAdd_overflow_max_pos {n : Int} (hn : 0 < n) :
    checkedAdd I64_MAX n = none := by
  unfold checkedAdd
  have hnot : ¬ inI64 (I64_MAX + n) := by
    unfold inI64 I64_MAX
    omega
  have hfalse : inI64Bool (I64_MAX + n) = false := by
    cases h : inI64Bool (I64_MAX + n)
    · rfl
    · exact absurd ((inI64Bool_iff _).mp h) hnot
  simp [hfalse]

theorem checkedAdd_underflow_min_neg {n : Int} (hn : n < 0) :
    checkedAdd I64_MIN n = none := by
  unfold checkedAdd
  have hnot : ¬ inI64 (I64_MIN + n) := by
    unfold inI64 I64_MIN
    omega
  have hfalse : inI64Bool (I64_MIN + n) = false := by
    cases h : inI64Bool (I64_MIN + n)
    · rfl
    · exact absurd ((inI64Bool_iff _).mp h) hnot
  simp [hfalse]

theorem checkedSub_sound {a b r : Int} (h : checkedSub a b = some r) :
    r = a - b ∧ inI64 r := by
  unfold checkedSub at h
  split at h
  · rename_i hok
    cases h
    exact ⟨rfl, (inI64Bool_iff _).mp hok⟩
  · cases h

theorem checkedNeg_sound {a r : Int} (h : checkedNeg a = some r) :
    r = -a ∧ inI64 r := by
  unfold checkedNeg at h
  split at h
  · rename_i hok
    cases h
    exact ⟨rfl, (inI64Bool_iff _).mp hok⟩
  · cases h

theorem checkedNeg_min_none : checkedNeg I64_MIN = none := by
  decide

theorem checkedMul_sound {a b r : Int} (h : checkedMul a b = some r) :
    r = a * b ∧ inI64 r := by
  unfold checkedMul at h
  split at h
  · rename_i hok
    cases h
    exact ⟨rfl, (inI64Bool_iff _).mp hok⟩
  · cases h

theorem checkedDiv_sound {a b r : Int} (h : checkedDiv a b = some r) :
    b ≠ 0 ∧ r = a / b ∧ inI64 r := by
  unfold checkedDiv at h
  split at h
  · cases h
  · rename_i hne0
    have hb0 : b ≠ 0 := by
      intro heq
      subst heq
      simp at hne0
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        exact ⟨hb0, rfl, (inI64Bool_iff _).mp hok⟩
      · cases h

theorem checkedDiv_zero_none (a : Int) : checkedDiv a 0 = none := by
  simp [checkedDiv]

theorem checkedDiv_min_neg1_none : checkedDiv I64_MIN (-1) = none := by
  decide

theorem checkedMod_sound {a b r : Int} (h : checkedMod a b = some r) :
    b ≠ 0 ∧ r = a % b ∧ inI64 r := by
  unfold checkedMod at h
  split at h
  · cases h
  · rename_i hne0
    have hb0 : b ≠ 0 := by
      intro heq
      subst heq
      simp at hne0
    split at h
    · cases h
    · split at h
      · rename_i hok
        cases h
        exact ⟨hb0, rfl, (inI64Bool_iff _).mp hok⟩
      · cases h

theorem checkedPowAux_inI64 (base acc : Int) (k : Nat) {r : Int}
    (h : checkedPowAux base acc k = some r) : inI64 r := by
  induction k generalizing acc with
  | zero =>
    unfold checkedPowAux at h
    split at h
    · rename_i hok
      cases h
      exact (inI64Bool_iff _).mp hok
    · cases h
  | succ k ih =>
    unfold checkedPowAux at h
    cases hm : checkedMul acc base with
    | none => simp [hm] at h
    | some next =>
      simp [hm] at h
      exact ih next h

theorem checkedPow_inI64 {base exp r : Int} (h : checkedPow base exp = some r) : inI64 r := by
  unfold checkedPow at h
  split at h
  · cases h
  · exact checkedPowAux_inI64 base 1 exp.toNat h

/-- Closed integer interval `[lo, hi]` with optional endpoints (`none` = unbounded). -/
structure Iv where
  lo : Option Int
  hi : Option Int
  deriving DecidableEq, Repr

namespace Iv

def top : Iv := { lo := none, hi := none }
def closed (l h : Int) : Iv := { lo := some l, hi := some h }
def singleton (v : Int) : Iv := closed v v
def lower (l : Int) : Iv := { lo := some l, hi := none }
def upper (h : Int) : Iv := { lo := none, hi := some h }
def i64Full : Iv := closed I64_MIN I64_MAX

/-- Concrete membership predicate `v ∈ iv`. -/
def mem (iv : Iv) (v : Int) : Prop :=
  (∀ l, iv.lo = some l → l ≤ v) ∧ (∀ h, iv.hi = some h → v ≤ h)

/-- Boolean subsumption check `sub ⊆ sup`. -/
def subsumed (sub sup : Iv) : Bool :=
  (match sup.lo, sub.lo with
   | none, _ => true
   | some l2, some l1 => decide (l2 ≤ l1)
   | some _, none => false) &&
  (match sup.hi, sub.hi with
   | none, _ => true
   | some h2, some h1 => decide (h1 ≤ h2)
   | some _, none => false)

def maxOpt (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (if x ≤ y then y else x)

def minOpt (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (if x ≤ y then x else y)

def joinLo (a b : Option Int) : Option Int :=
  match a, b with
  | some x, some y => some (if x ≤ y then x else y)
  | _, _ => none

def joinHi (a b : Option Int) : Option Int :=
  match a, b with
  | some x, some y => some (if x ≤ y then y else x)
  | _, _ => none

/-- Interval intersection (`a ∩ b`). -/
def isect (a b : Iv) : Iv := { lo := maxOpt a.lo b.lo, hi := minOpt a.hi b.hi }

/-- Interval hull / join (`a ⊔ b`). -/
def join (a b : Iv) : Iv := { lo := joinLo a.lo b.lo, hi := joinHi a.hi b.hi }

theorem mem_top (v : Int) : top.mem v :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem mem_closed {l h v : Int} (hl : l ≤ v) (hh : v ≤ h) : (closed l h).mem v :=
  ⟨fun _ hx => by cases hx; exact hl, fun _ hx => by cases hx; exact hh⟩

theorem mem_singleton (v : Int) : (singleton v).mem v :=
  mem_closed (Int.le_refl v) (Int.le_refl v)

theorem mem_i64Full {v : Int} (hv : inI64 v) : i64Full.mem v :=
  mem_closed hv.1 hv.2

theorem subsumed_sound {sub sup : Iv} {v : Int}
    (hsub : subsumed sub sup = true) (hv : sub.mem v) : sup.mem v := by
  unfold subsumed at hsub
  simp [Bool.and_eq_true] at hsub
  rcases hsub with ⟨hlo, hhi⟩
  constructor
  · intro l2 hl2
    rw [hl2] at hlo
    cases hsl : sub.lo with
    | none => simp [hsl] at hlo
    | some l1 =>
      simp [hsl] at hlo
      have hv1 : l1 ≤ v := hv.1 l1 hsl
      omega
  · intro h2 hh2
    rw [hh2] at hhi
    cases hsh : sub.hi with
    | none => simp [hsh] at hhi
    | some h1 =>
      simp [hsh] at hhi
      have hv2 : v ≤ h1 := hv.2 h1 hsh
      omega

theorem isect_sound {a b : Iv} {v : Int} (ha : a.mem v) (hb : b.mem v) :
    (isect a b).mem v := by
  constructor
  · intro l hl
    unfold isect maxOpt at hl
    cases hal : a.lo <;> cases hbl : b.lo <;> simp [hal, hbl] at hl
    · subst hl; exact hb.1 _ hbl
    · subst hl; exact ha.1 _ hal
    · subst hl
      have h1 := ha.1 _ hal
      have h2 := hb.1 _ hbl
      split <;> omega
  · intro h hh
    unfold isect minOpt at hh
    cases hah : a.hi <;> cases hbh : b.hi <;> simp [hah, hbh] at hh
    · subst hh; exact hb.2 _ hbh
    · subst hh; exact ha.2 _ hah
    · subst hh
      have h1 := ha.2 _ hah
      have h2 := hb.2 _ hbh
      split <;> omega

theorem join_sound_left {a b : Iv} {v : Int} (ha : a.mem v) : (join a b).mem v := by
  constructor
  · intro l hl
    unfold join joinLo at hl
    cases hal : a.lo <;> cases hbl : b.lo <;> simp [hal, hbl] at hl
    subst hl
    have h1 := ha.1 _ hal
    split <;> omega
  · intro h hh
    unfold join joinHi at hh
    cases hah : a.hi <;> cases hbh : b.hi <;> simp [hah, hbh] at hh
    subst hh
    have h1 := ha.2 _ hah
    split <;> omega

theorem join_sound_right {a b : Iv} {v : Int} (hb : b.mem v) : (join a b).mem v := by
  constructor
  · intro l hl
    unfold join joinLo at hl
    cases hal : a.lo <;> cases hbl : b.lo <;> simp [hal, hbl] at hl
    subst hl
    have h2 := hb.1 _ hbl
    split <;> omega
  · intro h hh
    unfold join joinHi at hh
    cases hah : a.hi <;> cases hbh : b.hi <;> simp [hah, hbh] at hh
    subst hh
    have h2 := hb.2 _ hbh
    split <;> omega

end Iv

/-! ============================================================================
    PART 2: OVERFLOW-SAFE EXPRESSION & INTERVAL EVALUATION + CONDITION NARROWING
    ============================================================================ -/

/-- Binary arithmetic operators in loop update expressions. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Stage-1 integer expressions used in loop updates and call arguments. -/
inductive Expr where
  | lit (v : Int)
  | var (name : String)
  | neg (e : Expr)
  | bin (op : BinOp) (lhs rhs : Expr)
  deriving DecidableEq, Repr

/-- Comparison operators for `if`/`while`/`match where` guards. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr

/-- Boolean guard conditions for path-sensitive narrowing. -/
inductive Cond where
  | cmp (op : CmpOp) (varName : String) (bound : Int)
  | conj (a b : Cond)
  | neg (c : Cond)
  deriving DecidableEq, Repr

/-- Concrete runtime environment mapping variable names to signed 64-bit integers. -/
abbrev CEnv := String → Int

/-- Abstract static range environment mapping variable names to intervals. -/
abbrev AEnv := String → Iv

/-- Update a concrete environment at a single variable. -/
def cenvSet (env : CEnv) (k : String) (v : Int) : CEnv :=
  fun x => if x == k then v else env x

/-- Update an abstract environment at a single variable. -/
def aenvSet (env : AEnv) (k : String) (iv : Iv) : AEnv :=
  fun x => if x == k then iv else env x

/-- Agreement between concrete environment `cenv` and abstract environment `aenv`:
    every variable holds a valid signed 64-bit integer contained in its abstract interval. -/
def envAgrees (cenv : CEnv) (aenv : AEnv) : Prop :=
  ∀ x, inI64 (cenv x) ∧ (aenv x).mem (cenv x)

theorem envAgrees_set {cenv : CEnv} {aenv : AEnv} {k : String} {v : Int} {iv : Iv}
    (hag : envAgrees cenv aenv) (hi64 : inI64 v) (hmem : iv.mem v) :
    envAgrees (cenvSet cenv k v) (aenvSet aenv k iv) := by
  intro x
  unfold cenvSet aenvSet
  by_cases hxk : (x == k) = true
  · simp [hxk]; exact ⟨hi64, hmem⟩
  · simp [hxk]; exact hag x

/-- Exact overflow-checked concrete binary operation (returns `none` on `i64` overflow). -/
def evalBinConcrete : BinOp → Int → Int → Option Int
  | .add, a, b => checkedAdd a b
  | .sub, a, b => checkedSub a b
  | .mul, a, b => checkedMul a b

/-- Exact overflow-checked concrete expression evaluation. -/
def evalExpr (cenv : CEnv) : Expr → Option Int
  | .lit v => if inI64Bool v then some v else none
  | .var x => if inI64Bool (cenv x) then some (cenv x) else none
  | .neg e =>
    match evalExpr cenv e with
    | none => none
    | some v => checkedNeg v
  | .bin op l r =>
    match evalExpr cenv l, evalExpr cenv r with
    | some vl, some vr => evalBinConcrete op vl vr
    | _, _ => none

theorem evalExpr_inI64 {cenv : CEnv} {e : Expr} {v : Int}
    (h : evalExpr cenv e = some v) : inI64 v := by
  induction e generalizing v with
  | lit n =>
    unfold evalExpr at h
    split at h
    · cases h; exact (inI64Bool_iff _).mp ‹_›
    · cases h
  | var x =>
    unfold evalExpr at h
    split at h
    · cases h; exact (inI64Bool_iff _).mp ‹_›
    · cases h
  | neg sub _ =>
    unfold evalExpr at h
    cases h1 : evalExpr cenv sub with
    | none => simp [h1] at h
    | some vs => simp [h1] at h; exact (checkedNeg_sound h).2
  | bin op l r _ _ =>
    unfold evalExpr at h
    cases h1 : evalExpr cenv l <;> cases h2 : evalExpr cenv r <;> simp [h1, h2] at h
    cases op with
    | add => exact (checkedAdd_sound h).2
    | sub => exact (checkedSub_sound h).2
    | mul => exact (checkedMul_sound h).2

/-- Overflow-safe binary interval evaluation: returns `some iv` ONLY when EVERY pair
    `(vl, vr) ∈ l × r` is guaranteed not to overflow signed 64-bit arithmetic!
    Crucially, `I64_MAX + n` (`n > 0`) returns `none` (never silently clamps to `I64_MAX`). -/
def evalBinIvNoOverflow (op : BinOp) (l r : Iv) : Option Iv :=
  match op, l.lo, l.hi, r.lo, r.hi with
  | .add, some llo, some lhi, some rlo, some rhi =>
    match checkedAdd llo rlo, checkedAdd lhi rhi with
    | some nlo, some nhi => some (Iv.closed nlo nhi)
    | _, _ => none
  | .sub, some llo, some lhi, some rlo, some rhi =>
    match checkedSub llo rhi, checkedSub lhi rlo with
    | some nlo, some nhi => some (Iv.closed nlo nhi)
    | _, _ => none
  | .mul, some llo, some lhi, some rlo, some rhi =>
    match checkedMul llo rlo, checkedMul llo rhi, checkedMul lhi rlo, checkedMul lhi rhi with
    | some p1, some p2, some p3, some p4 =>
      let mn := min (min p1 p2) (min p3 p4)
      let mx := max (max p1 p2) (max p3 p4)
      some (Iv.closed mn mx)
    | _, _, _, _ => none
  | _, _, _, _, _ => none

/-- Overflow-safe abstract expression evaluator: returns `some iv` ONLY when the expression
    is provably overflow-free under `aenv` and its value lies in `iv`. -/
def evalExprIvNoOverflow (aenv : AEnv) : Expr → Option Iv
  | .lit v => if inI64Bool v then some (Iv.singleton v) else none
  | .var x =>
    let iv := aenv x
    match iv.lo, iv.hi with
    | some lo, some hi =>
      if inI64Bool lo && inI64Bool hi then some iv else none
    | _, _ => none
  | .neg e =>
    match evalExprIvNoOverflow aenv e with
    | some { lo := some l, hi := some h } =>
      match checkedNeg h, checkedNeg l with
      | some nl, some nh => some (Iv.closed nl nh)
      | _, _ => none
    | _ => none
  | .bin op l r =>
    match evalExprIvNoOverflow aenv l, evalExprIvNoOverflow aenv r with
    | some ivl, some ivr => evalBinIvNoOverflow op ivl ivr
    | _, _ => none

/-- Corner-product sandwich lemma for integers: for `llo ≤ vl ≤ lhi` and `rlo ≤ vr ≤ rhi`,
    `vl * vr` is bounded between the minimum and maximum of the four corner products. -/
theorem mul_corners_bounds {llo lhi rlo rhi vl vr : Int}
    (hl1 : llo ≤ vl) (hl2 : vl ≤ lhi) (hr1 : rlo ≤ vr) (hr2 : vr ≤ rhi) :
    min (min (llo * rlo) (llo * rhi)) (min (lhi * rlo) (lhi * rhi)) ≤ vl * vr ∧
    vl * vr ≤ max (max (llo * rlo) (llo * rhi)) (max (lhi * rlo) (lhi * rhi)) := by
  have step1 : min (llo * vr) (lhi * vr) ≤ vl * vr ∧ vl * vr ≤ max (llo * vr) (lhi * vr) := by
    by_cases hvr : 0 ≤ vr
    · have h1 : llo * vr ≤ vl * vr := Int.mul_le_mul_of_nonneg_right hl1 hvr
      have h2 : vl * vr ≤ lhi * vr := Int.mul_le_mul_of_nonneg_right hl2 hvr
      constructor <;> omega
    · have hvr' : vr ≤ 0 := by omega
      have h1 : lhi * vr ≤ vl * vr := Int.mul_le_mul_of_nonpos_right hl2 hvr'
      have h2 : vl * vr ≤ llo * vr := Int.mul_le_mul_of_nonpos_right hl1 hvr'
      constructor <;> omega
  have stepL : min (llo * rlo) (llo * rhi) ≤ llo * vr ∧ llo * vr ≤ max (llo * rlo) (llo * rhi) := by
    by_cases hllo : 0 ≤ llo
    · have h1 : llo * rlo ≤ llo * vr := Int.mul_le_mul_of_nonneg_left hr1 hllo
      have h2 : llo * vr ≤ llo * rhi := Int.mul_le_mul_of_nonneg_left hr2 hllo
      constructor <;> omega
    · have hllo' : llo ≤ 0 := by omega
      have h1 : llo * rhi ≤ llo * vr := Int.mul_le_mul_of_nonpos_left hllo' hr2
      have h2 : llo * vr ≤ llo * rlo := Int.mul_le_mul_of_nonpos_left hllo' hr1
      constructor <;> omega
  have stepH : min (lhi * rlo) (lhi * rhi) ≤ lhi * vr ∧ lhi * vr ≤ max (lhi * rlo) (lhi * rhi) := by
    by_cases hlhi : 0 ≤ lhi
    · have h1 : lhi * rlo ≤ lhi * vr := Int.mul_le_mul_of_nonneg_left hr1 hlhi
      have h2 : lhi * vr ≤ lhi * rhi := Int.mul_le_mul_of_nonneg_left hr2 hlhi
      constructor <;> omega
    · have hlhi' : lhi ≤ 0 := by omega
      have h1 : lhi * rhi ≤ lhi * vr := Int.mul_le_mul_of_nonpos_left hlhi' hr2
      have h2 : lhi * vr ≤ lhi * rlo := Int.mul_le_mul_of_nonpos_left hlhi' hr1
      constructor <;> omega
  omega

/-- Soundness of overflow-safe binary interval evaluation: if `evalBinIvNoOverflow` succeeds,
    then the concrete `i64` operation CANNOT overflow and its result lies in `iv`. -/
theorem evalBinIvNoOverflow_sound {op : BinOp} {l r iv : Iv} {vl vr : Int}
    (hev : evalBinIvNoOverflow op l r = some iv)
    (hl : l.mem vl) (hr : r.mem vr) :
    ∃ v, evalBinConcrete op vl vr = some v ∧ inI64 v ∧ iv.mem v := by
  cases op with
  | add =>
    unfold evalBinIvNoOverflow at hev
    cases hll : l.lo <;> cases hlh : l.hi <;> cases hrl : r.lo <;> cases hrh : r.hi <;>
      simp [hll, hlh, hrl, hrh] at hev
    rename_i llo lhi rlo rhi
    cases h1 : checkedAdd llo rlo <;> cases h2 : checkedAdd lhi rhi <;>
      simp [h1, h2] at hev
    rename_i nlo nhi
    subst hev
    have ⟨hnlo, hi64lo⟩ := checkedAdd_sound h1
    have ⟨hnhi, hi64hi⟩ := checkedAdd_sound h2
    have hvl1 := hl.1 llo hll; have hvl2 := hl.2 lhi hlh
    have hvr1 := hr.1 rlo hrl; have hvr2 := hr.2 rhi hrh
    have hsum_i64 : inI64 (vl + vr) := by
      unfold inI64 at hi64lo hi64hi ⊢
      omega
    refine ⟨vl + vr, checkedAdd_complete hsum_i64, hsum_i64, ?_⟩
    exact Iv.mem_closed (by omega) (by omega)
  | sub =>
    unfold evalBinIvNoOverflow at hev
    cases hll : l.lo <;> cases hlh : l.hi <;> cases hrl : r.lo <;> cases hrh : r.hi <;>
      simp [hll, hlh, hrl, hrh] at hev
    rename_i llo lhi rlo rhi
    cases h1 : checkedSub llo rhi <;> cases h2 : checkedSub lhi rlo <;>
      simp [h1, h2] at hev
    rename_i nlo nhi
    subst hev
    have ⟨hnlo, hi64lo⟩ := checkedSub_sound h1
    have ⟨hnhi, hi64hi⟩ := checkedSub_sound h2
    have hvl1 := hl.1 llo hll; have hvl2 := hl.2 lhi hlh
    have hvr1 := hr.1 rlo hrl; have hvr2 := hr.2 rhi hrh
    have hsub_i64 : inI64 (vl - vr) := by
      unfold inI64 at hi64lo hi64hi ⊢
      omega
    have hcs : checkedSub vl vr = some (vl - vr) := by
      unfold checkedSub
      have hok := (inI64Bool_iff (vl - vr)).mpr hsub_i64
      simp [hok]
    refine ⟨vl - vr, hcs, hsub_i64, ?_⟩
    exact Iv.mem_closed (by omega) (by omega)
  | mul =>
    unfold evalBinIvNoOverflow at hev
    cases hll : l.lo <;> cases hlh : l.hi <;> cases hrl : r.lo <;> cases hrh : r.hi <;>
      simp [hll, hlh, hrl, hrh] at hev
    rename_i llo lhi rlo rhi
    cases h1 : checkedMul llo rlo <;> cases h2 : checkedMul llo rhi <;>
      cases h3 : checkedMul lhi rlo <;> cases h4 : checkedMul lhi rhi <;>
      simp [h1, h2, h3, h4] at hev
    rename_i p1 p2 p3 p4
    subst hev
    have ⟨hp1, hi1⟩ := checkedMul_sound h1
    have ⟨hp2, hi2⟩ := checkedMul_sound h2
    have ⟨hp3, hi3⟩ := checkedMul_sound h3
    have ⟨hp4, hi4⟩ := checkedMul_sound h4
    have hvl1 := hl.1 llo hll; have hvl2 := hl.2 lhi hlh
    have hvr1 := hr.1 rlo hrl; have hvr2 := hr.2 rhi hrh
    have ⟨hmin, hmax⟩ := mul_corners_bounds hvl1 hvl2 hvr1 hvr2
    have hmul_i64 : inI64 (vl * vr) := by
      unfold inI64 at hi1 hi2 hi3 hi4 ⊢
      omega
    have hcm : checkedMul vl vr = some (vl * vr) := by
      unfold checkedMul
      have hok := (inI64Bool_iff (vl * vr)).mpr hmul_i64
      simp [hok]
    refine ⟨vl * vr, hcm, hmul_i64, ?_⟩
    exact Iv.mem_closed (by omega) (by omega)

/-- S36 overflow rejection: `evalBinIvNoOverflow` rejects `[lo, I64_MAX] + [n, n]` for any `n > 0`. -/
theorem evalBinIvNoOverflow_rejects_max_plus_pos (lo n : Int) (hn : 0 < n) :
    evalBinIvNoOverflow .add (Iv.closed lo I64_MAX) (Iv.singleton n) = none := by
  unfold evalBinIvNoOverflow Iv.singleton Iv.closed
  dsimp only
  rw [checkedAdd_overflow_max_pos hn]
  cases checkedAdd lo n <;> rfl

/-- Structural soundness of `evalExprIvNoOverflow`: every statically accepted expression
    evaluates without `i64` overflow to a value inside the computed interval. -/
theorem evalExprIvNoOverflow_sound {cenv : CEnv} {aenv : AEnv} (hag : envAgrees cenv aenv) :
    ∀ {e : Expr} {iv : Iv}, evalExprIvNoOverflow aenv e = some iv →
      ∃ v, evalExpr cenv e = some v ∧ inI64 v ∧ iv.mem v := by
  intro e
  induction e with
  | lit n =>
    intro iv hev
    unfold evalExprIvNoOverflow at hev
    split at hev
    · rename_i hok
      cases hev
      refine ⟨n, ?_, (inI64Bool_iff n).mp hok, Iv.mem_singleton n⟩
      simp [evalExpr, hok]
    · cases hev
  | var x =>
    intro iv hev
    unfold evalExprIvNoOverflow at hev
    dsimp only at hev
    cases hlo : (aenv x).lo <;> cases hhi : (aenv x).hi <;> simp [hlo, hhi] at hev
    rcases hev with ⟨_, rfl⟩
    have ⟨hi64, hmem⟩ := hag x
    have hok := (inI64Bool_iff (cenv x)).mpr hi64
    exact ⟨cenv x, by simp [evalExpr, hok], hi64, hmem⟩
  | neg sub ih =>
    intro iv hev
    unfold evalExprIvNoOverflow at hev
    cases hsub : evalExprIvNoOverflow aenv sub with
    | none => simp [hsub] at hev
    | some siv =>
      rcases siv with ⟨loOpt, hiOpt⟩
      cases loOpt <;> cases hiOpt <;> simp [hsub] at hev
      rename_i l h
      cases hn1 : checkedNeg h <;> cases hn2 : checkedNeg l <;> simp [hn1, hn2] at hev
      rename_i nl nh
      subst hev
      have ⟨v, hv, _, hmem⟩ := ih hsub
      have ⟨hnl, hi1⟩ := checkedNeg_sound hn1
      have ⟨hnh, hi2⟩ := checkedNeg_sound hn2
      have h1 := hmem.1 l rfl; have h2 := hmem.2 h rfl
      have hneg_i64 : inI64 (-v) := by
        unfold inI64 at hi1 hi2 ⊢
        omega
      have hcn : checkedNeg v = some (-v) := by
        unfold checkedNeg
        have hok := (inI64Bool_iff (-v)).mpr hneg_i64
        simp [hok]
      refine ⟨-v, by simp [evalExpr, hv, hcn], hneg_i64, ?_⟩
      exact Iv.mem_closed (by omega) (by omega)
  | bin op l r ihl ihr =>
    intro iv hev
    unfold evalExprIvNoOverflow at hev
    cases hl : evalExprIvNoOverflow aenv l <;> cases hr : evalExprIvNoOverflow aenv r <;>
      simp [hl, hr] at hev
    rename_i ivl ivr
    have ⟨vl, hvl, _, hml⟩ := ihl hl
    have ⟨vr, hvr, _, hmr⟩ := ihr hr
    have ⟨v, hv, hi64, hmv⟩ := evalBinIvNoOverflow_sound hev hml hmr
    exact ⟨v, by simp [evalExpr, hvl, hvr, hv], hi64, hmv⟩

/-- Concrete semantics of a boolean guard condition. -/
def evalCond (cenv : CEnv) : Cond → Bool
  | .cmp .lt x k => decide (cenv x < k)
  | .cmp .le x k => decide (cenv x ≤ k)
  | .cmp .gt x k => decide (cenv x > k)
  | .cmp .ge x k => decide (cenv x ≥ k)
  | .cmp .eq x k => decide (cenv x = k)
  | .cmp .ne x k => decide (cenv x ≠ k)
  | .conj a b => evalCond cenv a && evalCond cenv b
  | .neg c => !evalCond cenv c

/-- Narrow a single variable interval given comparison `x op k`. -/
def narrowCmp (iv : Iv) (op : CmpOp) (k : Int) : Iv :=
  match op with
  | .lt => Iv.isect iv (Iv.upper (k - 1))
  | .le => Iv.isect iv (Iv.upper k)
  | .gt => Iv.isect iv (Iv.lower (k + 1))
  | .ge => Iv.isect iv (Iv.lower k)
  | .eq => Iv.isect iv (Iv.singleton k)
  | .ne => iv

/-- Negate a comparison operator. -/
def negateCmp : CmpOp → CmpOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

/-- Narrow an abstract environment assuming `cond` evaluates to `truth`. -/
def narrowCond (aenv : AEnv) (cond : Cond) (truth : Bool) : AEnv :=
  match cond, truth with
  | .neg c, t => narrowCond aenv c (!t)
  | .conj a b, true => narrowCond (narrowCond aenv a true) b true
  | .conj _ _, false => aenv
  | .cmp op x k, true => aenvSet aenv x (narrowCmp (aenv x) op k)
  | .cmp op x k, false => aenvSet aenv x (narrowCmp (aenv x) (negateCmp op) k)

theorem narrowCmp_sound {iv : Iv} {op : CmpOp} {k v : Int}
    (hv : iv.mem v) (hcmp : evalCond (fun _ => v) (.cmp op "_" k) = true) :
    (narrowCmp iv op k).mem v := by
  cases op <;> simp [narrowCmp, evalCond] at hcmp ⊢
  · exact Iv.isect_sound hv ⟨(fun _ h => nomatch h), (fun _ h => by cases h; omega)⟩
  · exact Iv.isect_sound hv ⟨(fun _ h => nomatch h), (fun _ h => by cases h; omega)⟩
  · exact Iv.isect_sound hv ⟨(fun _ h => by cases h; omega), (fun _ h => nomatch h)⟩
  · exact Iv.isect_sound hv ⟨(fun _ h => by cases h; omega), (fun _ h => nomatch h)⟩
  · subst hcmp; exact Iv.isect_sound hv (Iv.mem_singleton v)
  · exact hv

theorem narrowCond_sound {cenv : CEnv} {aenv : AEnv} (cond : Cond) (truth : Bool)
    (hag : envAgrees cenv aenv) (hc : evalCond cenv cond = truth) :
    envAgrees cenv (narrowCond aenv cond truth) := by
  induction cond generalizing aenv truth with
  | neg c ih =>
    unfold narrowCond
    apply ih (!truth) hag
    simp [evalCond] at hc
    cases truth <;> simp_all
  | conj a b iha ihb =>
    cases truth with
    | false => exact hag
    | true =>
      simp [evalCond, Bool.and_eq_true] at hc
      unfold narrowCond
      exact ihb true (iha true hag hc.1) hc.2
  | cmp op x k =>
    cases truth with
    | true =>
      unfold narrowCond
      intro y
      unfold aenvSet
      by_cases hyx : (y == x) = true
      · have hy : y = x := by simpa using hyx
        subst hy
        simp
        refine ⟨(hag y).1, narrowCmp_sound (hag y).2 ?_⟩
        cases op <;> simpa [evalCond] using hc
      · simp [hyx]; exact hag y
    | false =>
      unfold narrowCond
      intro y
      unfold aenvSet
      by_cases hyx : (y == x) = true
      · have hy : y = x := by simpa using hyx
        subst hy
        simp
        refine ⟨(hag y).1, narrowCmp_sound (hag y).2 ?_⟩
        cases op <;> simp [negateCmp, evalCond] at hc ⊢ <;> omega
      · simp [hyx]; exact hag y

/-! ============================================================================
    PART 3: CLAUDE_AUDIT S36 — NESTED PRIMED-UPDATE WALKING & TYPED LOOP-VAR
            OVERFLOW-SAFE INVARIANT VERIFICATION
    ============================================================================ -/

/-- Loop body statements supporting nested `if`, `match` (with optional `where` guard),
    nested blocks, `while` guard narrowing, single bindings, and tuple destructuring. -/
inductive LoopStmt where
  | bindSingle (lhs : String) (rhs : Expr)
  | bindTuple (lhss : List String) (rhss : List Expr)
  | ifStmt (cond : Cond) (thenStmts : List LoopStmt) (elseStmts : List LoopStmt)
  | matchStmt (arms : List (Option Cond × List LoopStmt))
  | blockStmt (stmts : List LoopStmt)
  | whileGuard (cond : Cond)

/-- Checks whether expression `e` is provably overflow-free and subsumed by declared range `dm`. -/
def exprInRangeNoOverflow (aenv : AEnv) (e : Expr) (dm : Iv) : Bool :=
  match evalExprIvNoOverflow aenv e with
  | none => false
  | some iv => Iv.subsumed iv dm

theorem exprInRangeNoOverflow_sound {cenv : CEnv} {aenv : AEnv} {e : Expr} {dm : Iv}
    (hag : envAgrees cenv aenv) (hok : exprInRangeNoOverflow aenv e dm = true) :
    ∃ v, evalExpr cenv e = some v ∧ inI64 v ∧ dm.mem v := by
  unfold exprInRangeNoOverflow at hok
  cases hev : evalExprIvNoOverflow aenv e with
  | none => simp [hev] at hok
  | some iv =>
    simp [hev] at hok
    have ⟨v, hv, hi64, hmem⟩ := evalExprIvNoOverflow_sound hag hev
    exact ⟨v, hv, hi64, Iv.subsumed_sound hok hmem⟩

/-- Checks every target in a parallel tuple destructuring `(l_0, ..., l_m) = (r_0, ..., r_k)`:
    all RHS expressions are evaluated against the pre-binding environment `aenv0`;
    whenever `l_i == pnm`, a corresponding `r_i` MUST exist and satisfy `exprInRangeNoOverflow`. -/
def checkTupleTargets (aenv0 : AEnv) (pnm : String) (dm : Iv) :
    List String → List Expr → Bool
  | [], _ => true
  | l :: ls, [] => (l != pnm) && checkTupleTargets aenv0 pnm dm ls []
  | l :: ls, r :: rs =>
    (if l == pnm then exprInRangeNoOverflow aenv0 r dm else true) &&
    checkTupleTargets aenv0 pnm dm ls rs

/-- Parallel abstract tuple binding update: evaluates every RHS in `aenv0`, updates `aenvCur`. -/
def evalTupleBindEnv (aenv0 aenvCur : AEnv) : List String → List Expr → AEnv
  | [], _ => aenvCur
  | l :: ls, [] => evalTupleBindEnv aenv0 (aenvSet aenvCur l Iv.top) ls []
  | l :: ls, r :: rs =>
    let iv := match evalExprIvNoOverflow aenv0 r with | some x => x | none => Iv.top
    evalTupleBindEnv aenv0 (aenvSet aenvCur l iv) ls rs

/-- Parallel concrete tuple binding execution: evaluates every RHS in `cenv0`, writes into `cenvCur`,
    and records the latest value written to `pnm` (if any). Fails (`none`) on overflow or short RHS. -/
def execTupleBind (cenv0 cenvCur : CEnv) (pnm : String) (acc : Option Int) :
    List String → List Expr → Option (CEnv × Option Int)
  | [], _ => some (cenvCur, acc)
  | _ :: _, [] => none
  | l :: ls, r :: rs =>
    match evalExpr cenv0 r with
    | none => none
    | some v =>
      let acc' := if l == pnm then some v else acc
      execTupleBind cenv0 (cenvSet cenvCur l v) pnm acc' ls rs

-- Mutual static checker walking ALL nested primed updates to `pnm` inside `if`, `match`,
-- nested blocks, single bindings, and tuple destructuring.
mutual
  def checkUpdStmt (aenv : AEnv) (pnm : String) (dm : Iv) : LoopStmt → Bool × AEnv
    | .bindSingle lhs rhs =>
      let ok := if lhs == pnm then exprInRangeNoOverflow aenv rhs dm else true
      let iv := match evalExprIvNoOverflow aenv rhs with | some x => x | none => Iv.top
      (ok, aenvSet aenv lhs iv)
    | .bindTuple lhss rhss =>
      (checkTupleTargets aenv pnm dm lhss rhss, evalTupleBindEnv aenv aenv lhss rhss)
    | .ifStmt cond ts es =>
      let okT := checkUpdStmts (narrowCond aenv cond true) pnm dm ts
      let okE := checkUpdStmts (narrowCond aenv cond false) pnm dm es
      (okT && okE, aenv)
    | .matchStmt arms =>
      (checkUpdArms aenv pnm dm arms, aenv)
    | .blockStmt ss =>
      (checkUpdStmts aenv pnm dm ss, aenv)
    | .whileGuard cond =>
      (true, narrowCond aenv cond true)

  def checkUpdStmts (aenv : AEnv) (pnm : String) (dm : Iv) : List LoopStmt → Bool
    | [] => true
    | s :: ss =>
      let (ok, aenv') := checkUpdStmt aenv pnm dm s
      ok && checkUpdStmts aenv' pnm dm ss

  def checkUpdArms (aenv : AEnv) (pnm : String) (dm : Iv) :
      List (Option Cond × List LoopStmt) → Bool
    | [] => true
    | (guardOpt, body) :: rest =>
      let ae := match guardOpt with | none => aenv | some g => narrowCond aenv g true
      checkUpdStmts ae pnm dm body && checkUpdArms aenv pnm dm rest
end

-- Concrete big-step relational semantics for a single loop iteration body.
mutual
inductive ExecStmt (pnm : String) : Nat → CEnv → LoopStmt → CEnv → Option Int → Prop where
  | bindSingle (cenv : CEnv) (lhs : String) (rhs : Expr) (v : Int) :
      evalExpr cenv rhs = some v →
      inI64 v →
      ExecStmt pnm 0 cenv (.bindSingle lhs rhs) (cenvSet cenv lhs v)
        (if lhs == pnm then some v else none)
  | bindTuple (cenv cenv' : CEnv) (lhss : List String) (rhss : List Expr) (upd : Option Int) :
      execTupleBind cenv cenv pnm none lhss rhss = some (cenv', upd) →
      ExecStmt pnm 0 cenv (.bindTuple lhss rhss) cenv' upd
  | ifTrue (d : Nat) (cenv cenv' : CEnv) (cond : Cond) (ts es : List LoopStmt) (upd : Option Int) :
      evalCond cenv cond = true →
      ExecStmts pnm d cenv ts cenv' upd →
      ExecStmt pnm (d + 1) cenv (.ifStmt cond ts es) cenv upd
  | ifFalse (d : Nat) (cenv cenv' : CEnv) (cond : Cond) (ts es : List LoopStmt) (upd : Option Int) :
      evalCond cenv cond = false →
      ExecStmts pnm d cenv es cenv' upd →
      ExecStmt pnm (d + 1) cenv (.ifStmt cond ts es) cenv upd
  | matchArm (d : Nat) (cenv cenv' : CEnv) (arms : List (Option Cond × List LoopStmt))
      (g : Option Cond) (body : List LoopStmt) (upd : Option Int) :
      (g, body) ∈ arms →
      (∀ gc, g = some gc → evalCond cenv gc = true) →
      ExecStmts pnm d cenv body cenv' upd →
      ExecStmt pnm (d + 1) cenv (.matchStmt arms) cenv upd
  | block (d : Nat) (cenv cenv' : CEnv) (ss : List LoopStmt) (upd : Option Int) :
      ExecStmts pnm d cenv ss cenv' upd →
      ExecStmt pnm (d + 1) cenv (.blockStmt ss) cenv upd
  | whileGuard (cenv : CEnv) (cond : Cond) :
      evalCond cenv cond = true →
      ExecStmt pnm 0 cenv (.whileGuard cond) cenv none

inductive ExecStmts (pnm : String) : Nat → CEnv → List LoopStmt → CEnv → Option Int → Prop where
  | nil (cenv : CEnv) : ExecStmts pnm 0 cenv [] cenv none
  | cons (d1 d2 : Nat) (cenv cenv1 cenv2 : CEnv) (s : LoopStmt) (ss : List LoopStmt)
      (u1 u2 : Option Int) :
      ExecStmt pnm d1 cenv s cenv1 u1 →
      ExecStmts pnm d2 cenv1 ss cenv2 u2 →
      ExecStmts pnm (d1 + d2 + 1) cenv (s :: ss) cenv2 (match u2 with | some v => some v | none => u1)
end

/-- Environment agreement preservation for `execTupleBind` / `evalTupleBindEnv`. -/
theorem evalTupleBindEnv_agrees {cenv0 cenvCur cenv' : CEnv} {aenv0 aenvCur : AEnv}
    {pnm : String} {acc upd : Option Int} {lhss : List String} {rhss : List Expr}
    (hag0 : envAgrees cenv0 aenv0)
    (hagCur : envAgrees cenvCur aenvCur)
    (hex : execTupleBind cenv0 cenvCur pnm acc lhss rhss = some (cenv', upd)) :
    envAgrees cenv' (evalTupleBindEnv aenv0 aenvCur lhss rhss) := by
  induction lhss generalizing cenvCur aenvCur acc rhss with
  | nil =>
    unfold execTupleBind at hex
    cases hex
    exact hagCur
  | cons l ls ih =>
    cases rhss with
    | nil => unfold execTupleBind at hex; cases hex
    | cons r rs =>
      unfold execTupleBind at hex
      cases hev : evalExpr cenv0 r with
      | none => simp [hev] at hex
      | some v =>
        simp [hev] at hex
        have hv_i64 : inI64 v := evalExpr_inI64 hev
        have hmem_iv :
            (match evalExprIvNoOverflow aenv0 r with | some x => x | none => Iv.top).mem v := by
          cases habs : evalExprIvNoOverflow aenv0 r with
          | none => exact Iv.mem_top v
          | some iv =>
            have ⟨v2, hv2, _, hmem2⟩ := evalExprIvNoOverflow_sound hag0 habs
            rw [hv2] at hev; cases hev; exact hmem2
        exact ih (envAgrees_set hagCur hv_i64 hmem_iv) hex

/-- Soundness of parallel tuple destructuring check: if `checkTupleTargets` succeeds and
    `execTupleBind` produces `some (cenv', upd)`, then `cenv'` agrees with `evalTupleBindEnv`
    and any primed update to `pnm` satisfies `inI64 v ∧ dm.mem v`. -/
theorem checkTupleTargets_sound {cenv0 cenvCur cenv' : CEnv} {aenv0 aenvCur : AEnv}
    {pnm : String} {dm : Iv} {acc upd : Option Int} {lhss : List String} {rhss : List Expr}
    (hag0 : envAgrees cenv0 aenv0)
    (hagCur : envAgrees cenvCur aenvCur)
    (hacc : ∀ v, acc = some v → inI64 v ∧ dm.mem v)
    (hchk : checkTupleTargets aenv0 pnm dm lhss rhss = true)
    (hex : execTupleBind cenv0 cenvCur pnm acc lhss rhss = some (cenv', upd)) :
    envAgrees cenv' (evalTupleBindEnv aenv0 aenvCur lhss rhss) ∧
    (∀ v, upd = some v → inI64 v ∧ dm.mem v) := by
  refine ⟨evalTupleBindEnv_agrees hag0 hagCur hex, ?_⟩
  clear hagCur
  induction lhss generalizing cenvCur acc rhss with
  | nil =>
    unfold execTupleBind at hex
    cases hex
    exact hacc
  | cons l ls ih =>
    cases rhss with
    | nil => unfold execTupleBind at hex; cases hex
    | cons r rs =>
      unfold checkTupleTargets at hchk
      simp [Bool.and_eq_true] at hchk
      rcases hchk with ⟨hl_ok, hls_ok⟩
      unfold execTupleBind at hex
      cases hev : evalExpr cenv0 r with
      | none => simp [hev] at hex
      | some v =>
        simp [hev] at hex
        have hacc' : ∀ w, (if l = pnm then some v else acc) = some w → inI64 w ∧ dm.mem w := by
          intro w hw
          by_cases hlp : l = pnm
          · subst hlp
            simp at hw hl_ok
            subst hw
            have ⟨v2, hv2, hi2, hdm2⟩ := exprInRangeNoOverflow_sound hag0 hl_ok
            rw [hv2] at hev; cases hev
            exact ⟨hi2, hdm2⟩
          · simp [hlp] at hw
            exact hacc w hw
        exact ih hacc' hls_ok hex

/-- Rejecting short RHS in tuple destructuring: if `pnm` is targeted with no matching RHS, fail closed. -/
theorem checkTupleTargets_rejects_short_rhs (aenv : AEnv) (pnm : String) (dm : Iv)
    (ls : List String) :
    checkTupleTargets aenv pnm dm (pnm :: ls) [] = false := by
  simp [checkTupleTargets]

/-- Helper for `checkUpdArms`: if `checkUpdArms` succeeds, then every arm in the list
    passes `checkUpdStmts` under its guard-narrowed environment. -/
theorem checkUpdArms_mem {aenv : AEnv} {pnm : String} {dm : Iv}
    {arms : List (Option Cond × List LoopStmt)} {g : Option Cond} {body : List LoopStmt}
    (hchk : checkUpdArms aenv pnm dm arms = true) (hmem : (g, body) ∈ arms) :
    checkUpdStmts (match g with | none => aenv | some gc => narrowCond aenv gc true) pnm dm body = true := by
  cases g with
  | none =>
    induction arms with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨g0, b0⟩
      unfold checkUpdArms at hchk
      simp [Bool.and_eq_true] at hchk
      cases hmem with
      | head => exact hchk.1
      | tail _ htl => exact ih hchk.2 htl
  | some gc =>
    induction arms with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨g0, b0⟩
      unfold checkUpdArms at hchk
      simp [Bool.and_eq_true] at hchk
      cases hmem with
      | head => exact hchk.1
      | tail _ htl => exact ih hchk.2 htl

-- Mutual soundness theorems for nested primed-update checking across `if`, `match`,
-- blocks, and tuple destructuring (`CLAUDE_AUDIT` S36).
mutual
  theorem checkUpdStmt_sound {pnm : String} {dm : Iv} {d : Nat} {cenv cenv' : CEnv}
      {s : LoopStmt} {upd : Option Int}
      (hex : ExecStmt pnm d cenv s cenv' upd)
      {aenv : AEnv} (hag : envAgrees cenv aenv)
      (hok : (checkUpdStmt aenv pnm dm s).1 = true) :
      envAgrees cenv' (checkUpdStmt aenv pnm dm s).2 ∧
      (∀ v, upd = some v → inI64 v ∧ dm.mem v) := by
    cases hex with
    | bindSingle cenv lhs rhs v hev hi64 =>
      unfold checkUpdStmt at hok ⊢
      dsimp only at hok ⊢
      have hmem_iv : (match evalExprIvNoOverflow aenv rhs with | some x => x | none => Iv.top).mem v := by
        cases habs : evalExprIvNoOverflow aenv rhs with
        | none => exact Iv.mem_top v
        | some iv =>
          have ⟨v2, hv2, _, hmem2⟩ := evalExprIvNoOverflow_sound hag habs
          rw [hv2] at hev; cases hev; exact hmem2
      refine ⟨envAgrees_set hag hi64 hmem_iv, ?_⟩
      intro w hw
      by_cases hlp : lhs = pnm
      · subst hlp; simp at hw hok; subst hw
        have ⟨v2, hv2, hi2, hdm2⟩ := exprInRangeNoOverflow_sound hag hok
        rw [hv2] at hev; cases hev
        exact ⟨hi2, hdm2⟩
      · simp [hlp] at hw
    | bindTuple cenv cenv' lhss rhss upd hexT =>
      unfold checkUpdStmt at hok ⊢
      dsimp only at hok ⊢
      exact checkTupleTargets_sound hag hag (fun _ h => by cases h) hok hexT
    | ifTrue d0 cenv cenv' cond ts es upd hc hts =>
      unfold checkUpdStmt at hok ⊢
      simp [Bool.and_eq_true] at hok ⊢
      exact ⟨hag, checkUpdStmts_sound (narrowCond_sound cond true hag hc) hok.1 hts⟩
    | ifFalse d0 cenv cenv' cond ts es upd hc hes =>
      unfold checkUpdStmt at hok ⊢
      simp [Bool.and_eq_true] at hok ⊢
      exact ⟨hag, checkUpdStmts_sound (narrowCond_sound cond false hag hc) hok.2 hes⟩
    | matchArm d0 cenv cenv' arms g body upd hmem hguard hbody =>
      unfold checkUpdStmt at hok ⊢
      dsimp only at hok ⊢
      cases g with
      | none =>
        have hbody_ok := checkUpdArms_mem hok hmem
        exact ⟨hag, checkUpdStmts_sound hag hbody_ok hbody⟩
      | some gc =>
        have hbody_ok := checkUpdArms_mem hok hmem
        have hag_arm := narrowCond_sound gc true hag (hguard gc rfl)
        exact ⟨hag, checkUpdStmts_sound hag_arm hbody_ok hbody⟩
    | block d0 cenv cenv' ss upd hss =>
      unfold checkUpdStmt at hok ⊢
      dsimp only at hok ⊢
      exact ⟨hag, checkUpdStmts_sound hag hok hss⟩
    | whileGuard cenv cond hc =>
      unfold checkUpdStmt
      exact ⟨narrowCond_sound cond true hag hc, (fun _ h => nomatch h)⟩
  termination_by d

  theorem checkUpdStmts_sound {pnm : String} {dm : Iv} {d : Nat} {cenv cenv' : CEnv}
      {aenv : AEnv} {stmts : List LoopStmt} {upd : Option Int}
      (hag : envAgrees cenv aenv)
      (hchk : checkUpdStmts aenv pnm dm stmts = true)
      (hex : ExecStmts pnm d cenv stmts cenv' upd) :
      ∀ v, upd = some v → inI64 v ∧ dm.mem v := by
    cases hex with
    | nil cenv => intro v hv; cases hv
    | cons d1 d2 cenv cenv1 cenv2 s ss u1 u2 hs hss =>
      unfold checkUpdStmts at hchk
      simp [Bool.and_eq_true] at hchk
      have ⟨hag1, hu1⟩ := checkUpdStmt_sound hs hag hchk.1
      intro v hv
      cases u2 with
      | none => exact hu1 v hv
      | some w =>
        cases hv
        exact checkUpdStmts_sound hag1 hchk.2 hss v rfl
  termination_by d
end

/-- Verification of a typed loop variable `varName : dm` initialized to `initExpr`
    with loop body `body`: checks both `initExpr ∈ dm` (overflow-free) and EVERY nested
    primed update to `varName ++ "'"` under `aenv[varName ↦ dm]`. -/
def verifyTypedLoopVar (aenv : AEnv) (varName : String) (initExpr : Expr)
    (dm : Iv) (body : List LoopStmt) : Bool :=
  exprInRangeNoOverflow aenv initExpr dm &&
  checkUpdStmts (aenvSet aenv varName dm) (varName ++ "'") dm body

/-- Single-iteration transition of a loop variable `varName`: if `body` executes from `cenv`
    and writes primed update `some v`, then `varName` becomes `v`; if `none`, it stays `cenv varName`. -/
def LoopIterStep (varName : String) (body : List LoopStmt) (cenv cenvNext : CEnv) : Prop :=
  ∃ d cenvEnd upd,
    ExecStmts (varName ++ "'") d cenv body cenvEnd upd ∧
    cenvNext = match upd with
               | some v => cenvSet cenv varName v
               | none => cenv

/-- Multi-step (`n` iterations) loop execution relation. -/
inductive LoopIterN (varName : String) (body : List LoopStmt) : Nat → CEnv → CEnv → Prop where
  | zero (cenv : CEnv) : LoopIterN varName body 0 cenv cenv
  | step {n : Nat} {c0 c1 c2 : CEnv} :
      LoopIterStep varName body c0 c1 →
      LoopIterN varName body n c1 c2 →
      LoopIterN varName body (n + 1) c0 c2

/-- S36 Typed Loop-Variable Single-Step Invariant Theorem. -/
theorem verifyTypedLoopVar_step_invariant {aenv : AEnv} {varName : String}
    {initExpr : Expr} {dm : Iv} {body : List LoopStmt} {cenv cenvNext : CEnv}
    (hver : verifyTypedLoopVar aenv varName initExpr dm body = true)
    (hag : envAgrees cenv (aenvSet aenv varName dm))
    (hstep : LoopIterStep varName body cenv cenvNext) :
    envAgrees cenvNext (aenvSet aenv varName dm) ∧ inI64 (cenvNext varName) ∧ dm.mem (cenvNext varName) := by
  unfold verifyTypedLoopVar at hver
  simp [Bool.and_eq_true] at hver
  rcases hstep with ⟨_d, cenvEnd, upd, hex, rfl⟩
  cases upd with
  | none =>
    have hcur := hag varName
    simp [aenvSet] at hcur
    exact ⟨hag, hcur.1, hcur.2⟩
  | some v =>
    have ⟨hi64, hdm⟩ := checkUpdStmts_sound hag hver.2 hex v rfl
    have hag' : envAgrees (cenvSet cenv varName v) (aenvSet aenv varName dm) := by
      intro x
      unfold cenvSet aenvSet
      by_cases hxv : (x == varName) = true
      · simp [hxv]; exact ⟨hi64, hdm⟩
      · simp [hxv]
        have hx := hag x
        unfold aenvSet at hx
        simp [hxv] at hx
        exact hx
    refine ⟨hag', ?_, ?_⟩ <;> simp [cenvSet, hi64, hdm]

/-- S36 Typed Loop-Variable Multi-Step Inductive Soundness Theorem:
    if `verifyTypedLoopVar` passes, then after ANY number of iterations `n : Nat`,
    `varName` remains in signed 64-bit bounds and satisfies `dm` without overflow! -/
theorem verifyTypedLoopVar_n_steps_sound {aenv : AEnv} {cenv0 cenvN : CEnv}
    {varName : String} {initExpr : Expr} {dm : Iv} {body : List LoopStmt} {n : Nat}
    (hag0 : envAgrees cenv0 aenv)
    (hver : verifyTypedLoopVar aenv varName initExpr dm body = true) :
    ∃ v0, evalExpr cenv0 initExpr = some v0 ∧ inI64 v0 ∧ dm.mem v0 ∧
      (LoopIterN varName body n (cenvSet cenv0 varName v0) cenvN →
        inI64 (cenvN varName) ∧ dm.mem (cenvN varName)) := by
  have hver' := hver
  unfold verifyTypedLoopVar at hver
  simp [Bool.and_eq_true] at hver
  have ⟨v0, hv0, hi0, hdm0⟩ := exprInRangeNoOverflow_sound hag0 hver.1
  refine ⟨v0, hv0, hi0, hdm0, ?_⟩
  intro hrun
  have hgen : ∀ k cStart cEnd,
      envAgrees cStart (aenvSet aenv varName dm) →
      LoopIterN varName body k cStart cEnd →
      inI64 (cEnd varName) ∧ dm.mem (cEnd varName) := by
    intro k
    induction k with
    | zero =>
      intro cStart cEnd hagS hr
      cases hr
      have hcur := hagS varName
      simp [aenvSet] at hcur
      exact hcur
    | succ k ih =>
      intro cStart cEnd hagS hr
      cases hr with
      | step hst hrest =>
        have ⟨hag1, _, _⟩ := verifyTypedLoopVar_step_invariant hver' hagS hst
        exact ih _ cEnd hag1 hrest
  exact hgen n (cenvSet cenv0 varName v0) cenvN (envAgrees_set hag0 hi0 hdm0) hrun

/-- S36 Typed Loop-Var Overflow Rejection: `x : int[0..=I64_MAX]` updated by `x' = x + n` (`n > 0`)
    is ALWAYS rejected by `verifyTypedLoopVar` (prevents silent `I64_MAX + n` overflow!). -/
theorem verifyTypedLoopVar_rejects_i64_max_plus_n (aenv : AEnv) (n : Int) (hn : 0 < n) :
    verifyTypedLoopVar aenv "x" (.lit 0) (Iv.closed 0 I64_MAX)
      [.bindSingle "x'" (.bin .add (.var "x") (.lit n))] = false := by
  have hx : evalExprIvNoOverflow (aenvSet aenv "x" (Iv.closed 0 I64_MAX)) (.var "x") =
      some (Iv.closed 0 I64_MAX) := by
    simp [evalExprIvNoOverflow, aenvSet, Iv.closed, inI64Bool, I64_MIN, I64_MAX]
  have hadd : evalExprIvNoOverflow (aenvSet aenv "x" (Iv.closed 0 I64_MAX))
      (.bin .add (.var "x") (.lit n)) = none := by
    unfold evalExprIvNoOverflow
    rw [hx]
    by_cases hni : inI64Bool n = true
    · simp [evalExprIvNoOverflow, hni]
      exact evalBinIvNoOverflow_rejects_max_plus_pos 0 n hn
    · simp [evalExprIvNoOverflow, hni]
  unfold verifyTypedLoopVar checkUpdStmts checkUpdStmt exprInRangeNoOverflow
  simp [hadd]

/-! ============================================================================
    PART 4: CLAUDE_AUDIT S36 — UNANNOTATED LOOP-VAR MONOTONE ANALYSIS &
            NON-MONOTONE JUMP REJECTION
    ============================================================================ -/

/-- Monotonicity tracking state for an unannotated loop variable (mirrors `static_range_facts.zed`
    `loop_var_monotone_iv`, extended to walk all nested `if`/`match`/block/tuple updates). -/
structure MonoState where
  nondec : Bool
  noninc : Bool
  saw : Bool
  deriving DecidableEq, Repr

namespace MonoState

def init : MonoState := { nondec := true, noninc := true, saw := false }

def nonMonotone : MonoState := { nondec := false, noninc := false, saw := true }

/-- Combine two monotonicity states across sequential statements or control-flow branches. -/
def comb (a b : MonoState) : MonoState :=
  { nondec := a.nondec && b.nondec
    noninc := a.noninc && b.noninc
    saw := a.saw || b.saw }

theorem comb_nondec {a b : MonoState} (h : (comb a b).nondec = true) :
    a.nondec = true ∧ b.nondec = true := by
  unfold comb at h
  simpa [Bool.and_eq_true] using h

theorem comb_noninc {a b : MonoState} (h : (comb a b).noninc = true) :
    a.noninc = true ∧ b.noninc = true := by
  unfold comb at h
  simpa [Bool.and_eq_true] using h

theorem comb_not_saw {a b : MonoState} (h : (comb a b).saw = false) :
    a.saw = false ∧ b.saw = false := by
  unfold comb at h
  simpa [Bool.or_eq_false_iff] using h

end MonoState

/-- Checks whether `rhs` is provably non-negative (`≥ 0`) and overflow-free under `aenv`. -/
def exprNonNeg (aenv : AEnv) (rhs : Expr) : Bool :=
  match evalExprIvNoOverflow aenv rhs with
  | some { lo := some l, hi := _ } => decide (0 ≤ l)
  | _ => false

theorem exprNonNeg_sound {cenv : CEnv} {aenv : AEnv} {rhs : Expr}
    (hag : envAgrees cenv aenv) (hok : exprNonNeg aenv rhs = true) :
    ∃ d, evalExpr cenv rhs = some d ∧ 0 ≤ d := by
  unfold exprNonNeg at hok
  cases hev : evalExprIvNoOverflow aenv rhs with
  | none => simp [hev] at hok
  | some iv =>
    rcases iv with ⟨loOpt, hiOpt⟩
    cases loOpt with
    | none => simp [hev] at hok
    | some l =>
      simp [hev] at hok
      have ⟨d, hd, _, hmem⟩ := evalExprIvNoOverflow_sound hag hev
      exact ⟨d, hd, Int.le_trans hok (hmem.1 l rfl)⟩

/-- Syntactic check that `varName` is never directly overwritten in-place during an iteration
    (Zed loops bind `varName'`, never rebinding the unprimed `varName` directly). -/
def noDirectBindList (varName : String) : List String → Bool
  | [] => true
  | l :: ls => (l != varName) && noDirectBindList varName ls

mutual
  def noDirectWriteStmt (varName : String) : LoopStmt → Bool
    | .bindSingle lhs _ => lhs != varName
    | .bindTuple lhss _ => noDirectBindList varName lhss
    | .ifStmt _ ts es => noDirectWriteStmts varName ts && noDirectWriteStmts varName es
    | .matchStmt arms => noDirectWriteArms varName arms
    | .blockStmt ss => noDirectWriteStmts varName ss
    | .whileGuard _ => true

  def noDirectWriteStmts (varName : String) : List LoopStmt → Bool
    | [] => true
    | s :: ss => noDirectWriteStmt varName s && noDirectWriteStmts varName ss

  def noDirectWriteArms (varName : String) : List (Option Cond × List LoopStmt) → Bool
    | [] => true
    | (_, body) :: rest => noDirectWriteStmts varName body && noDirectWriteArms varName rest
end

/-- Classifies a single primed update `varName' = rhs`:
    - `varName + d` with `d ≥ 0` → non-decreasing (`nondec = true, noninc = false, saw = true`)
    - `varName - d` with `d ≥ 0` → non-increasing (`nondec = false, noninc = true, saw = true`)
    - ANY other expression (arbitrary constant jump, multiplication, unknown sign) → `nonMonotone`! -/
def classifyUpdate (aenv : AEnv) (varName : String) (rhs : Expr) : MonoState :=
  match rhs with
  | .bin .add (.var x) d =>
    if x == varName && exprNonNeg aenv d then
      { nondec := true, noninc := false, saw := true }
    else MonoState.nonMonotone
  | .bin .sub (.var x) d =>
    if x == varName && exprNonNeg aenv d then
      { nondec := false, noninc := true, saw := true }
    else MonoState.nonMonotone
  | _ => MonoState.nonMonotone

/-- Classifies all primed updates to `varName'` inside a tuple destructuring `(lhss) = (rhss)`. -/
def classifyTupleUpdates (aenv0 : AEnv) (varName pnm : String) :
    List String → List Expr → MonoState
  | [], _ => MonoState.init
  | l :: ls, [] =>
    let cur := if l == pnm then MonoState.nonMonotone else MonoState.init
    MonoState.comb cur (classifyTupleUpdates aenv0 varName pnm ls [])
  | l :: ls, r :: rs =>
    let cur := if l == pnm then classifyUpdate aenv0 varName r else MonoState.init
    MonoState.comb cur (classifyTupleUpdates aenv0 varName pnm ls rs)

-- Mutual monotone analyzer walking ALL nested `if`, `match`, blocks, and tuple destructuring.
mutual
  def analyzeMonoStmt (aenv : AEnv) (varName : String) : LoopStmt → MonoState × AEnv
    | .bindSingle lhs rhs =>
      let pnm := varName ++ "'"
      let st := if lhs == pnm then classifyUpdate aenv varName rhs else MonoState.init
      let iv := match evalExprIvNoOverflow aenv rhs with | some x => x | none => Iv.top
      (st, aenvSet aenv lhs iv)
    | .bindTuple lhss rhss =>
      let pnm := varName ++ "'"
      (classifyTupleUpdates aenv varName pnm lhss rhss, evalTupleBindEnv aenv aenv lhss rhss)
    | .ifStmt cond ts es =>
      let stT := analyzeMonoStmts (narrowCond aenv cond true) varName ts
      let stE := analyzeMonoStmts (narrowCond aenv cond false) varName es
      (MonoState.comb stT stE, aenv)
    | .matchStmt arms =>
      (analyzeMonoArms aenv varName arms, aenv)
    | .blockStmt ss =>
      (analyzeMonoStmts aenv varName ss, aenv)
    | .whileGuard cond =>
      (MonoState.init, narrowCond aenv cond true)

  def analyzeMonoStmts (aenv : AEnv) (varName : String) : List LoopStmt → MonoState
    | [] => MonoState.init
    | s :: ss =>
      let (st, aenv') := analyzeMonoStmt aenv varName s
      MonoState.comb st (analyzeMonoStmts aenv' varName ss)

  def analyzeMonoArms (aenv : AEnv) (varName : String) :
      List (Option Cond × List LoopStmt) → MonoState
    | [] => MonoState.init
    | (g, body) :: rest =>
      let ae := match g with | none => aenv | some gc => narrowCond aenv gc true
      MonoState.comb (analyzeMonoStmts ae varName body) (analyzeMonoArms aenv varName rest)
end

/-- Computes the sound monotone half-bound interval for unannotated loop variable `varName`
    initialized to `initIv` (mirrors `loop_var_monotone_iv` in `static_range_facts.zed`):
    - No updates (`!saw`) → `initIv`
    - All updates non-decreasing (`nondec`) → `[init_lo, I64_MAX]`
    - All updates non-increasing (`noninc`) → `[I64_MIN, init_hi]`
    - Any non-monotone jump (`!nondec && !noninc`) → `Iv.top` (rejected!). -/
def loopVarMonotoneIv (aenv : AEnv) (varName : String) (initIv : Iv) (body : List LoopStmt) : Iv :=
  if !noDirectWriteStmts varName body then Iv.top
  else
    let st := analyzeMonoStmts aenv varName body
    if !st.saw then initIv
    else if st.nondec then
      match initIv.lo with
      | some lo => Iv.closed lo I64_MAX
      | none => Iv.top
    else if st.noninc then
      match initIv.hi with
      | some hi => Iv.closed I64_MIN hi
      | none => Iv.top
    else Iv.top

/-- Soundness of `classifyUpdate`: if `nondec = true`, the update value `v ≥ cenv varName`;
    if `noninc = true`, `v ≤ cenv varName`. -/
theorem classifyUpdate_sound {cenv : CEnv} {aenv : AEnv} {varName : String} {rhs : Expr} {v : Int}
    (hag : envAgrees cenv aenv) (hev : evalExpr cenv rhs = some v) :
    ((classifyUpdate aenv varName rhs).nondec = true → cenv varName ≤ v) ∧
    ((classifyUpdate aenv varName rhs).noninc = true → v ≤ cenv varName) ∧
    (classifyUpdate aenv varName rhs).saw = true := by
  unfold classifyUpdate
  cases rhs with
  | bin op l r =>
    cases op with
    | add =>
      cases l with
      | var x =>
        dsimp only
        split
        · rename_i hcond
          simp [Bool.and_eq_true] at hcond
          have hx : x = varName := hcond.1
          subst hx
          have ⟨d, hd, hd0⟩ := exprNonNeg_sound hag hcond.2
          have hxi : evalExpr cenv (.var x) = some (cenv x) := by
            simp [evalExpr, (inI64Bool_iff (cenv x)).mpr (hag x).1]
          unfold evalExpr at hev
          rw [hxi, hd] at hev
          have ⟨hv, _⟩ := checkedAdd_sound hev
          exact ⟨(fun _ => by omega), (fun h => by cases h), rfl⟩
        · exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩
      | _ => exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩
    | sub =>
      cases l with
      | var x =>
        dsimp only
        split
        · rename_i hcond
          simp [Bool.and_eq_true] at hcond
          have hx : x = varName := hcond.1
          subst hx
          have ⟨d, hd, hd0⟩ := exprNonNeg_sound hag hcond.2
          have hxi : evalExpr cenv (.var x) = some (cenv x) := by
            simp [evalExpr, (inI64Bool_iff (cenv x)).mpr (hag x).1]
          unfold evalExpr at hev
          rw [hxi, hd] at hev
          have ⟨hv, _⟩ := checkedSub_sound hev
          exact ⟨(fun h => by cases h), (fun _ => by omega), rfl⟩
        · exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩
      | _ => exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩
    | mul => exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩
  | _ => exact ⟨(fun h => by cases h), (fun h => by cases h), rfl⟩

/-- Tuple binding preserves `cenv varName` whenever `noDirectBindList varName lhss = true`. -/
theorem execTupleBind_preserves_var {cenv0 cenvCur cenv' : CEnv} {pnm varName : String}
    {acc upd : Option Int} {lhss : List String} {rhss : List Expr}
    (hnd : noDirectBindList varName lhss = true)
    (hex : execTupleBind cenv0 cenvCur pnm acc lhss rhss = some (cenv', upd)) :
    cenv' varName = cenvCur varName := by
  induction lhss generalizing cenvCur acc rhss with
  | nil => unfold execTupleBind at hex; cases hex; rfl
  | cons l ls ih =>
    cases rhss with
    | nil => unfold execTupleBind at hex; cases hex
    | cons r rs =>
      unfold noDirectBindList at hnd
      simp [Bool.and_eq_true] at hnd
      unfold execTupleBind at hex
      cases hev : evalExpr cenv0 r with
      | none => simp [hev] at hex
      | some v =>
        simp [hev] at hex
        rw [ih hnd.2 hex]
        unfold cenvSet
        have hne : (varName == l) = false := by
          by_cases h : varName = l
          · subst h; simp at hnd
          · simp [h]
        simp [hne]

/-- Soundness of `classifyTupleUpdates` for all three monotonicity properties (nondec, noninc, !saw). -/
theorem classifyTupleUpdates_sound {cenv0 cenvCur cenv' : CEnv} {aenv0 : AEnv}
    {varName : String} {acc upd : Option Int} {lhss : List String} {rhss : List Expr}
    (hag0 : envAgrees cenv0 aenv0)
    (hex : execTupleBind cenv0 cenvCur (varName ++ "'") acc lhss rhss = some (cenv', upd)) :
    ((classifyTupleUpdates aenv0 varName (varName ++ "'") lhss rhss).nondec = true →
      (∀ v, acc = some v → cenv0 varName ≤ v) → (∀ v, upd = some v → cenv0 varName ≤ v)) ∧
    ((classifyTupleUpdates aenv0 varName (varName ++ "'") lhss rhss).noninc = true →
      (∀ v, acc = some v → v ≤ cenv0 varName) → (∀ v, upd = some v → v ≤ cenv0 varName)) ∧
    ((classifyTupleUpdates aenv0 varName (varName ++ "'") lhss rhss).saw = false →
      acc = none → upd = none) := by
  induction lhss generalizing cenvCur acc rhss with
  | nil =>
    unfold execTupleBind at hex
    cases hex
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
  | cons l ls ih =>
    cases rhss with
    | nil => unfold execTupleBind at hex; cases hex
    | cons r rs =>
      unfold execTupleBind at hex
      cases hev : evalExpr cenv0 r with
      | none => simp [hev] at hex
      | some v =>
        simp [hev] at hex
        have ⟨hnd_tl, hni_tl, hns_tl⟩ := ih hex
        have ⟨hc_nd, hc_ni, hc_saw⟩ := classifyUpdate_sound (varName := varName) hag0 hev
        refine ⟨?_, ?_, ?_⟩
        · intro hnd hacc
          unfold classifyTupleUpdates at hnd
          have ⟨h1, h2⟩ := MonoState.comb_nondec hnd
          apply hnd_tl h2
          intro w hw
          by_cases hlp : l = varName ++ "'"
          · subst hlp; simp at hw h1; subst hw; exact hc_nd h1
          · simp [hlp] at hw; exact hacc w hw
        · intro hni hacc
          unfold classifyTupleUpdates at hni
          have ⟨h1, h2⟩ := MonoState.comb_noninc hni
          apply hni_tl h2
          intro w hw
          by_cases hlp : l = varName ++ "'"
          · subst hlp; simp at hw h1; subst hw; exact hc_ni h1
          · simp [hlp] at hw; exact hacc w hw
        · intro hns hacc
          unfold classifyTupleUpdates at hns
          have ⟨h1, h2⟩ := MonoState.comb_not_saw hns
          apply hns_tl h2
          by_cases hlp : l = varName ++ "'"
          · subst hlp; simp at h1; rw [hc_saw] at h1; cases h1
          · simp [hlp, hacc]

/-- Helper for `analyzeMonoArms` membership projection. -/
theorem analyzeMonoArms_mem {aenv : AEnv} {varName : String}
    {arms : List (Option Cond × List LoopStmt)} {g : Option Cond} {body : List LoopStmt}
    (hmem : (g, body) ∈ arms) :
    let ae := match g with | none => aenv | some gc => narrowCond aenv gc true
    ((analyzeMonoArms aenv varName arms).nondec = true → (analyzeMonoStmts ae varName body).nondec = true) ∧
    ((analyzeMonoArms aenv varName arms).noninc = true → (analyzeMonoStmts ae varName body).noninc = true) ∧
    ((analyzeMonoArms aenv varName arms).saw = false → (analyzeMonoStmts ae varName body).saw = false) := by
  cases g with
  | none =>
    induction arms with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨g0, b0⟩
      unfold analyzeMonoArms
      cases hmem with
      | head =>
        exact ⟨fun h => (MonoState.comb_nondec h).1,
               fun h => (MonoState.comb_noninc h).1,
               fun h => (MonoState.comb_not_saw h).1⟩
      | tail _ htl =>
        have ⟨i1, i2, i3⟩ := ih htl
        exact ⟨fun h => i1 (MonoState.comb_nondec h).2,
               fun h => i2 (MonoState.comb_noninc h).2,
               fun h => i3 (MonoState.comb_not_saw h).2⟩
  | some gc =>
    induction arms with
    | nil => cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨g0, b0⟩
      unfold analyzeMonoArms
      cases hmem with
      | head =>
        exact ⟨fun h => (MonoState.comb_nondec h).1,
               fun h => (MonoState.comb_noninc h).1,
               fun h => (MonoState.comb_not_saw h).1⟩
      | tail _ htl =>
        have ⟨i1, i2, i3⟩ := ih htl
        exact ⟨fun h => i1 (MonoState.comb_nondec h).2,
               fun h => i2 (MonoState.comb_noninc h).2,
               fun h => i3 (MonoState.comb_not_saw h).2⟩

theorem noDirectWriteArms_mem {varName : String}
    {arms : List (Option Cond × List LoopStmt)} {g : Option Cond} {body : List LoopStmt}
    (hnd : noDirectWriteArms varName arms = true) (hmem : (g, body) ∈ arms) :
    noDirectWriteStmts varName body = true := by
  induction arms with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold noDirectWriteArms at hnd
    simp [Bool.and_eq_true] at hnd
    cases hmem with
    | head => exact hnd.1
    | tail _ htl => exact ih hnd.2 htl

-- Helper: every primed update produced by `ExecStmt` / `ExecStmts` fits in signed 64-bit bounds.
mutual
  theorem execStmt_upd_inI64 {pnm : String} {d : Nat} {cenv cenv' : CEnv} {s : LoopStmt} {upd : Option Int}
      (hex : ExecStmt pnm d cenv s cenv' upd) : ∀ w, upd = some w → inI64 w := by
    cases hex with
    | bindSingle _ lhs _ vv _ hi =>
      intro w hw
      by_cases hlp : lhs = pnm
      · subst hlp; simp at hw; subst hw; exact hi
      · simp [hlp] at hw
    | bindTuple _ _ lh rh _ hx =>
      intro w hw
      have htg : ∀ cCur acc l r, (∀ x, acc = some x → inI64 x) →
          execTupleBind cenv cCur pnm acc l r = some (cenv', upd) → inI64 w := by
        intro cCur acc l r
        induction l generalizing cCur acc r with
        | nil => intro ha h; unfold execTupleBind at h; cases h; exact ha w hw
        | cons a as iha =>
          cases r with
          | nil => intro _ h; unfold execTupleBind at h; cases h
          | cons b bs =>
            intro ha h; unfold execTupleBind at h
            cases he : evalExpr cenv b with
            | none => simp [he] at h
            | some vb =>
              simp [he] at h
              apply iha _ _ bs _ h
              intro x hx
              by_cases hl : a = pnm
              · subst hl; simp at hx; subst hx; exact evalExpr_inI64 he
              · simp [hl] at hx; exact ha x hx
      exact htg cenv none lh rh (fun _ h => by cases h) hx
    | ifTrue _ _ _ _ _ _ _ _ hts => exact execStmts_upd_inI64 hts
    | ifFalse _ _ _ _ _ _ _ _ hes => exact execStmts_upd_inI64 hes
    | matchArm _ _ _ _ _ _ _ _ _ hb => exact execStmts_upd_inI64 hb
    | block _ _ _ _ _ hss => exact execStmts_upd_inI64 hss
    | whileGuard _ _ _ => intro _ hw; cases hw
  termination_by d

  theorem execStmts_upd_inI64 {pnm : String} {d : Nat} {cenv cenv' : CEnv} {ss : List LoopStmt} {upd : Option Int}
      (hex : ExecStmts pnm d cenv ss cenv' upd) : ∀ w, upd = some w → inI64 w := by
    cases hex with
    | nil _ => intro _ hw; cases hw
    | cons _ _ _ _ _ _ _ u1 u2 hs hss =>
      intro w hw
      cases u2 with
      | none => exact execStmt_upd_inI64 hs w hw
      | some z => cases hw; exact execStmts_upd_inI64 hss w rfl
  termination_by d
end

-- Mutual soundness of unannotated loop-variable monotone analysis across ALL nested
-- `if`, `match`, blocks, and tuple destructuring (`CLAUDE_AUDIT` S36).
mutual
  theorem analyzeMonoStmt_sound {varName : String} {d : Nat} {cenv cenv' : CEnv}
      {s : LoopStmt} {upd : Option Int}
      (hex : ExecStmt (varName ++ "'") d cenv s cenv' upd)
      {aenv : AEnv} (hag : envAgrees cenv aenv)
      (hnd : noDirectWriteStmt varName s = true) :
      let r := analyzeMonoStmt aenv varName s
      cenv' varName = cenv varName ∧
      envAgrees cenv' r.2 ∧
      (r.1.nondec = true → ∀ v, upd = some v → inI64 v ∧ cenv varName ≤ v) ∧
      (r.1.noninc = true → ∀ v, upd = some v → inI64 v ∧ v ≤ cenv varName) ∧
      (r.1.saw = false → upd = none) := by
    cases hex with
    | bindSingle cenv lhs rhs v hev hi64 =>
      unfold noDirectWriteStmt at hnd
      unfold analyzeMonoStmt
      dsimp only
      have hneq : (varName == lhs) = false := by
        by_cases h : varName = lhs
        · subst h; simp at hnd
        · simp [h]
      have hmem_iv : (match evalExprIvNoOverflow aenv rhs with | some x => x | none => Iv.top).mem v := by
        cases habs : evalExprIvNoOverflow aenv rhs with
        | none => exact Iv.mem_top v
        | some iv =>
          have ⟨v2, hv2, _, hmem2⟩ := evalExprIvNoOverflow_sound hag habs
          rw [hv2] at hev; cases hev; exact hmem2
      have ⟨hc_nd, hc_ni, hc_saw⟩ := classifyUpdate_sound (varName := varName) hag hev
      refine ⟨by simp [cenvSet, hneq], envAgrees_set hag hi64 hmem_iv, ?_, ?_, ?_⟩
      · intro hst w hw
        by_cases hlp : lhs = varName ++ "'"
        · subst hlp; simp at hst hw; subst hw; exact ⟨hi64, hc_nd hst⟩
        · simp [hlp] at hw
      · intro hst w hw
        by_cases hlp : lhs = varName ++ "'"
        · subst hlp; simp at hst hw; subst hw; exact ⟨hi64, hc_ni hst⟩
        · simp [hlp] at hw
      · intro hns
        by_cases hlp : lhs = varName ++ "'"
        · subst hlp; simp at hns; rw [hc_saw] at hns; cases hns
        · simp [hlp]
    | bindTuple cenv cenv' lhss rhss upd hexT =>
      unfold noDirectWriteStmt at hnd
      unfold analyzeMonoStmt
      dsimp only
      have hpres := execTupleBind_preserves_var hnd hexT
      have hag' := evalTupleBindEnv_agrees hag hag hexT
      have ⟨ht_nd, ht_ni, ht_ns⟩ := classifyTupleUpdates_sound (varName := varName) hag hexT
      have hupd_i64 := execStmt_upd_inI64 (ExecStmt.bindTuple cenv cenv' lhss rhss upd hexT)
      refine ⟨hpres, hag', ?_, ?_, ?_⟩
      · intro h1 w hw; exact ⟨hupd_i64 w hw, ht_nd h1 (fun _ h => nomatch h) w hw⟩
      · intro h1 w hw; exact ⟨hupd_i64 w hw, ht_ni h1 (fun _ h => nomatch h) w hw⟩
      · intro h1; exact ht_ns h1 rfl
    | ifTrue d0 cenv cenv' cond ts es upd hc hts =>
      unfold noDirectWriteStmt at hnd; simp [Bool.and_eq_true] at hnd
      unfold analyzeMonoStmt; dsimp only
      have ⟨_, i_nd, i_ni, i_ns⟩ := analyzeMonoStmts_sound hts (narrowCond_sound cond true hag hc) hnd.1
      exact ⟨rfl, hag,
             fun h => i_nd (MonoState.comb_nondec h).1,
             fun h => i_ni (MonoState.comb_noninc h).1,
             fun h => i_ns (MonoState.comb_not_saw h).1⟩
    | ifFalse d0 cenv cenv' cond ts es upd hc hes =>
      unfold noDirectWriteStmt at hnd; simp [Bool.and_eq_true] at hnd
      unfold analyzeMonoStmt; dsimp only
      have ⟨_, i_nd, i_ni, i_ns⟩ := analyzeMonoStmts_sound hes (narrowCond_sound cond false hag hc) hnd.2
      exact ⟨rfl, hag,
             fun h => i_nd (MonoState.comb_nondec h).2,
             fun h => i_ni (MonoState.comb_noninc h).2,
             fun h => i_ns (MonoState.comb_not_saw h).2⟩
    | matchArm d0 cenv cenv' arms g body upd hmem hguard hbody =>
      unfold noDirectWriteStmt at hnd
      unfold analyzeMonoStmt; dsimp only
      have hnd_b := noDirectWriteArms_mem hnd hmem
      cases g with
      | none =>
        have ⟨_, i_nd, i_ni, i_ns⟩ := analyzeMonoStmts_sound hbody hag hnd_b
        have ⟨p_nd, p_ni, p_ns⟩ := analyzeMonoArms_mem (aenv := aenv) (varName := varName) hmem
        exact ⟨rfl, hag, fun h => i_nd (p_nd h), fun h => i_ni (p_ni h), fun h => i_ns (p_ns h)⟩
      | some gc =>
        have hag_arm := narrowCond_sound gc true hag (hguard gc rfl)
        have ⟨_, i_nd, i_ni, i_ns⟩ := analyzeMonoStmts_sound hbody hag_arm hnd_b
        have ⟨p_nd, p_ni, p_ns⟩ := analyzeMonoArms_mem (aenv := aenv) (varName := varName) hmem
        exact ⟨rfl, hag, fun h => i_nd (p_nd h), fun h => i_ni (p_ni h), fun h => i_ns (p_ns h)⟩
    | block d0 cenv cenv' ss upd hss =>
      unfold noDirectWriteStmt at hnd
      unfold analyzeMonoStmt; dsimp only
      have ⟨_, i_nd, i_ni, i_ns⟩ := analyzeMonoStmts_sound hss hag hnd
      exact ⟨rfl, hag, i_nd, i_ni, i_ns⟩
    | whileGuard cenv cond hc =>
      unfold analyzeMonoStmt; dsimp only
      exact ⟨rfl, narrowCond_sound cond true hag hc,
             (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ => rfl)⟩
  termination_by d

  theorem analyzeMonoStmts_sound {varName : String} {d : Nat} {cenv cenv' : CEnv}
      {ss : List LoopStmt} {upd : Option Int}
      (hex : ExecStmts (varName ++ "'") d cenv ss cenv' upd)
      {aenv : AEnv} (hag : envAgrees cenv aenv)
      (hnd : noDirectWriteStmts varName ss = true) :
      let st := analyzeMonoStmts aenv varName ss
      cenv' varName = cenv varName ∧
      (st.nondec = true → ∀ v, upd = some v → inI64 v ∧ cenv varName ≤ v) ∧
      (st.noninc = true → ∀ v, upd = some v → inI64 v ∧ v ≤ cenv varName) ∧
      (st.saw = false → upd = none) := by
    cases hex with
    | nil cenv =>
      exact ⟨rfl, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ => rfl)⟩
    | cons d1 d2 cenv cenv1 cenv2 s ss u1 u2 hs hss =>
      unfold noDirectWriteStmts at hnd; simp [Bool.and_eq_true] at hnd
      unfold analyzeMonoStmts; dsimp only
      have ⟨hpres1, hag1, nd1, ni1, ns1⟩ := analyzeMonoStmt_sound hs hag hnd.1
      have ⟨hpres2, nd2, ni2, ns2⟩ := analyzeMonoStmts_sound hss hag1 hnd.2
      refine ⟨by rw [hpres2, hpres1], ?_, ?_, ?_⟩
      · intro hnd_c v hv
        have ⟨h1, h2⟩ := MonoState.comb_nondec hnd_c
        cases u2 with
        | none => exact nd1 h1 v hv
        | some w =>
          cases hv
          have ⟨hi, hle⟩ := nd2 h2 v rfl
          rw [hpres1] at hle
          exact ⟨hi, hle⟩
      · intro hni_c v hv
        have ⟨h1, h2⟩ := MonoState.comb_noninc hni_c
        cases u2 with
        | none => exact ni1 h1 v hv
        | some w =>
          cases hv
          have ⟨hi, hle⟩ := ni2 h2 v rfl
          rw [hpres1] at hle
          exact ⟨hi, hle⟩
      · intro hns_c
        have ⟨h1, h2⟩ := MonoState.comb_not_saw hns_c
        rw [ns2 h2, ns1 h1]
  termination_by d
end

/-- S36 Multi-Step Unannotated Monotone Loop-Variable Soundness Theorem:
    if `aenv` is invariant for non-`varName` variables (i.e. `aenv varName = Iv.top`),
    then `loopVarMonotoneIv` is a sound inductive invariant over ALL `n : Nat` iterations! -/
theorem loopVarMonotoneIv_n_steps_sound {aenv : AEnv} {varName : String}
    {initIv : Iv} {body : List LoopStmt} {cenv0 cenvN : CEnv} {n : Nat}
    (ha_top : aenv varName = Iv.top)
    (hag0 : envAgrees cenv0 aenv)
    (hinit : initIv.mem (cenv0 varName))
    (hrun : LoopIterN varName body n cenv0 cenvN) :
    inI64 (cenvN varName) ∧ (loopVarMonotoneIv aenv varName initIv body).mem (cenvN varName) := by
  unfold loopVarMonotoneIv
  by_cases hnd : noDirectWriteStmts varName body = true
  · simp [hnd]
    have hstep_gen : ∀ c0 c1, envAgrees c0 aenv →
        LoopIterStep varName body c0 c1 →
        envAgrees c1 aenv ∧
        ((analyzeMonoStmts aenv varName body).nondec = true → c0 varName ≤ c1 varName) ∧
        ((analyzeMonoStmts aenv varName body).noninc = true → c1 varName ≤ c0 varName) ∧
        ((analyzeMonoStmts aenv varName body).saw = false → c1 varName = c0 varName) := by
      intro c0 c1 hag hst
      rcases hst with ⟨_d, cEnd, upd, hex, rfl⟩
      have ⟨_, h_nd, h_ni, h_ns⟩ := analyzeMonoStmts_sound hex hag hnd
      cases upd with
      | none => exact ⟨hag, fun _ => Int.le_refl _, fun _ => Int.le_refl _, fun _ => rfl⟩
      | some v =>
        have hv_i64 : inI64 v := execStmts_upd_inI64 hex v rfl
        have hag1 : envAgrees (cenvSet c0 varName v) aenv := by
          intro x
          unfold cenvSet
          by_cases hxv : (x == varName) = true
          · have hx : x = varName := by simpa using hxv
            subst hx; simp [ha_top]; exact ⟨hv_i64, Iv.mem_top v⟩
          · simp [hxv]; exact hag x
        refine ⟨hag1, ?_, ?_, ?_⟩
        · intro h1; simp [cenvSet]; exact (h_nd h1 v rfl).2
        · intro h1; simp [cenvSet]; exact (h_ni h1 v rfl).2
        · intro h1; have hnone := h_ns h1; cases hnone
    have hmulti_gen : ∀ {k cA cB}, LoopIterN varName body k cA cB → envAgrees cA aenv →
        envAgrees cB aenv ∧
        ((analyzeMonoStmts aenv varName body).nondec = true → cA varName ≤ cB varName) ∧
        ((analyzeMonoStmts aenv varName body).noninc = true → cB varName ≤ cA varName) ∧
        ((analyzeMonoStmts aenv varName body).saw = false → cB varName = cA varName) := by
      intro k cA cB hr
      induction hr with
      | zero c => intro hag; exact ⟨hag, fun _ => Int.le_refl _, fun _ => Int.le_refl _, fun _ => rfl⟩
      | step hst _ ih =>
        intro hag
        have ⟨hag1, s_nd, s_ni, s_ns⟩ := hstep_gen _ _ hag hst
        have ⟨hagN, r_nd, r_ni, r_ns⟩ := ih hag1
        exact ⟨hagN,
               fun h => Int.le_trans (s_nd h) (r_nd h),
               fun h => Int.le_trans (r_ni h) (s_ni h),
               fun h => by rw [r_ns h, s_ns h]⟩
    have hmulti := hmulti_gen hrun hag0
    rcases hmulti with ⟨hagN, m_nd, m_ni, m_ns⟩
    refine ⟨(hagN varName).1, ?_⟩
    cases hsaw : (analyzeMonoStmts aenv varName body).saw with
    | false =>
      simp
      rw [m_ns hsaw]
      exact hinit
    | true =>
      simp
      cases hnd_m : (analyzeMonoStmts aenv varName body).nondec with
      | true =>
        simp
        cases hlo : initIv.lo with
        | none => exact Iv.mem_top _
        | some lo =>
          exact Iv.mem_closed (Int.le_trans (hinit.1 lo hlo) (m_nd hnd_m)) (hagN varName).1.2
      | false =>
        simp
        cases hni_m : (analyzeMonoStmts aenv varName body).noninc with
        | true =>
          simp
          cases hhi : initIv.hi with
          | none => exact Iv.mem_top _
          | some hi =>
            exact Iv.mem_closed (hagN varName).1.1 (Int.le_trans (m_ni hni_m) (hinit.2 hi hhi))
        | false =>
          simp
          exact Iv.mem_top _
  · have hndf : noDirectWriteStmts varName body = false := by
      cases h : noDirectWriteStmts varName body <;> simp_all
    simp [hndf]
    have hfin_gen : ∀ {k cA cB}, LoopIterN varName body k cA cB → inI64 (cA varName) → inI64 (cB varName) := by
      intro k cA cB hr
      induction hr with
      | zero _ => intro hi; exact hi
      | step hst _ ih =>
        intro hi
        apply ih
        rcases hst with ⟨_d, cEnd, upd, hex, rfl⟩
        cases upd with
        | none => exact hi
        | some v => simp [cenvSet]; exact execStmts_upd_inI64 hex v rfl
    exact ⟨hfin_gen hrun (hag0 varName).1, Iv.mem_top _⟩

/-- S36 Non-Monotone Jump Rejection (Mixed Inc/Dec in nested `if`):
    a loop with `if c then x' = x + 1 else x' = x - 1` is REJECTED to `Iv.top`. -/
theorem loopVarMonotoneIv_rejects_mixed_inc_dec (aenv : AEnv) (cond : Cond) :
    loopVarMonotoneIv aenv "x" (Iv.singleton 0)
      [.ifStmt cond
        [.bindSingle "x'" (.bin .add (.var "x") (.lit 1))]
        [.bindSingle "x'" (.bin .sub (.var "x") (.lit 1))]] = Iv.top := by
  simp [loopVarMonotoneIv, noDirectWriteStmts, noDirectWriteStmt,
        analyzeMonoStmts, analyzeMonoStmt, classifyUpdate, exprNonNeg,
        evalExprIvNoOverflow, inI64Bool, I64_MIN, I64_MAX, Iv.singleton, Iv.closed,
        MonoState.comb, MonoState.init]

/-- S36 Non-Monotone Jump Rejection (Arbitrary Constant Reset in `match` arm):
    a loop with `match` arm assigning `x' = -5` is REJECTED to `Iv.top`. -/
theorem loopVarMonotoneIv_rejects_arbitrary_jump (aenv : AEnv) :
    loopVarMonotoneIv aenv "x" (Iv.singleton 0)
      [.matchStmt [
        (none, [.bindSingle "x'" (.bin .add (.var "x") (.lit 1))]),
        (none, [.bindSingle "x'" (.lit (-5))])
      ]] = Iv.top := by
  simp [loopVarMonotoneIv, noDirectWriteStmts, noDirectWriteStmt, noDirectWriteArms,
        analyzeMonoStmts, analyzeMonoStmt, analyzeMonoArms, classifyUpdate, exprNonNeg,
        evalExprIvNoOverflow, inI64Bool, I64_MIN, I64_MAX, Iv.singleton, Iv.closed,
        MonoState.comb, MonoState.init, MonoState.nonMonotone]

/-- S36 Non-Monotone Jump Rejection inside Tuple Destructuring:
    `(x', y') = (x * 2, 0)` is REJECTED to `Iv.top`. -/
theorem loopVarMonotoneIv_rejects_tuple_mul_jump (aenv : AEnv) :
    loopVarMonotoneIv aenv "x" (Iv.singleton 1)
      [.bindTuple ["x'", "y'"] [.bin .mul (.var "x") (.lit 2), .lit 0]] = Iv.top := by
  simp [loopVarMonotoneIv, noDirectWriteStmts, noDirectWriteStmt, noDirectBindList,
        analyzeMonoStmts, analyzeMonoStmt, classifyTupleUpdates, classifyUpdate,
        MonoState.comb, MonoState.init, MonoState.nonMonotone]

/-! ============================================================================
    PART 5: CLAUDE_AUDIT S43 — CROSS-MODULE COMPILE-TIME CONSTANT RANGE BOUND
            EVALUATION & STRICT `#unbounded` VS `#invalidBound` SEPARATION
    ============================================================================ -/

/-- Binary operators supported in compile-time constant range bound expressions
    (mirrors `eval_const_int_in_unit` in `static_range_const.zed`). -/
inductive ConstBinOp where
  | add | sub | mul | intDiv | mod | pow
  deriving DecidableEq, Repr

/-- Compile-time constant expression AST supporting cross-module constant references
    (`cImport modName symName`) and non-constant runtime expressions (`cRuntime`). -/
inductive ConstExpr where
  | cLit (v : Int)
  | cLocal (name : String)
  | cImport (modName : String) (symName : String)
  | cNeg (e : ConstExpr)
  | cBin (op : ConstBinOp) (lhs rhs : ConstExpr)
  | cRuntime (tag : String)
  deriving DecidableEq, Repr

/-- Module constant table mapping `(modName, symName)` to its top-level constant RHS expression. -/
abbrev ModTable := String → String → Option ConstExpr

/-- Three-way range bound evaluation result (mirrors `type RangeBoundEval` in `static_range_const.zed`):
    strictly separates omitted bounds (`unbounded`) from written invalid/unknown bounds (`invalidBound`). -/
inductive RangeBoundEval where
  | unbounded
  | finite (v : Int)
  | invalidBound
  deriving DecidableEq, Repr

/-- Fuel-bounded cross-module compile-time integer constant evaluator with exact 64-bit
    overflow checking (`eval_const_int_in_unit` extended across a module graph). -/
def evalConstCrossMod (mt : ModTable) (curMod : String) : ConstExpr → Nat → Option Int
  | _, 0 => none
  | .cLit v, _ + 1 => if inI64Bool v then some v else none
  | .cLocal nm, fuel + 1 =>
    match mt curMod nm with
    | none => none
    | some rhs => evalConstCrossMod mt curMod rhs fuel
  | .cImport targetMod symNm, fuel + 1 =>
    match mt targetMod symNm with
    | none => none
    | some rhs => evalConstCrossMod mt targetMod rhs fuel
  | .cNeg e, fuel + 1 =>
    match evalConstCrossMod mt curMod e fuel with
    | none => none
    | some v => checkedNeg v
  | .cBin op l r, fuel + 1 =>
    match evalConstCrossMod mt curMod l fuel, evalConstCrossMod mt curMod r fuel with
    | some lv, some rv =>
      match op with
      | .add => checkedAdd lv rv
      | .sub => checkedSub lv rv
      | .mul => checkedMul lv rv
      | .intDiv => checkedDiv lv rv
      | .mod => checkedMod lv rv
      | .pow => checkedPow lv rv
    | _, _ => none
  | .cRuntime _, _ + 1 => none

/-- Default recursion depth matching `static_range_const.zed` (`depth = 16`). -/
def CONST_EVAL_DEPTH : Nat := 16

/-- Evaluates an optional range bound expression in module `curMod`, preserving the strict
    three-way separation between `none ↦ unbounded` and failing `some e ↦ invalidBound`. -/
def evalRangeBoundCrossMod (mt : ModTable) (curMod : String) : Option ConstExpr → RangeBoundEval
  | none => .unbounded
  | some e =>
    match evalConstCrossMod mt curMod e CONST_EVAL_DEPTH with
    | some v => .finite v
    | none => .invalidBound

/-- Resolves a declared integer range type `int[lo..=hi]` (`incl = true`) or `int[lo..<hi]`
    (`incl = false`) in module `curMod` (mirrors `apply_range_bound_meta` in `static_facets.zed`).
    Returns `none` (`E_INVALID_RANGE`) on any invalid/undefined/overflowing bound or empty range. -/
def resolveRangeMeta (mt : ModTable) (curMod : String)
    (loOpt hiOpt : Option ConstExpr) (incl : Bool) : Option Iv :=
  match evalRangeBoundCrossMod mt curMod loOpt, evalRangeBoundCrossMod mt curMod hiOpt with
  | .invalidBound, _ => none
  | _, .invalidBound => none
  | .unbounded, .unbounded => some Iv.i64Full
  | .finite lo, .unbounded => some (Iv.closed lo I64_MAX)
  | .unbounded, .finite hi =>
    if !incl && hi == I64_MIN then none
    else some (Iv.closed I64_MIN (if incl then hi else hi - 1))
  | .finite lo, .finite hi =>
    if (if incl then lo > hi else lo ≥ hi) then none
    else some (Iv.closed lo (if incl then hi else hi - 1))

/-- Every successfully evaluated cross-module constant lies in signed 64-bit bounds. -/
theorem evalConstCrossMod_inI64 {mt : ModTable} {m : String} {e : ConstExpr} {fuel : Nat} {v : Int}
    (h : evalConstCrossMod mt m e fuel = some v) : inI64 v := by
  induction fuel generalizing m e v with
  | zero => simp [evalConstCrossMod] at h
  | succ f ih =>
    cases e with
    | cLit n =>
      unfold evalConstCrossMod at h
      split at h
      · cases h; exact (inI64Bool_iff _).mp ‹_›
      · cases h
    | cLocal nm =>
      unfold evalConstCrossMod at h
      cases hm : mt m nm with
      | none => simp [hm] at h
      | some rhs => simp [hm] at h; exact ih h
    | cImport tm sn =>
      unfold evalConstCrossMod at h
      cases hm : mt tm sn with
      | none => simp [hm] at h
      | some rhs => simp [hm] at h; exact ih h
    | cNeg sub =>
      unfold evalConstCrossMod at h
      cases hs : evalConstCrossMod mt m sub f with
      | none => simp [hs] at h
      | some vs => simp [hs] at h; exact (checkedNeg_sound h).2
    | cBin op l r =>
      unfold evalConstCrossMod at h
      cases hl : evalConstCrossMod mt m l f <;> cases hr : evalConstCrossMod mt m r f <;>
        simp [hl, hr] at h
      cases op with
      | add => exact (checkedAdd_sound h).2
      | sub => exact (checkedSub_sound h).2
      | mul => exact (checkedMul_sound h).2
      | intDiv => exact (checkedDiv_sound h).2.2
      | mod => exact (checkedMod_sound h).2.2
      | pow => exact checkedPow_inI64 h
    | cRuntime tag => simp [evalConstCrossMod] at h

/-- Zero fuel fails closed (`none`), guaranteeing termination even on cyclic module constants. -/
theorem evalConstCrossMod_zero_fuel_none (mt : ModTable) (m : String) (e : ConstExpr) :
    evalConstCrossMod mt m e 0 = none := rfl

/-- Runtime expressions ALWAYS fail closed in compile-time constant evaluation. -/
theorem evalConstCrossMod_runtime_none (mt : ModTable) (m tag : String) (fuel : Nat) :
    evalConstCrossMod mt m (.cRuntime tag) fuel = none := by
  cases fuel <;> rfl

/-- Undefined cross-module constants ALWAYS fail closed (`none`). -/
theorem evalConstCrossMod_undef_import_none (mt : ModTable) (curMod targetMod symNm : String)
    (fuel : Nat) (hundef : mt targetMod symNm = none) :
    evalConstCrossMod mt curMod (.cImport targetMod symNm) fuel = none := by
  cases fuel with
  | zero => rfl
  | succ f => simp [evalConstCrossMod, hundef]

/-- Fuel monotonicity: increasing fuel preserves any already-converged constant value. -/
theorem evalConstCrossMod_fuel_mono {mt : ModTable} {m : String} {e : ConstExpr}
    {f1 f2 : Nat} {v : Int} (hle : f1 ≤ f2)
    (h : evalConstCrossMod mt m e f1 = some v) :
    evalConstCrossMod mt m e f2 = some v := by
  induction f1 generalizing m e f2 v with
  | zero => simp [evalConstCrossMod] at h
  | succ k ih =>
    cases f2 with
    | zero => omega
    | succ k2 =>
      have hk : k ≤ k2 := by omega
      cases e with
      | cLit n => simpa [evalConstCrossMod] using h
      | cLocal nm =>
        unfold evalConstCrossMod at h ⊢
        cases hm : mt m nm with
        | none => simp [hm] at h
        | some rhs => simp [hm] at h ⊢; exact ih hk h
      | cImport tm sn =>
        unfold evalConstCrossMod at h ⊢
        cases hm : mt tm sn with
        | none => simp [hm] at h
        | some rhs => simp [hm] at h ⊢; exact ih hk h
      | cNeg sub =>
        unfold evalConstCrossMod at h ⊢
        cases hs : evalConstCrossMod mt m sub k with
        | none => simp [hs] at h
        | some vs => simp [hs] at h; rw [ih hk hs]; exact h
      | cBin op l r =>
        unfold evalConstCrossMod at h ⊢
        cases hl : evalConstCrossMod mt m l k <;> cases hr : evalConstCrossMod mt m r k <;>
          simp [hl, hr] at h
        rw [ih hk hl, ih hk hr]; exact h
      | cRuntime tag => simp [evalConstCrossMod] at h

/-- S43 Three-Way Separation: omitted bound is `unbounded`, failing written bound is `invalidBound`. -/
theorem evalRangeBoundCrossMod_separates_omitted_invalid (mt : ModTable) (m : String)
    (e : ConstExpr) (hfail : evalConstCrossMod mt m e CONST_EVAL_DEPTH = none) :
    evalRangeBoundCrossMod mt m none = .unbounded ∧
    evalRangeBoundCrossMod mt m (some e) = .invalidBound := by
  simp [evalRangeBoundCrossMod, hfail]

/-- S43 Fail-Closed: any invalid lower bound causes `resolveRangeMeta` to return `none`. -/
theorem resolveRangeMeta_rejects_invalid_lo {mt : ModTable} {m : String}
    {loOpt hiOpt : Option ConstExpr} {incl : Bool}
    (hlo : evalRangeBoundCrossMod mt m loOpt = .invalidBound) :
    resolveRangeMeta mt m loOpt hiOpt incl = none := by
  unfold resolveRangeMeta
  rw [hlo]

/-- S43 Fail-Closed: any invalid upper bound causes `resolveRangeMeta` to return `none`. -/
theorem resolveRangeMeta_rejects_invalid_hi {mt : ModTable} {m : String}
    {loOpt hiOpt : Option ConstExpr} {incl : Bool}
    (hhi : evalRangeBoundCrossMod mt m hiOpt = .invalidBound) :
    resolveRangeMeta mt m loOpt hiOpt incl = none := by
  unfold resolveRangeMeta
  cases evalRangeBoundCrossMod mt m loOpt <;> simp [hhi]

/-- S43 Non-Emptiness: every accepted range metadata `resolveRangeMeta = some iv` is inhabited
    by at least one valid signed 64-bit integer `v`. -/
theorem resolveRangeMeta_nonempty {mt : ModTable} {m : String}
    {loOpt hiOpt : Option ConstExpr} {incl : Bool} {iv : Iv}
    (h : resolveRangeMeta mt m loOpt hiOpt incl = some iv) :
    ∃ v, inI64 v ∧ iv.mem v := by
  unfold resolveRangeMeta at h
  cases hlo : evalRangeBoundCrossMod mt m loOpt <;>
    cases hhi : evalRangeBoundCrossMod mt m hiOpt <;>
    simp [hlo, hhi] at h
  · -- unbounded, unbounded
    subst h
    refine ⟨0, ?_, Iv.mem_i64Full ?_⟩ <;> (unfold inI64 I64_MIN I64_MAX; omega)
  · -- unbounded, finite hi
    rename_i hi
    have hhi_i64 : inI64 hi := by
      cases hiOpt with
      | none => simp [evalRangeBoundCrossMod] at hhi
      | some e =>
        unfold evalRangeBoundCrossMod at hhi
        cases he : evalConstCrossMod mt m e CONST_EVAL_DEPTH with
        | none => simp [he] at hhi
        | some v => simp [he] at hhi; subst hhi; exact evalConstCrossMod_inI64 he
    cases incl with
    | true =>
      simp at h
      subst h
      exact ⟨hi, hhi_i64, Iv.mem_closed hhi_i64.1 (Int.le_refl hi)⟩
    | false =>
      simp at h
      rcases h with ⟨hne, rfl⟩
      have h1 : inI64 (hi - 1) := by unfold inI64 I64_MIN I64_MAX at hhi_i64 ⊢; unfold I64_MIN at hne; omega
      exact ⟨hi - 1, h1, Iv.mem_closed h1.1 (Int.le_refl _)⟩
  · -- finite lo, unbounded
    rename_i lo
    have hlo_i64 : inI64 lo := by
      cases loOpt with
      | none => simp [evalRangeBoundCrossMod] at hlo
      | some e =>
        unfold evalRangeBoundCrossMod at hlo
        cases he : evalConstCrossMod mt m e CONST_EVAL_DEPTH with
        | none => simp [he] at hlo
        | some v => simp [he] at hlo; subst hlo; exact evalConstCrossMod_inI64 he
    subst h
    exact ⟨lo, hlo_i64, Iv.mem_closed (Int.le_refl lo) hlo_i64.2⟩
  · -- finite lo, finite hi
    rename_i lo hi
    have hlo_i64 : inI64 lo := by
      cases loOpt with
      | none => simp [evalRangeBoundCrossMod] at hlo
      | some e =>
        unfold evalRangeBoundCrossMod at hlo
        cases he : evalConstCrossMod mt m e CONST_EVAL_DEPTH with
        | none => simp [he] at hlo
        | some v => simp [he] at hlo; subst hlo; exact evalConstCrossMod_inI64 he
    cases incl with
    | true =>
      simp at h
      rcases h with ⟨hle, rfl⟩
      exact ⟨lo, hlo_i64, Iv.mem_closed (Int.le_refl lo) hle⟩
    | false =>
      simp at h
      rcases h with ⟨hlt, rfl⟩
      exact ⟨lo, hlo_i64, Iv.mem_closed (Int.le_refl lo) (by omega)⟩

/-- Exact semantics of half-open range `int[lo..<hi]`: `iv.mem v ↔ lo ≤ v ∧ v < hi`. -/
theorem resolveRangeMeta_excl_exact {mt : ModTable} {m : String}
    {loOpt hiOpt : Option ConstExpr} {lo hi : Int} {iv : Iv}
    (hlo : evalRangeBoundCrossMod mt m loOpt = .finite lo)
    (hhi : evalRangeBoundCrossMod mt m hiOpt = .finite hi)
    (hres : resolveRangeMeta mt m loOpt hiOpt false = some iv) :
    ∀ v, iv.mem v ↔ lo ≤ v ∧ v < hi := by
  unfold resolveRangeMeta at hres
  simp [hlo, hhi] at hres
  rcases hres with ⟨_, rfl⟩
  intro v
  constructor
  · intro hm
    have h1 := hm.1 lo rfl
    have h2 := hm.2 (hi - 1) rfl
    omega
  · intro ⟨h1, h2⟩
    exact Iv.mem_closed h1 (by omega)

/-! ============================================================================
    PART 6: CLAUDE_AUDIT S43 — IMPORTED PARAMETER BOUND PRESERVATION ACROSS
            MODULE BOUNDARIES
    ============================================================================ -/

/-- A function parameter range specification declared in its defining module `defMod`. -/
structure ParamRangeSpec where
  paramName : String
  loOpt : Option ConstExpr
  hiOpt : Option ConstExpr
  incl : Bool
  deriving DecidableEq, Repr

/-- An exported function signature with its defining module `defMod` and parameter specs. -/
structure ExportedFnSig where
  defMod : String
  fnName : String
  param : ParamRangeSpec
  deriving DecidableEq, Repr

/-- S43 Imported Parameter Bound Resolution:
    ALWAYS evaluates the imported function's parameter range bounds inside `sig.defMod`,
    NEVER inside the caller module! -/
def resolveImportedParamBound (mt : ModTable) (sig : ExportedFnSig) : Option Iv :=
  resolveRangeMeta mt sig.defMod sig.param.loOpt sig.param.hiOpt sig.param.incl

/-- Cross-module call-site argument check in `callerMod`:
    resolves `sig`'s parameter bound in `sig.defMod` and checks `argExpr` under `callerAenv`. -/
def checkCrossModCall (mt : ModTable) (_callerMod : String) (callerAenv : AEnv)
    (sig : ExportedFnSig) (argExpr : Expr) : Bool :=
  match resolveImportedParamBound mt sig with
  | none => false
  | some paramIv => exprInRangeNoOverflow callerAenv argExpr paramIv

/-- Predicate stating that a constant expression only references modules in a closed set `S`. -/
def constExprOnlyUsesMods (S : String → Prop) : ConstExpr → Prop
  | .cLit _ => True
  | .cLocal _ => True
  | .cImport tm _ => S tm
  | .cNeg e => constExprOnlyUsesMods S e
  | .cBin _ l r => constExprOnlyUsesMods S l ∧ constExprOnlyUsesMods S r
  | .cRuntime _ => True

/-- Two module tables agree on all modules in `S` (and `S` is closed under constant references). -/
def modTableAgreesOn (S : String → Prop) (mt1 mt2 : ModTable) : Prop :=
  (∀ m nm, S m → mt1 m nm = mt2 m nm) ∧
  (∀ m nm e, S m → mt1 m nm = some e → constExprOnlyUsesMods S e)

/-- Module-table agreement preserves `evalConstCrossMod` for every module in `S`. -/
theorem evalConstCrossMod_agrees_on {S : String → Prop} {mt1 mt2 : ModTable}
    (hag : modTableAgreesOn S mt1 mt2) :
    ∀ fuel m e, S m → constExprOnlyUsesMods S e →
      evalConstCrossMod mt1 m e fuel = evalConstCrossMod mt2 m e fuel := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ f ih =>
    intro m e hm he
    cases e with
    | cLit n => rfl
    | cLocal nm =>
      unfold evalConstCrossMod
      rw [hag.1 m nm hm]
      cases h2 : mt2 m nm with
      | none => rfl
      | some rhs =>
        have h1 : mt1 m nm = some rhs := by rw [hag.1 m nm hm]; exact h2
        exact ih m rhs hm (hag.2 m nm rhs hm h1)
    | cImport tm sn =>
      unfold evalConstCrossMod
      have htm : S tm := he
      rw [hag.1 tm sn htm]
      cases h2 : mt2 tm sn with
      | none => rfl
      | some rhs =>
        have h1 : mt1 tm sn = some rhs := by rw [hag.1 tm sn htm]; exact h2
        exact ih tm rhs htm (hag.2 tm sn rhs htm h1)
    | cNeg sub =>
      unfold evalConstCrossMod
      rw [ih m sub hm he]
    | cBin op l r =>
      unfold evalConstCrossMod
      rw [ih m l hm he.1, ih m r hm he.2]
    | cRuntime tag => rfl

/-- S43 Imported Parameter Bound Preservation Theorem:
    modifying, adding, or shadowing constants in `callerMod` (outside `sig.defMod`'s
    dependency closure `S`) leaves `resolveImportedParamBound` bit-for-bit invariant! -/
theorem importedParamBound_preserved_under_caller_shadowing
    {S : String → Prop} {mt1 mt2 : ModTable} {sig : ExportedFnSig}
    (hag : modTableAgreesOn S mt1 mt2)
    (hdef : S sig.defMod)
    (hlo : ∀ e, sig.param.loOpt = some e → constExprOnlyUsesMods S e)
    (hhi : ∀ e, sig.param.hiOpt = some e → constExprOnlyUsesMods S e) :
    resolveImportedParamBound mt1 sig = resolveImportedParamBound mt2 sig := by
  unfold resolveImportedParamBound resolveRangeMeta evalRangeBoundCrossMod
  have h1 : (match sig.param.loOpt with
      | none => RangeBoundEval.unbounded
      | some e => match evalConstCrossMod mt1 sig.defMod e CONST_EVAL_DEPTH with
                  | some v => RangeBoundEval.finite v | none => RangeBoundEval.invalidBound) =
      (match sig.param.loOpt with
      | none => RangeBoundEval.unbounded
      | some e => match evalConstCrossMod mt2 sig.defMod e CONST_EVAL_DEPTH with
                  | some v => RangeBoundEval.finite v | none => RangeBoundEval.invalidBound) := by
    cases h : sig.param.loOpt with
    | none => rfl
    | some e => dsimp only; rw [evalConstCrossMod_agrees_on hag CONST_EVAL_DEPTH sig.defMod e hdef (hlo e h)]
  have h2 : (match sig.param.hiOpt with
      | none => RangeBoundEval.unbounded
      | some e => match evalConstCrossMod mt1 sig.defMod e CONST_EVAL_DEPTH with
                  | some v => RangeBoundEval.finite v | none => RangeBoundEval.invalidBound) =
      (match sig.param.hiOpt with
      | none => RangeBoundEval.unbounded
      | some e => match evalConstCrossMod mt2 sig.defMod e CONST_EVAL_DEPTH with
                  | some v => RangeBoundEval.finite v | none => RangeBoundEval.invalidBound) := by
    cases h : sig.param.hiOpt with
    | none => rfl
    | some e => dsimp only; rw [evalConstCrossMod_agrees_on hag CONST_EVAL_DEPTH sig.defMod e hdef (hhi e h)]
  rw [h1, h2]

/-- S43 Cross-Module Call Soundness Theorem:
    if `checkCrossModCall` accepts `argExpr` in `callerMod`, then `sig`'s parameter range
    is well-defined in `sig.defMod` AND `argExpr` evaluates overflow-free to a value inside it! -/
theorem checkCrossModCall_sound {mt : ModTable} {callerMod : String}
    {callerCenv : CEnv} {callerAenv : AEnv} {sig : ExportedFnSig} {argExpr : Expr}
    (hag : envAgrees callerCenv callerAenv)
    (hok : checkCrossModCall mt callerMod callerAenv sig argExpr = true) :
    ∃ paramIv v,
      resolveImportedParamBound mt sig = some paramIv ∧
      evalExpr callerCenv argExpr = some v ∧
      inI64 v ∧ paramIv.mem v := by
  unfold checkCrossModCall at hok
  cases hres : resolveImportedParamBound mt sig with
  | none => simp [hres] at hok
  | some paramIv =>
    simp [hres] at hok
    have ⟨v, hv, hi64, hmem⟩ := exprInRangeNoOverflow_sound hag hok
    exact ⟨paramIv, v, rfl, hv, hi64, hmem⟩

/-! ============================================================================
    PART 7: CLAUDE_AUDIT S43 — CANONICAL BUILTIN CONTRACT NAME RESOLUTION
    ============================================================================ -/

/-- The exact 12 canonical builtin contract identifiers from `static_range_const.zed`
    (`is_contract_builtin`). -/
inductive ContractBuiltin where
  | biLen | biMin | biMax | biAbs | biClamp
  | biTrue | biFalse | biInt | biBool
  | biResult | biRet | biThis
  deriving DecidableEq, Repr

/-- Canonical surface name of each contract builtin. -/
def ContractBuiltin.canonName : ContractBuiltin → String
  | .biLen    => "len"
  | .biMin    => "min"
  | .biMax    => "max"
  | .biAbs    => "abs"
  | .biClamp  => "clamp"
  | .biTrue   => "true"
  | .biFalse  => "false"
  | .biInt    => "int"
  | .biBool   => "bool"
  | .biResult => "result"
  | .biRet    => "ret"
  | .biThis   => "this"

/-- Canonical builtin contract name resolver: maps bare surface names as well as
    `builtin.<name>` and `core.<name>` qualified forms to their unique `ContractBuiltin`,
    or `none` if not a canonical contract builtin. -/
def canonicalContractBuiltin (raw : String) : Option ContractBuiltin :=
  match raw with
  | "len"    | "builtin.len"    | "core.len"    => some .biLen
  | "min"    | "builtin.min"    | "core.min"    => some .biMin
  | "max"    | "builtin.max"    | "core.max"    => some .biMax
  | "abs"    | "builtin.abs"    | "core.abs"    => some .biAbs
  | "clamp"  | "builtin.clamp"  | "core.clamp"  => some .biClamp
  | "true"   | "builtin.true"   | "core.true"   => some .biTrue
  | "false"  | "builtin.false"  | "core.false"  => some .biFalse
  | "int"    | "builtin.int"    | "core.int"    => some .biInt
  | "bool"   | "builtin.bool"   | "core.bool"   => some .biBool
  | "result" | "builtin.result" | "core.result" => some .biResult
  | "ret"    | "builtin.ret"    | "core.ret"    => some .biRet
  | "this"   | "builtin.this"   | "core.this"   => some .biThis
  | _ => none

/-- Boolean predicate matching `is_contract_builtin` in `static_range_const.zed`. -/
def isContractBuiltin (raw : String) : Bool :=
  (canonicalContractBuiltin raw).isSome

/-- Contract annotation expression AST (mirrors `check_contract_annot_names` traversal
    in `static_range_const.zed`). -/
inductive ContractExpr where
  | cName (nm : String)
  | cLit (v : Int)
  | cUnary (e : ContractExpr)
  | cBinary (l r : ContractExpr)
  | cField (recv : ContractExpr) (fld : String)
  | cIndex (recv idx : ContractExpr)
  | cCall (callee : ContractExpr) (args : List ContractExpr)
  | cIf (cond t : ContractExpr) (eOpt : Option ContractExpr)

-- Collects all free identifier references appearing anywhere inside a `ContractExpr`.
mutual
  def contractFreeNames : ContractExpr → List String
    | .cName nm => [nm]
    | .cLit _ => []
    | .cUnary e => contractFreeNames e
    | .cBinary l r => contractFreeNames l ++ contractFreeNames r
    | .cField recv _ => contractFreeNames recv
    | .cIndex recv idx => contractFreeNames recv ++ contractFreeNames idx
    | .cCall callee args => contractFreeNames callee ++ contractFreeNamesList args
    | .cIf cond t none => contractFreeNames cond ++ contractFreeNames t
    | .cIf cond t (some e) => contractFreeNames cond ++ contractFreeNames t ++ contractFreeNames e

  def contractFreeNamesList : List ContractExpr → List String
    | [] => []
    | a :: as => contractFreeNames a ++ contractFreeNamesList as
end

-- Validates that every identifier in a `@require`/`@requires`/`@ensure`/`@ensures`
-- expression is either in `scope` (module decls + imports + fn params) or a canonical
-- contract builtin (`check_contract_annot_names` in `static_range_const.zed`).
mutual
  def checkContractAnnotNames (scope : List String) : ContractExpr → Bool
    | .cName nm => scope.contains nm || isContractBuiltin nm
    | .cLit _ => true
    | .cUnary e => checkContractAnnotNames scope e
    | .cBinary l r => checkContractAnnotNames scope l && checkContractAnnotNames scope r
    | .cField recv _ => checkContractAnnotNames scope recv
    | .cIndex recv idx => checkContractAnnotNames scope recv && checkContractAnnotNames scope idx
    | .cCall callee args =>
      checkContractAnnotNames scope callee && checkContractAnnotNamesList scope args
    | .cIf cond t none =>
      checkContractAnnotNames scope cond && checkContractAnnotNames scope t
    | .cIf cond t (some e) =>
      checkContractAnnotNames scope cond &&
      checkContractAnnotNames scope t &&
      checkContractAnnotNames scope e

  def checkContractAnnotNamesList (scope : List String) : List ContractExpr → Bool
    | [] => true
    | a :: as => checkContractAnnotNames scope a && checkContractAnnotNamesList scope as
end

/-- Every `ContractBuiltin` round-trips through `canonName` and `canonicalContractBuiltin`. -/
theorem canonicalContractBuiltin_roundtrip (b : ContractBuiltin) :
    canonicalContractBuiltin b.canonName = some b := by
  cases b <;> decide

/-- `ContractBuiltin.canonName` is injective (no two distinct builtins share a canonical name). -/
theorem canonicalContractBuiltin_injective {b1 b2 : ContractBuiltin}
    (h : b1.canonName = b2.canonName) : b1 = b2 := by
  have h1 := canonicalContractBuiltin_roundtrip b1
  have h2 := canonicalContractBuiltin_roundtrip b2
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- Qualified `builtin.<name>` resolves to the exact same canonical builtin as `<name>`. -/
theorem canonicalContractBuiltin_qualified_builtin (b : ContractBuiltin) :
    canonicalContractBuiltin ("builtin." ++ b.canonName) = some b := by
  cases b <;> decide

/-- Qualified `core.<name>` resolves to the exact same canonical builtin as `<name>`. -/
theorem canonicalContractBuiltin_qualified_core (b : ContractBuiltin) :
    canonicalContractBuiltin ("core." ++ b.canonName) = some b := by
  cases b <;> decide

/-- Unknown / typo identifiers are NEVER misclassified as canonical contract builtins. -/
theorem contractBuiltin_rejects_typos :
    isContractBuiltin "NOPE" = false ∧
    isContractBuiltin "reuslt" = false ∧
    isContractBuiltin "length" = false ∧
    isContractBuiltin "builtin.NOPE" = false := by
  decide

-- Mutual soundness & completeness of `checkContractAnnotNames`:
-- a contract expression passes `checkContractAnnotNames scope` iff EVERY free identifier
-- anywhere inside it resolves either to `scope` or to a canonical `ContractBuiltin`.
mutual
  theorem checkContractAnnotNames_iff (scope : List String) : ∀ e : ContractExpr,
      checkContractAnnotNames scope e = true ↔
      ∀ nm, nm ∈ contractFreeNames e →
        scope.contains nm = true ∨ (canonicalContractBuiltin nm).isSome = true
    | .cName nm => by
      simp [checkContractAnnotNames, contractFreeNames, isContractBuiltin, Bool.or_eq_true]
    | .cLit _ => by
      simp [checkContractAnnotNames, contractFreeNames]
    | .cUnary e => by
      simpa [checkContractAnnotNames, contractFreeNames] using checkContractAnnotNames_iff scope e
    | .cBinary l r => by
      have ihl := checkContractAnnotNames_iff scope l
      have ihr := checkContractAnnotNames_iff scope r
      simp [checkContractAnnotNames, contractFreeNames, Bool.and_eq_true, ihl, ihr]
      constructor
      · intro ⟨hl, hr⟩ nm hmem
        cases hmem with
        | inl h1 => exact hl nm h1
        | inr h2 => exact hr nm h2
      · intro h
        exact ⟨fun nm h1 => h nm (Or.inl h1), fun nm h2 => h nm (Or.inr h2)⟩
    | .cField recv _ => by
      simpa [checkContractAnnotNames, contractFreeNames] using checkContractAnnotNames_iff scope recv
    | .cIndex recv idx => by
      have ihr := checkContractAnnotNames_iff scope recv
      have ihi := checkContractAnnotNames_iff scope idx
      simp [checkContractAnnotNames, contractFreeNames, Bool.and_eq_true, ihr, ihi]
      constructor
      · intro ⟨h1, h2⟩ nm hmem
        cases hmem with
        | inl a => exact h1 nm a
        | inr b => exact h2 nm b
      · intro h
        exact ⟨fun nm a => h nm (Or.inl a), fun nm b => h nm (Or.inr b)⟩
    | .cCall callee args => by
      have ihc := checkContractAnnotNames_iff scope callee
      have iha := checkContractAnnotNamesList_iff scope args
      simp [checkContractAnnotNames, contractFreeNames, Bool.and_eq_true, ihc, iha]
      constructor
      · intro ⟨h1, h2⟩ nm hmem
        cases hmem with
        | inl a => exact h1 nm a
        | inr b => exact h2 nm b
      · intro h
        exact ⟨fun nm a => h nm (Or.inl a), fun nm b => h nm (Or.inr b)⟩
    | .cIf cond t none => by
      have ihc := checkContractAnnotNames_iff scope cond
      have iht := checkContractAnnotNames_iff scope t
      simp [checkContractAnnotNames, contractFreeNames, Bool.and_eq_true, ihc, iht]
      constructor
      · intro ⟨h1, h2⟩ nm hmem
        cases hmem with
        | inl a => exact h1 nm a
        | inr b => exact h2 nm b
      · intro h
        exact ⟨fun nm a => h nm (Or.inl a), fun nm b => h nm (Or.inr b)⟩
    | .cIf cond t (some e) => by
      have ihc := checkContractAnnotNames_iff scope cond
      have iht := checkContractAnnotNames_iff scope t
      have ihe := checkContractAnnotNames_iff scope e
      simp [checkContractAnnotNames, contractFreeNames, Bool.and_eq_true, ihc, iht, ihe]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩ nm hmem
        rcases hmem with a | b | c
        · exact h1 nm a
        · exact h2 nm b
        · exact h3 nm c
      · intro h
        exact ⟨⟨fun nm a => h nm (Or.inl a),
                fun nm b => h nm (Or.inr (Or.inl b))⟩,
               fun nm c => h nm (Or.inr (Or.inr c))⟩

  theorem checkContractAnnotNamesList_iff (scope : List String) : ∀ es : List ContractExpr,
      checkContractAnnotNamesList scope es = true ↔
      ∀ nm, nm ∈ contractFreeNamesList es →
        scope.contains nm = true ∨ (canonicalContractBuiltin nm).isSome = true
    | [] => by simp [checkContractAnnotNamesList, contractFreeNamesList]
    | a :: as => by
      have iha := checkContractAnnotNames_iff scope a
      have ihas := checkContractAnnotNamesList_iff scope as
      simp [checkContractAnnotNamesList, contractFreeNamesList, Bool.and_eq_true, iha, ihas]
      constructor
      · intro ⟨h1, h2⟩ nm hmem
        cases hmem with
        | inl x => exact h1 nm x
        | inr y => exact h2 nm y
      · intro h
        exact ⟨fun nm x => h nm (Or.inl x), fun nm y => h nm (Or.inr y)⟩
end

/-- Public soundness corollary: every accepted contract expression resolves every free
    identifier to either `scope` or a canonical `ContractBuiltin`. -/
theorem checkContractAnnotNames_sound {scope : List String} {e : ContractExpr}
    (hok : checkContractAnnotNames scope e = true) :
    ∀ nm, nm ∈ contractFreeNames e →
      scope.contains nm = true ∨ ∃ b : ContractBuiltin, canonicalContractBuiltin nm = some b := by
  intro nm hmem
  have h := (checkContractAnnotNames_iff scope e).mp hok nm hmem
  cases h with
  | inl hs => exact Or.inl hs
  | inr hb =>
    cases hcan : canonicalContractBuiltin nm with
    | none => simp [hcan] at hb
    | some b => exact Or.inr ⟨b, rfl⟩

/-- Fail-closed corollary: any unbound non-builtin identifier anywhere in `e` causes rejection. -/
theorem checkContractAnnotNames_rejects_unbound {scope : List String} {e : ContractExpr} {nm : String}
    (hmem : nm ∈ contractFreeNames e)
    (hnotscope : scope.contains nm = false)
    (hnotbi : canonicalContractBuiltin nm = none) :
    checkContractAnnotNames scope e = false := by
  cases h : checkContractAnnotNames scope e with
  | false => rfl
  | true =>
    have hres := checkContractAnnotNames_sound h nm hmem
    cases hres with
    | inl hs => rw [hnotscope] at hs; cases hs
    | inr hex =>
      rcases hex with ⟨_, hb⟩
      rw [hnotbi] at hb; cases hb

/-! ============================================================================
    PART 8: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES & MASTER S36+S43
            END-TO-END SOUNDNESS THEOREM
    ============================================================================ -/

/-- Buggy S36 variant 1: shallow primed-update checker that only inspects top-level `bindSingle`
    and ignores nested `if`/`match`/tuple statements. -/
def buggyShallowCheckUpd (aenv : AEnv) (pnm : String) (dm : Iv) : List LoopStmt → Bool
  | [] => true
  | .bindSingle lhs rhs :: ss =>
    (if lhs == pnm then exprInRangeNoOverflow aenv rhs dm else true) &&
    buggyShallowCheckUpd aenv pnm dm ss
  | _ :: ss => buggyShallowCheckUpd aenv pnm dm ss

/-- Counterexample 1 (S36): shallow checker unsoundly accepts a loop with nested `if` update
    `x' = 100` violating `int[0..=10]`, while our sound `verifyTypedLoopVar` rejects it! -/
theorem buggy_shallow_loop_update_unsound :
    let aenv : AEnv := fun _ => Iv.closed 0 10
    let dm := Iv.closed 0 10
    let body : List LoopStmt := [
      .ifStmt (.cmp .lt "x" 5)
        [.bindSingle "x'" (.lit 100)]
        [.bindSingle "x'" (.lit 0)]
    ]
    buggyShallowCheckUpd aenv "x'" dm body = true ∧
    verifyTypedLoopVar aenv "x" (.lit 0) dm body = false := by
  decide

/-- Buggy S36 variant 2: monotone analyzer that ignores nested `match`/tuple jumps. -/
def buggyShallowMono (body : List LoopStmt) : Iv :=
  match body with
  | .bindSingle _ (.bin .add _ _) :: _ => Iv.closed 0 I64_MAX
  | _ => Iv.top

/-- Counterexample 2 (S36): shallow monotone analyzer claims `x ∈ [0, I64_MAX]` even when a
    subsequent tuple destructuring jumps `x' = -10`, while `loopVarMonotoneIv` rejects to `Iv.top`! -/
theorem buggy_monotone_ignores_jump_unsound :
    let aenv : AEnv := fun _ => Iv.top
    let body : List LoopStmt := [
      .bindSingle "x'" (.bin .add (.var "x") (.lit 1)),
      .bindTuple ["x'", "y'"] [.lit (-10), .lit 0]
    ]
    buggyShallowMono body = Iv.closed 0 I64_MAX ∧
    loopVarMonotoneIv aenv "x" (Iv.singleton 0) body = Iv.top := by
  decide

/-- Buggy S36 variant 3: clamping `add` that clamps `lhi + rhi` at `I64_MAX` instead of
    rejecting `INT64_MAX + n` overflow. -/
def buggyClampingAddIv (l r : Iv) : Iv :=
  match l.lo, l.hi, r.lo, r.hi with
  | some llo, some lhi, some rlo, some rhi =>
    Iv.closed (llo + rlo) (min (lhi + rhi) I64_MAX)
  | _, _, _, _ => Iv.top

/-- Counterexample 3 (S36): clamping interval addition unsoundly reports `[0, I64_MAX] + 1 ⊆ [0, I64_MAX]`
    even though `checkedAdd I64_MAX 1 = none` (64-bit overflow!), whereas `evalBinIvNoOverflow`
    and `verifyTypedLoopVar` reject it! -/
theorem buggy_clamping_i64_max_plus_n_unsound :
    Iv.subsumed (buggyClampingAddIv (Iv.closed 0 I64_MAX) (Iv.singleton 1)) (Iv.closed 0 I64_MAX) = true ∧
    checkedAdd I64_MAX 1 = none ∧
    evalBinIvNoOverflow .add (Iv.closed 0 I64_MAX) (Iv.singleton 1) = none := by
  decide

/-- Buggy S43 variant 4: evaluates an imported function's parameter range in `callerMod`
    instead of `sig.defMod`! -/
def buggyCallerEnvCrossModCall (mt : ModTable) (callerMod : String) (callerAenv : AEnv)
    (sig : ExportedFnSig) (argExpr : Expr) : Bool :=
  match resolveRangeMeta mt callerMod sig.param.loOpt sig.param.hiOpt sig.param.incl with
  | none => false
  | some paramIv => exprInRangeNoOverflow callerAenv argExpr paramIv

/-- Counterexample 4 (S43): `lib` defines `LIM = 10` and `f(x: int[0..=LIM])`; `app` shadows
    `LIM = 100` and calls `f(50)`. The buggy caller-env resolver unsoundly accepts `f(50)`,
    whereas `checkCrossModCall` preserves `lib`'s bound `[0, 10]` and rejects `f(50)`! -/
theorem buggy_caller_env_param_bound_unsound :
    let mt : ModTable := fun m nm =>
      if m == "lib" && nm == "LIM" then some (.cLit 10)
      else if m == "app" && nm == "LIM" then some (.cLit 100)
      else none
    let sig : ExportedFnSig := {
      defMod := "lib"
      fnName := "f"
      param := { paramName := "x", loOpt := some (.cLit 0), hiOpt := some (.cLocal "LIM"), incl := true }
    }
    let aenv : AEnv := fun _ => Iv.top
    buggyCallerEnvCrossModCall mt "app" aenv sig (.lit 50) = true ∧
    checkCrossModCall mt "app" aenv sig (.lit 50) = false := by
  decide

/-- Buggy S43 variant 5: conflates `#invalidBound` with `#unbounded`, silently dropping
    undefined constant bounds like `int[0..=NOPE]`. -/
def buggyConflateBound (mt : ModTable) (m : String) (loOpt hiOpt : Option ConstExpr) : Iv :=
  let lo := match loOpt with
    | none => I64_MIN
    | some e => match evalConstCrossMod mt m e CONST_EVAL_DEPTH with | some v => v | none => I64_MIN
  let hi := match hiOpt with
    | none => I64_MAX
    | some e => match evalConstCrossMod mt m e CONST_EVAL_DEPTH with | some v => v | none => I64_MAX
  Iv.closed lo hi

/-- Counterexample 5 (S43): conflating `#invalidBound` with `#unbounded` turns `int[0..=NOPE]`
    into `[0, I64_MAX]`, whereas `resolveRangeMeta` rejects it fail-closed (`none`)! -/
theorem buggy_conflate_invalid_unbounded_unsound :
    let mt : ModTable := fun _ _ => none
    Iv.subsumed (Iv.singleton 999) (buggyConflateBound mt "app" (some (.cLit 0)) (some (.cLocal "NOPE"))) = true ∧
    resolveRangeMeta mt "app" (some (.cLit 0)) (some (.cLocal "NOPE")) true = none := by
  decide

/-- Counterexample 6 (S43): `@requires(x < NOPE)` in scope `["x"]` is rejected fail-closed
    by `checkContractAnnotNames`, while `@requires(x < len(arr) && result >= 0)` in scope
    `["x", "arr"]` is accepted via canonical builtin resolution! -/
theorem contract_annot_positive_and_negative_controls :
    let badContract : ContractExpr := .cBinary (.cName "x") (.cName "NOPE")
    let goodContract : ContractExpr :=
      .cBinary
        (.cBinary (.cName "x") (.cCall (.cName "len") [.cName "arr"]))
        (.cBinary (.cName "result") (.cLit 0))
    checkContractAnnotNames ["x"] badContract = false ∧
    checkContractAnnotNames ["x", "arr"] goodContract = true := by
  decide

/-- Master End-to-End CLAUDE_AUDIT S36 + S43 Combined Soundness Theorem:
    For any module table `mt`, defining/caller modules, exported function signature `sig`,
    contract annotation `contract`, typed loop variable `varName`, and unannotated monotone
    loop variable `monoVar`:
    1. (S43 Cross-Module Constant Bound) `resolveImportedParamBound` evaluates in `sig.defMod`,
       is preserved under caller-side constant shadowing, and every accepted call-site argument
       evaluates overflow-free into `sig.defMod`'s declared interval.
    2. (S43 Canonical Contract Builtins) Every accepted contract annotation resolves all free
       identifiers strictly to in-scope declarations or canonical `ContractBuiltin`s.
    3. (S36 Typed Loop-Var Nested Updates & Overflow Safety) Every verified typed loop variable
       stays overflow-free inside its declared range across all `n : Nat` iterations, walking
       all nested `if`/`match`/block/tuple primed updates and rejecting `INT64_MAX + n`.
    4. (S36 Unannotated Monotone Loop-Var) Every unannotated loop variable stays within
       `loopVarMonotoneIv` across all `n : Nat` iterations, rejecting non-monotone jumps. -/
theorem stage1_s36_s43_master_soundness
    {mt : ModTable} {callerMod : String} {callerCenv : CEnv} {callerAenv : AEnv}
    {sig : ExportedFnSig} {argExpr : Expr}
    {contractScope : List String} {contract : ContractExpr}
    {loopVar : String} {initExpr : Expr} {dm : Iv} {typedBody : List LoopStmt}
    {cenv0 cenvN : CEnv} {aenv0 : AEnv} {n : Nat}
    {monoVar : String} {monoInitIv : Iv} {monoBody : List LoopStmt}
    {mc0 mcN : CEnv} {maenv : AEnv} {mSteps : Nat}
    (hagCaller : envAgrees callerCenv callerAenv)
    (hCallOk : checkCrossModCall mt callerMod callerAenv sig argExpr = true)
    (hContractOk : checkContractAnnotNames contractScope contract = true)
    (hagLoop : envAgrees cenv0 aenv0)
    (hTypedOk : verifyTypedLoopVar aenv0 loopVar initExpr dm typedBody = true)
    (hMonoTop : maenv monoVar = Iv.top)
    (hagMono : envAgrees mc0 maenv)
    (hMonoInit : monoInitIv.mem (mc0 monoVar))
    (hMonoRun : LoopIterN monoVar monoBody mSteps mc0 mcN) :
    (∃ paramIv argV,
      resolveImportedParamBound mt sig = some paramIv ∧
      evalExpr callerCenv argExpr = some argV ∧
      inI64 argV ∧ paramIv.mem argV) ∧
    (∀ nm, nm ∈ contractFreeNames contract →
      contractScope.contains nm = true ∨ ∃ b : ContractBuiltin, canonicalContractBuiltin nm = some b) ∧
    (∃ v0, evalExpr cenv0 initExpr = some v0 ∧ inI64 v0 ∧ dm.mem v0 ∧
      (LoopIterN loopVar typedBody n (cenvSet cenv0 loopVar v0) cenvN →
        inI64 (cenvN loopVar) ∧ dm.mem (cenvN loopVar))) ∧
    (inI64 (mcN monoVar) ∧ (loopVarMonotoneIv maenv monoVar monoInitIv monoBody).mem (mcN monoVar)) :=
  ⟨checkCrossModCall_sound hagCaller hCallOk,
   checkContractAnnotNames_sound hContractOk,
   verifyTypedLoopVar_n_steps_sound hagLoop hTypedOk,
   loopVarMonotoneIv_n_steps_sound hMonoTop hagMono hMonoInit hMonoRun⟩

end ZedVerify.Stage1S36S43LoopUpdateConstRangeSound
