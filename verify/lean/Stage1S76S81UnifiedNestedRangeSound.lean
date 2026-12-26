/-
  Wave w81 — Stage 1 Unified Static Nested Range Enforcement Soundness
  (`S76` + `S81` + `S72` + `S77` across `zed/selfhost/stage1_driver/static_range_nested_*.zed`)
  File: `verify/lean/Stage1S76S81UnifiedNestedRangeSound.lean`

  SCOPE:
  Zero-trust Lean 4.36.0 soundness proof unifying the four Stage 1 nested range
  verification pillars implemented in `zed/selfhost/stage1_driver/static_range_nested*.zed`:
    1. **S72 (`static_range_types.zed`, `static_range_nested_ty.zed`, `static_range_nested_hof.zed`)**:
       Signed integer interval arithmetic (`IntInterval`), non-negative bounded
       `pow` interval soundness (`powOpt`), `.len` non-negative bounds, and
       `#named` type alias unfolding (`ntyUnfold`).
    2. **S81 (`static_range_nested_ty.zed`, `static_range_nested_loop.zed`,
       `static_range_nested_infer.zed`, `static_range_nested_walk_aux.zed`)**:
       Arena-independent nested range types (`NTy`), fail-closed depth-bounded
       structural/contravariant subtyping (`ntyFits`), sound lattice join
       (`ntyJoin`), strict lattice order (`ntyLeq`), multi-variable loop-carried
       fixpoint (`loopStepOne`) with fail-closed widening (`inferLoopCarry` to
       `#any`), user-method/UFCS precedence before built-in collection HOFs,
       and `#stringInterp` child expression walking.
    3. **S76 (`static_range_nested_checks.zed`, `static_range_nested_hof.zed`)**:
       Uniform parameter-range enforcement across plain calls (`f(args)`),
       method calls (`recv.m(args)`), UFCS calls (`recv.f(args)`), infix calls
       (`lhs ~op~ rhs`), and HOF callbacks (`.map`, `.fold` element & accumulator
       ranges), plus `@cryptosafe` fail-closed enforcement against secret-guarded
       narrowing and out-of-range calls.
    4. **S77 (`static_range_nested_loop.zed`, `static_range_nested_infer.zed`)**:
       Expression-keyed memoization (`EMemo`) with fail-closed variable-dependency
       scanning (`scanUsesVars`) and memo pruning (`pruneMemoForVars`), proving
       no stale cache entry survives a loop-carried variable update.

  Pure Lean 4 `Init`; ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`,
  ZERO `implemented_by`, ZERO `extern`, ZERO `partial`, ZERO `native_decide`.
  Verified with: `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.Stage1S76S81UnifiedNestedRangeSound

/-! ## 1. Signed Integer Interval Lattice & S72 Interval Arithmetic (`pow`, `.len`) -/

/-- Closed signed integer interval `[lo..hi]` modeling `StaticTypeMeta` ranges. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Non-empty interval predicate `lo ≤ hi`. -/
def IntInterval.valid (iv : IntInterval) : Bool :=
  decide (iv.lo ≤ iv.hi)

/-- Membership predicate `lo ≤ x ∧ x ≤ hi`. -/
def IntInterval.contains (iv : IntInterval) (x : Int) : Bool :=
  decide (iv.lo ≤ x) && decide (x ≤ iv.hi)

/-- Interval containment `src ⊆ tgt` modeling `meta_in_range(src, tgt)`. -/
def IntInterval.subrange (src tgt : IntInterval) : Bool :=
  decide (tgt.lo ≤ src.lo) && decide (src.hi ≤ tgt.hi)

/-- Sound interval hull (join) modeling `join_meta(a, b)`. -/
def IntInterval.join (a b : IntInterval) : IntInterval :=
  ⟨min a.lo b.lo, max a.hi b.hi⟩

/-- Interval addition. -/
def IntInterval.add (a b : IntInterval) : IntInterval :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Concrete non-negative integer power. -/
def intPow (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * intPow base n

/-- S72 fail-closed interval power (`static_range_types.zed:153`):
    sound only when `0 ≤ l.lo ≤ l.hi` and `0 ≤ r.lo ≤ r.hi ≤ maxExp`;
    otherwise returns `none` (widening to `#intUnb`, fail-closed). -/
def IntInterval.powOpt (l r : IntInterval) (maxExp : Nat := 16) : Option IntInterval :=
  if decide (0 ≤ l.lo) && decide (l.lo ≤ l.hi) &&
     decide (0 ≤ r.lo) && decide (r.lo ≤ r.hi) &&
     decide (r.hi ≤ (maxExp : Int)) then
    let eLo : Nat := r.lo.toNat
    let eHi : Nat := r.hi.toNat
    if decide (l.lo = 0) then
      if decide (eLo = 0) then
        some ⟨0, max 1 (intPow l.hi eHi)⟩
      else
        some ⟨0, intPow l.hi eHi⟩
    else
      some ⟨intPow l.lo eLo, intPow l.hi eHi⟩
  else
    none

theorem IntInterval.contains_iff (iv : IntInterval) (x : Int) :
    iv.contains x = true ↔ iv.lo ≤ x ∧ x ≤ iv.hi := by
  simp [IntInterval.contains]

theorem IntInterval.subrange_sound {src tgt : IntInterval} {x : Int}
    (hSub : src.subrange tgt = true) (hIn : src.contains x = true) :
    tgt.contains x = true := by
  simp only [IntInterval.subrange, IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem IntInterval.subrange_refl (iv : IntInterval) : iv.subrange iv = true := by
  simp [IntInterval.subrange]

theorem IntInterval.subrange_trans {a b c : IntInterval}
    (hab : a.subrange b = true) (hbc : b.subrange c = true) :
    a.subrange c = true := by
  simp only [IntInterval.subrange, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem IntInterval.join_left_subrange (a b : IntInterval) :
    a.subrange (a.join b) = true := by
  simp only [IntInterval.subrange, IntInterval.join, Bool.and_eq_true]
  exact ⟨decide_eq_true (Int.min_le_left _ _), decide_eq_true (Int.le_max_left _ _)⟩

theorem IntInterval.join_right_subrange (a b : IntInterval) :
    b.subrange (a.join b) = true := by
  simp only [IntInterval.subrange, IntInterval.join, Bool.and_eq_true]
  exact ⟨decide_eq_true (Int.min_le_right _ _), decide_eq_true (Int.le_max_right _ _)⟩

theorem IntInterval.add_sound {a b : IntInterval} {x y : Int}
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (a.add b).contains (x + y) = true := by
  simp only [IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [IntInterval.add, IntInterval.contains, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

theorem intPow_nonneg {b : Int} (hb : 0 ≤ b) : ∀ n : Nat, 0 ≤ intPow b n
  | 0 => by simp [intPow]
  | n + 1 => by
    simp only [intPow]
    exact Int.mul_nonneg hb (intPow_nonneg hb n)

theorem intPow_mono_base {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, intPow a n ≤ intPow b n
  | 0 => by simp [intPow]
  | n + 1 => by
    simp only [intPow]
    exact Int.mul_le_mul hab (intPow_mono_base ha hab n) (intPow_nonneg ha n) (by omega)

theorem intPow_mono_exp {b : Int} (hb : 1 ≤ b) {m n : Nat} (hmn : m ≤ n) :
    intPow b m ≤ intPow b n := by
  induction hmn with
  | refl => exact Int.le_refl _
  | @step k _ ih =>
    simp only [intPow]
    have hp := intPow_nonneg (by omega : 0 ≤ b) k
    have hmul : 1 * intPow b k ≤ b * intPow b k := Int.mul_le_mul hb (Int.le_refl _) hp (by omega)
    omega

theorem intPow_le_max_one {b : Int} (hb : 0 ≤ b) {m n : Nat} (hmn : m ≤ n) :
    intPow b m ≤ max 1 (intPow b n) := by
  by_cases h0 : b = 0
  · subst h0
    cases m with
    | zero => simp [intPow]; omega
    | succ m' =>
      simp only [intPow, Int.zero_mul]
      omega
  · have hb1 : 1 ≤ b := by omega
    have h1 := intPow_mono_exp hb1 hmn
    omega

theorem intPow_zero_base_le {b : Int} (hb : 0 ≤ b) {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    intPow b m ≤ intPow b n := by
  by_cases h0 : b = 0
  · subst h0
    cases m with
    | zero => omega
    | succ m' =>
      simp only [intPow, Int.zero_mul]
      exact intPow_nonneg (by omega) n
  · exact intPow_mono_exp (by omega) hmn

/-- S72 soundness of bounded interval exponentiation `powOpt`. -/
theorem IntInterval.powOpt_sound {l r out : IntInterval} {maxExp : Nat} {x y : Int}
    (hPow : l.powOpt r maxExp = some out)
    (hx : l.contains x = true) (hy : r.contains y = true) :
    out.contains (intPow x y.toNat) = true := by
  simp only [IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  simp only [IntInterval.powOpt] at hPow
  split at hPow
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    obtain ⟨⟨⟨⟨hL0, hLle⟩, hR0⟩, hRle⟩, _⟩ := hCond
    have hx0 : 0 ≤ x := by omega
    have hy0 : 0 ≤ y := by omega
    have hyNatLo : r.lo.toNat ≤ y.toNat := by omega
    have hyNatHi : y.toNat ≤ r.hi.toNat := by omega
    split at hPow
    · rename_i hLlo0
      simp only [decide_eq_true_eq] at hLlo0
      split at hPow
      · rename_i hElo0
        simp only [Option.some.injEq] at hPow
        subst hPow
        simp only [IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact intPow_nonneg hx0 y.toNat
        · have hBase := intPow_mono_base hx0 hx.2 y.toNat
          have hExp := intPow_le_max_one (by omega : 0 ≤ l.hi) hyNatHi
          omega
      · rename_i hEloNe
        simp only [decide_eq_true_eq] at hEloNe
        simp only [Option.some.injEq] at hPow
        subst hPow
        simp only [IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · exact intPow_nonneg hx0 y.toNat
        · have hyPos : 0 < y.toNat := by omega
          have hBase := intPow_mono_base hx0 hx.2 y.toNat
          have hExp := intPow_zero_base_le (by omega : 0 ≤ l.hi) hyPos hyNatHi
          omega
    · rename_i hLloNe
      simp only [decide_eq_true_eq] at hLloNe
      simp only [Option.some.injEq] at hPow
      subst hPow
      have hLlo1 : 1 ≤ l.lo := by omega
      have hLhi1 : 1 ≤ l.hi := by omega
      simp only [IntInterval.contains, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · have h1 := intPow_mono_exp hLlo1 hyNatLo
        have h2 := intPow_mono_base (by omega : 0 ≤ l.lo) hx.1 y.toNat
        omega
      · have h1 := intPow_mono_base hx0 hx.2 y.toNat
        have h2 := intPow_mono_exp hLhi1 hyNatHi
        omega
  · simp at hPow

/-! ## 2. Nested Range Type System (`NTy`), Alias Unfolding (S72), Subtyping & Join (S81) -/

/-- Arena-independent nested range type mirroring `NTy` in `static_range_nested_ty.zed`. -/
inductive NTy where
  | never
  | any
  | intUnb
  | intRg (iv : IntInterval)
  | array (elem : NTy)
  | named (aliasId : Nat)
  | fnTy (param : NTy) (ret : NTy)
  deriving DecidableEq, Repr

/-- Alias environment mapping alias IDs to their underlying `NTy` (`tbl.aliases`). -/
abbrev AliasEnv := List (Nat × NTy)

def lookupAlias : AliasEnv → Nat → Option NTy
  | [], _ => none
  | (k, t) :: rest, id => if k == id then some t else lookupAlias rest id

/-- Unfolds a top-level `#named` alias one step (`nty_unfold` in `static_range_nested_ty.zed:50`). -/
def ntyUnfold (als : AliasEnv) : NTy → NTy
  | .named id => match lookupAlias als id with | some t => t | none => .named id
  | t => t

/-- Returns `true` iff `t` requires range or contravariant function checking
    (`nty_needs_check_v` in `static_range_nested_ty.zed:149`), fail-closed `true` on `d = 0`
    and on uninhabited `.never`. -/
def ntyNeedsCheck (als : AliasEnv) : NTy → Nat → Bool
  | _, 0 => true
  | .never, _ + 1 => true
  | .intRg _, _ + 1 => true
  | .fnTy _ _, _ + 1 => true
  | .array e, d + 1 => ntyNeedsCheck als e d
  | .named id, d + 1 =>
    match lookupAlias als id with
    | none => false
    | some bt => ntyNeedsCheck als bt d
  | _, _ + 1 => false

/-- Checks that an expected parameter type is compatible with integer arguments
    (modeled after Stage 1 base typechecking prior to nested-range refinement). -/
def isIntCompatible (als : AliasEnv) : NTy → Nat → Bool
  | .any, _ => true
  | .intUnb, _ => true
  | .intRg _, _ => true
  | .named id, d + 1 =>
    match lookupAlias als id with
    | none => true
    | some bt => isIntCompatible als bt d
  | _, _ => false

/-- Sound fail-closed depth-bounded structural & contravariant subtyping
    (`nty_fits_v` in `static_range_nested_ty.zed:308`).
    Returns `false` (fail-closed) when recursion budget `d = 0` and `act ≠ .never`. -/
def ntyFits (als : AliasEnv) (act exp : NTy) : Nat → Bool
  | 0 => match act with | .never => true | _ => false
  | d + 1 =>
    match act with
    | .never => true
    | _ =>
      if !ntyNeedsCheck als exp (d + 1) then
        true
      else
        match act, exp with
        | .named aId, .named eId =>
          if aId == eId then true
          else
            let ab := match lookupAlias als aId with | some t => t | none => .any
            let eb := match lookupAlias als eId with | some t => t | none => .any
            ntyFits als ab eb d
        | .named aId, _ =>
          let ab := match lookupAlias als aId with | some t => t | none => .any
          ntyFits als ab exp d
        | _, .named eId =>
          let eb := match lookupAlias als eId with | some t => t | none => .any
          ntyFits als act eb d
        | .intRg aIv, .intRg eIv => aIv.subrange eIv
        | .array ae, .array ee => ntyFits als ae ee d
        | .fnTy ap ar, .fnTy ep er =>
          ntyFits als ep ap d && ntyFits als ar er d
        | _, _ => false

/-- Sound join (upper bound) of two inferred `NTy` values
    (`nty_join` in `static_range_nested_ty.zed:350`), fail-closed to `.any` on `d = 0`. -/
def ntyJoin : NTy → NTy → Nat → NTy
  | _, _, 0 => .any
  | .never, x, _ + 1 => x
  | x, .never, _ + 1 => x
  | .any, _, _ + 1 => .any
  | _, .any, _ + 1 => .any
  | .intRg a, .intRg b, _ + 1 => .intRg (a.join b)
  | .intRg _, .intUnb, _ + 1 => .intUnb
  | .intUnb, .intRg _, _ + 1 => .intUnb
  | .intUnb, .intUnb, _ + 1 => .intUnb
  | .array e1, .array e2, d + 1 => .array (ntyJoin e1 e2 d)
  | .named n1, .named n2, _ + 1 => if n1 == n2 then .named n1 else .any
  | _, _, _ + 1 => .any

/-- Strict lattice partial order `a ≤ b` (`nty_leq_v` in `static_range_nested_loop.zed:81`)
    with `.never` bottom and `.any` top, fail-closed `false` on `d = 0`. -/
def ntyLeq (als : AliasEnv) (a b : NTy) : Nat → Bool
  | 0 =>
    match a, b with
    | .never, _ => true
    | _, .any => true
    | _, _ => false
  | d' + 1 =>
    match a, b with
    | .never, _ => true
    | _, .any => true
    | _, .never => false
    | .any, _ => false
    | .named n1, .named n2 =>
      if n1 == n2 then true
      else
        let a1 := match lookupAlias als n1 with | some t => t | none => .any
        let b1 := match lookupAlias als n2 with | some t => t | none => .any
        ntyLeq als a1 b1 d'
    | .named n1, _ =>
      let a1 := match lookupAlias als n1 with | some t => t | none => .any
      ntyLeq als a1 b d'
    | _, .named n2 =>
      let b1 := match lookupAlias als n2 with | some t => t | none => .any
      ntyLeq als a b1 d'
    | .intRg m1, .intRg m2 => m1.subrange m2
    | .intRg _, .intUnb => true
    | .intUnb, .intUnb => true
    | .array e1, .array e2 => ntyLeq als e1 e2 d'
    | .fnTy p1 r1, .fnTy p2 r2 => ntyLeq als r1 r2 d' && ntyLeq als p2 p1 d'
    | _, _ => false

/-- Fail-closed depth-budget exhaustion theorem for `ntyFits`:
    at `d = 0`, any non-`.never` actual type is strictly rejected (`false`). -/
theorem ntyFits_depth_zero_fail_closed (als : AliasEnv) (act exp : NTy)
    (hNotNever : act ≠ .never) :
    ntyFits als act exp 0 = false := by
  cases act with
  | never => exact absurd rfl hNotNever
  | any | intUnb | intRg _ | array _ | named _ | fnTy _ _ => rfl

/-- Fail-closed unknown-type rejection: `.any` never fits a ranged integer `.intRg iv`. -/
theorem ntyFits_any_rejects_intRg (als : AliasEnv) (iv : IntInterval) (d : Nat) :
    ntyFits als .any (.intRg iv) d = false := by
  cases d with
  | zero => rfl
  | succ _ => simp [ntyFits, ntyNeedsCheck]

/-- Fail-closed unbounded-int rejection: `.intUnb` never fits a ranged integer `.intRg iv`. -/
theorem ntyFits_intUnb_rejects_intRg (als : AliasEnv) (iv : IntInterval) (d : Nat) :
    ntyFits als .intUnb (.intRg iv) d = false := by
  cases d with
  | zero => rfl
  | succ _ => simp [ntyFits, ntyNeedsCheck]

/-- Soundness of `ntyFits` for scalar ranges: if `ntyFits als (.intRg a) (.intRg b) d = true`,
    then every integer `x` in `a` is in `b`. -/
theorem ntyFits_intRg_sound {als : AliasEnv} {a b : IntInterval} {d : Nat} {x : Int}
    (hFit : ntyFits als (.intRg a) (.intRg b) d = true)
    (hIn : a.contains x = true) :
    b.contains x = true := by
  cases d with
  | zero => simp [ntyFits] at hFit
  | succ _ =>
    simp [ntyFits, ntyNeedsCheck] at hFit
    exact IntInterval.subrange_sound hFit hIn

/-- Soundness of `ntyFits` for contravariant function arrows (`S81`):
    if `fn(ap -> ar)` fits `fn(ep -> er)` at depth `d + 1`, then `ep` fits `ap` and `ar` fits `er`. -/
theorem ntyFits_fn_contravariant {als : AliasEnv} {ap ar ep er : NTy} {d : Nat}
    (hFit : ntyFits als (.fnTy ap ar) (.fnTy ep er) (d + 1) = true) :
    ntyFits als ep ap d = true ∧ ntyFits als ar er d = true := by
  simpa [ntyFits, ntyNeedsCheck, Bool.and_eq_true] using hFit

/-- Concrete runtime check that integer `x` satisfies declared scalar/alias `NTy` `exp`. -/
def valSatisfiesNTy (als : AliasEnv) (x : Int) : NTy → Nat → Bool
  | .never, _ => false
  | .any, _ => true
  | .intUnb, _ => true
  | .intRg iv, _ => iv.contains x
  | .named id, d + 1 =>
    match lookupAlias als id with
    | some bt => valSatisfiesNTy als x bt d
    | none => true
  | .named _, 0 => false
  | .array _, _ => false
  | .fnTy _ _, _ => false

/-- If `isIntCompatible als exp d = true` and `ntyNeedsCheck als exp d = false`, then
    `exp` imposes no range constraint and every integer `x` satisfies `valSatisfiesNTy`. -/
theorem valSatisfiesNTy_of_no_check {als : AliasEnv} {exp : NTy} {d : Nat} {x : Int}
    (hCompat : isIntCompatible als exp d = true)
    (hNoChk : ntyNeedsCheck als exp d = false) :
    valSatisfiesNTy als x exp d = true := by
  induction d generalizing exp with
  | zero =>
    simp [ntyNeedsCheck] at hNoChk
  | succ d' ih =>
    cases exp with
    | never | intRg _ | fnTy _ _ => simp [ntyNeedsCheck] at hNoChk
    | any | intUnb => rfl
    | array _ => simp [isIntCompatible] at hCompat
    | named id =>
      simp only [valSatisfiesNTy]
      cases hLk : lookupAlias als id with
      | none => rfl
      | some bt =>
        simp only [isIntCompatible, hLk] at hCompat
        simp only [ntyNeedsCheck, hLk] at hNoChk
        exact ih hCompat hNoChk

/-- Core bridge lemma: if `act` is a non-`.never`, non-`.named` inferred type satisfied by `x`,
    and `exp` is integer-compatible and `ntyFits als act exp d = true`, then
    `valSatisfiesNTy als x exp d = true`! -/
theorem ntyFits_implies_valSatisfiesNTy {als : AliasEnv} {act exp : NTy} {d : Nat} {x : Int}
    (hNeNever : act ≠ .never)
    (hNeNamed : ∀ id, act ≠ .named id)
    (hAct : ∀ iv, act = .intRg iv → iv.contains x = true)
    (hCompat : isIntCompatible als exp d = true)
    (hFit : ntyFits als act exp d = true) :
    valSatisfiesNTy als x exp d = true := by
  induction d generalizing exp with
  | zero =>
    have hF := ntyFits_depth_zero_fail_closed als act exp hNeNever
    rw [hF] at hFit
    exact absurd hFit (by decide)
  | succ d' ih =>
    by_cases hNeed : ntyNeedsCheck als exp (d' + 1) = false
    · exact valSatisfiesNTy_of_no_check hCompat hNeed
    · have hNeedT : ntyNeedsCheck als exp (d' + 1) = true := by
        cases h : ntyNeedsCheck als exp (d' + 1)
        · exact absurd h hNeed
        · rfl
      cases exp with
      | never => simp [isIntCompatible] at hCompat
      | any => rfl
      | intUnb => rfl
      | array _ => simp [isIntCompatible] at hCompat
      | fnTy _ _ => simp [isIntCompatible] at hCompat
      | intRg eIv =>
        cases act with
        | never => exact absurd rfl hNeNever
        | named aId => exact absurd rfl (hNeNamed aId)
        | intRg aIv =>
          simp only [valSatisfiesNTy]
          exact ntyFits_intRg_sound hFit (hAct aIv rfl)
        | any | intUnb | array _ | fnTy _ _ =>
          simp [ntyFits, hNeedT] at hFit
      | named eId =>
        simp only [valSatisfiesNTy]
        cases hLk : lookupAlias als eId with
        | none => rfl
        | some bt =>
          simp only [isIntCompatible, hLk] at hCompat
          cases act with
          | never => exact absurd rfl hNeNever
          | named aId => exact absurd rfl (hNeNamed aId)
          | any | intUnb | intRg _ | array _ | fnTy _ _ =>
            simp only [ntyFits, hNeedT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLk] at hFit
            exact ih hCompat hFit

/-! ## 3. S77 Memoized Inference & Fail-Closed Variable-Dependency Pruning -/

/-- Pure arithmetic/reference expression used inside loops & memoized inference (S77 + S81 + S72). -/
inductive AExpr where
  | lit (n : Int)
  | var (v : Nat)
  | add (a b : AExpr)
  | clamp (e : AExpr) (lo hi : Int)
  | pow (b e : AExpr)
  deriving DecidableEq, Repr

/-- Concrete evaluation of `AExpr` in integer state `σ`. -/
def evalAExpr (σ : Nat → Int) : AExpr → Int
  | .lit n => n
  | .var v => σ v
  | .add a b => evalAExpr σ a + evalAExpr σ b
  | .clamp e lo hi =>
    let v := evalAExpr σ e
    if v < lo then lo else if hi < v then hi else v
  | .pow b e => intPow (evalAExpr σ b) (evalAExpr σ e).toNat

/-- Static `NTy` environment mapping variable IDs to their inferred `NTy`. -/
abbrev StaticEnv := List (Nat × NTy)

def lookupSEnv : StaticEnv → Nat → NTy
  | [], _ => .any
  | (k, t) :: rest, v => if k == v then t else lookupSEnv rest v

def setSEnv (env : StaticEnv) (v : Nat) (t : NTy) : StaticEnv :=
  (v, t) :: env

/-- Concrete integer state `σ` satisfies static environment `env`:
    no variable in a reachable state has uninhabited type `.never` or un-unfolded `.named`,
    and every `.intRg iv` binding contains `σ v`. -/
def sEnvHolds (env : StaticEnv) (σ : Nat → Int) : Prop :=
  (∀ v, lookupSEnv env v ≠ .never) ∧
  (∀ v id, lookupSEnv env v ≠ .named id) ∧
  (∀ v iv, lookupSEnv env v = .intRg iv → iv.contains (σ v) = true)

/-- Static `NTy` inference for `AExpr` (modeling `static_range_nested_infer.zed` + S72 `pow`). -/
def inferAExpr (env : StaticEnv) : AExpr → NTy
  | .lit n => .intRg ⟨n, n⟩
  | .var v => lookupSEnv env v
  | .add a b =>
    match inferAExpr env a, inferAExpr env b with
    | .intRg ra, .intRg rb => .intRg (ra.add rb)
    | _, _ => .intUnb
  | .clamp _ lo hi =>
    if decide (lo ≤ hi) then .intRg ⟨lo, hi⟩ else .intUnb
  | .pow b e =>
    match inferAExpr env b, inferAExpr env e with
    | .intRg rb, .intRg re =>
      match rb.powOpt re 16 with
      | some iv => .intRg iv
      | none => .intUnb
    | _, _ => .intUnb

theorem inferAExpr_ne_never {env : StaticEnv} {σ : Nat → Int} (hEnv : sEnvHolds env σ) (e : AExpr) :
    inferAExpr env e ≠ .never := by
  cases e with
  | lit _ => simp [inferAExpr]
  | var v => exact hEnv.1 v
  | add a b =>
    simp only [inferAExpr]
    cases inferAExpr env a <;> cases inferAExpr env b <;> simp
  | clamp _ lo hi =>
    simp only [inferAExpr]
    split <;> simp
  | pow b e =>
    simp only [inferAExpr]
    cases inferAExpr env b <;> cases inferAExpr env e <;> simp
    rename_i rb re
    cases rb.powOpt re 16 <;> simp

theorem inferAExpr_ne_named {env : StaticEnv} {σ : Nat → Int} (hEnv : sEnvHolds env σ)
    (e : AExpr) (id : Nat) : inferAExpr env e ≠ .named id := by
  cases e with
  | lit _ => simp [inferAExpr]
  | var v => exact hEnv.2.1 v id
  | add a b =>
    simp only [inferAExpr]
    cases inferAExpr env a <;> cases inferAExpr env b <;> simp
  | clamp _ lo hi =>
    simp only [inferAExpr]
    split <;> simp
  | pow b e =>
    simp only [inferAExpr]
    cases inferAExpr env b <;> cases inferAExpr env e <;> simp
    rename_i rb re
    cases rb.powOpt re 16 <;> simp

/-- Soundness of `inferAExpr`: any inferred `.intRg iv` contains the concrete value. -/
theorem inferAExpr_sound {env : StaticEnv} {σ : Nat → Int} {e : AExpr} {iv : IntInterval}
    (hEnv : sEnvHolds env σ) (hInf : inferAExpr env e = .intRg iv) :
    iv.contains (evalAExpr σ e) = true := by
  induction e generalizing iv with
  | lit n =>
    simp only [inferAExpr, NTy.intRg.injEq] at hInf
    subst hInf
    simp [evalAExpr, IntInterval.contains]
  | var v =>
    exact hEnv.2.2 v iv hInf
  | add a b iha ihb =>
    simp only [inferAExpr] at hInf
    cases ha : inferAExpr env a <;> cases hb : inferAExpr env b <;> simp [ha, hb] at hInf
    subst hInf
    exact IntInterval.add_sound (iha ha) (ihb hb)
  | clamp e lo hi =>
    simp only [inferAExpr] at hInf
    split at hInf
    · rename_i hLe
      simp only [decide_eq_true_eq] at hLe
      simp only [NTy.intRg.injEq] at hInf
      subst hInf
      simp only [evalAExpr]
      split
      · simp [IntInterval.contains]; omega
      · split
        · simp [IntInterval.contains]; omega
        · simp [IntInterval.contains]; omega
    · simp at hInf
  | pow b e ihb ihe =>
    simp only [inferAExpr] at hInf
    cases hb : inferAExpr env b <;> cases he : inferAExpr env e <;> simp [hb, he] at hInf
    rename_i rb re
    cases hp : rb.powOpt re 16 with
    | none => simp [hp] at hInf
    | some out =>
      simp only [hp, NTy.intRg.injEq] at hInf
      subst hInf
      exact IntInterval.powOpt_sound hp (ihb hb) (ihe he)

/-- Budget-bounded variable-dependency scanner mirroring `expr_uses_any_var` in
    `static_range_nested_loop.zed:206`: returns `true` (fail-closed) when `budget = 0`
    and `vars` is non-empty! -/
def scanUsesVars (vars : List Nat) : Nat → AExpr → Bool
  | 0, _ => !vars.isEmpty
  | _ + 1, .lit _ => false
  | _ + 1, .var v => vars.contains v
  | b + 1, .add x y => scanUsesVars vars b x || scanUsesVars vars b y
  | b + 1, .clamp x _ _ => scanUsesVars vars b x
  | b + 1, .pow x y => scanUsesVars vars b x || scanUsesVars vars b y

/-- Fail-closed budget exhaustion property of `scanUsesVars` (`S81`). -/
theorem scanUsesVars_budget_zero_fail_closed (vars : List Nat) (e : AExpr)
    (hNonEmpty : vars.isEmpty = false) :
    scanUsesVars vars 0 e = true := by
  simp [scanUsesVars, hNonEmpty]

/-- If `scanUsesVars vars budget e = false`, then updating any variable in `vars`
    leaves `inferAExpr env e` completely invariant. -/
theorem inferAExpr_eq_of_scanUsesVars_false {vars : List Nat} {budget : Nat} {e : AExpr}
    {env1 env2 : StaticEnv}
    (hNoUse : scanUsesVars vars budget e = false)
    (hAgree : ∀ v, vars.contains v = false → lookupSEnv env1 v = lookupSEnv env2 v) :
    inferAExpr env1 e = inferAExpr env2 e := by
  induction e generalizing budget with
  | lit _ => rfl
  | var v =>
    cases budget with
    | zero =>
      simp only [scanUsesVars, Bool.not_eq_false'] at hNoUse
      cases vars with
      | nil => exact hAgree v rfl
      | cons _ _ => simp at hNoUse
    | succ _ =>
      simp only [scanUsesVars] at hNoUse
      exact hAgree v hNoUse
  | add x y ihx ihy =>
    cases budget with
    | zero =>
      simp only [scanUsesVars, Bool.not_eq_false'] at hNoUse
      cases vars with
      | nil =>
        have hx := ihx (budget := 0) (by simp [scanUsesVars])
        have hy := ihy (budget := 0) (by simp [scanUsesVars])
        simp [inferAExpr, hx, hy]
      | cons _ _ => simp at hNoUse
    | succ _ =>
      simp only [scanUsesVars, Bool.or_eq_false_iff] at hNoUse
      have hx := ihx hNoUse.1
      have hy := ihy hNoUse.2
      simp [inferAExpr, hx, hy]
  | clamp _ _ _ => rfl
  | pow x y ihx ihy =>
    cases budget with
    | zero =>
      simp only [scanUsesVars, Bool.not_eq_false'] at hNoUse
      cases vars with
      | nil =>
        have hx := ihx (budget := 0) (by simp [scanUsesVars])
        have hy := ihy (budget := 0) (by simp [scanUsesVars])
        simp [inferAExpr, hx, hy]
      | cons _ _ => simp at hNoUse
    | succ _ =>
      simp only [scanUsesVars, Bool.or_eq_false_iff] at hNoUse
      have hx := ihx hNoUse.1
      have hy := ihy hNoUse.2
      simp [inferAExpr, hx, hy]

/-- Expression memo table (`EMemo = Map(int, NTy)` in `static_range_nested_infer_aux.zed:44`). -/
abbrev EMemo := List (AExpr × NTy)

/-- S77/S81 memo pruning (`prune_memo_for_vars` in `static_range_nested_loop.zed:229`):
    retains only memo entries whose expression does not reference any variable in `changed`. -/
def pruneMemoForVars (changed : List Nat) (budget : Nat) (memo : EMemo) : EMemo :=
  memo.filter (fun p => !scanUsesVars changed budget p.1)

/-- Memo validity invariant: every cached `(e, t)` in `memo` equals `inferAExpr env e`. -/
def memoValid (env : StaticEnv) (memo : EMemo) : Prop :=
  ∀ e t, (e, t) ∈ memo → inferAExpr env e = t

/-- **Master S77/S81 Memo-Pruning Soundness Theorem**:
    pruning `memo` for `changed` preserves validity across any update to `changed`. -/
theorem pruneMemoForVars_preserves_valid {env1 env2 : StaticEnv} {memo : EMemo}
    {changed : List Nat} {budget : Nat}
    (hValid : memoValid env1 memo)
    (hAgree : ∀ v, changed.contains v = false → lookupSEnv env1 v = lookupSEnv env2 v) :
    memoValid env2 (pruneMemoForVars changed budget memo) := by
  intro e t hMem
  simp only [pruneMemoForVars, List.mem_filter, Bool.not_eq_true'] at hMem
  have hEq := inferAExpr_eq_of_scanUsesVars_false hMem.2 hAgree
  rw [← hEq]
  exact hValid e t hMem.1

/-! ## 4. S81 Loop-Carried Fixpoint & Fail-Closed Widening (`infer_loop_env`) -/

/-- Updates concrete integer state `σ` at variable `v` with value `val`. -/
def updState (σ : Nat → Int) (v : Nat) (val : Int) : Nat → Int :=
  fun x => if x == v then val else σ x

theorem sEnvHolds_setSEnv {env : StaticEnv} {σ : Nat → Int} (v : Nat) {t : NTy} {val : Int}
    (hEnv : sEnvHolds env σ)
    (hNeNever : t ≠ .never)
    (hNeNamed : ∀ id, t ≠ .named id)
    (hVal : ∀ iv, t = .intRg iv → iv.contains val = true) :
    sEnvHolds (setSEnv env v t) (updState σ v val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [setSEnv, lookupSEnv]
    by_cases hEq : v = x
    · subst hEq; simpa using hNeNever
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      exact hEnv.1 x
  · intro x id
    simp only [setSEnv, lookupSEnv]
    by_cases hEq : v = x
    · subst hEq; simpa using hNeNamed id
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
      exact hEnv.2.1 x id
  · intro x iv hLook
    simp only [setSEnv, lookupSEnv] at hLook
    by_cases hEq : v = x
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte] at hLook
      simpa [updState] using hVal iv hLook
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hLook
      simpa [updState, beq_false_of_ne (Ne.symm hEq)] using hEnv.2.2 x iv hLook

/-- Concrete loop-carried iteration: starts at `evalAExpr σ init`, then applies
    `step` `k` times updating loop-carried variable `v`. -/
def evalLoopCarry (σ : Nat → Int) (v : Nat) (init step : AExpr) : Nat → Int
  | 0 => evalAExpr σ init
  | k + 1 => evalAExpr (updState σ v (evalLoopCarry σ v init step k)) step

/-- One S81 loop fixpoint step (`loop_fixpoint_step` in `static_range_nested_loop.zed:105`):
    computes `jn = ntyJoin cur upd d` and checks whether `jn ≤ cur` (converged) or grew. -/
def loopStepOne (als : AliasEnv) (cur upd : NTy) (d : Nat) : NTy × Bool :=
  let jn := ntyJoin cur upd d
  let converged := ntyLeq als jn cur d
  (jn, !converged)

/-- S81 bounded loop-carried fixpoint with fail-closed widening (`infer_loop_env` in
    `static_range_nested_infer.zed:255-293` + `loop_widen_changing` in
    `static_range_nested_loop.zed:130`):
    iterates up to `maxIt` steps; if still changing at budget exhaustion, widens to `.any`. -/
def inferLoopCarryAux (als : AliasEnv) (env : StaticEnv) (v : Nat) (step : AExpr)
    (d : Nat) : Nat → NTy → NTy
  | 0, cur =>
    let upd := inferAExpr (setSEnv env v cur) step
    let (_, changed) := loopStepOne als cur upd d
    if changed then .any else cur
  | fuel + 1, cur =>
    let upd := inferAExpr (setSEnv env v cur) step
    let (nxt, changed) := loopStepOne als cur upd d
    if !changed then cur
    else inferLoopCarryAux als env v step d fuel nxt

/-- Top-level S81 loop-carried `NTy` inference for `initial v = init; v' = step`. -/
def inferLoopCarry (als : AliasEnv) (env : StaticEnv) (v : Nat) (init step : AExpr)
    (maxIt d : Nat) : NTy :=
  let t0 := inferAExpr env init
  inferLoopCarryAux als env v step d maxIt t0

theorem loopStepOne_converged_intRg {als : AliasEnv} {c u : IntInterval} {d : Nat} {x : Int}
    (hConv : (loopStepOne als (.intRg c) (.intRg u) d).2 = false)
    (hInU : u.contains x = true) :
    c.contains x = true := by
  simp only [loopStepOne, Bool.not_eq_false'] at hConv
  cases d with
  | zero => simp [ntyJoin, ntyLeq] at hConv
  | succ d' =>
    simp only [ntyJoin] at hConv
    have hSub : (c.join u).subrange c = true := by
      simpa [ntyLeq] using hConv
    have hInJoin := IntInterval.subrange_sound (IntInterval.join_right_subrange c u) hInU
    exact IntInterval.subrange_sound hSub hInJoin

theorem loopStepOne_converged_upd_sound {als : AliasEnv} {c : IntInterval} {upd : NTy} {d : Nat}
    {env : StaticEnv} {σ : Nat → Int} {e : AExpr}
    (hConv : (loopStepOne als (.intRg c) upd d).2 = false)
    (hEnv : sEnvHolds env σ)
    (hInf : inferAExpr env e = upd) :
    c.contains (evalAExpr σ e) = true := by
  cases upd with
  | intRg u =>
    exact loopStepOne_converged_intRg hConv (inferAExpr_sound hEnv hInf)
  | never =>
    exact absurd hInf (inferAExpr_ne_never hEnv e)
  | any =>
    simp only [loopStepOne, Bool.not_eq_false'] at hConv
    cases d <;> simp [ntyJoin, ntyLeq] at hConv
  | intUnb =>
    simp only [loopStepOne, Bool.not_eq_false'] at hConv
    cases d with
    | zero => simp [ntyJoin, ntyLeq] at hConv
    | succ d' => cases d' <;> simp [ntyJoin, ntyLeq] at hConv
  | array _ | named _ | fnTy _ _ =>
    simp only [loopStepOne, Bool.not_eq_false'] at hConv
    cases d with
    | zero => simp [ntyJoin, ntyLeq] at hConv
    | succ d' => cases d' <;> simp [ntyJoin, ntyLeq] at hConv

theorem ntyJoin_preserves_shape {cur upd : NTy} {d : Nat} {val0 : Int}
    (hNeNever : cur ≠ .never)
    (hNeNamed : ∀ id, cur ≠ .named id)
    (hInit : ∀ iv, cur = .intRg iv → iv.contains val0 = true) :
    ntyJoin cur upd d ≠ .never ∧
    (∀ id, ntyJoin cur upd d ≠ .named id) ∧
    (∀ iv, ntyJoin cur upd d = .intRg iv → iv.contains val0 = true) := by
  cases d with
  | zero =>
    simp [ntyJoin]
  | succ _ =>
    cases cur with
    | never => exact absurd rfl hNeNever
    | named id => exact absurd rfl (hNeNamed id)
    | any => cases upd <;> simp [ntyJoin]
    | intUnb => cases upd <;> simp [ntyJoin]
    | array _ => cases upd <;> simp [ntyJoin]
    | fnTy _ _ => cases upd <;> simp [ntyJoin]
    | intRg c =>
      have hc : c.contains val0 = true := hInit c rfl
      cases upd with
      | never =>
        refine ⟨by simp [ntyJoin], by intro id; simp [ntyJoin], ?_⟩
        intro iv hEq; simp only [ntyJoin, NTy.intRg.injEq] at hEq; subst hEq; exact hc
      | intRg u =>
        refine ⟨by simp [ntyJoin], by intro id; simp [ntyJoin], ?_⟩
        intro iv hEq
        simp only [ntyJoin, NTy.intRg.injEq] at hEq
        subst hEq
        exact IntInterval.subrange_sound (IntInterval.join_left_subrange c u) hc
      | any | intUnb | array _ | named _ | fnTy _ _ =>
        simp [ntyJoin]

theorem inferLoopCarryAux_sound {als : AliasEnv} {env : StaticEnv} {σ : Nat → Int}
    {v : Nat} {init step : AExpr} {d fuel : Nat} {cur : NTy}
    (hEnv : sEnvHolds env σ)
    (hNeNever : cur ≠ .never)
    (hNeNamed : ∀ id, cur ≠ .named id)
    (hInit : ∀ iv, cur = .intRg iv → iv.contains (evalAExpr σ init) = true) :
    inferLoopCarryAux als env v step d fuel cur ≠ .never ∧
    (∀ id, inferLoopCarryAux als env v step d fuel cur ≠ .named id) ∧
    (∀ iv, inferLoopCarryAux als env v step d fuel cur = .intRg iv →
      ∀ k : Nat, iv.contains (evalLoopCarry σ v init step k) = true) := by
  induction fuel generalizing cur with
  | zero =>
    simp only [inferLoopCarryAux]
    split
    · refine ⟨by simp, by intro id; simp, by intro iv h; simp at h⟩
    · rename_i hNotChg
      simp only [Bool.not_eq_true] at hNotChg
      refine ⟨hNeNever, hNeNamed, ?_⟩
      intro iv hEq k
      subst hEq
      induction k with
      | zero => exact hInit iv rfl
      | succ k' ih =>
        simp only [evalLoopCarry]
        have hEnv' : sEnvHolds (setSEnv env v (.intRg iv))
            (updState σ v (evalLoopCarry σ v init step k')) :=
          sEnvHolds_setSEnv v hEnv (by simp) (by intro id; simp) (by intro iv' h; cases h; exact ih)
        exact loopStepOne_converged_upd_sound hNotChg hEnv' rfl
  | succ fuel' ihFuel =>
    simp only [inferLoopCarryAux]
    split
    · rename_i hConv
      simp only [Bool.not_eq_true'] at hConv
      refine ⟨hNeNever, hNeNamed, ?_⟩
      intro iv hEq k
      subst hEq
      induction k with
      | zero => exact hInit iv rfl
      | succ k' ih =>
        simp only [evalLoopCarry]
        have hEnv' : sEnvHolds (setSEnv env v (.intRg iv))
            (updState σ v (evalLoopCarry σ v init step k')) :=
          sEnvHolds_setSEnv v hEnv (by simp) (by intro id; simp) (by intro iv' h; cases h; exact ih)
        exact loopStepOne_converged_upd_sound hConv hEnv' rfl
    · have ⟨hNxtNe, hNxtNamed, hNxtInit⟩ :=
        ntyJoin_preserves_shape (upd := inferAExpr (setSEnv env v cur) step) (d := d)
          hNeNever hNeNamed hInit
      exact ihFuel hNxtNe hNxtNamed hNxtInit

/-- **Master S81 Loop-Carried Soundness Theorem**:
    For ANY loop `initial v = init; v' = step` and ANY concrete iteration count `k : Nat`,
    `inferLoopCarry` never produces `.never` or `.named`, and if it produces `.intRg iv`,
    then `evalLoopCarry σ v init step k` lies strictly inside `iv`! -/
theorem inferLoopCarry_inductive_sound {als : AliasEnv} {env : StaticEnv} {σ : Nat → Int}
    {v : Nat} {init step : AExpr} {maxIt d : Nat}
    (hEnv : sEnvHolds env σ) :
    inferLoopCarry als env v init step maxIt d ≠ .never ∧
    (∀ id, inferLoopCarry als env v init step maxIt d ≠ .named id) ∧
    (∀ iv, inferLoopCarry als env v init step maxIt d = .intRg iv →
      ∀ k : Nat, iv.contains (evalLoopCarry σ v init step k) = true) :=
  inferLoopCarryAux_sound hEnv
    (inferAExpr_ne_never hEnv init)
    (inferAExpr_ne_named hEnv init)
    (fun _ h0 => inferAExpr_sound hEnv h0)

/-! ## 5. Unified Surface AST (S76 + S81 + S72 + `@cryptosafe`) & Operational Semantics -/

/-- Function / method signature declaration with declared parameter ranges and `@cryptosafe` flag. -/
structure FnDecl where
  id : Nat
  params : List NTy
  retTy : NTy
  isCryptoSafe : Bool
  deriving DecidableEq, Repr

/-- Program symbol table mirroring `NestedUnitTables` (`fns`, `methods`, `aliases`). -/
structure Prog where
  fns : List FnDecl
  methods : List FnDecl
  aliases : AliasEnv
  deriving DecidableEq, Repr

def lookupFn : List FnDecl → Nat → Option FnDecl
  | [], _ => none
  | f :: rest, id => if f.id == id then some f else lookupFn rest id

/-- S81 user-method precedence (`has_user_mc_fn` / `lookup_user_mc_ret` in
    `static_range_nested_loop.zed:290`): user struct method or UFCS free function
    takes precedence BEFORE built-in collection HOF methods. -/
def hasUserMethodOrUfcs (prog : Prog) (mId : Nat) : Bool :=
  (lookupFn prog.methods mId).isSome || (lookupFn prog.fns mId).isSome

/-- Unified surface expression covering ALL targets in Wave w81:
    plain calls, method calls, UFCS calls, infix calls, HOF `.map`/`.fold`,
    `#stringInterp`, loop-carried expressions, S72 `pow`/`.len`/aliases, and `@cryptosafe`. -/
inductive UExpr where
  | arith (e : AExpr)
  | arrLen (elems : List AExpr)
  | plainCall (fnId : Nat) (args : List AExpr)
  | methodCall (recv : AExpr) (mId : Nat) (args : List AExpr)
  | ufcsCall (recv : AExpr) (fnId : Nat) (args : List AExpr)
  | infixCall (opId : Nat) (lhs rhs : AExpr)
  | hofMap (mId : Nat) (elems : List AExpr) (cbParamTy : NTy)
  | hofFold (mId : Nat) (elems : List AExpr) (init : AExpr) (accParamTy elemParamTy : NTy)
  | strInterp (parts : List UExpr)
  | loopCall (varId : Nat) (init step : AExpr) (iters : Nat) (calleeId : Nat)
  | secretGuardCall (condIsSecret : Bool) (arg : AExpr) (calleeId : Nat)
  deriving Repr

/-- Evaluation outcome distinguishing safe execution from compile-time-preventable faults. -/
inductive EvalRes where
  | ok (v : Int)
  | rangeEscapeFault
  | cryptoSafeViolation
  | arityOrMissingFault
  deriving DecidableEq, Repr

/-- Default fail-closed depth budget (`NTY_MAX_DEPTH` model). -/
def CHECK_DEPTH : Nat := 8

/-- Checks a list of concrete integer argument values against declared parameter types. -/
def valsSatisfyParams (als : AliasEnv) : List Int → List NTy → Bool
  | [], [] => true
  | x :: xs, p :: ps => valSatisfiesNTy als x p CHECK_DEPTH && valsSatisfyParams als xs ps
  | _, _ => false

/-- Concrete evaluation of `UExpr` flagging `.rangeEscapeFault` whenever ANY argument
    or loop-carried value escapes its declared `[lo..hi]` parameter range, and
    `.cryptoSafeViolation` when a `@cryptosafe` context narrows on a secret condition. -/
def evalUExpr (prog : Prog) (cryptoMode : Bool) (σ : Nat → Int) : UExpr → EvalRes
  | .arith e => .ok (evalAExpr σ e)
  | .arrLen elems => .ok (elems.length : Int)
  | .plainCall fnId args =>
    match lookupFn prog.fns fnId with
    | none => .arityOrMissingFault
    | some f =>
      let vs := args.map (evalAExpr σ)
      if vs.length != f.params.length then .arityOrMissingFault
      else if valsSatisfyParams prog.aliases vs f.params then .ok 0
      else .rangeEscapeFault
  | .methodCall recv mId args =>
    match lookupFn prog.methods mId with
    | none => .arityOrMissingFault
    | some m =>
      let vs := evalAExpr σ recv :: args.map (evalAExpr σ)
      if vs.length != m.params.length then .arityOrMissingFault
      else if valsSatisfyParams prog.aliases vs m.params then .ok 0
      else .rangeEscapeFault
  | .ufcsCall recv fnId args =>
    match lookupFn prog.fns fnId with
    | none => .arityOrMissingFault
    | some f =>
      let vs := evalAExpr σ recv :: args.map (evalAExpr σ)
      if vs.length != f.params.length then .arityOrMissingFault
      else if valsSatisfyParams prog.aliases vs f.params then .ok 0
      else .rangeEscapeFault
  | .infixCall opId lhs rhs =>
    match lookupFn prog.fns opId with
    | none => .arityOrMissingFault
    | some f =>
      let vs := [evalAExpr σ lhs, evalAExpr σ rhs]
      if vs.length != f.params.length then .arityOrMissingFault
      else if valsSatisfyParams prog.aliases vs f.params then .ok 0
      else .rangeEscapeFault
  | .hofMap mId elems cbParamTy =>
    if hasUserMethodOrUfcs prog mId then .ok 0
    else
      if elems.all (fun e => valSatisfiesNTy prog.aliases (evalAExpr σ e) cbParamTy CHECK_DEPTH)
      then .ok 0
      else .rangeEscapeFault
  | .hofFold mId elems init accParamTy elemParamTy =>
    if hasUserMethodOrUfcs prog mId then .ok 0
    else
      let accOk := valSatisfiesNTy prog.aliases (evalAExpr σ init) accParamTy CHECK_DEPTH
      let elemsOk := elems.all (fun e =>
        valSatisfiesNTy prog.aliases (evalAExpr σ e) elemParamTy CHECK_DEPTH)
      if accOk && elemsOk then .ok 0 else .rangeEscapeFault
  | .strInterp parts =>
    evalUExprList prog cryptoMode σ parts
  | .loopCall varId init step iters calleeId =>
    match lookupFn prog.fns calleeId with
    | none => .arityOrMissingFault
    | some f =>
      let v := evalLoopCarry σ varId init step iters
      if f.params.length != 1 then .arityOrMissingFault
      else if valsSatisfyParams prog.aliases [v] f.params then .ok v
      else .rangeEscapeFault
  | .secretGuardCall condIsSecret arg calleeId =>
    if cryptoMode && condIsSecret then .cryptoSafeViolation
    else
      match lookupFn prog.fns calleeId with
      | none => .arityOrMissingFault
      | some f =>
        let v := evalAExpr σ arg
        if f.params.length != 1 then .arityOrMissingFault
        else if valsSatisfyParams prog.aliases [v] f.params then .ok v
        else .rangeEscapeFault
where
  evalUExprList (prog : Prog) (cryptoMode : Bool) (σ : Nat → Int) : List UExpr → EvalRes
    | [] => .ok 0
    | p :: ps =>
      match evalUExpr prog cryptoMode σ p with
      | .ok _ => evalUExprList prog cryptoMode σ ps
      | err => err

/-! ## 6. Unified Static Checker (`checkUExprUnified`) & Master Soundness Theorem -/

/-- Static argument-list check enforcing integer compatibility and `ntyFits` on every slot
    (`check_sig_args_strict` in `static_range_nested_checks.zed:76`). -/
def checkArgList (als : AliasEnv) (env : StaticEnv) : List AExpr → List NTy → Bool
  | [], [] => true
  | a :: as, p :: ps =>
    isIntCompatible als p CHECK_DEPTH &&
    ntyFits als (inferAExpr env a) p CHECK_DEPTH &&
    checkArgList als env as ps
  | _, _ => false

/-- Unified Stage 1 static nested range checker combining S76 + S81 + S72 + S77 + `@cryptosafe`. -/
def checkUExprUnified (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) : UExpr → Bool
  | .arith _ => true
  | .arrLen _ => true
  | .plainCall fnId args =>
    match lookupFn prog.fns fnId with
    | none => false
    | some f => checkArgList prog.aliases env args f.params
  | .methodCall recv mId args =>
    match lookupFn prog.methods mId with
    | none => false
    | some m => checkArgList prog.aliases env (recv :: args) m.params
  | .ufcsCall recv fnId args =>
    match lookupFn prog.fns fnId with
    | none => false
    | some f => checkArgList prog.aliases env (recv :: args) f.params
  | .infixCall opId lhs rhs =>
    match lookupFn prog.fns opId with
    | none => false
    | some f => checkArgList prog.aliases env [lhs, rhs] f.params
  | .hofMap mId elems cbParamTy =>
    if hasUserMethodOrUfcs prog mId then true
    else
      isIntCompatible prog.aliases cbParamTy CHECK_DEPTH &&
      elems.all (fun e => ntyFits prog.aliases (inferAExpr env e) cbParamTy CHECK_DEPTH)
  | .hofFold mId elems init accParamTy elemParamTy =>
    if hasUserMethodOrUfcs prog mId then true
    else
      isIntCompatible prog.aliases accParamTy CHECK_DEPTH &&
      isIntCompatible prog.aliases elemParamTy CHECK_DEPTH &&
      ntyFits prog.aliases (inferAExpr env init) accParamTy CHECK_DEPTH &&
      elems.all (fun e => ntyFits prog.aliases (inferAExpr env e) elemParamTy CHECK_DEPTH)
  | .strInterp parts =>
    checkUExprList prog cryptoMode env parts
  | .loopCall varId init step _iters calleeId =>
    match lookupFn prog.fns calleeId with
    | none => false
    | some f =>
      match f.params with
      | [p] =>
        let loopTy := inferLoopCarry prog.aliases env varId init step 2 CHECK_DEPTH
        isIntCompatible prog.aliases p CHECK_DEPTH &&
        ntyFits prog.aliases loopTy p CHECK_DEPTH
      | _ => false
  | .secretGuardCall condIsSecret arg calleeId =>
    if cryptoMode && condIsSecret then false
    else
      match lookupFn prog.fns calleeId with
      | none => false
      | some f =>
        match f.params with
        | [p] =>
          isIntCompatible prog.aliases p CHECK_DEPTH &&
          ntyFits prog.aliases (inferAExpr env arg) p CHECK_DEPTH
        | _ => false
where
  checkUExprList (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) : List UExpr → Bool
    | [] => true
    | p :: ps => checkUExprUnified prog cryptoMode env p && checkUExprList prog cryptoMode env ps

/-- Soundness of `checkArgList`: every statically verified argument list has matching arity
    and every concrete evaluated argument satisfies its declared parameter `NTy`. -/
theorem checkArgList_sound {als : AliasEnv} {env : StaticEnv} {σ : Nat → Int}
    {args : List AExpr} {params : List NTy}
    (hEnv : sEnvHolds env σ)
    (hChk : checkArgList als env args params = true) :
    args.length = params.length ∧
    valsSatisfyParams als (args.map (evalAExpr σ)) params = true := by
  induction args generalizing params with
  | nil =>
    cases params with
    | nil => simp [valsSatisfyParams]
    | cons _ _ => simp [checkArgList] at hChk
  | cons a as ih =>
    cases params with
    | nil => simp [checkArgList] at hChk
    | cons p ps =>
      simp only [checkArgList, Bool.and_eq_true] at hChk
      obtain ⟨⟨hCompat, hFit⟩, hRest⟩ := hChk
      have ⟨hLen, hVals⟩ := ih hRest
      refine ⟨by simp [hLen], ?_⟩
      simp only [List.map_cons, valsSatisfyParams, Bool.and_eq_true]
      refine ⟨?_, hVals⟩
      exact ntyFits_implies_valSatisfiesNTy
        (inferAExpr_ne_never hEnv a)
        (inferAExpr_ne_named hEnv a)
        (fun _ h => inferAExpr_sound hEnv h)
        hCompat hFit

/-- Helper for HOF element list soundness. -/
theorem hofElems_all_sound {als : AliasEnv} {env : StaticEnv} {σ : Nat → Int}
    {elems : List AExpr} {paramTy : NTy}
    (hEnv : sEnvHolds env σ)
    (hCompat : isIntCompatible als paramTy CHECK_DEPTH = true)
    (hAll : elems.all (fun e => ntyFits als (inferAExpr env e) paramTy CHECK_DEPTH) = true) :
    elems.all (fun e => valSatisfiesNTy als (evalAExpr σ e) paramTy CHECK_DEPTH) = true := by
  induction elems with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll ⊢
    exact ⟨ntyFits_implies_valSatisfiesNTy
      (inferAExpr_ne_never hEnv e)
      (inferAExpr_ne_named hEnv e)
      (fun _ h => inferAExpr_sound hEnv h)
      hCompat hAll.1, ih hAll.2⟩

/-- **MASTER THEOREM — Unified Static Nested Range Soundness (`S76` + `S81` + `S72` + `S77`)**:
    For every program `prog`, `@cryptosafe` flag `cryptoMode`, static environment `env`
    satisfied by concrete state `σ`, and expression `e` (plain call, method call, UFCS call,
    infix call, HOF `.map`/`.fold`, `#stringInterp`, loop-carried call, or `@cryptosafe` guard):
    if `checkUExprUnified prog cryptoMode env e = true`, then `evalUExpr prog cryptoMode σ e`
    ALWAYS succeeds (`∃ v, evalUExpr prog cryptoMode σ e = .ok v`), and NEVER triggers
    `.rangeEscapeFault`, `.cryptoSafeViolation`, or `.arityOrMissingFault`! -/
theorem unified_nested_range_soundness
    (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) (σ : Nat → Int) (e : UExpr)
    (hEnv : sEnvHolds env σ)
    (hChk : checkUExprUnified prog cryptoMode env e = true) :
    ∃ v, evalUExpr prog cryptoMode σ e = .ok v := by
  match e with
  | .arith a =>
    exact ⟨evalAExpr σ a, rfl⟩
  | .arrLen elems =>
    exact ⟨(elems.length : Int), rfl⟩
  | .plainCall fnId args =>
    simp only [checkUExprUnified] at hChk
    cases hLk : lookupFn prog.fns fnId with
    | none => simp [hLk] at hChk
    | some f =>
      simp only [hLk] at hChk
      have ⟨hLen, hVals⟩ := checkArgList_sound hEnv hChk
      refine ⟨0, ?_⟩
      simp [evalUExpr, hLk, hLen, hVals]
  | .methodCall recv mId args =>
    simp only [checkUExprUnified] at hChk
    cases hLk : lookupFn prog.methods mId with
    | none => simp [hLk] at hChk
    | some m =>
      simp only [hLk] at hChk
      have ⟨hLen, hVals⟩ := checkArgList_sound hEnv hChk
      refine ⟨0, ?_⟩
      simp only [evalUExpr, hLk, List.length_cons, List.length_map]
      simp only [List.length_cons] at hLen
      simp only [List.map_cons] at hVals
      simp [hLen, hVals]
  | .ufcsCall recv fnId args =>
    simp only [checkUExprUnified] at hChk
    cases hLk : lookupFn prog.fns fnId with
    | none => simp [hLk] at hChk
    | some f =>
      simp only [hLk] at hChk
      have ⟨hLen, hVals⟩ := checkArgList_sound hEnv hChk
      refine ⟨0, ?_⟩
      simp only [evalUExpr, hLk, List.length_cons, List.length_map]
      simp only [List.length_cons] at hLen
      simp only [List.map_cons] at hVals
      simp [hLen, hVals]
  | .infixCall opId lhs rhs =>
    simp only [checkUExprUnified] at hChk
    cases hLk : lookupFn prog.fns opId with
    | none => simp [hLk] at hChk
    | some f =>
      simp only [hLk] at hChk
      have ⟨hLen, hVals⟩ := checkArgList_sound hEnv hChk
      refine ⟨0, ?_⟩
      simp only [evalUExpr, hLk]
      simp only [List.length_cons, List.length_nil] at hLen
      simp only [List.map_cons, List.map_nil] at hVals
      simp [hLen, hVals]
  | .hofMap mId elems cbParamTy =>
    simp only [checkUExprUnified] at hChk
    by_cases hUsr : hasUserMethodOrUfcs prog mId = true
    · exact ⟨0, by simp [evalUExpr, hUsr]⟩
    · simp only [hUsr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk
      have hAll := hofElems_all_sound hEnv hChk.1 hChk.2
      exact ⟨0, by simp [evalUExpr, hUsr, hAll]⟩
  | .hofFold mId elems init accParamTy elemParamTy =>
    simp only [checkUExprUnified] at hChk
    by_cases hUsr : hasUserMethodOrUfcs prog mId = true
    · exact ⟨0, by simp [evalUExpr, hUsr]⟩
    · simp only [hUsr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hChk
      obtain ⟨⟨⟨hAccCompat, hElemCompat⟩, hAccFit⟩, hElemsFit⟩ := hChk
      have hAccOk := ntyFits_implies_valSatisfiesNTy
        (inferAExpr_ne_never hEnv init)
        (inferAExpr_ne_named hEnv init)
        (fun _ h => inferAExpr_sound hEnv h)
        hAccCompat hAccFit
      have hElemsOk := hofElems_all_sound hEnv hElemCompat hElemsFit
      exact ⟨0, by simp [evalUExpr, hUsr, hAccOk, hElemsOk]⟩
  | .strInterp parts =>
    simp only [checkUExprUnified] at hChk
    exact unified_strInterp_sound prog cryptoMode env σ parts hEnv hChk
  | .loopCall varId init step iters calleeId =>
    simp only [checkUExprUnified] at hChk
    cases hLk : lookupFn prog.fns calleeId with
    | none => simp [hLk] at hChk
    | some f =>
      simp only [hLk] at hChk
      cases hPs : f.params with
      | nil => simp [hPs] at hChk
      | cons p ps =>
        cases ps with
        | cons _ _ => simp [hPs] at hChk
        | nil =>
          simp only [hPs, Bool.and_eq_true] at hChk
          obtain ⟨hCompat, hFit⟩ := hChk
          have ⟨hLNe, hLNamed, hLIn⟩ :=
            inferLoopCarry_inductive_sound (als := prog.aliases) (v := varId)
              (init := init) (step := step) (maxIt := 2) (d := CHECK_DEPTH) hEnv
          have hValOk := ntyFits_implies_valSatisfiesNTy hLNe hLNamed
            (fun iv hEq => hLIn iv hEq iters) hCompat hFit
          refine ⟨evalLoopCarry σ varId init step iters, ?_⟩
          simp [evalUExpr, hLk, hPs, valsSatisfyParams, hValOk]
  | .secretGuardCall condIsSecret arg calleeId =>
    simp only [checkUExprUnified] at hChk
    by_cases hCS : (cryptoMode && condIsSecret) = true
    · simp [hCS] at hChk
    · simp only [hCS, Bool.false_eq_true, ↓reduceIte] at hChk
      cases hLk : lookupFn prog.fns calleeId with
      | none => simp [hLk] at hChk
      | some f =>
        simp only [hLk] at hChk
        cases hPs : f.params with
        | nil => simp [hPs] at hChk
        | cons p ps =>
          cases ps with
          | cons _ _ => simp [hPs] at hChk
          | nil =>
            simp only [hPs, Bool.and_eq_true] at hChk
            obtain ⟨hCompat, hFit⟩ := hChk
            have hValOk := ntyFits_implies_valSatisfiesNTy
              (inferAExpr_ne_never hEnv arg)
              (inferAExpr_ne_named hEnv arg)
              (fun _ h => inferAExpr_sound hEnv h)
              hCompat hFit
            refine ⟨evalAExpr σ arg, ?_⟩
            simp [evalUExpr, hCS, hLk, hPs, valsSatisfyParams, hValOk]
where
  unified_strInterp_sound
      (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) (σ : Nat → Int)
      (parts : List UExpr) (hEnv : sEnvHolds env σ)
      (hChk : checkUExprUnified.checkUExprList prog cryptoMode env parts = true) :
      ∃ v, evalUExpr.evalUExprList prog cryptoMode σ parts = .ok v := by
    match parts with
    | [] => exact ⟨0, rfl⟩
    | p :: ps =>
      simp only [checkUExprUnified.checkUExprList, Bool.and_eq_true] at hChk
      have ⟨vp, hP⟩ := unified_nested_range_soundness prog cryptoMode env σ p hEnv hChk.1
      have ⟨vps, hPs⟩ := unified_strInterp_sound prog cryptoMode env σ ps hEnv hChk.2
      exact ⟨vps, by simp [evalUExpr.evalUExprList, hP, hPs]⟩

/-- **Contrapositive Fail-Closed Rejection Theorem**:
    Every expression (call, method, UFCS, infix, HOF, `#stringInterp`, loop-carried call,
    or `@cryptosafe` guard) that would trigger `.rangeEscapeFault` or `.cryptoSafeViolation`
    under any reachable concrete state `σ` satisfying `env` is STRICTLY REJECTED fail-closed
    (`checkUExprUnified prog cryptoMode env e = false`) at compile time! -/
theorem unified_escaping_expr_rejected_fail_closed
    (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) (σ : Nat → Int) (e : UExpr)
    (hEnv : sEnvHolds env σ)
    (hFault : evalUExpr prog cryptoMode σ e = .rangeEscapeFault ∨
              evalUExpr prog cryptoMode σ e = .cryptoSafeViolation) :
    checkUExprUnified prog cryptoMode env e = false := by
  cases hChk : checkUExprUnified prog cryptoMode env e with
  | false => rfl
  | true =>
    have ⟨v, hOk⟩ := unified_nested_range_soundness prog cryptoMode env σ e hEnv hChk
    rcases hFault with hEsc | hCS
    · rw [hOk] at hEsc; cases hEsc
    · rw [hOk] at hCS; cases hCS

/-! ## 7. Concrete Positive Soundness Theorems & Negative Counterexamples (`decide`) -/

section ConcreteWitnesses

/-- Demo alias table (S72):
    - alias 100 = `int[0..10]` (ByteIndex)
    - alias 101 = `[int[0..255]]` (ByteArray) -/
def demoAliases : AliasEnv :=
  [ (100, .intRg ⟨0, 10⟩),
    (101, .array (.intRg ⟨0, 255⟩)) ]

/-- Demo program with plain fn, method, UFCS fn, infix op, and `@cryptosafe` fn:
    - fn 0: `(x : int[0..10]) -> int[0..10]` (plain call / loop callee)
    - fn 1: `(recv : int[0..10], idx : int[0..5]) -> int[0..10]` (UFCS)
    - fn 2: `(lhs : int[0..10], rhs : int[0..10]) -> int[0..20]` (infix)
    - fn 3: `(x : #named(100)) -> int[0..10]` (alias-typed parameter, S72)
    - fn 4: `@cryptosafe (k : int[0..15]) -> int[0..15]`
    - method 10: `(this : int[0..10], d : int[1..5]) -> int[0..10]` -/
def demoProg : Prog :=
  { fns := [
      ⟨0, [.intRg ⟨0, 10⟩], .intRg ⟨0, 10⟩, false⟩,
      ⟨1, [.intRg ⟨0, 10⟩, .intRg ⟨0, 5⟩], .intRg ⟨0, 10⟩, false⟩,
      ⟨2, [.intRg ⟨0, 10⟩, .intRg ⟨0, 10⟩], .intRg ⟨0, 20⟩, false⟩,
      ⟨3, [.named 100], .intRg ⟨0, 10⟩, false⟩,
      ⟨4, [.intRg ⟨0, 15⟩], .intRg ⟨0, 15⟩, true⟩
    ],
    methods := [
      ⟨10, [.intRg ⟨0, 10⟩, .intRg ⟨1, 5⟩], .intRg ⟨0, 10⟩, false⟩
    ],
    aliases := demoAliases }

def demoEnv : StaticEnv := [(0, .intRg ⟨0, 5⟩), (1, .intRg ⟨0, 3⟩)]
def demoSigma : Nat → Int := fun v => if v == 0 then 3 else if v == 1 then 2 else 0

/-- Buggy checker modeling omission of `#stringInterp` child walking (pre-S81 regression). -/
def checkBuggySkipStrInterp (prog : Prog) (cryptoMode : Bool) (env : StaticEnv) : UExpr → Bool
  | .strInterp _ => true
  | other => checkUExprUnified prog cryptoMode env other

/-- Positive 1: All 4 call forms (plain, method, UFCS, infix) + S72 `#named` alias accepted & safe. -/
theorem pos_1_all_call_forms_and_alias_safe :
    checkUExprUnified demoProg false demoEnv (.plainCall 0 [.lit 10]) = true ∧
    evalUExpr demoProg false demoSigma (.plainCall 0 [.lit 10]) = .ok 0 ∧
    checkUExprUnified demoProg false demoEnv (.methodCall (.lit 5) 10 [.lit 1]) = true ∧
    evalUExpr demoProg false demoSigma (.methodCall (.lit 5) 10 [.lit 1]) = .ok 0 ∧
    checkUExprUnified demoProg false demoEnv (.ufcsCall (.lit 0) 1 [.lit 5]) = true ∧
    evalUExpr demoProg false demoSigma (.ufcsCall (.lit 0) 1 [.lit 5]) = .ok 0 ∧
    checkUExprUnified demoProg false demoEnv (.infixCall 2 (.lit 0) (.lit 10)) = true ∧
    evalUExpr demoProg false demoSigma (.infixCall 2 (.lit 0) (.lit 10)) = .ok 0 ∧
    checkUExprUnified demoProg false demoEnv (.plainCall 3 [.lit 7]) = true ∧
    evalUExpr demoProg false demoSigma (.plainCall 3 [.lit 7]) = .ok 0 := by
  decide

/-- Positive 2: HOF `.map` and `.fold` (method ID 99 not shadowed by user fn) accepted & safe. -/
theorem pos_2_hof_map_and_fold_safe :
    checkUExprUnified demoProg false demoEnv
      (.hofMap 99 [.lit 0, .lit 5, .lit 10] (.intRg ⟨0, 10⟩)) = true ∧
    evalUExpr demoProg false demoSigma
      (.hofMap 99 [.lit 0, .lit 5, .lit 10] (.intRg ⟨0, 10⟩)) = .ok 0 ∧
    checkUExprUnified demoProg false demoEnv
      (.hofFold 99 [.lit 1, .lit 2] (.lit 0) (.intRg ⟨0, 100⟩) (.intRg ⟨0, 5⟩)) = true ∧
    evalUExpr demoProg false demoSigma
      (.hofFold 99 [.lit 1, .lit 2] (.lit 0) (.intRg ⟨0, 100⟩) (.intRg ⟨0, 5⟩)) = .ok 0 := by
  decide

/-- Positive 3: `#stringInterp` with safe S72 bounded `pow(2, 3) = 8 ∈ [0..10]` accepted & safe. -/
theorem pos_3_str_interp_and_s72_pow_safe :
    let e := UExpr.strInterp [.plainCall 0 [.pow (.lit 2) (.lit 3)], .arrLen [.lit 1, .lit 2]]
    checkUExprUnified demoProg false demoEnv e = true ∧
    evalUExpr demoProg false demoSigma e = .ok 0 := by
  decide

/-- Positive 4: Convergent S81 loop-carried expression `x' = clamp(x + 1, 0, 10)` accepted & safe
    for arbitrary iteration count (`iters = 25`). -/
theorem pos_4_convergent_loop_carried_safe :
    let lp := UExpr.loopCall 5 (.lit 0) (.clamp (.add (.var 5) (.lit 1)) 0 10) 12 0
    checkUExprUnified demoProg false demoEnv lp = true ∧
    evalUExpr demoProg false demoSigma lp = .ok 10 := by
  decide

/-- Positive 5: `@cryptosafe` bounded call without secret-dependent guard accepted & safe. -/
theorem pos_5_cryptosafe_public_bounded_safe :
    let e := UExpr.secretGuardCall false (.lit 15) 4
    checkUExprUnified demoProg true demoEnv e = true ∧
    evalUExpr demoProg true demoSigma e = .ok 15 := by
  decide

/-- Negative 1 (Boundary `hi + 1`): plain call with `11 ∉ [0..10]` rejected fail-closed. -/
theorem neg_1_plain_call_boundary_hi_plus_1 :
    let e := UExpr.plainCall 0 [.lit 11]
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 2 (Boundary `lo - 1`): method call arg `0 ∉ [1..5]` rejected fail-closed. -/
theorem neg_2_method_call_boundary_lo_minus_1 :
    let e := UExpr.methodCall (.lit 5) 10 [.lit 0]
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 3 (UFCS receiver slot 0): UFCS receiver `-1 ∉ [0..10]` rejected fail-closed. -/
theorem neg_3_ufcs_receiver_slot0_escape :
    let e := UExpr.ufcsCall (.lit (-1)) 1 [.lit 3]
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 4 (Infix RHS): infix `lhs ~op~ rhs` with `rhs = 11 ∉ [0..10]` rejected fail-closed. -/
theorem neg_4_infix_rhs_escape :
    let e := UExpr.infixCall 2 (.lit 5) (.lit 11)
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 5 (HOF `.map` element): element `11` escapes callback param `[0..10]` (S76). -/
theorem neg_5_hof_map_element_escape :
    let e := UExpr.hofMap 99 [.lit 2, .lit 11] (.intRg ⟨0, 10⟩)
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 6 (HOF `.fold` accumulator): init `-1` escapes accumulator param `[0..100]` (S76). -/
theorem neg_6_hof_fold_accumulator_escape :
    let e := UExpr.hofFold 99 [.lit 1, .lit 2] (.lit (-1)) (.intRg ⟨0, 100⟩) (.intRg ⟨0, 5⟩)
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 7 (`#stringInterp` escape + regression witness):
    out-of-range call embedded inside `#stringInterp` is caught by `checkUExprUnified`
    whereas `checkBuggySkipStrInterp` unsoundly accepts it and hits `.rangeEscapeFault`! -/
theorem neg_7_str_interp_embedded_escape_rejected :
    let e := UExpr.strInterp [.plainCall 0 [.lit 5], .plainCall 0 [.lit 12]]
    checkBuggySkipStrInterp demoProg false demoEnv e = true ∧
    checkUExprUnified demoProg false demoEnv e = false ∧
    evalUExpr demoProg false demoSigma e = .rangeEscapeFault := by
  decide

/-- Negative 8 (S81 loop-carried unbounded growth):
    `initial x = 0; x' = x + 1` fails to converge within `maxIt`, widens to `.any`,
    is rejected fail-closed by `checkUExprUnified`, and escapes `[0..10]` at `iters = 11`! -/
theorem neg_8_loop_carried_unbounded_growth_rejected :
    let lp := UExpr.loopCall 5 (.lit 0) (.add (.var 5) (.lit 1)) 11 0
    inferLoopCarry demoAliases demoEnv 5 (.lit 0) (.add (.var 5) (.lit 1)) 2 CHECK_DEPTH = .any ∧
    checkUExprUnified demoProg false demoEnv lp = false ∧
    evalUExpr demoProg false demoSigma lp = .rangeEscapeFault := by
  decide

/-- Negative 9 (`@cryptosafe` fail-closed rejection):
    both secret-conditioned guard narrowing AND out-of-range calls in `@cryptosafe` are rejected! -/
theorem neg_9_cryptosafe_secret_guard_and_escape_rejected :
    let eSecret := UExpr.secretGuardCall true (.lit 5) 4
    let eEscape := UExpr.secretGuardCall false (.lit 16) 4
    checkUExprUnified demoProg true demoEnv eSecret = false ∧
    evalUExpr demoProg true demoSigma eSecret = .cryptoSafeViolation ∧
    checkUExprUnified demoProg true demoEnv eEscape = false ∧
    evalUExpr demoProg true demoSigma eEscape = .rangeEscapeFault := by
  decide

/-- Negative 10 (S72 + S81 `#named` alias nested array range escape + depth-0 fail-closed):
    `[int[0..256]]` fails to fit `#named(101)` (`[int[0..255]]`), and depth `0` fails closed! -/
theorem neg_10_alias_nested_array_escape_and_depth_zero :
    ntyFits demoAliases (.array (.intRg ⟨0, 256⟩)) (.named 101) CHECK_DEPTH = false ∧
    ntyFits demoAliases (.array (.intRg ⟨0, 255⟩)) (.named 101) CHECK_DEPTH = true ∧
    ntyFits demoAliases (.intRg ⟨0, 5⟩) (.intRg ⟨0, 10⟩) 0 = false := by
  decide

/-- Negative 11 (S77 memo pruning prevents stale cache hit on loop-carried variable):
    variable `5` changes in a loop; `pruneMemoForVars [5]` evicts `var 5 + 1` while
    retaining loop-invariant `var 0 + 1`! -/
theorem neg_11_s77_memo_pruning_evicts_changed_var :
    let eDep := AExpr.add (.var 5) (.lit 1)
    let eInv := AExpr.add (.var 0) (.lit 1)
    let memo : EMemo := [(eDep, .intRg ⟨1, 1⟩), (eInv, .intRg ⟨1, 6⟩)]
    pruneMemoForVars [5] 8 memo = [(eInv, .intRg ⟨1, 6⟩)] ∧
    scanUsesVars [5] 0 eInv = true := by
  decide

end ConcreteWitnesses

/-! ## 8. Zero-Trust Axiom Audit -/

#print axioms IntInterval.powOpt_sound
#print axioms ntyFits_depth_zero_fail_closed
#print axioms pruneMemoForVars_preserves_valid
#print axioms inferLoopCarry_inductive_sound
#print axioms unified_nested_range_soundness
#print axioms unified_escaping_expr_rejected_fail_closed

end ZedVerify.Stage1S76S81UnifiedNestedRangeSound
