/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bootstrapped Self-Fuzzing Differential Oracle Soundness
  (Compiler vs Reference Evaluator Agreement, Formatter Idempotency `fmt (fmt s) = fmt s`,
   and Crash/Leak/Poison Fail-Closed Rejection)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SelfFuzzDifferentialOracleSound.lean
  Mirrors:
    - `zed/selfhost/driver/oracle.zed` (4-way differential oracle:
      `zed-kernel == Pre-PE JIT == Post-PE JIT == Stripped AOT ELF`,
      `verify_oracle_invariants`, `check_standalone_aot_size`, `MainLimits`)
    - `zed/selfhost/stage1_driver/fmt.zed` & `zed/selfhost/syntax/fmt_indent4.zed`
      (canonical formatter `CanonFmt` idempotency `fmt (fmt s) = fmt s`)
    - `ZED_S1_VERIFY_LIVE_ZERO=1`, `ZED_RT_STRICT=1`, `ZED_RT_ASSERT_UNIQUE=1`
      (zero live RC object leaks and zero uniqueness poison trips at exit)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive proofs only;
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Core Expression AST, Reference Evaluator & Sound Compiler Optimizer
      - Total structural reference evaluator `refEval` with explicit `EvalErr` traps
      - Purity-guarded constant folding & algebraic simplification pass `optExpr`
      - Exact semantic preservation theorem `optExpr_preserves_refEval` (compiler vs reference
        evaluator agreement across all environments and expressions)

    Part 2 — Canonical Formatter & Strict Idempotency (`fmt (fmt s) = fmt s`)
      - Part 2A: Structural AST Token Formatter (`renderExpr`, `parseTokens`, `fmtTokens`)
        * Exact parse-after-render round-trip theorem `parseTokens_renderExpr`
        * Strict idempotency theorem `fmtTokens_idempotent`:
          `fmtTokens ts = some out → fmtTokens out = some out`
        * Exact semantic invariance theorem `fmtTokens_preserves_refEval`
      - Part 2B: Indentation & Whitespace Line Formatter (`fmtLines`, mirroring `fmt_indent4.zed`)
        * Exact idempotency theorem `fmtLines_idempotent`:
          `∀ src, fmtLines (fmtLines src) = fmtLines src`

    Part 3 — 4-Way Differential Oracle & Crash/Leak/Poison Fail-Closed Rejection
      - 4-tier execution model (`kernel`, `prePeJit`, `postPeJit`, `aotElf`)
      - Explicit `CrashKind`, `RuntimeMetrics` (`liveObjects`, `uniquePoisonTrips`,
        `aotBinaryBytes`, `compilerSymbolsLeaked`, `maxCheckVisits`), and `RejectReason`
      - Fail-closed oracle `checkDifferentialOracle`
      - Zero-tolerance rejection theorems for crashes, RC leaks (`liveObjects > 0`),
        uniqueness poison trips (`uniquePoisonTrips > 0`), AOT size violations,
        leaked compiler symbols, checker revisit violations, and value/wire/trap divergence
      - Soundness theorems `oracle_passValue_implies_full_agreement` and
        `oracle_passTrap_implies_full_trap_agreement`

    Part 4 — Bootstrapped Self-Fuzzing Campaign & Inductive Bootstrap Fixpoint Soundness
      - End-to-end single-case self-fuzz gate `checkFuzzCase` (formatter idempotency +
        formatter semantic invariance + 4-way differential & hygiene oracle)
      - Corpus campaign `runFuzzCampaign` with completeness (`campaign_pass_implies_all_cases_sound`)
        and fail-closed monotonicity (`campaign_fail_closed_mem`)
      - Bootstrapped self-hosting transitivity (`bootstrap_stage_transitivity`) and
        inductive `k`-stage fixpoint preservation (`bootstrap_fixpoint_preserves_refEval`,
        `optBootstrapStep_preserves_refEval`)

    Part 5 — Master Combined Soundness Theorem (`self_fuzz_differential_oracle_master_sound`)

    Part 6 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - CE1: Unsound `mul e 0 ↦ 0` on trapping `div 1 0` breaks compiler/evaluator agreement
        and is caught by the differential oracle
      - CE2: RC leak (`liveObjects = 1`) with matching values fools a naive value-only oracle
        but is rejected fail-closed by `checkDifferentialOracle`
      - CE3: `sigsegv` crash in `aotElf` is rejected even when `kernel` and both JIT tiers pass
      - CE4: Broken non-idempotent formatter (`brokenGrowingFmt`) violates `fmt (fmt s) = fmt s`
        and is rejected by `checkFuzzCase`
      - CE5: Uniqueness poison trip (`uniquePoisonTrips = 1`) with `liveObjects = 0` is rejected
      - CE6: Single failing case in a corpus cannot be masked by passing cases

    Part 7 — Zero-Trust Axiom Guard Audit (`#guard_msgs in #print axioms`)

  Verification command:
    lean --trust=0 -DwarningAsError=true verify/lean/SelfFuzzDifferentialOracleSound.lean
-/

namespace ZedVerify.SelfFuzzDifferentialOracleSound

/-! ============================================================================
    PART 1: CORE LANGUAGE, REFERENCE EVALUATOR & SOUND COMPILER OPTIMIZER
    ============================================================================ -/

/-- Canonical runtime values produced by both the reference evaluator and compiled tiers. -/
inductive Val where
  | intVal (n : Int)
  | boolVal (b : Bool)
  | unitVal
  deriving DecidableEq, Repr

/-- Deterministic evaluation traps (explicitly distinguished from crashes). -/
inductive EvalErr where
  | divByZero
  | unboundVar (x : Nat)
  | typeMismatch
  | fuelExhausted
  deriving DecidableEq, Repr

/-- Result of evaluating an expression in the deterministic reference evaluator. -/
inductive EvalRes where
  | ok (v : Val)
  | err (e : EvalErr)
  deriving DecidableEq, Repr

/-- Core expression AST targeted by both the reference evaluator and bootstrapped compiler. -/
inductive Expr where
  | litInt (n : Int)
  | litBool (b : Bool)
  | var (x : Nat)
  | add (lhs rhs : Expr)
  | sub (lhs rhs : Expr)
  | mul (lhs rhs : Expr)
  | div (lhs rhs : Expr)
  | eq (lhs rhs : Expr)
  | lt (lhs rhs : Expr)
  | ite (cond thn els : Expr)
  | letE (x : Nat) (rhs body : Expr)
  deriving DecidableEq, Repr

/-- Lexical environment mapping variable IDs to canonical values. -/
abbrev Env := Nat → Option Val

/-- Functional environment update. -/
def envSet (env : Env) (x : Nat) (v : Val) : Env :=
  fun y => if y == x then some v else env y

/-- Total structural reference evaluator (`zed-kernel` specification).
    Evaluates an expression deterministically in `env` with no side effects. -/
def refEval (env : Env) : Expr → EvalRes
  | .litInt n => .ok (.intVal n)
  | .litBool b => .ok (.boolVal b)
  | .var x =>
      match env x with
      | some v => .ok v
      | none => .err (.unboundVar x)
  | .add a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) => .ok (.intVal (va + vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .sub a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) => .ok (.intVal (va - vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .mul a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) => .ok (.intVal (va * vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .div a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) =>
              if vb == 0 then .err .divByZero else .ok (.intVal (va / vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .eq a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) => .ok (.boolVal (va == vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .lt a b =>
      match refEval env a with
      | .err e => .err e
      | .ok (.intVal va) =>
          match refEval env b with
          | .err e => .err e
          | .ok (.intVal vb) => .ok (.boolVal (va < vb))
          | .ok _ => .err .typeMismatch
      | .ok _ => .err .typeMismatch
  | .ite c t f =>
      match refEval env c with
      | .err e => .err e
      | .ok (.boolVal true) => refEval env t
      | .ok (.boolVal false) => refEval env f
      | .ok _ => .err .typeMismatch
  | .letE x rhs body =>
      match refEval env rhs with
      | .err e => .err e
      | .ok v => refEval (envSet env x v) body

/-- Static totality & integer-type certificate: expressions that are guaranteed to
    evaluate cleanly to an `intVal` in EVERY environment without trapping.
    Used to guard algebraic zero-annihilation (`mul e 0 ↦ 0`) so traps are never erased. -/
def isTotalInt : Expr → Bool
  | .litInt _ => true
  | .add a b => isTotalInt a && isTotalInt b
  | .sub a b => isTotalInt a && isTotalInt b
  | .mul a b => isTotalInt a && isTotalInt b
  | _ => false

/-- Soundness of `isTotalInt`: any expression certified by `isTotalInt` evaluates to some
    `Val.intVal n` in every environment `env`. -/
theorem isTotalInt_sound (e : Expr) (h : isTotalInt e = true) (env : Env) :
    ∃ n : Int, refEval env e = .ok (.intVal n) := by
  induction e with
  | litInt n => exact ⟨n, rfl⟩
  | litBool _ => simp [isTotalInt] at h
  | var _ => simp [isTotalInt] at h
  | add a b iha ihb =>
      simp only [isTotalInt, Bool.and_eq_true] at h
      obtain ⟨na, hna⟩ := iha h.1
      obtain ⟨nb, hnb⟩ := ihb h.2
      exact ⟨na + nb, by simp [refEval, hna, hnb]⟩
  | sub a b iha ihb =>
      simp only [isTotalInt, Bool.and_eq_true] at h
      obtain ⟨na, hna⟩ := iha h.1
      obtain ⟨nb, hnb⟩ := ihb h.2
      exact ⟨na - nb, by simp [refEval, hna, hnb]⟩
  | mul a b iha ihb =>
      simp only [isTotalInt, Bool.and_eq_true] at h
      obtain ⟨na, hna⟩ := iha h.1
      obtain ⟨nb, hnb⟩ := ihb h.2
      exact ⟨na * nb, by simp [refEval, hna, hnb]⟩
  | div _ _ => simp [isTotalInt] at h
  | eq _ _ => simp [isTotalInt] at h
  | lt _ _ => simp [isTotalInt] at h
  | ite _ _ _ => simp [isTotalInt] at h
  | letE _ _ _ => simp [isTotalInt] at h

/-- Sound bootstrapped compiler optimization pass (constant folding, identity elimination,
    purity-guarded zero annihilation, and constant-branch pruning). -/
def optExpr : Expr → Expr
  | .litInt n => .litInt n
  | .litBool b => .litBool b
  | .var x => .var x
  | .add a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb => .litInt (na + nb)
      | .litInt 0, _ => if isTotalInt b' then b' else .add a' b'
      | _, .litInt 0 => if isTotalInt a' then a' else .add a' b'
      | _, _ => .add a' b'
  | .sub a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb => .litInt (na - nb)
      | _, .litInt 0 => if isTotalInt a' then a' else .sub a' b'
      | _, _ => .sub a' b'
  | .mul a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb => .litInt (na * nb)
      | .litInt 1, _ => if isTotalInt b' then b' else .mul a' b'
      | _, .litInt 1 => if isTotalInt a' then a' else .mul a' b'
      | .litInt 0, _ => if isTotalInt b' then .litInt 0 else .mul a' b'
      | _, .litInt 0 => if isTotalInt a' then .litInt 0 else .mul a' b'
      | _, _ => .mul a' b'
  | .div a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb =>
          if nb == 0 then .div a' b' else .litInt (na / nb)
      | _, .litInt 1 => if isTotalInt a' then a' else .div a' b'
      | _, _ => .div a' b'
  | .eq a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb => .litBool (na == nb)
      | _, _ => .eq a' b'
  | .lt a b =>
      let a' := optExpr a
      let b' := optExpr b
      match a', b' with
      | .litInt na, .litInt nb => .litBool (na < nb)
      | _, _ => .lt a' b'
  | .ite c t f =>
      let c' := optExpr c
      let t' := optExpr t
      let f' := optExpr f
      match c' with
      | .litBool true => t'
      | .litBool false => f'
      | _ => .ite c' t' f'
  | .letE x rhs body =>
      .letE x (optExpr rhs) (optExpr body)

/-- Helper lemma: `add` simplification step preserves `refEval`. -/
private theorem optAdd_sound (env : Env) (a' b' : Expr) :
    refEval env (match a', b' with
      | .litInt na, .litInt nb => .litInt (na + nb)
      | .litInt 0, _ => if isTotalInt b' then b' else .add a' b'
      | _, .litInt 0 => if isTotalInt a' then a' else .add a' b'
      | _, _ => .add a' b') = refEval env (.add a' b') := by
  split
  · simp [refEval]
  · split
    · rename_i ht
      obtain ⟨nb, hnb⟩ := isTotalInt_sound _ ht env
      simp [refEval, hnb]
    · rfl
  · split
    · rename_i ht
      obtain ⟨na, hna⟩ := isTotalInt_sound _ ht env
      simp [refEval, hna]
    · rfl
  · rfl

/-- Helper lemma: `sub` simplification step preserves `refEval`. -/
private theorem optSub_sound (env : Env) (a' b' : Expr) :
    refEval env (match a', b' with
      | .litInt na, .litInt nb => .litInt (na - nb)
      | _, .litInt 0 => if isTotalInt a' then a' else .sub a' b'
      | _, _ => .sub a' b') = refEval env (.sub a' b') := by
  split
  · simp [refEval]
  · split
    · rename_i ht
      obtain ⟨na, hna⟩ := isTotalInt_sound _ ht env
      simp [refEval, hna]
    · rfl
  · rfl

/-- Helper lemma: `mul` simplification step preserves `refEval`. -/
private theorem optMul_sound (env : Env) (a' b' : Expr) :
    refEval env (match a', b' with
      | .litInt na, .litInt nb => .litInt (na * nb)
      | .litInt 1, _ => if isTotalInt b' then b' else .mul a' b'
      | _, .litInt 1 => if isTotalInt a' then a' else .mul a' b'
      | .litInt 0, _ => if isTotalInt b' then .litInt 0 else .mul a' b'
      | _, .litInt 0 => if isTotalInt a' then .litInt 0 else .mul a' b'
      | _, _ => .mul a' b') = refEval env (.mul a' b') := by
  split
  · simp [refEval]
  · split
    · rename_i ht
      obtain ⟨nb, hnb⟩ := isTotalInt_sound _ ht env
      simp [refEval, hnb]
    · rfl
  · split
    · rename_i ht
      obtain ⟨na, hna⟩ := isTotalInt_sound _ ht env
      simp [refEval, hna]
    · rfl
  · split
    · rename_i ht
      obtain ⟨nb, hnb⟩ := isTotalInt_sound _ ht env
      simp [refEval, hnb]
    · rfl
  · split
    · rename_i ht
      obtain ⟨na, hna⟩ := isTotalInt_sound _ ht env
      simp [refEval, hna]
    · rfl
  · rfl

/-- Helper lemma: `div` simplification step preserves `refEval`. -/
private theorem optDiv_sound (env : Env) (a' b' : Expr) :
    refEval env (match a', b' with
      | .litInt na, .litInt nb =>
          if nb == 0 then .div a' b' else .litInt (na / nb)
      | _, .litInt 1 => if isTotalInt a' then a' else .div a' b'
      | _, _ => .div a' b') = refEval env (.div a' b') := by
  split
  · rename_i na nb
    by_cases h0 : nb = 0
    · subst h0; simp [refEval]
    · simp [refEval, h0]
  · split
    · rename_i ht
      obtain ⟨na, hna⟩ := isTotalInt_sound _ ht env
      simp [refEval, hna]
    · rfl
  · rfl

/-- **Theorem 1 (Compiler Optimizer vs Reference Evaluator Exact Agreement)**:
    For every expression `e` and every lexical environment `env`, evaluating the
    optimized expression `optExpr e` produces the exact same `EvalRes` (value OR trap)
    as evaluating `e` directly in the reference evaluator `refEval`. -/
theorem optExpr_preserves_refEval (e : Expr) :
    ∀ env : Env, refEval env (optExpr e) = refEval env e := by
  induction e with
  | litInt _ => intro _; rfl
  | litBool _ => intro _; rfl
  | var _ => intro _; rfl
  | add a b iha ihb =>
      intro env
      simp only [optExpr]
      rw [optAdd_sound]
      simp only [refEval, iha env, ihb env]
  | sub a b iha ihb =>
      intro env
      simp only [optExpr]
      rw [optSub_sound]
      simp only [refEval, iha env, ihb env]
  | mul a b iha ihb =>
      intro env
      simp only [optExpr]
      rw [optMul_sound]
      simp only [refEval, iha env, ihb env]
  | div a b iha ihb =>
      intro env
      simp only [optExpr]
      rw [optDiv_sound]
      simp only [refEval, iha env, ihb env]
  | eq a b iha ihb =>
      intro env
      simp only [optExpr]
      have hstep :
          refEval env (match optExpr a, optExpr b with
            | .litInt na, .litInt nb => .litBool (na == nb)
            | _, _ => .eq (optExpr a) (optExpr b)) =
          refEval env (.eq (optExpr a) (optExpr b)) := by
        cases optExpr a <;> cases optExpr b <;> simp [refEval]
      rw [hstep]
      simp only [refEval, iha env, ihb env]
  | lt a b iha ihb =>
      intro env
      simp only [optExpr]
      have hstep :
          refEval env (match optExpr a, optExpr b with
            | .litInt na, .litInt nb => .litBool (na < nb)
            | _, _ => .lt (optExpr a) (optExpr b)) =
          refEval env (.lt (optExpr a) (optExpr b)) := by
        cases optExpr a <;> cases optExpr b <;> simp [refEval]
      rw [hstep]
      simp only [refEval, iha env, ihb env]
  | ite c t f ihc iht ihf =>
      intro env
      simp only [optExpr]
      have hstep :
          refEval env (match optExpr c with
            | .litBool true => optExpr t
            | .litBool false => optExpr f
            | _ => .ite (optExpr c) (optExpr t) (optExpr f)) =
          refEval env (.ite (optExpr c) (optExpr t) (optExpr f)) := by
        cases optExpr c with
        | litBool b => cases b <;> simp [refEval]
        | _ => rfl
      rw [hstep]
      simp only [refEval, ihc env, iht env, ihf env]
  | letE x rhs body ihr ihb =>
      intro env
      simp only [optExpr, refEval, ihr env]
      cases refEval env rhs with
      | err e => rfl
      | ok v => exact ihb (envSet env x v)

/-! ============================================================================
    PART 2: CANONICAL FORMATTER & STRICT IDEMPOTENCY (`fmt (fmt s) = fmt s`)
    ============================================================================ -/

/-! ### Part 2A: Structural AST Token Formatter (Round-Trip & Semantic Invariance) -/

/-- Canonical token vocabulary for prefix/S-expression formatted programs,
    including non-semantic whitespace trivia (`Tok.ws`, `Tok.nl`) that the formatter strips. -/
inductive Tok where
  | ws (spaces : Nat)
  | nl
  | tInt (n : Int)
  | tBool (b : Bool)
  | tVar (x : Nat)
  | tAdd
  | tSub
  | tMul
  | tDiv
  | tEq
  | tLt
  | tIte
  | tLet (x : Nat)
  deriving DecidableEq, Repr

/-- Strips non-semantic trivia (`ws`, `nl`) before parsing. -/
def stripTrivia : List Tok → List Tok
  | [] => []
  | .ws _ :: rest => stripTrivia rest
  | .nl :: rest => stripTrivia rest
  | t :: rest => t :: stripTrivia rest

/-- Trivia-free predicate on token streams. -/
def isTriviaFree : List Tok → Bool
  | [] => true
  | .ws _ :: _ => false
  | .nl :: _ => false
  | _ :: rest => isTriviaFree rest

theorem stripTrivia_append (xs ys : List Tok) :
    stripTrivia (xs ++ ys) = stripTrivia xs ++ stripTrivia ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simp [stripTrivia, ih]

theorem stripTrivia_of_triviaFree (xs : List Tok) (h : isTriviaFree xs = true) :
    stripTrivia xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases x <;> simp [isTriviaFree] at h <;> simp [stripTrivia, ih h]

/-- Canonical token emitter for `Expr` (produces a unique, trivia-free prefix token sequence). -/
def renderExpr : Expr → List Tok
  | .litInt n => [.tInt n]
  | .litBool b => [.tBool b]
  | .var x => [.tVar x]
  | .add a b => .tAdd :: (renderExpr a ++ renderExpr b)
  | .sub a b => .tSub :: (renderExpr a ++ renderExpr b)
  | .mul a b => .tMul :: (renderExpr a ++ renderExpr b)
  | .div a b => .tDiv :: (renderExpr a ++ renderExpr b)
  | .eq a b => .tEq :: (renderExpr a ++ renderExpr b)
  | .lt a b => .tLt :: (renderExpr a ++ renderExpr b)
  | .ite c t f => .tIte :: (renderExpr c ++ renderExpr t ++ renderExpr f)
  | .letE x rhs body => .tLet x :: (renderExpr rhs ++ renderExpr body)

theorem isTriviaFree_append (xs ys : List Tok)
    (hx : isTriviaFree xs = true) (hy : isTriviaFree ys = true) :
    isTriviaFree (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
      cases x <;> simp [isTriviaFree] at hx ⊢ <;> exact ih hx

theorem renderExpr_isTriviaFree (e : Expr) : isTriviaFree (renderExpr e) = true := by
  induction e with
  | litInt _ => rfl
  | litBool _ => rfl
  | var _ => rfl
  | add _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | sub _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | mul _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | div _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | eq _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | lt _ _ iha ihb => exact isTriviaFree_append _ _ iha ihb
  | ite _ _ _ ihc iht ihf =>
      exact isTriviaFree_append _ _ (isTriviaFree_append _ _ ihc iht) ihf
  | letE _ _ _ ihr ihb => exact isTriviaFree_append _ _ ihr ihb

/-- Total structural recursive-descent parser with explicit fuel (`fuel = tokens.length`). -/
def parseExprFuel : Nat → List Tok → Option (Expr × List Tok)
  | 0, _ => none
  | fuel + 1, ts =>
      match ts with
      | [] => none
      | .ws _ :: _ => none
      | .nl :: _ => none
      | .tInt n :: rest => some (.litInt n, rest)
      | .tBool b :: rest => some (.litBool b, rest)
      | .tVar x :: rest => some (.var x, rest)
      | .tAdd :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.add a b, r2)
      | .tSub :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.sub a b, r2)
      | .tMul :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.mul a b, r2)
      | .tDiv :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.div a b, r2)
      | .tEq :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.eq a b, r2)
      | .tLt :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (a, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (b, r2) => some (.lt a b, r2)
      | .tIte :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (c, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (t, r2) =>
                  match parseExprFuel fuel r2 with
                  | none => none
                  | some (f, r3) => some (.ite c t f, r3)
      | .tLet x :: rest =>
          match parseExprFuel fuel rest with
          | none => none
          | some (rhs, r1) =>
              match parseExprFuel fuel r1 with
              | none => none
              | some (body, r2) => some (.letE x rhs body, r2)

/-- AST size (exact number of tokens emitted by `renderExpr`). -/
def exprSize : Expr → Nat
  | .litInt _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .add a b => 1 + exprSize a + exprSize b
  | .sub a b => 1 + exprSize a + exprSize b
  | .mul a b => 1 + exprSize a + exprSize b
  | .div a b => 1 + exprSize a + exprSize b
  | .eq a b => 1 + exprSize a + exprSize b
  | .lt a b => 1 + exprSize a + exprSize b
  | .ite c t f => 1 + exprSize c + exprSize t + exprSize f
  | .letE _ rhs body => 1 + exprSize rhs + exprSize body

theorem renderExpr_length (e : Expr) : (renderExpr e).length = exprSize e := by
  induction e with
  | litInt _ => rfl
  | litBool _ => rfl
  | var _ => rfl
  | add a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | sub a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | mul a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | div a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | eq a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | lt a b iha ihb => simp [renderExpr, exprSize, iha, ihb]; omega
  | ite c t f ihc iht ihf => simp [renderExpr, exprSize, ihc, iht, ihf]; omega
  | letE _ rhs body ihr ihb => simp [renderExpr, exprSize, ihr, ihb]; omega

/-- Exact round-trip lemma: for any `fuel ≥ exprSize e`, parsing `renderExpr e ++ rest`
    recovers `(e, rest)` identically. -/
theorem parseExprFuel_renderExpr (e : Expr) :
    ∀ (fuel : Nat) (rest : List Tok),
      exprSize e ≤ fuel →
      parseExprFuel fuel (renderExpr e ++ rest) = some (e, rest) := by
  induction e with
  | litInt n =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ _ => rfl
  | litBool b =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ _ => rfl
  | var x =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ _ => rfl
  | add a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | sub a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | mul a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | div a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | eq a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | lt a b iha ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [iha k (renderExpr b ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]
  | ite c t f ihc iht ihf =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [ihc k (renderExpr t ++ (renderExpr f ++ rest)) (by omega)]
          dsimp only
          rw [iht k (renderExpr f ++ rest) (by omega)]
          dsimp only
          rw [ihf k rest (by omega)]
  | letE x rhs body ihr ihb =>
      intro fuel rest hfuel
      cases fuel with
      | zero => simp [exprSize] at hfuel
      | succ k =>
          simp only [exprSize] at hfuel
          simp only [renderExpr, List.cons_append, List.append_assoc, parseExprFuel]
          rw [ihr k (renderExpr body ++ rest) (by omega)]
          dsimp only
          rw [ihb k rest (by omega)]

/-- Full-stream parser: strips trivia and requires the entire token stream to parse into one `Expr`. -/
def parseTokens (ts : List Tok) : Option Expr :=
  let clean := stripTrivia ts
  match parseExprFuel clean.length clean with
  | some (e, []) => some e
  | _ => none

/-- Exact parse-after-render theorem on full token streams. -/
theorem parseTokens_renderExpr (e : Expr) :
    parseTokens (renderExpr e) = some e := by
  unfold parseTokens
  rw [stripTrivia_of_triviaFree (renderExpr e) (renderExpr_isTriviaFree e)]
  dsimp only
  have h := parseExprFuel_renderExpr e (renderExpr e).length []
    (by rw [renderExpr_length]; exact Nat.le_refl _)
  simp only [List.append_nil] at h
  rw [h]

/-- Canonical AST token formatter (`CanonFmt`): parses `ts` and emits its canonical token stream. -/
def fmtTokens (ts : List Tok) : Option (List Tok) :=
  match parseTokens ts with
  | some e => some (renderExpr e)
  | none => none

/-- **Theorem 2A (Structural Formatter Strict Idempotency: `fmt (fmt s) = fmt s`)**:
    Whenever `fmtTokens ts = some out`, applying `fmtTokens` a second time returns `some out`
    identically — zero formatting drift on re-formatting. -/
theorem fmtTokens_idempotent (ts out : List Tok) (h : fmtTokens ts = some out) :
    fmtTokens out = some out := by
  unfold fmtTokens at h ⊢
  cases hp : parseTokens ts with
  | none => simp [hp] at h
  | some e =>
      simp only [hp, Option.some.injEq] at h
      subst h
      rw [parseTokens_renderExpr e]

/-- **Theorem 2B (Formatter Semantic Invariance)**:
    Formatting a valid token stream preserves its parsed AST and therefore its exact
    reference-evaluator semantics in every environment `env`. -/
theorem fmtTokens_preserves_refEval (ts out : List Tok) (e : Expr)
    (hp : parseTokens ts = some e)
    (hf : fmtTokens ts = some out) (env : Env) :
    parseTokens out = some e ∧
    (match parseTokens out with
     | some e' => refEval env e' = refEval env e
     | none => False) := by
  unfold fmtTokens at hf
  rw [hp] at hf
  simp only [Option.some.injEq] at hf
  subst hf
  rw [parseTokens_renderExpr e]
  exact ⟨rfl, rfl⟩

/-! ### Part 2B: Indentation & Line-Level Canonical Formatter (`fmt_indent4.zed`) -/

/-- Line representation with leading indent, brace-close prefix flag, body payload,
    and trailing spaces. Models `zed/selfhost/syntax/fmt_indent4.zed`. -/
structure RawLine where
  indent : Nat
  startsWithCloseBrace : Bool
  opensBlock : Bool
  closesBlock : Bool
  body : List Nat         -- non-empty payload bytes (empty = blank line)
  trailingSpaces : Nat
  deriving DecidableEq, Repr

/-- Checks whether a line is blank (empty payload). -/
def RawLine.isBlank (l : RawLine) : Bool :=
  l.body.isEmpty

/-- Normalizes one non-blank line at a given brace depth `depth`:
    - `4 * effDepth` leading spaces (dedenting by 1 level if line starts with `}`)
    - `0` trailing spaces
    - preserves all semantic payload and brace flags verbatim. -/
def formatOneLine (depth : Nat) (l : RawLine) : RawLine × Nat :=
  let effDepth := if l.startsWithCloseBrace then depth - 1 else depth
  let outLine : RawLine :=
    { indent := 4 * effDepth
      startsWithCloseBrace := l.startsWithCloseBrace
      opensBlock := l.opensBlock
      closesBlock := l.closesBlock
      body := l.body
      trailingSpaces := 0 }
  let afterClose := if l.closesBlock then depth - 1 else depth
  let nextDepth := if l.opensBlock then afterClose + 1 else afterClose
  (outLine, nextDepth)

/-- Canonical blank line (`indent = 0`, `trailingSpaces = 0`, empty body). -/
def canonBlankLine : RawLine :=
  { indent := 0
    startsWithCloseBrace := false
    opensBlock := false
    closesBlock := false
    body := []
    trailingSpaces := 0 }

/-- Formats a list of lines tracking brace depth and collapsing consecutive blank lines. -/
def fmtLinesAux (depth : Nat) (prevBlank : Bool) : List RawLine → List RawLine
  | [] => []
  | l :: rest =>
      if l.isBlank then
        if prevBlank then
          fmtLinesAux depth true rest
        else
          canonBlankLine :: fmtLinesAux depth true rest
      else
        let (fl, nextDepth) := formatOneLine depth l
        fl :: fmtLinesAux nextDepth false rest

/-- Top-level line formatter mirroring `fmt_indent4.zed`:
    starts at `depth = 0`, drops leading blank lines (`prevBlank = true`),
    collapses consecutive interior blank lines, and enforces 4-space indentation with
    zero trailing spaces. -/
def fmtLines (src : List RawLine) : List RawLine :=
  fmtLinesAux 0 true src

theorem formatOneLine_preserves_flags (depth : Nat) (l : RawLine) :
    let (fl, nextDepth) := formatOneLine depth l
    fl.isBlank = l.isBlank ∧
    formatOneLine depth fl = (fl, nextDepth) := by
  exact ⟨rfl, rfl⟩

/-- Inductive idempotency invariant for `fmtLinesAux`. -/
theorem fmtLinesAux_idempotent (src : List RawLine) :
    ∀ (depth : Nat) (prevBlank : Bool),
      fmtLinesAux depth prevBlank (fmtLinesAux depth prevBlank src) =
      fmtLinesAux depth prevBlank src := by
  induction src with
  | nil =>
      intro depth prevBlank
      rfl
  | cons l rest ih =>
      intro depth prevBlank
      simp only [fmtLinesAux]
      by_cases hb : l.isBlank = true
      · simp only [hb, ↓reduceIte]
        by_cases hp : prevBlank = true
        · simp only [hp, ↓reduceIte]
          exact ih depth true
        · have hpf : prevBlank = false := Bool.eq_false_iff.mpr hp
          simp only [hpf, Bool.false_eq_true, ↓reduceIte, fmtLinesAux]
          have hcb : canonBlankLine.isBlank = true := rfl
          simp only [hcb, ↓reduceIte]
          rw [ih depth true]
      · have hbf : l.isBlank = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hfl := formatOneLine_preserves_flags depth l
        simp only at hfl
        have hblank : (formatOneLine depth l).1.isBlank = false := by
          rw [hfl.1, hbf]
        simp only [fmtLinesAux, hblank, Bool.false_eq_true, ↓reduceIte]
        have hsecond : formatOneLine depth (formatOneLine depth l).1 =
            ((formatOneLine depth l).1, (formatOneLine depth l).2) := hfl.2
        rw [hsecond]
        simp only
        rw [ih (formatOneLine depth l).2 false]

/-- **Theorem 2C (Line-Level Indentation Formatter Strict Idempotency)**:
    For EVERY source file `src : List RawLine`, `fmtLines (fmtLines src) = fmtLines src`. -/
theorem fmtLines_idempotent (src : List RawLine) :
    fmtLines (fmtLines src) = fmtLines src :=
  fmtLinesAux_idempotent src 0 true

/-! ============================================================================
    PART 3: 4-WAY DIFFERENTIAL ORACLE & CRASH/LEAK/POISON FAIL-CLOSED REJECTION
    ============================================================================ -/

/-- The 4 execution tiers verified by `zed/selfhost/driver/oracle.zed`. -/
inductive Tier where
  | kernel
  | prePeJit
  | postPeJit
  | aotElf
  deriving DecidableEq, Repr

/-- Fatal runtime crash signals that MUST trigger fail-closed rejection. -/
inductive CrashKind where
  | sigsegv
  | sigabrt
  | sigill
  | sigfpe
  | oomKill
  | timeout
  | panicTrap
  deriving DecidableEq, Repr

/-- Per-tier runtime hygiene and resource metrics (`ZED_S1_VERIFY_LIVE_ZERO=1`,
    `ZED_RT_ASSERT_UNIQUE=1`, `oracle.zed`). -/
structure RuntimeMetrics where
  liveObjects : Nat
  uniquePoisonTrips : Nat
  aotBinaryBytes : Nat
  compilerSymbolsLeaked : Nat
  maxCheckVisits : Nat
  deriving DecidableEq, Repr

/-- Concrete execution outcome of a single compiler/runtime tier. -/
inductive TierOutcome where
  | completed (val : Val) (canonWire : List Nat) (metrics : RuntimeMetrics)
  | evalTrap (err : EvalErr) (metrics : RuntimeMetrics)
  | compileError (code : Nat)
  | crash (sig : CrashKind)
  deriving DecidableEq, Repr

/-- Oracle policy configuration mirroring `OracleConfig` in `zed/selfhost/driver/oracle.zed`. -/
structure OracleConfig where
  stripAot : Bool
  maxAotBytes : Nat          -- default 1_000_000 in `oracle.zed`
  requireZeroLeaks : Bool    -- `ZED_S1_VERIFY_LIVE_ZERO=1`
  requireZeroPoison : Bool   -- `ZED_RT_ASSERT_UNIQUE=1`
  maxCheckVisitsAllowed : Nat -- default 1 in `verify_oracle_invariants`
  deriving DecidableEq, Repr

/-- Strict production oracle config used by `ZedPL/zedc` CI & self-fuzzing. -/
def strictOracleConfig : OracleConfig :=
  { stripAot := true
    maxAotBytes := 1000000
    requireZeroLeaks := true
    requireZeroPoison := true
    maxCheckVisitsAllowed := 1 }

/-- All 4 tier execution results for a single differential test case. -/
structure FourWayRun where
  kernelRes : TierOutcome
  prePeRes : TierOutcome
  postPeRes : TierOutcome
  aotRes : TierOutcome
  deriving DecidableEq, Repr

/-- Explicit fail-closed rejection taxonomy. -/
inductive RejectReason where
  | crashDetected (tier : Tier) (sig : CrashKind)
  | compileErrorDetected (tier : Tier) (code : Nat)
  | memoryLeakDetected (tier : Tier) (liveObjects : Nat)
  | uniquePoisonDetected (tier : Tier) (trips : Nat)
  | aotSizeExceeded (bytes limit : Nat)
  | compilerSymbolLeak (count : Nat)
  | checkerRevisitViolation (tier : Tier) (visits limit : Nat)
  | valueMismatch (tierA tierB : Tier)
  | wireCodecMismatch (tierA tierB : Tier)
  | trapMismatch (tierA tierB : Tier)
  | formatterParseFailure
  | formatterNonIdempotent
  | formatterSemanticDrift
  deriving DecidableEq, Repr

/-- Final verdict of the differential oracle. -/
inductive OracleVerdict where
  | passValue (v : Val) (wire : List Nat)
  | passTrap (e : EvalErr)
  | reject (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Predicate: verdict accepted (not rejected). -/
def OracleVerdict.isPass : OracleVerdict → Bool
  | .passValue _ _ => true
  | .passTrap _ => true
  | .reject _ => false

/-- Checks per-tier hygiene metrics fail-closed. Returns `some reason` on the first violation. -/
def checkTierMetrics (cfg : OracleConfig) (tier : Tier) (m : RuntimeMetrics) :
    Option RejectReason :=
  if cfg.requireZeroLeaks && m.liveObjects > 0 then
    some (.memoryLeakDetected tier m.liveObjects)
  else if cfg.requireZeroPoison && m.uniquePoisonTrips > 0 then
    some (.uniquePoisonDetected tier m.uniquePoisonTrips)
  else if m.maxCheckVisits > cfg.maxCheckVisitsAllowed then
    some (.checkerRevisitViolation tier m.maxCheckVisits cfg.maxCheckVisitsAllowed)
  else if tier == .aotElf && cfg.stripAot && m.aotBinaryBytes ≥ cfg.maxAotBytes then
    some (.aotSizeExceeded m.aotBinaryBytes cfg.maxAotBytes)
  else if tier == .aotElf && cfg.stripAot && m.compilerSymbolsLeaked > 0 then
    some (.compilerSymbolLeak m.compilerSymbolsLeaked)
  else
    none

/-- Checks a single tier outcome for crashes, compile errors, and hygiene violations. -/
def checkTierHealth (cfg : OracleConfig) (tier : Tier) (o : TierOutcome) :
    Option RejectReason :=
  match o with
  | .crash sig => some (.crashDetected tier sig)
  | .compileError code => some (.compileErrorDetected tier code)
  | .completed _ _ m => checkTierMetrics cfg tier m
  | .evalTrap _ m => checkTierMetrics cfg tier m

/-- Pairwise semantic + wire-codec agreement check between reference `kernel` and another tier. -/
def checkPairParity (otherTier : Tier) (k o : TierOutcome) : Option RejectReason :=
  match k, o with
  | .completed vk wk _, .completed vo wo _ =>
      if vk != vo then some (.valueMismatch .kernel otherTier)
      else if wk != wo then some (.wireCodecMismatch .kernel otherTier)
      else none
  | .evalTrap ek _, .evalTrap eo _ =>
      if ek != eo then some (.trapMismatch .kernel otherTier)
      else none
  | .completed _ _ _, .evalTrap _ _ => some (.valueMismatch .kernel otherTier)
  | .evalTrap _ _, .completed _ _ _ => some (.valueMismatch .kernel otherTier)
  | .crash sig, _ => some (.crashDetected .kernel sig)
  | _, .crash sig => some (.crashDetected otherTier sig)
  | .compileError c, _ => some (.compileErrorDetected .kernel c)
  | _, .compileError c => some (.compileErrorDetected otherTier c)

/-- Complete 4-way fail-closed differential oracle (`zed-kernel == Pre-PE == Post-PE == AOT`). -/
def checkDifferentialOracle (cfg : OracleConfig) (run : FourWayRun) : OracleVerdict :=
  match checkTierHealth cfg .kernel run.kernelRes with
  | some r => .reject r
  | none =>
      match checkTierHealth cfg .prePeJit run.prePeRes with
      | some r => .reject r
      | none =>
          match checkTierHealth cfg .postPeJit run.postPeRes with
          | some r => .reject r
          | none =>
              match checkTierHealth cfg .aotElf run.aotRes with
              | some r => .reject r
              | none =>
                  match checkPairParity .prePeJit run.kernelRes run.prePeRes with
                  | some r => .reject r
                  | none =>
                      match checkPairParity .postPeJit run.kernelRes run.postPeRes with
                      | some r => .reject r
                      | none =>
                          match checkPairParity .aotElf run.kernelRes run.aotRes with
                          | some r => .reject r
                          | none =>
                              match run.kernelRes with
                              | .completed v w _ => .passValue v w
                              | .evalTrap e _ => .passTrap e
                              | .crash sig => .reject (.crashDetected .kernel sig)
                              | .compileError c => .reject (.compileErrorDetected .kernel c)

/-- Helper: if `checkTierHealth cfg t o = some r`, then `checkDifferentialOracle` rejects
    for each of the 4 tiers. -/
theorem oracle_rejects_on_kernel_health (cfg : OracleConfig) (run : FourWayRun)
    (r : RejectReason) (h : checkTierHealth cfg .kernel run.kernelRes = some r) :
    (checkDifferentialOracle cfg run).isPass = false := by
  simp [checkDifferentialOracle, h, OracleVerdict.isPass]

theorem oracle_rejects_on_prePe_health (cfg : OracleConfig) (run : FourWayRun)
    (r : RejectReason) (h : checkTierHealth cfg .prePeJit run.prePeRes = some r) :
    (checkDifferentialOracle cfg run).isPass = false := by
  unfold checkDifferentialOracle
  cases hk : checkTierHealth cfg .kernel run.kernelRes with
  | some _ => rfl
  | none => simp [h, OracleVerdict.isPass]

theorem oracle_rejects_on_postPe_health (cfg : OracleConfig) (run : FourWayRun)
    (r : RejectReason) (h : checkTierHealth cfg .postPeJit run.postPeRes = some r) :
    (checkDifferentialOracle cfg run).isPass = false := by
  unfold checkDifferentialOracle
  cases hk : checkTierHealth cfg .kernel run.kernelRes with
  | some _ => rfl
  | none =>
      cases h1 : checkTierHealth cfg .prePeJit run.prePeRes with
      | some _ => rfl
      | none => simp [h, OracleVerdict.isPass]

theorem oracle_rejects_on_aot_health (cfg : OracleConfig) (run : FourWayRun)
    (r : RejectReason) (h : checkTierHealth cfg .aotElf run.aotRes = some r) :
    (checkDifferentialOracle cfg run).isPass = false := by
  unfold checkDifferentialOracle
  cases hk : checkTierHealth cfg .kernel run.kernelRes with
  | some _ => rfl
  | none =>
      cases h1 : checkTierHealth cfg .prePeJit run.prePeRes with
      | some _ => rfl
      | none =>
          cases h2 : checkTierHealth cfg .postPeJit run.postPeRes with
          | some _ => rfl
          | none => simp [h, OracleVerdict.isPass]

/-- **Theorem 3A (Zero-Tolerance Fail-Closed Crash Rejection)**:
    If ANY of the 4 execution tiers crashes with any `CrashKind`, `checkDifferentialOracle`
    strictly rejects the run (`isPass = false`). -/
theorem oracle_rejects_any_crash (cfg : OracleConfig) (run : FourWayRun) (sig : CrashKind)
    (hcrash : run.kernelRes = .crash sig ∨
              run.prePeRes = .crash sig ∨
              run.postPeRes = .crash sig ∨
              run.aotRes = .crash sig) :
    (checkDifferentialOracle cfg run).isPass = false := by
  rcases hcrash with hk | h1 | h2 | h3
  · exact oracle_rejects_on_kernel_health cfg run (.crashDetected .kernel sig)
      (by simp [checkTierHealth, hk])
  · exact oracle_rejects_on_prePe_health cfg run (.crashDetected .prePeJit sig)
      (by simp [checkTierHealth, h1])
  · exact oracle_rejects_on_postPe_health cfg run (.crashDetected .postPeJit sig)
      (by simp [checkTierHealth, h2])
  · exact oracle_rejects_on_aot_health cfg run (.crashDetected .aotElf sig)
      (by simp [checkTierHealth, h3])

/-- Helper: extracts metrics from a non-crashing, non-compile-error outcome. -/
def TierOutcome.metrics? : TierOutcome → Option RuntimeMetrics
  | .completed _ _ m => some m
  | .evalTrap _ m => some m
  | .compileError _ => none
  | .crash _ => none

/-- Helper: any single tier with `liveObjects > 0` fails `checkTierHealth`. -/
private theorem tier_leak_fails_health (cfg : OracleConfig) (t : Tier) (o : TierOutcome)
    (m : RuntimeMetrics) (hreq : cfg.requireZeroLeaks = true)
    (hm : o.metrics? = some m) (hgt : m.liveObjects > 0) :
    ∃ r, checkTierHealth cfg t o = some r := by
  cases o with
  | completed _ _ m' =>
      simp only [TierOutcome.metrics?, Option.some.injEq] at hm
      cases hm
      exact ⟨.memoryLeakDetected t m.liveObjects,
        by simp [checkTierHealth, checkTierMetrics, hreq, hgt]⟩
  | evalTrap _ m' =>
      simp only [TierOutcome.metrics?, Option.some.injEq] at hm
      cases hm
      exact ⟨.memoryLeakDetected t m.liveObjects,
        by simp [checkTierHealth, checkTierMetrics, hreq, hgt]⟩
  | compileError _ => simp [TierOutcome.metrics?] at hm
  | crash _ => simp [TierOutcome.metrics?] at hm

/-- **Theorem 3B (Zero-Tolerance Fail-Closed RC Leak Rejection)**:
    Whenever `cfg.requireZeroLeaks = true`, if ANY of the 4 tiers terminates with
    `m.liveObjects > 0` (even if its return value and wire bytes match the reference
    evaluator!), `checkDifferentialOracle` strictly rejects (`isPass = false`). -/
theorem oracle_rejects_any_leak (cfg : OracleConfig) (run : FourWayRun)
    (hreq : cfg.requireZeroLeaks = true)
    (hleak : (∃ m, run.kernelRes.metrics? = some m ∧ m.liveObjects > 0) ∨
             (∃ m, run.prePeRes.metrics? = some m ∧ m.liveObjects > 0) ∨
             (∃ m, run.postPeRes.metrics? = some m ∧ m.liveObjects > 0) ∨
             (∃ m, run.aotRes.metrics? = some m ∧ m.liveObjects > 0)) :
    (checkDifferentialOracle cfg run).isPass = false := by
  rcases hleak with ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩
  · obtain ⟨r, hr⟩ := tier_leak_fails_health cfg .kernel run.kernelRes m hreq hm hgt
    exact oracle_rejects_on_kernel_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_leak_fails_health cfg .prePeJit run.prePeRes m hreq hm hgt
    exact oracle_rejects_on_prePe_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_leak_fails_health cfg .postPeJit run.postPeRes m hreq hm hgt
    exact oracle_rejects_on_postPe_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_leak_fails_health cfg .aotElf run.aotRes m hreq hm hgt
    exact oracle_rejects_on_aot_health cfg run r hr

/-- Helper: any single tier with `uniquePoisonTrips > 0` fails `checkTierHealth`. -/
private theorem tier_poison_fails_health (cfg : OracleConfig) (t : Tier) (o : TierOutcome)
    (m : RuntimeMetrics) (hreq : cfg.requireZeroPoison = true)
    (hm : o.metrics? = some m) (hgt : m.uniquePoisonTrips > 0) :
    ∃ r, checkTierHealth cfg t o = some r := by
  cases o with
  | completed _ _ m' =>
      simp only [TierOutcome.metrics?, Option.some.injEq] at hm
      cases hm
      by_cases hleak : cfg.requireZeroLeaks = true ∧ m.liveObjects > 0
      · exact ⟨.memoryLeakDetected t m.liveObjects,
          by simp [checkTierHealth, checkTierMetrics, hleak.1, hleak.2]⟩
      · exact ⟨.uniquePoisonDetected t m.uniquePoisonTrips,
          by simp [checkTierHealth, checkTierMetrics, hleak, hreq, hgt]⟩
  | evalTrap _ m' =>
      simp only [TierOutcome.metrics?, Option.some.injEq] at hm
      cases hm
      by_cases hleak : cfg.requireZeroLeaks = true ∧ m.liveObjects > 0
      · exact ⟨.memoryLeakDetected t m.liveObjects,
          by simp [checkTierHealth, checkTierMetrics, hleak.1, hleak.2]⟩
      · exact ⟨.uniquePoisonDetected t m.uniquePoisonTrips,
          by simp [checkTierHealth, checkTierMetrics, hleak, hreq, hgt]⟩
  | compileError _ => simp [TierOutcome.metrics?] at hm
  | crash _ => simp [TierOutcome.metrics?] at hm

/-- **Theorem 3C (Zero-Tolerance Fail-Closed Uniqueness-Poison Rejection)**:
    Whenever `cfg.requireZeroPoison = true`, if ANY tier records `uniquePoisonTrips > 0`,
    `checkDifferentialOracle` strictly rejects (`isPass = false`). -/
theorem oracle_rejects_any_poison (cfg : OracleConfig) (run : FourWayRun)
    (hreq : cfg.requireZeroPoison = true)
    (hpoison : (∃ m, run.kernelRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
               (∃ m, run.prePeRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
               (∃ m, run.postPeRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
               (∃ m, run.aotRes.metrics? = some m ∧ m.uniquePoisonTrips > 0)) :
    (checkDifferentialOracle cfg run).isPass = false := by
  rcases hpoison with ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩ | ⟨m, hm, hgt⟩
  · obtain ⟨r, hr⟩ := tier_poison_fails_health cfg .kernel run.kernelRes m hreq hm hgt
    exact oracle_rejects_on_kernel_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_poison_fails_health cfg .prePeJit run.prePeRes m hreq hm hgt
    exact oracle_rejects_on_prePe_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_poison_fails_health cfg .postPeJit run.postPeRes m hreq hm hgt
    exact oracle_rejects_on_postPe_health cfg run r hr
  · obtain ⟨r, hr⟩ := tier_poison_fails_health cfg .aotElf run.aotRes m hreq hm hgt
    exact oracle_rejects_on_aot_health cfg run r hr

/-- Helper: `checkTierMetrics = none` implies all hygiene obligations hold. -/
theorem checkTierMetrics_none_implies (cfg : OracleConfig) (tier : Tier) (m : RuntimeMetrics)
    (h : checkTierMetrics cfg tier m = none) :
    (cfg.requireZeroLeaks = true → m.liveObjects = 0) ∧
    (cfg.requireZeroPoison = true → m.uniquePoisonTrips = 0) ∧
    m.maxCheckVisits ≤ cfg.maxCheckVisitsAllowed ∧
    (tier = .aotElf → cfg.stripAot = true →
      m.aotBinaryBytes < cfg.maxAotBytes ∧ m.compilerSymbolsLeaked = 0) := by
  unfold checkTierMetrics at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · cases h
        · rename_i h4
          split at h
          · cases h
          · rename_i h5
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro hrl
              simp only [hrl, Bool.true_and, decide_eq_true_eq] at h1
              omega
            · intro hrp
              simp only [hrp, Bool.true_and, decide_eq_true_eq] at h2
              omega
            · omega
            · intro ht hs
              subst ht
              simp only [beq_self_eq_true, hs, Bool.true_and, decide_eq_true_eq] at h4 h5
              exact ⟨by omega, by omega⟩

/-- **Theorem 3D (Fail-Closed AOT Size & Compiler-Symbol-Leak Rejection)**:
    Whenever `cfg.stripAot = true` and `aotElf` exceeds `cfg.maxAotBytes` or leaks
    any compiler symbol (`compilerSymbolsLeaked > 0`), `checkDifferentialOracle` rejects. -/
theorem oracle_rejects_aot_hygiene_violation (cfg : OracleConfig) (run : FourWayRun)
    (m : RuntimeMetrics) (hstrip : cfg.stripAot = true)
    (hm : run.aotRes.metrics? = some m)
    (hbad : m.aotBinaryBytes ≥ cfg.maxAotBytes ∨ m.compilerSymbolsLeaked > 0) :
    (checkDifferentialOracle cfg run).isPass = false := by
  cases hhealth : checkTierHealth cfg .aotElf run.aotRes with
  | some r => exact oracle_rejects_on_aot_health cfg run r hhealth
  | none =>
      exfalso
      cases haot : run.aotRes with
      | completed _ _ m' =>
          simp only [haot, TierOutcome.metrics?, Option.some.injEq] at hm
          cases hm
          simp only [haot, checkTierHealth] at hhealth
          have hall := (checkTierMetrics_none_implies cfg .aotElf m hhealth).2.2.2 rfl hstrip
          rcases hbad with hsz | hsym
          · omega
          · omega
      | evalTrap _ m' =>
          simp only [haot, TierOutcome.metrics?, Option.some.injEq] at hm
          cases hm
          simp only [haot, checkTierHealth] at hhealth
          have hall := (checkTierMetrics_none_implies cfg .aotElf m hhealth).2.2.2 rfl hstrip
          rcases hbad with hsz | hsym
          · omega
          · omega
      | compileError _ => simp [haot, TierOutcome.metrics?] at hm
      | crash _ => simp [haot, TierOutcome.metrics?] at hm

/-- Helper: `checkPairParity = none` on `completed` kernel outcome implies identical value & wire. -/
private theorem pairParity_completed_eq (t : Tier) (vk : Val) (wk : List Nat) (mk : RuntimeMetrics)
    (o : TierOutcome) (hp : checkPairParity t (.completed vk wk mk) o = none) :
    ∃ mo, o = .completed vk wk mo := by
  cases o with
  | crash _ => simp [checkPairParity] at hp
  | compileError _ => simp [checkPairParity] at hp
  | evalTrap _ _ => simp [checkPairParity] at hp
  | completed vo wo mo =>
      simp only [checkPairParity] at hp
      by_cases hv : vk = vo
      · subst hv
        by_cases hw : wk = wo
        · subst hw
          exact ⟨mo, rfl⟩
        · have hne : (wk != wo) = true := bne_iff_ne.mpr hw
          simp [hne] at hp
      · have hne : (vk != vo) = true := bne_iff_ne.mpr hv
        simp [hne] at hp

/-- Helper: `checkPairParity = none` on `evalTrap` kernel outcome implies identical trap. -/
private theorem pairParity_trap_eq (t : Tier) (ek : EvalErr) (mk : RuntimeMetrics)
    (o : TierOutcome) (hp : checkPairParity t (.evalTrap ek mk) o = none) :
    ∃ mo, o = .evalTrap ek mo := by
  cases o with
  | crash _ => simp [checkPairParity] at hp
  | compileError _ => simp [checkPairParity] at hp
  | completed _ _ _ => simp [checkPairParity] at hp
  | evalTrap eo mo =>
      simp only [checkPairParity] at hp
      by_cases he : ek = eo
      · subst he
        exact ⟨mo, rfl⟩
      · have hne : (ek != eo) = true := bne_iff_ne.mpr he
        simp [hne] at hp

/-- **Theorem 3E (Differential Oracle `passValue` Soundness)**:
    Whenever `checkDifferentialOracle strictOracleConfig run = .passValue v w`, ALL 4 tiers
    completed cleanly with the exact same value `v` and bit-identical wire encoding `w`,
    with `liveObjects = 0`, `uniquePoisonTrips = 0`, `maxCheckVisits ≤ 1` on every tier,
    and stripped AOT binary `< 1_000_000` bytes with `0` leaked compiler symbols. -/
theorem oracle_passValue_implies_full_agreement (run : FourWayRun) (v : Val) (w : List Nat)
    (hpass : checkDifferentialOracle strictOracleConfig run = .passValue v w) :
    (∃ mk m1 m2 m3,
      run.kernelRes = .completed v w mk ∧
      run.prePeRes = .completed v w m1 ∧
      run.postPeRes = .completed v w m2 ∧
      run.aotRes = .completed v w m3 ∧
      mk.liveObjects = 0 ∧ mk.uniquePoisonTrips = 0 ∧ mk.maxCheckVisits ≤ 1 ∧
      m1.liveObjects = 0 ∧ m1.uniquePoisonTrips = 0 ∧ m1.maxCheckVisits ≤ 1 ∧
      m2.liveObjects = 0 ∧ m2.uniquePoisonTrips = 0 ∧ m2.maxCheckVisits ≤ 1 ∧
      m3.liveObjects = 0 ∧ m3.uniquePoisonTrips = 0 ∧ m3.maxCheckVisits ≤ 1 ∧
      m3.aotBinaryBytes < 1000000 ∧ m3.compilerSymbolsLeaked = 0) := by
  unfold checkDifferentialOracle at hpass
  cases hkH : checkTierHealth strictOracleConfig .kernel run.kernelRes with
  | some _ => simp [hkH] at hpass
  | none =>
      simp only [hkH] at hpass
      cases h1H : checkTierHealth strictOracleConfig .prePeJit run.prePeRes with
      | some _ => simp [h1H] at hpass
      | none =>
          simp only [h1H] at hpass
          cases h2H : checkTierHealth strictOracleConfig .postPeJit run.postPeRes with
          | some _ => simp [h2H] at hpass
          | none =>
              simp only [h2H] at hpass
              cases h3H : checkTierHealth strictOracleConfig .aotElf run.aotRes with
              | some _ => simp [h3H] at hpass
              | none =>
                  simp only [h3H] at hpass
                  cases hp1 : checkPairParity .prePeJit run.kernelRes run.prePeRes with
                  | some _ => simp [hp1] at hpass
                  | none =>
                      simp only [hp1] at hpass
                      cases hp2 : checkPairParity .postPeJit run.kernelRes run.postPeRes with
                      | some _ => simp [hp2] at hpass
                      | none =>
                          simp only [hp2] at hpass
                          cases hp3 : checkPairParity .aotElf run.kernelRes run.aotRes with
                          | some _ => simp [hp3] at hpass
                          | none =>
                              simp only [hp3] at hpass
                              cases hk : run.kernelRes with
                              | crash _ => simp [hk] at hpass
                              | compileError _ => simp [hk] at hpass
                              | evalTrap _ _ => simp [hk] at hpass
                              | completed vk wk mk =>
                                  simp only [hk, OracleVerdict.passValue.injEq] at hpass
                                  obtain ⟨rfl, rfl⟩ := hpass
                                  rw [hk] at hp1 hp2 hp3
                                  obtain ⟨m1, h1⟩ := pairParity_completed_eq .prePeJit vk wk mk _ hp1
                                  obtain ⟨m2, h2⟩ := pairParity_completed_eq .postPeJit vk wk mk _ hp2
                                  obtain ⟨m3, h3⟩ := pairParity_completed_eq .aotElf vk wk mk _ hp3
                                  simp only [hk, checkTierHealth] at hkH
                                  simp only [h1, checkTierHealth] at h1H
                                  simp only [h2, checkTierHealth] at h2H
                                  simp only [h3, checkTierHealth] at h3H
                                  have hmk := checkTierMetrics_none_implies strictOracleConfig .kernel mk hkH
                                  have hm1 := checkTierMetrics_none_implies strictOracleConfig .prePeJit m1 h1H
                                  have hm2 := checkTierMetrics_none_implies strictOracleConfig .postPeJit m2 h2H
                                  have hm3 := checkTierMetrics_none_implies strictOracleConfig .aotElf m3 h3H
                                  have haot := hm3.2.2.2 rfl rfl
                                  exact ⟨mk, m1, m2, m3, rfl, h1, h2, h3,
                                    hmk.1 rfl, hmk.2.1 rfl, hmk.2.2.1,
                                    hm1.1 rfl, hm1.2.1 rfl, hm1.2.2.1,
                                    hm2.1 rfl, hm2.2.1 rfl, hm2.2.2.1,
                                    hm3.1 rfl, hm3.2.1 rfl, hm3.2.2.1,
                                    haot.1, haot.2⟩

/-- **Theorem 3F (Differential Oracle `passTrap` Soundness)**:
    Whenever `checkDifferentialOracle strictOracleConfig run = .passTrap e`, ALL 4 tiers
    trapped identically with `e` (e.g. `divByZero`) with zero leaks, zero poison trips,
    and clean stripped AOT hygiene. -/
theorem oracle_passTrap_implies_full_trap_agreement (run : FourWayRun) (e : EvalErr)
    (hpass : checkDifferentialOracle strictOracleConfig run = .passTrap e) :
    (∃ mk m1 m2 m3,
      run.kernelRes = .evalTrap e mk ∧
      run.prePeRes = .evalTrap e m1 ∧
      run.postPeRes = .evalTrap e m2 ∧
      run.aotRes = .evalTrap e m3 ∧
      mk.liveObjects = 0 ∧ m1.liveObjects = 0 ∧ m2.liveObjects = 0 ∧ m3.liveObjects = 0 ∧
      mk.uniquePoisonTrips = 0 ∧ m1.uniquePoisonTrips = 0 ∧
      m2.uniquePoisonTrips = 0 ∧ m3.uniquePoisonTrips = 0 ∧
      m3.aotBinaryBytes < 1000000 ∧ m3.compilerSymbolsLeaked = 0) := by
  unfold checkDifferentialOracle at hpass
  cases hkH : checkTierHealth strictOracleConfig .kernel run.kernelRes with
  | some _ => simp [hkH] at hpass
  | none =>
      simp only [hkH] at hpass
      cases h1H : checkTierHealth strictOracleConfig .prePeJit run.prePeRes with
      | some _ => simp [h1H] at hpass
      | none =>
          simp only [h1H] at hpass
          cases h2H : checkTierHealth strictOracleConfig .postPeJit run.postPeRes with
          | some _ => simp [h2H] at hpass
          | none =>
              simp only [h2H] at hpass
              cases h3H : checkTierHealth strictOracleConfig .aotElf run.aotRes with
              | some _ => simp [h3H] at hpass
              | none =>
                  simp only [h3H] at hpass
                  cases hp1 : checkPairParity .prePeJit run.kernelRes run.prePeRes with
                  | some _ => simp [hp1] at hpass
                  | none =>
                      simp only [hp1] at hpass
                      cases hp2 : checkPairParity .postPeJit run.kernelRes run.postPeRes with
                      | some _ => simp [hp2] at hpass
                      | none =>
                          simp only [hp2] at hpass
                          cases hp3 : checkPairParity .aotElf run.kernelRes run.aotRes with
                          | some _ => simp [hp3] at hpass
                          | none =>
                              simp only [hp3] at hpass
                              cases hk : run.kernelRes with
                              | crash _ => simp [hk] at hpass
                              | compileError _ => simp [hk] at hpass
                              | completed _ _ _ => simp [hk] at hpass
                              | evalTrap ek mk =>
                                  simp only [hk, OracleVerdict.passTrap.injEq] at hpass
                                  subst hpass
                                  rw [hk] at hp1 hp2 hp3
                                  obtain ⟨m1, h1⟩ := pairParity_trap_eq .prePeJit ek mk _ hp1
                                  obtain ⟨m2, h2⟩ := pairParity_trap_eq .postPeJit ek mk _ hp2
                                  obtain ⟨m3, h3⟩ := pairParity_trap_eq .aotElf ek mk _ hp3
                                  simp only [hk, checkTierHealth] at hkH
                                  simp only [h1, checkTierHealth] at h1H
                                  simp only [h2, checkTierHealth] at h2H
                                  simp only [h3, checkTierHealth] at h3H
                                  have hmk := checkTierMetrics_none_implies strictOracleConfig .kernel mk hkH
                                  have hm1 := checkTierMetrics_none_implies strictOracleConfig .prePeJit m1 h1H
                                  have hm2 := checkTierMetrics_none_implies strictOracleConfig .postPeJit m2 h2H
                                  have hm3 := checkTierMetrics_none_implies strictOracleConfig .aotElf m3 h3H
                                  have haot := hm3.2.2.2 rfl rfl
                                  exact ⟨mk, m1, m2, m3, rfl, h1, h2, h3,
                                    hmk.1 rfl, hm1.1 rfl, hm2.1 rfl, hm3.1 rfl,
                                    hmk.2.1 rfl, hm1.2.1 rfl, hm2.2.1 rfl, hm3.2.1 rfl,
                                    haot.1, haot.2⟩

/-! ============================================================================
    PART 4: BOOTSTRAPPED SELF-FUZZING CAMPAIGN & FIXPOINT SOUNDNESS
    ============================================================================ -/

/-- A single self-fuzz test case bundling token source, line source, and 4-way trace. -/
structure FuzzCase where
  seedId : Nat
  tokenSrc : List Tok
  lineSrc : List RawLine
  fourWay : FourWayRun

/-- End-to-end single-case self-fuzz oracle parameterized by a token formatter `fmtTok`
    and a line formatter `fmtLn`. Checks:
    1. Token formatter parses and is strictly idempotent (`fmtTok out = some out`).
    2. Formatted tokens parse to the exact same AST (semantic invariance).
    3. Line formatter is strictly idempotent (`fmtLn (fmtLn lineSrc) = fmtLn lineSrc`).
    4. 4-way differential execution passes with zero crashes, leaks, poison, or divergence. -/
def checkFuzzCase
    (cfg : OracleConfig)
    (fmtTok : List Tok → Option (List Tok))
    (fmtLn : List RawLine → List RawLine)
    (fc : FuzzCase) : OracleVerdict :=
  match parseTokens fc.tokenSrc with
  | none => .reject .formatterParseFailure
  | some origAst =>
      match fmtTok fc.tokenSrc with
      | none => .reject .formatterParseFailure
      | some out1 =>
          if fmtTok out1 != some out1 then
            .reject .formatterNonIdempotent
          else
            match parseTokens out1 with
            | none => .reject .formatterSemanticDrift
            | some fmtAst =>
                if fmtAst != origAst then
                  .reject .formatterSemanticDrift
                else
                  let l1 := fmtLn fc.lineSrc
                  if fmtLn l1 != l1 then
                    .reject .formatterNonIdempotent
                  else
                    checkDifferentialOracle cfg fc.fourWay

/-- Deterministic self-fuzzing campaign over a corpus of fuzz cases.
    Collects `(seedId, RejectReason)` for every rejected case (never silently drops failures). -/
def runFuzzCampaign
    (cfg : OracleConfig)
    (fmtTok : List Tok → Option (List Tok))
    (fmtLn : List RawLine → List RawLine) :
    List FuzzCase → List (Nat × RejectReason)
  | [] => []
  | fc :: rest =>
      match checkFuzzCase cfg fmtTok fmtLn fc with
      | .reject r => (fc.seedId, r) :: runFuzzCampaign cfg fmtTok fmtLn rest
      | .passValue _ _ => runFuzzCampaign cfg fmtTok fmtLn rest
      | .passTrap _ => runFuzzCampaign cfg fmtTok fmtLn rest

/-- **Theorem 4A (Campaign Pass Completeness)**:
    If `runFuzzCampaign` returns `[]` (zero rejections), then EVERY case `fc ∈ cases`
    individually passed the formatter idempotency gate, semantic invariance gate, and
    the 4-way fail-closed differential oracle. -/
theorem campaign_pass_implies_all_cases_sound
    (cfg : OracleConfig)
    (fmtTok : List Tok → Option (List Tok))
    (fmtLn : List RawLine → List RawLine)
    (cases : List FuzzCase)
    (hpass : runFuzzCampaign cfg fmtTok fmtLn cases = []) :
    ∀ fc, fc ∈ cases → (checkFuzzCase cfg fmtTok fmtLn fc).isPass = true := by
  induction cases with
  | nil =>
      intro fc hmem
      cases hmem
  | cons c rest ih =>
      intro fc hmem
      simp only [runFuzzCampaign] at hpass
      cases hv : checkFuzzCase cfg fmtTok fmtLn c with
      | reject r =>
          simp [hv] at hpass
      | passValue v w =>
          simp only [hv] at hpass
          cases hmem with
          | head => simp [hv, OracleVerdict.isPass]
          | tail _ htail => exact ih hpass fc htail
      | passTrap e =>
          simp only [hv] at hpass
          cases hmem with
          | head => simp [hv, OracleVerdict.isPass]
          | tail _ htail => exact ih hpass fc htail

/-- **Theorem 4B (Campaign Fail-Closed Monotonicity)**:
    If ANY case `fc ∈ cases` fails `checkFuzzCase` with reason `r`, then
    `(fc.seedId, r) ∈ runFuzzCampaign cfg fmtTok fmtLn cases` (and thus the campaign
    rejects: `runFuzzCampaign ≠ []`). Passing cases can never mask a failing case. -/
theorem campaign_fail_closed_mem
    (cfg : OracleConfig)
    (fmtTok : List Tok → Option (List Tok))
    (fmtLn : List RawLine → List RawLine)
    (cases : List FuzzCase) (fc : FuzzCase) (r : RejectReason)
    (hmem : fc ∈ cases)
    (hfail : checkFuzzCase cfg fmtTok fmtLn fc = .reject r) :
    (fc.seedId, r) ∈ runFuzzCampaign cfg fmtTok fmtLn cases := by
  induction cases with
  | nil => cases hmem
  | cons c rest ih =>
      simp only [runFuzzCampaign]
      cases hmem with
      | head =>
          rw [hfail]
          exact List.Mem.head _
      | tail _ htail =>
          cases hv : checkFuzzCase cfg fmtTok fmtLn c with
          | reject r' => exact List.Mem.tail _ (ih htail)
          | passValue _ _ => exact ih htail
          | passTrap _ => exact ih htail

/-- **Theorem 4C (Verified Formatter Simplifies `checkFuzzCase` to Differential Oracle)**:
    When using our verified `fmtTokens` and `fmtLines` on any parseable token stream,
    the formatter idempotency and semantic-invariance gates are GUARANTEED to succeed,
    so `checkFuzzCase` reduces directly to `checkDifferentialOracle`. -/
theorem checkFuzzCase_with_verified_formatters
    (cfg : OracleConfig) (fc : FuzzCase) (e : Expr)
    (hp : parseTokens fc.tokenSrc = some e) :
    checkFuzzCase cfg fmtTokens fmtLines fc = checkDifferentialOracle cfg fc.fourWay := by
  unfold checkFuzzCase
  rw [hp]
  have hfmt : fmtTokens fc.tokenSrc = some (renderExpr e) := by
    simp [fmtTokens, hp]
  rw [hfmt]
  have hidem : fmtTokens (renderExpr e) = some (renderExpr e) :=
    fmtTokens_idempotent fc.tokenSrc (renderExpr e) hfmt
  have hparse : parseTokens (renderExpr e) = some e := parseTokens_renderExpr e
  have hline : fmtLines (fmtLines fc.lineSrc) = fmtLines fc.lineSrc :=
    fmtLines_idempotent fc.lineSrc
  simp [hidem, hparse, hline]

/-- Bootstrapped compiler stage model: extensionally maps `Expr → Env → EvalRes`. -/
abbrev CompilerSem := Expr → Env → EvalRes

/-- Differential agreement between two semantics. -/
def SemAgrees (s1 s2 : CompilerSem) : Prop :=
  ∀ e env, s1 e env = s2 e env

/-- **Theorem 4D (Bootstrapped Stage Transitivity)**:
    If Stage 1 agrees with `refEval`, and Stage 2 (compiled by Stage 1) agrees with Stage 1,
    then Stage 2 agrees with `refEval`. -/
theorem bootstrap_stage_transitivity (stage1 stage2 : CompilerSem)
    (h1 : SemAgrees stage1 (fun e env => refEval env e))
    (h2 : SemAgrees stage2 stage1) :
    SemAgrees stage2 (fun e env => refEval env e) := by
  intro e env
  rw [h2 e env, h1 e env]

/-- Iterated `k`-stage bootstrap compilation (`stage_0 = base`, `stage_{k+1} = step stage_k`). -/
def bootstrapIter (step : CompilerSem → CompilerSem) (base : CompilerSem) : Nat → CompilerSem
  | 0 => base
  | k + 1 => step (bootstrapIter step base k)

/-- **Theorem 4E (Inductive `k`-Stage Bootstrap Fixpoint Preservation)**:
    If every bootstrap compilation step `step` preserves semantic agreement with its input
    compiler, then for ALL bootstrap depths `k : Nat`, `bootstrapIter step refSem k` agrees
    identically with `refEval`. -/
theorem bootstrap_fixpoint_preserves_refEval
    (step : CompilerSem → CompilerSem)
    (hstep : ∀ s, SemAgrees (step s) s) :
    ∀ k : Nat, SemAgrees (bootstrapIter step (fun e env => refEval env e) k)
                         (fun e env => refEval env e) := by
  intro k
  induction k with
  | zero =>
      intro e env
      rfl
  | succ k ih =>
      intro e env
      rw [bootstrapIter, hstep _ e env, ih e env]

/-- Instantiating the bootstrap step with our verified `optExpr` compiler pass. -/
def optBootstrapStep (s : CompilerSem) : CompilerSem :=
  fun e env => s (optExpr e) env

theorem optBootstrapStep_preserves_refEval :
    ∀ k : Nat, SemAgrees (bootstrapIter optBootstrapStep (fun e env => refEval env e) k)
                         (fun e env => refEval env e) := by
  intro k
  induction k with
  | zero => intro e env; rfl
  | succ k ih =>
      intro e env
      simp only [bootstrapIter, optBootstrapStep]
      rw [ih (optExpr e) env]
      exact optExpr_preserves_refEval e env

/-! ============================================================================
    PART 5: MASTER COMBINED SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Theorem 5 (Master Bootstrapped Self-Fuzzing Differential Oracle Soundness)**:
    Unifies all core soundness properties into a single kernel-checked theorem:
    1. Compiler optimizer `optExpr` agrees identically with `refEval` across all inputs.
    2. Structural token formatter `fmtTokens` is strictly idempotent (`fmt (fmt s) = fmt s`).
    3. Indentation line formatter `fmtLines` is strictly idempotent (`fmt (fmt s) = fmt s`).
    4. Any crash in any tier is rejected fail-closed by `checkDifferentialOracle`.
    5. Any RC memory leak (`liveObjects > 0`) in any tier is rejected fail-closed.
    6. Any uniqueness poison trip (`uniquePoisonTrips > 0`) in any tier is rejected fail-closed.
    7. Any `k`-stage iterated bootstrap of `optExpr` preserves `refEval` identically. -/
theorem self_fuzz_differential_oracle_master_sound :
    (∀ e env, refEval env (optExpr e) = refEval env e) ∧
    (∀ ts out, fmtTokens ts = some out → fmtTokens out = some out) ∧
    (∀ src, fmtLines (fmtLines src) = fmtLines src) ∧
    (∀ cfg run sig,
      (run.kernelRes = .crash sig ∨ run.prePeRes = .crash sig ∨
       run.postPeRes = .crash sig ∨ run.aotRes = .crash sig) →
      (checkDifferentialOracle cfg run).isPass = false) ∧
    (∀ cfg run, cfg.requireZeroLeaks = true →
      ((∃ m, run.kernelRes.metrics? = some m ∧ m.liveObjects > 0) ∨
       (∃ m, run.prePeRes.metrics? = some m ∧ m.liveObjects > 0) ∨
       (∃ m, run.postPeRes.metrics? = some m ∧ m.liveObjects > 0) ∨
       (∃ m, run.aotRes.metrics? = some m ∧ m.liveObjects > 0)) →
      (checkDifferentialOracle cfg run).isPass = false) ∧
    (∀ cfg run, cfg.requireZeroPoison = true →
      ((∃ m, run.kernelRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
       (∃ m, run.prePeRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
       (∃ m, run.postPeRes.metrics? = some m ∧ m.uniquePoisonTrips > 0) ∨
       (∃ m, run.aotRes.metrics? = some m ∧ m.uniquePoisonTrips > 0)) →
      (checkDifferentialOracle cfg run).isPass = false) ∧
    (∀ k, SemAgrees (bootstrapIter optBootstrapStep (fun e env => refEval env e) k)
                    (fun e env => refEval env e)) := by
  exact ⟨fun e env => optExpr_preserves_refEval e env,
         fmtTokens_idempotent,
         fmtLines_idempotent,
         oracle_rejects_any_crash,
         oracle_rejects_any_leak,
         oracle_rejects_any_poison,
         optBootstrapStep_preserves_refEval⟩

/-! ============================================================================
    PART 6: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS (`¬ ...`)
    ============================================================================ -/

/-- Clean metrics baseline (`0` leaks, `0` poison, `48_000` B AOT, `0` leaked symbols, `1` visit). -/
def cleanMetrics : RuntimeMetrics :=
  { liveObjects := 0
    uniquePoisonTrips := 0
    aotBinaryBytes := 48000
    compilerSymbolsLeaked := 0
    maxCheckVisits := 1 }

/-- Unsound optimizer that blindly folds `mul e (litInt 0) ↦ litInt 0` without checking
    `isTotalInt e`. -/
def unsoundOptExpr : Expr → Expr
  | .mul _ (.litInt 0) => .litInt 0
  | e => e

/-- **CE1 (Unsound `mul e 0 ↦ 0` Breaks Compiler vs Reference Evaluator Agreement)**:
    On `e = mul (div (litInt 1) (litInt 0)) (litInt 0)`, `refEval` traps with `divByZero`,
    whereas `unsoundOptExpr` silently returns `intVal 0` — violating compiler/evaluator
    agreement. Our differential oracle rejects this divergence fail-closed. -/
theorem neg_ctrl_unsafe_mul_zero_breaks_agreement :
    let e : Expr := .mul (.div (.litInt 1) (.litInt 0)) (.litInt 0)
    let emptyEnv : Env := fun _ => none
    let run : FourWayRun :=
      { kernelRes := .evalTrap .divByZero cleanMetrics
        prePeRes := .completed (.intVal 0) [0] cleanMetrics
        postPeRes := .completed (.intVal 0) [0] cleanMetrics
        aotRes := .completed (.intVal 0) [0] cleanMetrics }
    refEval emptyEnv e = .err .divByZero ∧
    refEval emptyEnv (unsoundOptExpr e) = .ok (.intVal 0) ∧
    ¬ (refEval emptyEnv (unsoundOptExpr e) = refEval emptyEnv e) ∧
    refEval emptyEnv (optExpr e) = refEval emptyEnv e ∧
    checkDifferentialOracle strictOracleConfig run = .reject (.valueMismatch .kernel .prePeJit) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  decide

/-- Naive value-only oracle that ignores `liveObjects` (demonstrating why leak checks are mandatory). -/
def naiveValueOnlyAccepts (run : FourWayRun) : Bool :=
  match run.kernelRes, run.prePeRes, run.postPeRes, run.aotRes with
  | .completed v0 _ _, .completed v1 _ _, .completed v2 _ _, .completed v3 _ _ =>
      v0 == v1 && v0 == v2 && v0 == v3
  | _, _, _, _ => false

/-- **CE2 (RC Memory Leak With Matching Values Is Rejected Fail-Closed)**:
    Even when all 4 tiers return the exact same value `intVal 42` and wire bytes `[42]`,
    a single leaked object (`liveObjects = 1`) in `postPeJit` fools a naive value-only
    oracle (`naiveValueOnlyAccepts = true`) but is strictly rejected by
    `checkDifferentialOracle` with `.memoryLeakDetected .postPeJit 1`. -/
theorem neg_ctrl_leaking_tier_with_matching_value_rejected :
    let leakMetrics : RuntimeMetrics := { cleanMetrics with liveObjects := 1 }
    let run : FourWayRun :=
      { kernelRes := .completed (.intVal 42) [42] cleanMetrics
        prePeRes := .completed (.intVal 42) [42] cleanMetrics
        postPeRes := .completed (.intVal 42) [42] leakMetrics
        aotRes := .completed (.intVal 42) [42] cleanMetrics }
    naiveValueOnlyAccepts run = true ∧
    checkDifferentialOracle strictOracleConfig run =
      .reject (.memoryLeakDetected .postPeJit 1) ∧
    ¬ ((checkDifferentialOracle strictOracleConfig run).isPass = true) := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- **CE3 (Crashing AOT Tier Is Rejected Even When Kernel & Both JIT Tiers Pass)**:
    A `sigsegv` crash in `aotElf` cannot be bypassed by passing `kernel`, `prePeJit`,
    and `postPeJit` tiers. -/
theorem neg_ctrl_crashing_aot_rejected :
    let run : FourWayRun :=
      { kernelRes := .completed (.intVal 7) [7] cleanMetrics
        prePeRes := .completed (.intVal 7) [7] cleanMetrics
        postPeRes := .completed (.intVal 7) [7] cleanMetrics
        aotRes := .crash .sigsegv }
    checkDifferentialOracle strictOracleConfig run =
      .reject (.crashDetected .aotElf .sigsegv) ∧
    ¬ ((checkDifferentialOracle strictOracleConfig run).isPass = true) := by
  refine ⟨rfl, ?_⟩
  decide

/-- Broken formatter that appends a trailing `Tok.ws 1` on every invocation (violating idempotency). -/
def brokenGrowingFmt (ts : List Tok) : Option (List Tok) :=
  some (ts ++ [.ws 1])

/-- **CE4 (Non-Idempotent Formatter Violates `fmt (fmt s) = fmt s` and Is Rejected)**:
    `brokenGrowingFmt` grows the token stream by `[.ws 1]` on every invocation, so
    `brokenGrowingFmt (out1) ≠ some out1`, and `checkFuzzCase` rejects it with
    `.formatterNonIdempotent` whereas our verified `fmtTokens` passes. -/
theorem neg_ctrl_non_idempotent_formatter_rejected :
    let src : List Tok := [.tAdd, .tInt 2, .tInt 3]
    let run : FourWayRun :=
      { kernelRes := .completed (.intVal 5) [5] cleanMetrics
        prePeRes := .completed (.intVal 5) [5] cleanMetrics
        postPeRes := .completed (.intVal 5) [5] cleanMetrics
        aotRes := .completed (.intVal 5) [5] cleanMetrics }
    let fc : FuzzCase := { seedId := 101, tokenSrc := src, lineSrc := [], fourWay := run }
    ¬ (brokenGrowingFmt (src ++ [.ws 1]) = some (src ++ [.ws 1])) ∧
    checkFuzzCase strictOracleConfig brokenGrowingFmt fmtLines fc =
      .reject .formatterNonIdempotent ∧
    checkFuzzCase strictOracleConfig fmtTokens fmtLines fc =
      .passValue (.intVal 5) [5] := by
  refine ⟨?_, rfl, rfl⟩
  decide

/-- **CE5 (Uniqueness Poison Trip With Zero Leaks Is Still Rejected Fail-Closed)**:
    A tier with `liveObjects = 0` and matching value `intVal 99` but `uniquePoisonTrips = 1`
    is strictly rejected under `strictOracleConfig`. -/
theorem neg_ctrl_unique_poison_trip_rejected :
    let poisonMetrics : RuntimeMetrics := { cleanMetrics with uniquePoisonTrips := 1 }
    let run : FourWayRun :=
      { kernelRes := .completed (.intVal 99) [99] cleanMetrics
        prePeRes := .completed (.intVal 99) [99] poisonMetrics
        postPeRes := .completed (.intVal 99) [99] cleanMetrics
        aotRes := .completed (.intVal 99) [99] cleanMetrics }
    checkDifferentialOracle strictOracleConfig run =
      .reject (.uniquePoisonDetected .prePeJit 1) ∧
    ¬ ((checkDifferentialOracle strictOracleConfig run).isPass = true) := by
  refine ⟨rfl, ?_⟩
  decide

/-- **CE6 (Single Failing Case Cannot Be Masked by Passing Cases in a Fuzz Campaign)**:
    In a 3-case corpus where seeds `1` and `3` pass cleanly and seed `2` leaks 1 object
    in `aotElf`, `runFuzzCampaign` strictly reports `(2, .memoryLeakDetected .aotElf 1)`
    and cannot return `[]`. -/
theorem neg_ctrl_single_bad_case_not_masked :
    let goodRun : FourWayRun :=
      { kernelRes := .completed (.intVal 10) [10] cleanMetrics
        prePeRes := .completed (.intVal 10) [10] cleanMetrics
        postPeRes := .completed (.intVal 10) [10] cleanMetrics
        aotRes := .completed (.intVal 10) [10] cleanMetrics }
    let badRun : FourWayRun :=
      { goodRun with aotRes := .completed (.intVal 10) [10] { cleanMetrics with liveObjects := 1 } }
    let src : List Tok := [.tInt 10]
    let c1 : FuzzCase := { seedId := 1, tokenSrc := src, lineSrc := [], fourWay := goodRun }
    let c2 : FuzzCase := { seedId := 2, tokenSrc := src, lineSrc := [], fourWay := badRun }
    let c3 : FuzzCase := { seedId := 3, tokenSrc := src, lineSrc := [], fourWay := goodRun }
    runFuzzCampaign strictOracleConfig fmtTokens fmtLines [c1, c2, c3] =
      [(2, .memoryLeakDetected .aotElf 1)] ∧
    ¬ (runFuzzCampaign strictOracleConfig fmtTokens fmtLines [c1, c2, c3] = []) := by
  refine ⟨rfl, ?_⟩
  decide

end ZedVerify.SelfFuzzDifferentialOracleSound

/-! ============================================================================
    PART 7: ZERO-TRUST AXIOM AUDIT (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.optExpr_preserves_refEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.optExpr_preserves_refEval

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.fmtTokens_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.fmtTokens_idempotent

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.fmtTokens_preserves_refEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.fmtTokens_preserves_refEval

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.fmtLines_idempotent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.fmtLines_idempotent

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_crash' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_crash

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_leak' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_leak

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_poison' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_any_poison

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_aot_hygiene_violation' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_rejects_aot_hygiene_violation

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_passValue_implies_full_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_passValue_implies_full_agreement

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.oracle_passTrap_implies_full_trap_agreement' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.oracle_passTrap_implies_full_trap_agreement

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.campaign_pass_implies_all_cases_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.campaign_pass_implies_all_cases_sound

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.campaign_fail_closed_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.campaign_fail_closed_mem

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.checkFuzzCase_with_verified_formatters' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.checkFuzzCase_with_verified_formatters

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.bootstrap_fixpoint_preserves_refEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.bootstrap_fixpoint_preserves_refEval

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.optBootstrapStep_preserves_refEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.optBootstrapStep_preserves_refEval

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.self_fuzz_differential_oracle_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.self_fuzz_differential_oracle_master_sound

/--
info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_unsafe_mul_zero_breaks_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_unsafe_mul_zero_breaks_agreement

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_leaking_tier_with_matching_value_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_leaking_tier_with_matching_value_rejected

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_crashing_aot_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_crashing_aot_rejected

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_non_idempotent_formatter_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_non_idempotent_formatter_rejected

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_unique_poison_trip_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_unique_poison_trip_rejected

/-- info: 'ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_single_bad_case_not_masked' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.SelfFuzzDifferentialOracleSound.neg_ctrl_single_bad_case_not_masked
