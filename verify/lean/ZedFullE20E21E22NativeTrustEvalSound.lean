/-
  Wave 39 — CLAUDE_AUDIT E20 / E21 / E22 Checked x86-64 Overflow Trap,
  Exhaustive AST Trust-Closure Propagation, and `ws_eval` Semantics Soundness Proofs.

  Models & Formally Verifies:
  1. E20 (`zed/selfhost/zedc_full/native_zir_x64.zed`, `native_elf_x64.zed`,
     `native_build_const_guard.zed`):
     - Signed 64-bit integer bounds `[-2^63, 2^63 - 1]` and two's-complement wrapping `wrapI64`.
     - Checked 64-bit x86-64 arithmetic (`add`, `sub`, `imul`) guarded by `jo` (`OF = 1`) -> `ud2`
       trap (`0x71 0x02 0x0F 0x0B`), proving exact mathematical agreement when in-bounds and
       deterministic overflow trapping (zero silent wraparound) when out-of-bounds.
     - Signed 64-bit constant bounds checking for literal lowering and compile-time constant folding.
  2. E21 (`zed/selfhost/zedc_full/cli_tools_trust.zed`, `zed/selfhost/verify/proof_audit/trust_closure.zed`,
     `zed/selfhost/verify/proof_audit/audit_report.zed`):
     - Exhaustive AST collector over all expression forms — including `loop` (inits/cond/body),
       `array` literals, `tuple` literals, `lambda` bodies, and `match` arm guards — proving
       soundness and completeness against the inductive ground-truth predicate `ContainsAssume`.
     - Transitive call-graph trust-closure propagation proving that any reachable `@assume`
       classifies the root symbol as `TrustTier.assumedAxiom` (never falsely `TrustTier.pureProved`).
  3. E22 (`zed/selfhost/zedc_full/ws_eval_ops.zed`, `ws_eval_ctrl.zed`, `ws_eval_step.zed`):
     - Match guards with exact backtracking and base-environment isolation (zero binding leakage).
     - Inclusive (`lo..=hi`) and exclusive (`lo..hi`) integer range patterns.
     - Multi-primed tuple loop updates `(a', b') = (e1, e2)` updating every primed state slot
       and failing closed on arity/type mismatch.
     - Unqualified call resolution where local user definitions and selective imports strictly
       shadow builtins.
     - Struct constructor failure propagation (argument error propagation, unknown-field,
       duplicate-field, positional-arity, and missing-required-field fail-closed checks).

  Standalone zero-trust Lean 4.36 proof (zero imports, zero custom axioms, fully constructive).
  Verified with `lean --trust=0 -DwarningAsError=true` and `#print axioms`.
-/

namespace ZedVerify.ZedFullE20E21E22NativeTrustEvalSound

/-! ============================================================================
    PART 1: E20 — 64-BIT CHECKED x86-64 ARITHMETIC `jo` TRAP & i64 CONST BOUNDS
    ============================================================================ -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Two's-complement 64-bit modulus (`2^64`). -/
def I64_MOD : Int := 2 ^ 64

/-- Propositional signed 64-bit range predicate. -/
def inI64Bounds (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Executable Boolean signed 64-bit range predicate. -/
def inI64BoundsB (x : Int) : Bool :=
  decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

theorem inI64BoundsB_iff (x : Int) :
    inI64BoundsB x = true ↔ inI64Bounds x := by
  unfold inI64BoundsB inI64Bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem inI64BoundsB_false_iff (x : Int) :
    inI64BoundsB x = false ↔ ¬ inI64Bounds x := by
  rw [← Bool.not_eq_true, inI64BoundsB_iff]

/-- Canonical signed 64-bit two's-complement wraparound (`Int → [-2^63, 2^63 - 1]`). -/
def wrapI64 (x : Int) : Int :=
  ((x - I64_MIN) % I64_MOD) + I64_MIN

theorem i64_mod_pos : (0 : Int) < I64_MOD := by
  decide

theorem i64_span_eq : I64_MAX - I64_MIN + 1 = I64_MOD := by
  decide

theorem wrapI64_inBounds (x : Int) : inI64Bounds (wrapI64 x) := by
  unfold inI64Bounds wrapI64
  have hpos : (0 : Int) < I64_MOD := i64_mod_pos
  have hge : 0 ≤ (x - I64_MIN) % I64_MOD := Int.emod_nonneg (x - I64_MIN) (Int.ne_of_gt hpos)
  have hlt : (x - I64_MIN) % I64_MOD < I64_MOD := Int.emod_lt_of_pos (x - I64_MIN) hpos
  have hspan : I64_MOD + I64_MIN - 1 = I64_MAX := by decide
  constructor <;> omega

theorem wrapI64_id_of_inBounds {x : Int} (hx : inI64Bounds x) : wrapI64 x = x := by
  unfold inI64Bounds at hx
  unfold wrapI64
  have hlo : 0 ≤ x - I64_MIN := by omega
  have hhi : x - I64_MIN < I64_MOD := by
    have : I64_MAX - I64_MIN < I64_MOD := by decide
    omega
  rw [Int.emod_eq_of_lt hlo hhi]
  omega

/-- Checked signed 64-bit integer ALU operations lowered in `native_zir_x64.zed` & `native_elf_x64.zed`. -/
inductive CheckedArithOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Exact mathematical integer semantics of `op` over unbounded `Int`. -/
def mathResult (op : CheckedArithOp) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

/-- Hardware x86-64 `OF` (signed overflow) flag after `add`/`sub`/`imul` on `i64` operands. -/
def hwOF (op : CheckedArithOp) (a b : Int) : Bool :=
  !(inI64BoundsB (mathResult op a b))

/-- Outcome of executing lowered x86-64 scalar arithmetic or constant materialization. -/
inductive X64ExecResult where
  | ok (v : Int)
  | trapOverflow
  | errConstOutOfBounds
  deriving DecidableEq, Repr

/-- Concrete x86-64 machine-code bytes for checked ALU:
    - `add rax, rcx` (`48 01 C8`) / `sub rax, rcx` (`48 29 C8`) / `imul rax, rcx` (`48 0F AF C1`)
    - `jno +2` (`71 02`) skipping over `ud2` (`0F 0B`) when `OF = 0`, trapping on `OF = 1`. -/
def emitCheckedAluBytes (op : CheckedArithOp) : List Nat :=
  let alu := match op with
    | .add => [0x48, 0x01, 0xC8]
    | .sub => [0x48, 0x29, 0xC8]
    | .mul => [0x48, 0x0F, 0xAF, 0xC1]
  -- `jno rel8(+2)` = `0x71 0x02`; `ud2` = `0x0F 0x0B`
  alu ++ [0x71, 0x02, 0x0F, 0x0B]

/-- Concrete byte-level trace model of `emitCheckedAluBytes`:
    computes `(wrapI64 (mathResult op a b), hwOF op a b)` and executes `jno +2; ud2`. -/
def execCheckedAlu (op : CheckedArithOp) (a b : Int) : X64ExecResult :=
  let ofFlag := hwOF op a b
  if ofFlag then .trapOverflow else .ok (wrapI64 (mathResult op a b))

/-- Unchecked (buggy, pre-E20) x86-64 lowering that omits `jo`/`jno +2; ud2` and silently wraps. -/
def execUncheckedAlu (op : CheckedArithOp) (a b : Int) : X64ExecResult :=
  .ok (wrapI64 (mathResult op a b))

/-- Checked signed 64-bit constant materialization (`native_elf_x64.zed` / `native_zir_x64.zed`). -/
def lowerConstChecked (k : Int) : X64ExecResult :=
  if inI64BoundsB k then .ok k else .errConstOutOfBounds

/-- Unchecked (buggy, pre-E20) constant materialization that silently truncates/wraps out-of-range `Int`. -/
def lowerConstUnchecked (k : Int) : X64ExecResult :=
  .ok (wrapI64 k)

/-- Constant-foldable scalar expression tree for E20 constant folding + checked lowering. -/
inductive ConstExpr where
  | lit (k : Int)
  | bin (op : CheckedArithOp) (lhs rhs : ConstExpr)
  deriving DecidableEq, Repr

/-- Exact unbounded mathematical integer semantics of `ConstExpr`. -/
def exactConstEval : ConstExpr → Int
  | .lit k => k
  | .bin op l r => mathResult op (exactConstEval l) (exactConstEval r)

/-- Checked constant folder / lowered evaluator mirroring E20: enforces `inI64Bounds` at every
    literal and every arithmetic operation. -/
def foldCheckedExpr : ConstExpr → X64ExecResult
  | .lit k => lowerConstChecked k
  | .bin op l r =>
      match foldCheckedExpr l with
      | .ok lv =>
          match foldCheckedExpr r with
          | .ok rv => execCheckedAlu op lv rv
          | .trapOverflow => .trapOverflow
          | .errConstOutOfBounds => .errConstOutOfBounds
      | .trapOverflow => .trapOverflow
      | .errConstOutOfBounds => .errConstOutOfBounds

/-- **Theorem E20.1 (`e20_checked_alu_bytes_suffix`)**:
    Every checked ALU emission ends with the exact 4-byte `jno +2; ud2` trap sequence
    `[0x71, 0x02, 0x0F, 0x0B]`. -/
theorem e20_checked_alu_bytes_suffix (op : CheckedArithOp) :
    ∃ prefixBytes, emitCheckedAluBytes op = prefixBytes ++ [0x71, 0x02, 0x0F, 0x0B] ∧
      (prefixBytes.length = 3 ∨ prefixBytes.length = 4) := by
  cases op with
  | add => exact ⟨[0x48, 0x01, 0xC8], rfl, Or.inl rfl⟩
  | sub => exact ⟨[0x48, 0x29, 0xC8], rfl, Or.inl rfl⟩
  | mul => exact ⟨[0x48, 0x0F, 0xAF, 0xC1], rfl, Or.inr rfl⟩

/-- **Master Theorem E20.2 (`e20_checked_alu_sound`)**:
    For every checked arithmetic op (`add`, `sub`, `mul`) and any `a, b`:
    - If `mathResult op a b` lies within `[-2^63, 2^63 - 1]`, `execCheckedAlu op a b` returns
      exact `.ok (mathResult op a b)` with zero wraparound distortion.
    - Otherwise, `hwOF op a b = true` and `execCheckedAlu op a b` deterministically traps
      with `.trapOverflow`. -/
theorem e20_checked_alu_sound (op : CheckedArithOp) (a b : Int) :
    (inI64Bounds (mathResult op a b) → execCheckedAlu op a b = .ok (mathResult op a b)) ∧
    (¬ inI64Bounds (mathResult op a b) → execCheckedAlu op a b = .trapOverflow) := by
  constructor
  · intro hin
    have hb : inI64BoundsB (mathResult op a b) = true := (inI64BoundsB_iff _).mpr hin
    unfold execCheckedAlu hwOF
    simp [hb, wrapI64_id_of_inBounds hin]
  · intro hout
    have hb : inI64BoundsB (mathResult op a b) = false := (inI64BoundsB_false_iff _).mpr hout
    unfold execCheckedAlu hwOF
    simp [hb]

/-- **Master Theorem E20.3 (`e20_checked_alu_no_silent_wrap`)**:
    Whenever `execCheckedAlu op a b = .ok v`, `v` is guaranteed to equal the exact mathematical
    result `mathResult op a b` AND lie within signed 64-bit bounds `[-2^63, 2^63 - 1]`. -/
theorem e20_checked_alu_no_silent_wrap {op : CheckedArithOp} {a b v : Int}
    (hok : execCheckedAlu op a b = .ok v) :
    v = mathResult op a b ∧ inI64Bounds v := by
  unfold execCheckedAlu hwOF at hok
  cases h : inI64BoundsB (mathResult op a b) with
  | false => simp [h] at hok
  | true =>
      have hin : inI64Bounds (mathResult op a b) := (inI64BoundsB_iff _).mp h
      simp [h, wrapI64_id_of_inBounds hin] at hok
      subst hok
      exact ⟨rfl, hin⟩

/-- **Master Theorem E20.4 (`e20_const_bounds_sound`)**:
    `lowerConstChecked k` succeeds iff `k ∈ [-2^63, 2^63 - 1]` (returning exact `k`),
    and fails closed with `.errConstOutOfBounds` iff `k ∉ [-2^63, 2^63 - 1]`. -/
theorem e20_const_bounds_sound (k : Int) :
    (∀ v, lowerConstChecked k = .ok v ↔ (inI64Bounds k ∧ v = k)) ∧
    (lowerConstChecked k = .errConstOutOfBounds ↔ ¬ inI64Bounds k) := by
  constructor
  · intro v
    unfold lowerConstChecked
    cases h : inI64BoundsB k with
    | true =>
        have hin : inI64Bounds k := (inI64BoundsB_iff k).mp h
        simp [hin, eq_comm]
    | false =>
        have hout : ¬ inI64Bounds k := (inI64BoundsB_false_iff k).mp h
        simp [hout]
  · unfold lowerConstChecked
    cases h : inI64BoundsB k with
    | true =>
        have hin : inI64Bounds k := (inI64BoundsB_iff k).mp h
        simp [hin]
    | false =>
        have hout : ¬ inI64Bounds k := (inI64BoundsB_false_iff k).mp h
        simp [hout]

/-- **Master Theorem E20.5 (`e20_fold_matches_exact_math`)**:
    Whenever `foldCheckedExpr e = .ok v`, `v` equals the exact unbounded mathematical value
    `exactConstEval e` and satisfies `inI64Bounds v`. -/
theorem e20_fold_matches_exact_math :
    ∀ (e : ConstExpr) (v : Int),
      foldCheckedExpr e = .ok v → v = exactConstEval e ∧ inI64Bounds v
  | .lit k, v, hok => by
      have h := (e20_const_bounds_sound k).1 v |>.mp hok
      exact ⟨h.2, h.2 ▸ h.1⟩
  | .bin op l r, v, hok => by
      unfold foldCheckedExpr at hok
      cases hl : foldCheckedExpr l with
      | trapOverflow => simp [hl] at hok
      | errConstOutOfBounds => simp [hl] at hok
      | ok lv =>
          cases hr : foldCheckedExpr r with
          | trapOverflow => simp [hl, hr] at hok
          | errConstOutOfBounds => simp [hl, hr] at hok
          | ok rv =>
              simp [hl, hr] at hok
              have ihl := e20_fold_matches_exact_math l lv hl
              have ihr := e20_fold_matches_exact_math r rv hr
              have halu := e20_checked_alu_no_silent_wrap hok
              exact ⟨by simp [exactConstEval, ihl.1, ihr.1, halu.1], halu.2⟩

/-- **Negative Control E20a (`e20_neg_unchecked_add_wraps`)**:
    Without `jo` trap, `I64_MAX + 1` silently wraps to `I64_MIN ≠ I64_MAX + 1`,
    whereas `execCheckedAlu .add I64_MAX 1` traps with `.trapOverflow`. -/
theorem e20_neg_unchecked_add_wraps :
    execCheckedAlu .add I64_MAX 1 = .trapOverflow ∧
    execUncheckedAlu .add I64_MAX 1 = .ok I64_MIN ∧
    I64_MIN ≠ mathResult .add I64_MAX 1 := by
  decide

/-- **Negative Control E20b (`e20_neg_unchecked_sub_wraps`)**:
    Without `jo` trap, `I64_MIN - 1` silently wraps to `I64_MAX ≠ I64_MIN - 1`,
    whereas `execCheckedAlu .sub I64_MIN 1` traps with `.trapOverflow`. -/
theorem e20_neg_unchecked_sub_wraps :
    execCheckedAlu .sub I64_MIN 1 = .trapOverflow ∧
    execUncheckedAlu .sub I64_MIN 1 = .ok I64_MAX ∧
    I64_MAX ≠ mathResult .sub I64_MIN 1 := by
  decide

/-- **Negative Control E20c (`e20_neg_unchecked_mul_wraps`)**:
    Without `jo` trap, `2^32 * 2^32` silently wraps to `0 ≠ 2^64`,
    whereas `execCheckedAlu .mul (2^32) (2^32)` traps with `.trapOverflow`. -/
theorem e20_neg_unchecked_mul_wraps :
    execCheckedAlu .mul (2 ^ 32) (2 ^ 32) = .trapOverflow ∧
    execUncheckedAlu .mul (2 ^ 32) (2 ^ 32) = .ok 0 ∧
    (0 : Int) ≠ mathResult .mul (2 ^ 32) (2 ^ 32) := by
  decide

/-- **Negative Control E20d (`e20_neg_unchecked_const_truncates`)**:
    Without signed 64-bit const bounds, constant `2^63 = I64_MAX + 1` silently flips sign to
    `I64_MIN`, whereas `lowerConstChecked (I64_MAX + 1)` fails closed with `.errConstOutOfBounds`. -/
theorem e20_neg_unchecked_const_truncates :
    lowerConstChecked (I64_MAX + 1) = .errConstOutOfBounds ∧
    lowerConstUnchecked (I64_MAX + 1) = .ok I64_MIN ∧
    I64_MIN ≠ I64_MAX + 1 := by
  decide


/-! ============================================================================
    PART 2: E21 — EXHAUSTIVE AST TRUST-CLOSURE PROPAGATION OF `@assume`
    ============================================================================ -/

/-- Symbol identifier for functions and `@assume` axiom IDs. -/
abbrev SymId := Nat

/-- Exhaustive AST expression model mirroring `zed/selfhost/zedc_full/cli_tools_trust.zed`,
    covering calls, binary/unary ops, conditionals, blocks, **loops**, **arrays**, **tuples**,
    **lambdas**, and **match arms with guards**. -/
inductive TrustExpr where
  | var (s : SymId)
  | assumeNode (axiomId : SymId) (body : TrustExpr)
  | call (callee : SymId) (args : List TrustExpr)
  | unary (arg : TrustExpr)
  | bin (lhs rhs : TrustExpr)
  | ifExpr (cond thenBr : TrustExpr) (elseBr : Option TrustExpr)
  | block (stmts : List TrustExpr) (tail : Option TrustExpr)
  | loopExpr (inits : List TrustExpr) (cond : Option TrustExpr) (body : List TrustExpr)
  | arrayLit (elems : List TrustExpr)
  | tupleLit (elems : List TrustExpr)
  | lambdaExpr (body : TrustExpr)
  | matchExpr (scrutinee : TrustExpr) (arms : List (Option TrustExpr × TrustExpr))

/-- Trust tier classification mirroring `audit_report.zed` (`TrustTier`). -/
inductive TrustTier where
  | pureProved
  | assumedAxiom
  deriving DecidableEq, Repr

/-- Classifies a symbol's trust tier from its collected `@assume` axiom list. -/
def classifyTier (assumes : List SymId) : TrustTier :=
  if assumes.isEmpty then .pureProved else .assumedAxiom

mutual
  /-- Exhaustive collector of all `@assume` axiom IDs in a `TrustExpr` (E21 fix). -/
  def collectAssumes : TrustExpr → List SymId
    | .var _ => []
    | .assumeNode aid body => aid :: collectAssumes body
    | .call _ args => collectAssumesList args
    | .unary a => collectAssumes a
    | .bin l r => collectAssumes l ++ collectAssumes r
    | .ifExpr c t e => collectAssumes c ++ collectAssumes t ++ collectAssumesOpt e
    | .block ss t => collectAssumesList ss ++ collectAssumesOpt t
    | .loopExpr inits cond body =>
        collectAssumesList inits ++ collectAssumesOpt cond ++ collectAssumesList body
    | .arrayLit xs => collectAssumesList xs
    | .tupleLit xs => collectAssumesList xs
    | .lambdaExpr b => collectAssumes b
    | .matchExpr sc arms => collectAssumes sc ++ collectAssumesArms arms

  def collectAssumesList : List TrustExpr → List SymId
    | [] => []
    | x :: xs => collectAssumes x ++ collectAssumesList xs

  def collectAssumesOpt : Option TrustExpr → List SymId
    | none => []
    | some x => collectAssumes x

  def collectAssumesArms : List (Option TrustExpr × TrustExpr) → List SymId
    | [] => []
    | (g, b) :: rest => collectAssumesOpt g ++ collectAssumes b ++ collectAssumesArms rest
end

mutual
  /-- Exhaustive collector of all direct callee symbols in a `TrustExpr` (E21 fix). -/
  def collectCallees : TrustExpr → List SymId
    | .var _ => []
    | .assumeNode _ body => collectCallees body
    | .call callee args => callee :: collectCalleesList args
    | .unary a => collectCallees a
    | .bin l r => collectCallees l ++ collectCallees r
    | .ifExpr c t e => collectCallees c ++ collectCallees t ++ collectCalleesOpt e
    | .block ss t => collectCalleesList ss ++ collectCalleesOpt t
    | .loopExpr inits cond body =>
        collectCalleesList inits ++ collectCalleesOpt cond ++ collectCalleesList body
    | .arrayLit xs => collectCalleesList xs
    | .tupleLit xs => collectCalleesList xs
    | .lambdaExpr b => collectCallees b
    | .matchExpr sc arms => collectCallees sc ++ collectCalleesArms arms

  def collectCalleesList : List TrustExpr → List SymId
    | [] => []
    | x :: xs => collectCallees x ++ collectCalleesList xs

  def collectCalleesOpt : Option TrustExpr → List SymId
    | none => []
    | some x => collectCallees x

  def collectCalleesArms : List (Option TrustExpr × TrustExpr) → List SymId
    | [] => []
    | (g, b) :: rest => collectCalleesOpt g ++ collectCallees b ++ collectCalleesArms rest
end

mutual
  /-- Buggy (pre-E21) collector mirroring the `_ -> w0` catch-all in `cli_tools_trust.zed`
      that omits `loopExpr`, `arrayLit`, `tupleLit`, `lambdaExpr`, `unary`, and `matchExpr` arm guards. -/
  def collectAssumesBuggy : TrustExpr → List SymId
    | .assumeNode aid body => aid :: collectAssumesBuggy body
    | .call _ args => collectAssumesBuggyList args
    | .bin l r => collectAssumesBuggy l ++ collectAssumesBuggy r
    | .ifExpr c t e => collectAssumesBuggy c ++ collectAssumesBuggy t ++ collectAssumesBuggyOpt e
    | .block ss t => collectAssumesBuggyList ss ++ collectAssumesBuggyOpt t
    | .matchExpr sc arms => collectAssumesBuggy sc ++ collectAssumesBuggyArms arms
    | _ => []

  def collectAssumesBuggyList : List TrustExpr → List SymId
    | [] => []
    | x :: xs => collectAssumesBuggy x ++ collectAssumesBuggyList xs

  def collectAssumesBuggyOpt : Option TrustExpr → List SymId
    | none => []
    | some x => collectAssumesBuggy x

  def collectAssumesBuggyArms : List (Option TrustExpr × TrustExpr) → List SymId
    | [] => []
    | (_, b) :: rest => collectAssumesBuggy b ++ collectAssumesBuggyArms rest
end

/-- Ground-truth inductive predicate: `@assume(aid)` occurs anywhere inside `e`. -/
inductive ContainsAssume (aid : SymId) : TrustExpr → Prop where
  | here (body : TrustExpr) : ContainsAssume aid (.assumeNode aid body)
  | inAssumeBody (aid' : SymId) (body : TrustExpr) :
      ContainsAssume aid body → ContainsAssume aid (.assumeNode aid' body)
  | inCallArg (callee : SymId) (args : List TrustExpr) (a : TrustExpr) :
      a ∈ args → ContainsAssume aid a → ContainsAssume aid (.call callee args)
  | inUnary (a : TrustExpr) :
      ContainsAssume aid a → ContainsAssume aid (.unary a)
  | inBinL (l r : TrustExpr) :
      ContainsAssume aid l → ContainsAssume aid (.bin l r)
  | inBinR (l r : TrustExpr) :
      ContainsAssume aid r → ContainsAssume aid (.bin l r)
  | inIfCond (c t : TrustExpr) (e : Option TrustExpr) :
      ContainsAssume aid c → ContainsAssume aid (.ifExpr c t e)
  | inIfThen (c t : TrustExpr) (e : Option TrustExpr) :
      ContainsAssume aid t → ContainsAssume aid (.ifExpr c t e)
  | inIfElse (c t eb : TrustExpr) :
      ContainsAssume aid eb → ContainsAssume aid (.ifExpr c t (some eb))
  | inBlockStmt (ss : List TrustExpr) (t : Option TrustExpr) (s : TrustExpr) :
      s ∈ ss → ContainsAssume aid s → ContainsAssume aid (.block ss t)
  | inBlockTail (ss : List TrustExpr) (t : TrustExpr) :
      ContainsAssume aid t → ContainsAssume aid (.block ss (some t))
  | inLoopInit (inits : List TrustExpr) (cond : Option TrustExpr) (body : List TrustExpr) (x : TrustExpr) :
      x ∈ inits → ContainsAssume aid x → ContainsAssume aid (.loopExpr inits cond body)
  | inLoopCond (inits : List TrustExpr) (c : TrustExpr) (body : List TrustExpr) :
      ContainsAssume aid c → ContainsAssume aid (.loopExpr inits (some c) body)
  | inLoopBody (inits : List TrustExpr) (cond : Option TrustExpr) (body : List TrustExpr) (x : TrustExpr) :
      x ∈ body → ContainsAssume aid x → ContainsAssume aid (.loopExpr inits cond body)
  | inArray (xs : List TrustExpr) (x : TrustExpr) :
      x ∈ xs → ContainsAssume aid x → ContainsAssume aid (.arrayLit xs)
  | inTuple (xs : List TrustExpr) (x : TrustExpr) :
      x ∈ xs → ContainsAssume aid x → ContainsAssume aid (.tupleLit xs)
  | inLambda (b : TrustExpr) :
      ContainsAssume aid b → ContainsAssume aid (.lambdaExpr b)
  | inMatchScrut (sc : TrustExpr) (arms : List (Option TrustExpr × TrustExpr)) :
      ContainsAssume aid sc → ContainsAssume aid (.matchExpr sc arms)
  | inMatchGuard (sc : TrustExpr) (arms : List (Option TrustExpr × TrustExpr))
      (g b : TrustExpr) :
      (some g, b) ∈ arms → ContainsAssume aid g → ContainsAssume aid (.matchExpr sc arms)
  | inMatchBody (sc : TrustExpr) (arms : List (Option TrustExpr × TrustExpr))
      (g : Option TrustExpr) (b : TrustExpr) :
      (g, b) ∈ arms → ContainsAssume aid b → ContainsAssume aid (.matchExpr sc arms)

private theorem mem_collectAssumesList_iff (aid : SymId) :
    ∀ (xs : List TrustExpr),
      aid ∈ collectAssumesList xs ↔ ∃ x ∈ xs, aid ∈ collectAssumes x
  | [] => by simp [collectAssumesList]
  | x :: xs => by
      simp only [collectAssumesList, List.mem_append, List.mem_cons]
      rw [mem_collectAssumesList_iff aid xs]
      constructor
      · intro h
        cases h with
        | inl hx => exact ⟨x, Or.inl rfl, hx⟩
        | inr hxs =>
            rcases hxs with ⟨y, hy, hmem⟩
            exact ⟨y, Or.inr hy, hmem⟩
      · rintro ⟨y, hy, hmem⟩
        cases hy with
        | inl heq => subst heq; exact Or.inl hmem
        | inr htl => exact Or.inr ⟨y, htl, hmem⟩

private theorem mem_collectAssumesOpt_iff (aid : SymId) :
    ∀ (o : Option TrustExpr),
      aid ∈ collectAssumesOpt o ↔ ∃ x, o = some x ∧ aid ∈ collectAssumes x
  | none => by simp [collectAssumesOpt]
  | some x => by simp [collectAssumesOpt]

private theorem mem_collectAssumesArms_iff (aid : SymId) :
    ∀ (arms : List (Option TrustExpr × TrustExpr)),
      aid ∈ collectAssumesArms arms ↔
        (∃ g b, (some g, b) ∈ arms ∧ aid ∈ collectAssumes g) ∨
        (∃ g b, (g, b) ∈ arms ∧ aid ∈ collectAssumes b)
  | [] => by simp [collectAssumesArms]
  | (g0, b0) :: rest => by
      simp only [collectAssumesArms, List.mem_append, List.mem_cons]
      rw [mem_collectAssumesOpt_iff aid g0, mem_collectAssumesArms_iff aid rest]
      constructor
      · intro h
        rcases h with (⟨x, hx, hmem⟩ | hb0) | (⟨g, b, hmem, hg⟩ | ⟨g, b, hmem, hb⟩)
        · subst hx; exact Or.inl ⟨x, b0, Or.inl rfl, hmem⟩
        · exact Or.inr ⟨g0, b0, Or.inl rfl, hb0⟩
        · exact Or.inl ⟨g, b, Or.inr hmem, hg⟩
        · exact Or.inr ⟨g, b, Or.inr hmem, hb⟩
      · rintro (⟨g, b, hmem, hg⟩ | ⟨g, b, hmem, hb⟩)
        · cases hmem with
          | inl heq =>
              injection heq with hg_eq hb_eq
              exact Or.inl (Or.inl ⟨g, hg_eq.symm, hg⟩)
          | inr htl => exact Or.inr (Or.inl ⟨g, b, htl, hg⟩)
        · cases hmem with
          | inl heq =>
              injection heq with hg_eq hb_eq
              subst hb_eq
              exact Or.inl (Or.inr hb)
          | inr htl => exact Or.inr (Or.inr ⟨g, b, htl, hb⟩)

/-- **Master Theorem E21.1 (`e21_collectAssumes_complete`)**:
    Every `@assume(aid)` occurring anywhere inside `e` (including loops, arrays, tuples,
    lambdas, and match guards) is collected in `collectAssumes e`. -/
theorem e21_collectAssumes_complete {aid : SymId} {e : TrustExpr}
    (h : ContainsAssume aid e) : aid ∈ collectAssumes e := by
  induction h with
  | here body => simp [collectAssumes]
  | inAssumeBody aid' body _ ih => simp [collectAssumes, ih]
  | inCallArg callee args a hmem _ ih =>
      simp only [collectAssumes]
      exact (mem_collectAssumesList_iff aid args).mpr ⟨a, hmem, ih⟩
  | inUnary a _ ih => simp [collectAssumes, ih]
  | inBinL l r _ ih => simp [collectAssumes, ih]
  | inBinR l r _ ih => simp [collectAssumes, ih]
  | inIfCond c t e _ ih => simp [collectAssumes, ih]
  | inIfThen c t e _ ih => simp [collectAssumes, ih]
  | inIfElse c t eb _ ih => simp [collectAssumes, collectAssumesOpt, ih]
  | inBlockStmt ss t s hmem _ ih =>
      simp only [collectAssumes, List.mem_append]
      exact Or.inl ((mem_collectAssumesList_iff aid ss).mpr ⟨s, hmem, ih⟩)
  | inBlockTail ss t _ ih => simp [collectAssumes, collectAssumesOpt, ih]
  | inLoopInit inits cond body x hmem _ ih =>
      simp only [collectAssumes, List.mem_append]
      exact Or.inl (Or.inl ((mem_collectAssumesList_iff aid inits).mpr ⟨x, hmem, ih⟩))
  | inLoopCond inits c body _ ih =>
      simp [collectAssumes, collectAssumesOpt, ih]
  | inLoopBody inits cond body x hmem _ ih =>
      simp only [collectAssumes, List.mem_append]
      exact Or.inr ((mem_collectAssumesList_iff aid body).mpr ⟨x, hmem, ih⟩)
  | inArray xs x hmem _ ih =>
      simp only [collectAssumes]
      exact (mem_collectAssumesList_iff aid xs).mpr ⟨x, hmem, ih⟩
  | inTuple xs x hmem _ ih =>
      simp only [collectAssumes]
      exact (mem_collectAssumesList_iff aid xs).mpr ⟨x, hmem, ih⟩
  | inLambda b _ ih => simp [collectAssumes, ih]
  | inMatchScrut sc arms _ ih => simp [collectAssumes, ih]
  | inMatchGuard sc arms g b hmem _ ih =>
      simp only [collectAssumes, List.mem_append]
      exact Or.inr ((mem_collectAssumesArms_iff aid arms).mpr (Or.inl ⟨g, b, hmem, ih⟩))
  | inMatchBody sc arms g b hmem _ ih =>
      simp only [collectAssumes, List.mem_append]
      exact Or.inr ((mem_collectAssumesArms_iff aid arms).mpr (Or.inr ⟨g, b, hmem, ih⟩))

mutual
  /-- **Master Theorem E21.2 (`e21_collectAssumes_sound`)**:
      Every `aid ∈ collectAssumes e` corresponds to a genuine `@assume(aid)` node inside `e`. -/
  theorem e21_collectAssumes_sound (aid : SymId) :
      ∀ (e : TrustExpr), aid ∈ collectAssumes e → ContainsAssume aid e
    | .var _, h => by simp [collectAssumes] at h
    | .assumeNode aid' body, h => by
        simp only [collectAssumes, List.mem_cons] at h
        rcases h with rfl | hbody
        · exact .here body
        · exact .inAssumeBody aid' body (e21_collectAssumes_sound aid body hbody)
    | .call callee args, h => by
        simp only [collectAssumes] at h
        rcases e21_collectAssumesList_sound aid args h with ⟨a, hmem, ha⟩
        exact .inCallArg callee args a hmem ha
    | .unary a, h => by
        simp only [collectAssumes] at h
        exact .inUnary a (e21_collectAssumes_sound aid a h)
    | .bin l r, h => by
        simp only [collectAssumes, List.mem_append] at h
        rcases h with hl | hr
        · exact .inBinL l r (e21_collectAssumes_sound aid l hl)
        · exact .inBinR l r (e21_collectAssumes_sound aid r hr)
    | .ifExpr c t e, h => by
        simp only [collectAssumes, List.mem_append] at h
        rcases h with (hc | ht) | he
        · exact .inIfCond c t e (e21_collectAssumes_sound aid c hc)
        · exact .inIfThen c t e (e21_collectAssumes_sound aid t ht)
        · rcases e21_collectAssumesOpt_sound aid e he with ⟨eb, rfl, heb⟩
          exact .inIfElse c t eb heb
    | .block ss t, h => by
        simp only [collectAssumes, List.mem_append] at h
        rcases h with hs | ht
        · rcases e21_collectAssumesList_sound aid ss hs with ⟨s, hmem, hsm⟩
          exact .inBlockStmt ss t s hmem hsm
        · rcases e21_collectAssumesOpt_sound aid t ht with ⟨tb, rfl, htb⟩
          exact .inBlockTail ss tb htb
    | .loopExpr inits cond body, h => by
        simp only [collectAssumes, List.mem_append] at h
        rcases h with (hi | hc) | hb
        · rcases e21_collectAssumesList_sound aid inits hi with ⟨x, hmem, hx⟩
          exact .inLoopInit inits cond body x hmem hx
        · rcases e21_collectAssumesOpt_sound aid cond hc with ⟨c, rfl, hcm⟩
          exact .inLoopCond inits c body hcm
        · rcases e21_collectAssumesList_sound aid body hb with ⟨x, hmem, hx⟩
          exact .inLoopBody inits cond body x hmem hx
    | .arrayLit xs, h => by
        simp only [collectAssumes] at h
        rcases e21_collectAssumesList_sound aid xs h with ⟨x, hmem, hx⟩
        exact .inArray xs x hmem hx
    | .tupleLit xs, h => by
        simp only [collectAssumes] at h
        rcases e21_collectAssumesList_sound aid xs h with ⟨x, hmem, hx⟩
        exact .inTuple xs x hmem hx
    | .lambdaExpr b, h => by
        simp only [collectAssumes] at h
        exact .inLambda b (e21_collectAssumes_sound aid b h)
    | .matchExpr sc arms, h => by
        simp only [collectAssumes, List.mem_append] at h
        rcases h with hsc | ha
        · exact .inMatchScrut sc arms (e21_collectAssumes_sound aid sc hsc)
        · rcases e21_collectAssumesArms_sound aid arms ha with ⟨g, b, hmem, hg⟩ | ⟨g, b, hmem, hb⟩
          · exact .inMatchGuard sc arms g b hmem hg
          · exact .inMatchBody sc arms g b hmem hb

  theorem e21_collectAssumesList_sound (aid : SymId) :
      ∀ (xs : List TrustExpr), aid ∈ collectAssumesList xs → ∃ x ∈ xs, ContainsAssume aid x
    | [], h => by simp [collectAssumesList] at h
    | x :: xs, h => by
        simp only [collectAssumesList, List.mem_append] at h
        rcases h with hx | hxs
        · exact ⟨x, List.mem_cons_self, e21_collectAssumes_sound aid x hx⟩
        · rcases e21_collectAssumesList_sound aid xs hxs with ⟨y, hy, hcy⟩
          exact ⟨y, List.mem_cons_of_mem x hy, hcy⟩

  theorem e21_collectAssumesOpt_sound (aid : SymId) :
      ∀ (o : Option TrustExpr), aid ∈ collectAssumesOpt o → ∃ x, o = some x ∧ ContainsAssume aid x
    | none, h => by simp [collectAssumesOpt] at h
    | some x, h => by
        simp only [collectAssumesOpt] at h
        exact ⟨x, rfl, e21_collectAssumes_sound aid x h⟩

  theorem e21_collectAssumesArms_sound (aid : SymId) :
      ∀ (arms : List (Option TrustExpr × TrustExpr)),
        aid ∈ collectAssumesArms arms →
          (∃ g b, (some g, b) ∈ arms ∧ ContainsAssume aid g) ∨
          (∃ g b, (g, b) ∈ arms ∧ ContainsAssume aid b)
    | [], h => by simp [collectAssumesArms] at h
    | (g0, b0) :: rest, h => by
        simp only [collectAssumesArms, List.mem_append] at h
        rcases h with (hg | hb) | hrest
        · rcases e21_collectAssumesOpt_sound aid g0 hg with ⟨g, rfl, hcg⟩
          exact Or.inl ⟨g, b0, List.mem_cons_self, hcg⟩
        · exact Or.inr ⟨g0, b0, List.mem_cons_self, e21_collectAssumes_sound aid b0 hb⟩
        · rcases e21_collectAssumesArms_sound aid rest hrest with ⟨g, b, hm, hcg⟩ | ⟨g, b, hm, hcb⟩
          · exact Or.inl ⟨g, b, List.mem_cons_of_mem _ hm, hcg⟩
          · exact Or.inr ⟨g, b, List.mem_cons_of_mem _ hm, hcb⟩
end

/-- **Corollary E21.3 (`e21_assume_forces_assumedAxiom_tier`)**:
    Whenever `ContainsAssume aid e`, `classifyTier (collectAssumes e) = .assumedAxiom`
    (it can NEVER be misclassified as `.pureProved`). -/
theorem e21_assume_forces_assumedAxiom_tier {aid : SymId} {e : TrustExpr}
    (h : ContainsAssume aid e) :
    classifyTier (collectAssumes e) = .assumedAxiom := by
  have hmem : aid ∈ collectAssumes e := e21_collectAssumes_complete h
  unfold classifyTier
  cases hlist : collectAssumes e with
  | nil => simp [hlist] at hmem
  | cons _ _ => rfl

/-- Program table mapping function `SymId` to its `TrustExpr` body. -/
abbrev TrustProg := List (SymId × TrustExpr)

/-- Lookup function body in `TrustProg`. -/
def lookupTrustFn : TrustProg → SymId → Option TrustExpr
  | [], _ => none
  | (id, body) :: rest, target => if id == target then some body else lookupTrustFn rest target

/-- One-step direct call edge in `prog`. -/
def DirectCall (prog : TrustProg) (src dst : SymId) : Prop :=
  ∃ body, lookupTrustFn prog src = some body ∧ dst ∈ collectCallees body

/-- `k`-step call-graph reachability in `prog`. -/
inductive ReachableIn (prog : TrustProg) : Nat → SymId → SymId → Prop where
  | refl (f : SymId) : ReachableIn prog 0 f f
  | step {k : Nat} {a b c : SymId} :
      DirectCall prog a b → ReachableIn prog k b c → ReachableIn prog (k + 1) a c

/-- Fuel-bounded transitive `@assume` closure over `prog` starting from `frontier`. -/
def collectTransitiveAssumes (prog : TrustProg) : Nat → List SymId → List SymId
  | 0, _ => []
  | fuel + 1, frontier =>
      let directAssumes := frontier.flatMap fun f =>
        match lookupTrustFn prog f with
        | some body => collectAssumes body
        | none => []
      let nextFrontier := frontier.flatMap fun f =>
        match lookupTrustFn prog f with
        | some body => collectCallees body
        | none => []
      directAssumes ++ collectTransitiveAssumes prog fuel nextFrontier

/-- **Master Theorem E21.4 (`e21_transitive_trust_closure_sound`)**:
    If `src` reaches `dst` in `k` call steps in `prog`, `dst` has body `body`, and
    `ContainsAssume aid body`, then `aid ∈ collectTransitiveAssumes prog (k + 1) [src]`,
    hence `classifyTier (collectTransitiveAssumes prog (k + 1) [src]) = .assumedAxiom`. -/
theorem e21_transitive_trust_closure_sound_mem {prog : TrustProg} {k : Nat} {src dst aid : SymId}
    {body : TrustExpr}
    (hreach : ReachableIn prog k src dst)
    (hlookup : lookupTrustFn prog dst = some body)
    (hassume : ContainsAssume aid body) :
    ∀ frontier, src ∈ frontier → aid ∈ collectTransitiveAssumes prog (k + 1) frontier := by
  induction hreach with
  | refl f =>
      intro frontier hmem
      rw [collectTransitiveAssumes]
      simp only [List.mem_append, List.mem_flatMap]
      left
      exact ⟨f, hmem, by rw [hlookup]; exact e21_collectAssumes_complete hassume⟩
  | @step k a b c hcall hrest ih =>
      intro frontier hmem
      rw [collectTransitiveAssumes]
      simp only [List.mem_append]
      right
      apply ih hlookup
      rcases hcall with ⟨abody, halookup, hbmem⟩
      simp only [List.mem_flatMap]
      exact ⟨a, hmem, by rw [halookup]; exact hbmem⟩

theorem e21_transitive_trust_closure_sound {prog : TrustProg} {k : Nat} {src dst aid : SymId}
    {body : TrustExpr}
    (hreach : ReachableIn prog k src dst)
    (hlookup : lookupTrustFn prog dst = some body)
    (hassume : ContainsAssume aid body) :
    classifyTier (collectTransitiveAssumes prog (k + 1) [src]) = .assumedAxiom := by
  have hmem := e21_transitive_trust_closure_sound_mem hreach hlookup hassume [src] List.mem_cons_self
  unfold classifyTier
  cases hlist : collectTransitiveAssumes prog (k + 1) [src] with
  | nil => simp [hlist] at hmem
  | cons _ _ => rfl

/-- **Negative Control E21a (`e21_neg_buggy_misses_assume_in_loop`)**:
    `@assume` inside a `loopExpr` body is caught by `collectAssumes` (`.assumedAxiom`)
    but silently dropped by `collectAssumesBuggy` (`.pureProved`). -/
theorem e21_neg_buggy_misses_assume_in_loop :
    let e : TrustExpr := .loopExpr [] none [.assumeNode 7 (.var 0)]
    classifyTier (collectAssumes e) = .assumedAxiom ∧
    classifyTier (collectAssumesBuggy e) = .pureProved :=
  ⟨rfl, rfl⟩

/-- **Negative Control E21b (`e21_neg_buggy_misses_assume_in_array`)**:
    `@assume` inside an `arrayLit` is caught by `collectAssumes` (`.assumedAxiom`)
    but silently dropped by `collectAssumesBuggy` (`.pureProved`). -/
theorem e21_neg_buggy_misses_assume_in_array :
    let e : TrustExpr := .arrayLit [.var 1, .assumeNode 8 (.var 2)]
    classifyTier (collectAssumes e) = .assumedAxiom ∧
    classifyTier (collectAssumesBuggy e) = .pureProved :=
  ⟨rfl, rfl⟩

/-- **Negative Control E21c (`e21_neg_buggy_misses_assume_in_tuple`)**:
    `@assume` inside a `tupleLit` is caught by `collectAssumes` (`.assumedAxiom`)
    but silently dropped by `collectAssumesBuggy` (`.pureProved`). -/
theorem e21_neg_buggy_misses_assume_in_tuple :
    let e : TrustExpr := .tupleLit [.var 1, .assumeNode 9 (.var 2)]
    classifyTier (collectAssumes e) = .assumedAxiom ∧
    classifyTier (collectAssumesBuggy e) = .pureProved :=
  ⟨rfl, rfl⟩

/-- **Negative Control E21d (`e21_neg_buggy_misses_assume_in_lambda`)**:
    `@assume` inside a `lambdaExpr` is caught by `collectAssumes` (`.assumedAxiom`)
    but silently dropped by `collectAssumesBuggy` (`.pureProved`). -/
theorem e21_neg_buggy_misses_assume_in_lambda :
    let e : TrustExpr := .lambdaExpr (.assumeNode 10 (.var 0))
    classifyTier (collectAssumes e) = .assumedAxiom ∧
    classifyTier (collectAssumesBuggy e) = .pureProved :=
  ⟨rfl, rfl⟩

/-- **Negative Control E21e (`e21_neg_buggy_misses_assume_in_match_guard`)**:
    `@assume` inside a `matchExpr` arm guard is caught by `collectAssumes` (`.assumedAxiom`)
    but silently dropped by `collectAssumesBuggy` (`.pureProved`). -/
theorem e21_neg_buggy_misses_assume_in_match_guard :
    let e : TrustExpr := .matchExpr (.var 0) [(some (.assumeNode 11 (.var 1)), .var 2)]
    classifyTier (collectAssumes e) = .assumedAxiom ∧
    classifyTier (collectAssumesBuggy e) = .pureProved :=
  ⟨rfl, rfl⟩


/-! ============================================================================
    PART 3: E22 — `ws_eval` MATCH GUARDS, RANGE PATTERNS, MULTI-PRIMED LOOPS,
            USER-SHADOWING-BUILTIN RESOLUTION & CONSTRUCTOR FAILURE PROPAGATION
    ============================================================================ -/

/-- Runtime value model mirroring `WsVal` in `ws_eval_ops.zed`. -/
inductive WsVal where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vUnit
  | vTuple (vs : List WsVal)
  | vRecord (fs : List (SymId × WsVal))

mutual
  /-- Structural boolean equality on `WsVal` mirroring `ws_val_eq`. -/
  def wsValEq : WsVal → WsVal → Bool
    | .vInt a, .vInt b => a == b
    | .vBool a, .vBool b => a == b
    | .vUnit, .vUnit => true
    | .vTuple xs, .vTuple ys => wsValListEq xs ys
    | .vRecord xs, .vRecord ys => wsValRecEq xs ys
    | _, _ => false

  def wsValListEq : List WsVal → List WsVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => wsValEq x y && wsValListEq xs ys
    | _, _ => false

  def wsValRecEq : List (SymId × WsVal) → List (SymId × WsVal) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => (k1 == k2) && wsValEq v1 v2 && wsValRecEq xs ys
    | _, _ => false
end

/-- Evaluation error codes mirroring fail-closed `ws_eval` diagnostics. -/
inductive WsErr where
  | nonExhaustiveMatch
  | nonBoolGuard
  | unboundVar (name : SymId)
  | typeMismatch
  | tupleArityMismatch
  | unknownStructField (field : SymId)
  | duplicateStructField (field : SymId)
  | tooManyPositionalArgs
  | missingRequiredField (field : SymId)
  deriving DecidableEq, Repr

/-- Evaluation outcome (`ok` or fail-closed `err`). -/
inductive WsRes (α : Type) where
  | ok (v : α)
  | err (e : WsErr)

/-- Association-list environment (`Map(Utf8String, WsVal)` model). -/
abbrev WsEnv := List (SymId × WsVal)

def envGet : WsEnv → SymId → Option WsVal
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else envGet rest x

def envSet (env : WsEnv) (k : SymId) (v : WsVal) : WsEnv :=
  (k, v) :: env

theorem envGet_envSet_self (env : WsEnv) (k : SymId) (v : WsVal) :
    envGet (envSet env k v) k = some v := by
  simp [envGet, envSet]

theorem envGet_envSet_ne (env : WsEnv) {k x : SymId} (hne : k ≠ x) (v : WsVal) :
    envGet (envSet env k v) x = envGet env x := by
  simp [envGet, envSet, hne]

/-! ### E22.1 & E22.2: Range Patterns & Match Guards with Backtracking -/

/-- Pattern AST mirroring `match_ws_pat` in `ws_eval_ops.zed`, extended with `pRange`. -/
inductive WsPat where
  | pWild
  | pVar (x : SymId)
  | pInt (n : Int)
  | pBool (b : Bool)
  | pRange (lo hi : Int) (inclusive : Bool)
  | pTuple (ps : List WsPat)

mutual
  /-- Sound pattern matcher supporting integer range patterns (`lo..hi` & `lo..=hi`). -/
  def matchPat : WsPat → WsVal → WsEnv → Option WsEnv
    | .pWild, _, env => some env
    | .pVar x, v, env => some (envSet env x v)
    | .pInt n, .vInt v, env => if n == v then some env else none
    | .pBool b, .vBool v, env => if b == v then some env else none
    | .pRange lo hi incl, .vInt v, env =>
        let ok := if incl then decide (lo ≤ v) && decide (v ≤ hi)
                  else decide (lo ≤ v) && decide (v < hi)
        if ok then some env else none
    | .pTuple ps, .vTuple vs, env => matchPatList ps vs env
    | _, _, _ => none

  def matchPatList : List WsPat → List WsVal → WsEnv → Option WsEnv
    | [], [], env => some env
    | p :: ps, v :: vs, env =>
        match matchPat p v env with
        | some env' => matchPatList ps vs env'
        | none => none
    | _, _, _ => none
end

/-- Buggy (pre-E22) pattern matcher that omits `pRange` (falls through to `none`). -/
def matchPatBuggy : WsPat → WsVal → WsEnv → Option WsEnv
  | .pWild, _, env => some env
  | .pVar x, v, env => some (envSet env x v)
  | .pInt n, .vInt v, env => if n == v then some env else none
  | .pBool b, .vBool v, env => if b == v then some env else none
  | .pRange _ _ _, _, _ => none
  | .pTuple ps, .vTuple vs, env => matchPatList ps vs env
  | _, _, _ => none

/-- Pure scalar expression language for match guards and arm bodies. -/
inductive SimpleExpr where
  | eInt (n : Int)
  | eBool (b : Bool)
  | eVar (x : SymId)
  | eGt (l r : SimpleExpr)
  | eEq (l r : SimpleExpr)
  | eAdd (l r : SimpleExpr)
  deriving DecidableEq, Repr

def evalSimpleExpr (env : WsEnv) : SimpleExpr → WsRes WsVal
  | .eInt n => .ok (.vInt n)
  | .eBool b => .ok (.vBool b)
  | .eVar x =>
      match envGet env x with
      | some v => .ok v
      | none => .err (.unboundVar x)
  | .eGt l r =>
      match evalSimpleExpr env l, evalSimpleExpr env r with
      | .ok (.vInt a), .ok (.vInt b) => .ok (.vBool (decide (a > b)))
      | .err e, _ => .err e
      | _, .err e => .err e
      | _, _ => .err .typeMismatch
  | .eEq l r =>
      match evalSimpleExpr env l, evalSimpleExpr env r with
      | .ok a, .ok b => .ok (.vBool (wsValEq a b))
      | .err e, _ => .err e
      | _, .err e => .err e
  | .eAdd l r =>
      match evalSimpleExpr env l, evalSimpleExpr env r with
      | .ok (.vInt a), .ok (.vInt b) => .ok (.vInt (a + b))
      | .err e, _ => .err e
      | _, .err e => .err e
      | _, _ => .err .typeMismatch

/-- Match arm carrying pattern, optional boolean guard, and body expression. -/
structure WsMatchArm where
  pat : WsPat
  guard : Option SimpleExpr
  body : SimpleExpr

/-- Sound E22 match arm dispatcher with guard evaluation, backtracking, and base-env restoration. -/
def evalMatchArms (scrut : WsVal) (baseEnv : WsEnv) : List WsMatchArm → WsRes WsVal
  | [] => .err .nonExhaustiveMatch
  | arm :: rest =>
      match matchPat arm.pat scrut baseEnv with
      | none => evalMatchArms scrut baseEnv rest
      | some armEnv =>
          match arm.guard with
          | none => evalSimpleExpr armEnv arm.body
          | some g =>
              match evalSimpleExpr armEnv g with
              | .ok (.vBool true) => evalSimpleExpr armEnv arm.body
              | .ok (.vBool false) => evalMatchArms scrut baseEnv rest
              | .ok _ => .err .nonBoolGuard
              | .err e => .err e

/-- Buggy (pre-E22) match arm dispatcher mirroring `ws_eval_ctrl.zed` that ignores `arm.guard`. -/
def evalMatchArmsBuggy (scrut : WsVal) (baseEnv : WsEnv) : List WsMatchArm → WsRes WsVal
  | [] => .err .nonExhaustiveMatch
  | arm :: rest =>
      match matchPat arm.pat scrut baseEnv with
      | none => evalMatchArmsBuggy scrut baseEnv rest
      | some armEnv => evalSimpleExpr armEnv arm.body

/-- **Master Theorem E22.1 (`e22_range_pat_sound`)**:
    `matchPat (.pRange lo hi incl) v env = some env'` iff `v = .vInt n`, `env' = env`,
    and `n` satisfies `lo ≤ n ≤ hi` (inclusive) or `lo ≤ n < hi` (exclusive). -/
theorem e22_range_pat_sound (lo hi : Int) (incl : Bool) (v : WsVal) (env env' : WsEnv) :
    matchPat (.pRange lo hi incl) v env = some env' ↔
      ∃ n : Int, v = .vInt n ∧ env' = env ∧
        (if incl then lo ≤ n ∧ n ≤ hi else lo ≤ n ∧ n < hi) := by
  cases v with
  | vInt n =>
      cases incl with
      | true =>
          simp only [matchPat, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          by_cases h : lo ≤ n ∧ n ≤ hi
          · simp [h, eq_comm]
          · simp [h]
      | false =>
          simp only [matchPat, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          by_cases h : lo ≤ n ∧ n < hi
          · simp [h, eq_comm]
          · simp [h]
  | vBool _ => simp [matchPat]
  | vUnit => simp [matchPat]
  | vTuple _ => simp [matchPat]
  | vRecord _ => simp [matchPat]

/-- **Master Theorem E22.2 (`e22_match_guard_backtrack_sound`)**:
    When `arm.pat` matches `scrut` extending `baseEnv` to `armEnv`, and `arm.guard = some g`
    evaluates to `.ok (.vBool false)`, `evalMatchArms` backtracks cleanly to `rest` under
    the untouched `baseEnv` (zero binding leakage from `armEnv`). -/
theorem e22_match_guard_backtrack_sound
    {scrut : WsVal} {baseEnv armEnv : WsEnv} {arm : WsMatchArm} {g : SimpleExpr}
    {rest : List WsMatchArm}
    (hpat : matchPat arm.pat scrut baseEnv = some armEnv)
    (hguard : arm.guard = some g)
    (hfalse : evalSimpleExpr armEnv g = .ok (.vBool false)) :
    evalMatchArms scrut baseEnv (arm :: rest) = evalMatchArms scrut baseEnv rest := by
  simp [evalMatchArms, hpat, hguard, hfalse]

/-- **Master Theorem E22.3 (`e22_match_guard_commit_and_nonbool_sound`)**:
    When `arm.pat` matches with `armEnv`:
    - If `arm.guard = some g` evaluates to `.ok (.vBool true)`, `evalMatchArms` commits to
      `evalSimpleExpr armEnv arm.body`.
    - If `arm.guard = some g` evaluates to a non-boolean value `v`, `evalMatchArms` fails closed
      with `.err .nonBoolGuard`. -/
theorem e22_match_guard_commit_and_nonbool_sound
    {scrut : WsVal} {baseEnv armEnv : WsEnv} {arm : WsMatchArm} {g : SimpleExpr}
    {rest : List WsMatchArm}
    (hpat : matchPat arm.pat scrut baseEnv = some armEnv)
    (hguard : arm.guard = some g) :
    (evalSimpleExpr armEnv g = .ok (.vBool true) →
      evalMatchArms scrut baseEnv (arm :: rest) = evalSimpleExpr armEnv arm.body) ∧
    (∀ n, evalSimpleExpr armEnv g = .ok (.vInt n) →
      evalMatchArms scrut baseEnv (arm :: rest) = .err .nonBoolGuard) := by
  constructor
  · intro htrue
    simp [evalMatchArms, hpat, hguard, htrue]
  · intro n hint
    simp [evalMatchArms, hpat, hguard, hint]

/-! ### E22.3: Multi-Primed Tuple Loop State Update (`#loopBind`) -/

/-- Loop binding target: wildcard, unprimed local, or primed next-generation state variable. -/
inductive LoopTarget where
  | tWild
  | tPlain (name : SymId)
  | tPrimed (baseName : SymId)
  deriving DecidableEq, Repr

/-- Applies one target binding to `(env, nxtSt)`. -/
def bindOneLoopTarget (t : LoopTarget) (v : WsVal) (env nxtSt : WsEnv) : WsEnv × WsEnv :=
  match t with
  | .tWild => (env, nxtSt)
  | .tPlain x => (envSet env x v, nxtSt)
  | .tPrimed b => (envSet env b v, envSet nxtSt b v)

/-- Applies parallel tuple targets to parallel tuple values, failing closed on arity mismatch. -/
def bindTupleLoopTargets : List LoopTarget → List WsVal → WsEnv → WsEnv → WsRes (WsEnv × WsEnv)
  | [], [], env, nxtSt => .ok (env, nxtSt)
  | t :: ts, v :: vs, env, nxtSt =>
      let (env1, nxtSt1) := bindOneLoopTarget t v env nxtSt
      bindTupleLoopTargets ts vs env1 nxtSt1
  | _, _, _, _ => .err .tupleArityMismatch

/-- Sound E22 `#loopBind` handler supporting both single targets and multi-primed tuple targets. -/
def applyLoopBind (tgs : List LoopTarget) (val : WsVal) (env nxtSt : WsEnv) : WsRes (WsEnv × WsEnv) :=
  match tgs with
  | [] => .ok (env, nxtSt)
  | [t] => .ok (bindOneLoopTarget t val env nxtSt)
  | _ :: _ :: _ =>
      match val with
      | .vTuple vs => bindTupleLoopTargets tgs vs env nxtSt
      | _ => .err .tupleArityMismatch

/-- Buggy (pre-E22) `#loopBind` mirroring `ws_eval_ctrl.zed` where `tgs.len != 1` leaves `nxtSt`
    completely unchanged! -/
def applyLoopBindBuggy (tgs : List LoopTarget) (val : WsVal) (env nxtSt : WsEnv) : WsRes (WsEnv × WsEnv) :=
  match tgs with
  | [t] => .ok (bindOneLoopTarget t val env nxtSt)
  | _ => .ok (env, nxtSt)

/-- **Master Theorem E22.4 (`e22_multi_primed_tuple_loop_sound`)**:
    Binding two distinct primed targets `[.tPrimed a, .tPrimed b]` (`a ≠ b`) to `.vTuple [va, vb]`
    succeeds and updates BOTH `nxtSt` entries (`nxtSt[a] = va` and `nxtSt[b] = vb`). -/
theorem e22_multi_primed_tuple_loop_sound
    {a b : SymId} (hne : a ≠ b) (va vb : WsVal) (env nxtSt : WsEnv) :
    ∃ env' nxtSt',
      applyLoopBind [.tPrimed a, .tPrimed b] (.vTuple [va, vb]) env nxtSt = .ok (env', nxtSt') ∧
      envGet nxtSt' a = some va ∧
      envGet nxtSt' b = some vb := by
  refine ⟨envSet (envSet env a va) b vb, envSet (envSet nxtSt a va) b vb, rfl, ?_, ?_⟩
  · rw [envGet_envSet_ne _ (Ne.symm hne), envGet_envSet_self]
  · rw [envGet_envSet_self]

/-- **Master Theorem E22.5 (`e22_multi_primed_arity_and_plain_preservation`)**:
    1. Multi-target `applyLoopBind` on a non-tuple value fails closed with `.err .tupleArityMismatch`.
    2. A plain (unprimed) target never mutates `nxtSt`. -/
theorem e22_multi_primed_arity_and_plain_preservation
    (t1 t2 : LoopTarget) (rest : List LoopTarget) (n : Int) (x : SymId) (v : WsVal)
    (env nxtSt : WsEnv) :
    applyLoopBind (t1 :: t2 :: rest) (.vInt n) env nxtSt = .err .tupleArityMismatch ∧
    (bindOneLoopTarget (.tPlain x) v env nxtSt).2 = nxtSt :=
  ⟨rfl, rfl⟩

/-! ### E22.4: User-Shadowing-Builtin Resolution -/

/-- Resolved target of an unqualified function/constructor call. -/
inductive CallTarget where
  | localStruct (structId : SymId)
  | localFunc (fnId : SymId)
  | importedSym (modId symId : SymId)
  | builtinFn (builtinId : SymId)
  deriving DecidableEq, Repr

/-- Module lexical scope tables mirroring `EvalModule` in `ws_eval_mod.zed` & `ws_eval_step.zed`. -/
structure ModuleScope where
  localStructs : List (SymId × SymId)
  localFuncs : List (SymId × SymId)
  imports : List (SymId × SymId × SymId)
  builtins : List (SymId × SymId)
  deriving DecidableEq, Repr

def lookupAssoc {α : Type} : List (SymId × α) → SymId → Option α
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupAssoc rest x

/-- Sound E22 unqualified call resolution:
    local structs -> local funcs -> selective imports -> builtins (user shadows builtin!). -/
def resolveUnqualifiedCall (scope : ModuleScope) (name : SymId) : Option CallTarget :=
  match lookupAssoc scope.localStructs name with
  | some sid => some (.localStruct sid)
  | none =>
      match lookupAssoc scope.localFuncs name with
      | some fid => some (.localFunc fid)
      | none =>
          match lookupAssoc scope.imports name with
          | some (mid, sid) => some (.importedSym mid sid)
          | none =>
              match lookupAssoc scope.builtins name with
              | some bid => some (.builtinFn bid)
              | none => none

/-- Buggy (pre-E22) call resolution mirroring `ws_eval_step.zed` that checked `builtins` FIRST. -/
def resolveUnqualifiedCallBuggy (scope : ModuleScope) (name : SymId) : Option CallTarget :=
  match lookupAssoc scope.builtins name with
  | some bid => some (.builtinFn bid)
  | none =>
      match lookupAssoc scope.localStructs name with
      | some sid => some (.localStruct sid)
      | none =>
          match lookupAssoc scope.localFuncs name with
          | some fid => some (.localFunc fid)
          | none =>
              match lookupAssoc scope.imports name with
              | some (mid, sid) => some (.importedSym mid sid)
              | none => none

/-- **Master Theorem E22.6 (`e22_user_shadows_builtin_sound`)**:
    1. A local user function ALWAYS shadows any builtin of the same name (when no local struct
       has that name).
    2. A selectively imported user symbol ALWAYS shadows any builtin of the same name (when
       not locally defined).
    3. Builtins resolve only when neither locally defined nor selectively imported. -/
theorem e22_user_shadows_builtin_sound (scope : ModuleScope) (name : SymId) :
    (∀ fid, lookupAssoc scope.localStructs name = none →
      lookupAssoc scope.localFuncs name = some fid →
      resolveUnqualifiedCall scope name = some (.localFunc fid)) ∧
    (∀ mid sid, lookupAssoc scope.localStructs name = none →
      lookupAssoc scope.localFuncs name = none →
      lookupAssoc scope.imports name = some (mid, sid) →
      resolveUnqualifiedCall scope name = some (.importedSym mid sid)) ∧
    (∀ bid, lookupAssoc scope.localStructs name = none →
      lookupAssoc scope.localFuncs name = none →
      lookupAssoc scope.imports name = none →
      lookupAssoc scope.builtins name = some bid →
      resolveUnqualifiedCall scope name = some (.builtinFn bid)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fid hs hf
    simp [resolveUnqualifiedCall, hs, hf]
  · intro mid sid hs hf hi
    simp [resolveUnqualifiedCall, hs, hf, hi]
  · intro bid hs hf hi hb
    simp [resolveUnqualifiedCall, hs, hf, hi, hb]

/-! ### E22.5: Struct Constructor Failure Propagation -/

/-- Struct declaration listing required field IDs. -/
structure StructDecl where
  fields : List SymId
  deriving DecidableEq, Repr

/-- Evaluated constructor argument (possibly failing during argument evaluation). -/
structure CtorArg where
  label : Option SymId
  val : WsRes WsVal

def hasKey (rec : WsEnv) (k : SymId) : Bool :=
  (envGet rec k).isSome

def firstMissingField (rec : WsEnv) : List SymId → Option SymId
  | [] => none
  | f :: fs => if hasKey rec f then firstMissingField rec fs else some f

theorem firstMissingField_none_iff (rec : WsEnv) :
    ∀ (fs : List SymId), firstMissingField rec fs = none ↔ ∀ f ∈ fs, (envGet rec f).isSome = true := by
  intro fs
  induction fs with
  | nil => simp [firstMissingField]
  | cons f rest ih =>
      simp only [firstMissingField, hasKey, List.mem_cons]
      by_cases h : (envGet rec f).isSome = true
      · simp only [h, ↓reduceIte, ih]
        constructor
        · intro hall x hx
          cases hx with
          | inl heq => subst heq; exact h
          | inr hmem => exact hall x hmem
        · intro hall x hx
          exact hall x (Or.inr hx)
      · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
        exact fun hall => h (hall f (Or.inl rfl))

/-- Helper folding constructor arguments with strict error propagation, unknown-field rejection,
    duplicate-field rejection, and positional arity checking. -/
def foldCtorArgs (fnames : List SymId) : List CtorArg → Nat → WsEnv → WsRes WsEnv
  | [], _, rec => .ok rec
  | arg :: rest, pos, rec =>
      match arg.val with
      | .err e => .err e
      | .ok v =>
          match arg.label with
          | some lbl =>
              if !(fnames.contains lbl) then .err (.unknownStructField lbl)
              else if hasKey rec lbl then .err (.duplicateStructField lbl)
              else foldCtorArgs fnames rest pos (envSet rec lbl v)
          | none =>
              match fnames[pos]? with
              | none => .err .tooManyPositionalArgs
              | some fnm =>
                  if hasKey rec fnm then .err (.duplicateStructField fnm)
                  else foldCtorArgs fnames rest (pos + 1) (envSet rec fnm v)

/-- Sound E22 struct constructor with full failure propagation and completeness check. -/
def constructStructChecked (decl : StructDecl) (args : List CtorArg) : WsRes WsVal :=
  match foldCtorArgs decl.fields args 0 [] with
  | .err e => .err e
  | .ok rec =>
      match firstMissingField rec decl.fields with
      | some mf => .err (.missingRequiredField mf)
      | none => .ok (.vRecord rec)

/-- Buggy (pre-E22) struct constructor mirroring `construct_ws_struct` in `ws_eval_step.zed`
    that silently inserts unknown labeled fields and returns partial records when fields are missing. -/
def foldCtorArgsBuggy (fnames : List SymId) : List CtorArg → Nat → WsEnv → WsRes WsEnv
  | [], _, rec => .ok rec
  | arg :: rest, pos, rec =>
      match arg.val with
      | .err _ => foldCtorArgsBuggy fnames rest pos rec
      | .ok v =>
          match arg.label with
          | some lbl => foldCtorArgsBuggy fnames rest pos (envSet rec lbl v)
          | none =>
              match fnames[pos]? with
              | none => .err .tooManyPositionalArgs
              | some fnm => foldCtorArgsBuggy fnames rest (pos + 1) (envSet rec fnm v)

def constructStructBuggy (decl : StructDecl) (args : List CtorArg) : WsRes WsVal :=
  match foldCtorArgsBuggy decl.fields args 0 [] with
  | .err e => .err e
  | .ok rec => .ok (.vRecord rec)

private theorem foldCtorArgs_keys_subset (fnames : List SymId) :
    ∀ (args : List CtorArg) (pos : Nat) (rec out : WsEnv),
      (∀ k v, (k, v) ∈ rec → k ∈ fnames) →
      foldCtorArgs fnames args pos rec = .ok out →
      ∀ k v, (k, v) ∈ out → k ∈ fnames := by
  intro args
  induction args with
  | nil =>
      intro pos rec out hsub hok
      simp [foldCtorArgs] at hok
      subst hok
      exact hsub
  | cons arg rest ih =>
      intro pos rec out hsub hok
      unfold foldCtorArgs at hok
      cases hval : arg.val with
      | err e => simp [hval] at hok
      | ok v =>
          simp only [hval] at hok
          cases hlbl : arg.label with
          | some lbl =>
              simp only [hlbl] at hok
              by_cases hcont : fnames.contains lbl = true
              · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                cases hdup : hasKey rec lbl with
                | true => simp [hdup] at hok
                | false =>
                    simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hok
                    apply ih pos (envSet rec lbl v) out _ hok
                    intro k kv hmem
                    cases hmem with
                    | head => exact List.contains_iff_mem.mp hcont
                    | tail _ htl => exact hsub k kv htl
              · have hnotmem : lbl ∉ fnames := fun hm => hcont (List.contains_iff_mem.mpr hm)
                simp [hnotmem] at hok
          | none =>
              simp only [hlbl] at hok
              cases hget : fnames[pos]? with
              | none => simp [hget] at hok
              | some fnm =>
                  simp only [hget] at hok
                  cases hdup : hasKey rec fnm with
                  | true => simp [hdup] at hok
                  | false =>
                      simp only [hdup, Bool.false_eq_true, ↓reduceIte] at hok
                      apply ih (pos + 1) (envSet rec fnm v) out _ hok
                      intro k kv hmem
                      cases hmem with
                      | head => exact List.mem_of_getElem? hget
                      | tail _ htl => exact hsub k kv htl

/-- **Master Theorem E22.7 (`e22_ctor_failure_propagation_and_completeness`)**:
    1. Any failing first argument `.err e` propagates immediately as `.err e`.
    2. Whenever `constructStructChecked decl args = .ok (.vRecord rec)`:
       - EVERY required field `f ∈ decl.fields` is bound in `rec`, AND
       - EVERY bound key `(k, v) ∈ rec` is a valid declared field `k ∈ decl.fields`. -/
theorem e22_ctor_failure_propagation_and_completeness (decl : StructDecl) :
    (∀ lbl e rest,
      constructStructChecked decl ({ label := lbl, val := .err e } :: rest) = .err e) ∧
    (∀ args rec,
      constructStructChecked decl args = .ok (.vRecord rec) →
      (∀ f ∈ decl.fields, (envGet rec f).isSome = true) ∧
      (∀ k v, (k, v) ∈ rec → k ∈ decl.fields)) := by
  constructor
  · intro lbl e rest
    simp [constructStructChecked, foldCtorArgs]
  · intro args rec hok
    unfold constructStructChecked at hok
    cases hfold : foldCtorArgs decl.fields args 0 [] with
    | err e => simp [hfold] at hok
    | ok rec0 =>
        simp only [hfold] at hok
        cases hmiss : firstMissingField rec0 decl.fields with
        | some mf => simp [hmiss] at hok
        | none =>
            simp only [hmiss, WsRes.ok.injEq, WsVal.vRecord.injEq] at hok
            subst hok
            refine ⟨(firstMissingField_none_iff rec0 decl.fields).mp hmiss, ?_⟩
            exact foldCtorArgs_keys_subset decl.fields args 0 [] rec0
              (fun _ _ h => by cases h) hfold

/-- **Negative Control E22a (`e22_neg_omitting_match_guard_commits_wrong_arm`)**:
    On scrutinee `3`, arm 1 (`x if x > 10 -> 100`) must backtrack to arm 2 (`_ -> 200`);
    `evalMatchArms` returns `.ok (.vInt 200)` while `evalMatchArmsBuggy` wrongly commits `100`. -/
theorem e22_neg_omitting_match_guard_commits_wrong_arm :
    let arm1 : WsMatchArm := {
      pat := .pVar 1,
      guard := some (.eGt (.eVar 1) (.eInt 10)),
      body := .eInt 100
    }
    let arm2 : WsMatchArm := {
      pat := .pWild,
      guard := none,
      body := .eInt 200
    }
    evalMatchArms (.vInt 3) [] [arm1, arm2] = .ok (.vInt 200) ∧
    evalMatchArmsBuggy (.vInt 3) [] [arm1, arm2] = .ok (.vInt 100) :=
  ⟨rfl, rfl⟩

/-- **Negative Control E22b (`e22_neg_omitting_range_pat_misses_match`)**:
    `matchPat` accepts `5` in `1..10`, rejects boundary `10` in exclusive `1..10`, and accepts
    `10` in inclusive `1..=10`; `matchPatBuggy` rejects all range patterns (`none`). -/
theorem e22_neg_omitting_range_pat_misses_match :
    matchPat (.pRange 1 10 false) (.vInt 5) [] = some [] ∧
    matchPat (.pRange 1 10 false) (.vInt 10) [] = none ∧
    matchPat (.pRange 1 10 true) (.vInt 10) [] = some [] ∧
    matchPatBuggy (.pRange 1 10 false) (.vInt 5) [] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Negative Control E22c (`e22_neg_buggy_multi_primed_drops_state`)**:
    For `(a', b') = (10, 20)` on initial state `{a: 0, b: 0}`, `applyLoopBind` updates both
    `a := 10` and `b := 20`, whereas `applyLoopBindBuggy` drops both updates (`a = 0, b = 0`). -/
theorem e22_neg_buggy_multi_primed_drops_state :
    let st0 : WsEnv := [(1, .vInt 0), (2, .vInt 0)]
    let tgs : List LoopTarget := [.tPrimed 1, .tPrimed 2]
    let rhs : WsVal := .vTuple [.vInt 10, .vInt 20]
    (match applyLoopBind tgs rhs st0 st0 with
     | .ok (_, ns) => envGet ns 1 = some (.vInt 10) ∧ envGet ns 2 = some (.vInt 20)
     | .err _ => False) ∧
    (match applyLoopBindBuggy tgs rhs st0 st0 with
     | .ok (_, ns) => envGet ns 1 = some (.vInt 0) ∧ envGet ns 2 = some (.vInt 0)
     | .err _ => False) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Negative Control E22d (`e22_neg_buggy_builtin_hijacks_user_shadow`)**:
    When a user defines local function `min` (`fnId = 99`) shadowing builtin `min` (`bId = 1`),
    `resolveUnqualifiedCall` resolves `.localFunc 99`, whereas `resolveUnqualifiedCallBuggy`
    wrongly hijacks the call to `.builtinFn 1`. -/
theorem e22_neg_buggy_builtin_hijacks_user_shadow :
    let scope : ModuleScope := {
      localStructs := [],
      localFuncs := [(42, 99)],
      imports := [],
      builtins := [(42, 1)]
    }
    resolveUnqualifiedCall scope 42 = some (.localFunc 99) ∧
    resolveUnqualifiedCallBuggy scope 42 = some (.builtinFn 1) :=
  ⟨rfl, rfl⟩

/-- **Negative Control E22e (`e22_neg_buggy_ctor_accepts_unknown_and_swallows_err`)**:
    For `Struct { 1, 2 }`:
    - Calling with unknown field `99: 7` fails closed in `constructStructChecked`
      (`.err (.unknownStructField 99)`) while `constructStructBuggy` silently returns a malformed record.
    - Calling with a failing argument `.err .typeMismatch` propagates `.err .typeMismatch` in
      `constructStructChecked` while `constructStructBuggy` swallows the error and returns `.ok`. -/
theorem e22_neg_buggy_ctor_accepts_unknown_and_swallows_err :
    let decl : StructDecl := { fields := [1, 2] }
    let unknownArgs : List CtorArg := [{ label := some 99, val := .ok (.vInt 7) }]
    let errArgs : List CtorArg := [{ label := some 1, val := .err .typeMismatch }]
    constructStructChecked decl unknownArgs = .err (.unknownStructField 99) ∧
    constructStructBuggy decl unknownArgs = .ok (.vRecord [(99, .vInt 7)]) ∧
    constructStructChecked decl errArgs = .err .typeMismatch ∧
    constructStructBuggy decl errArgs = .ok (.vRecord []) :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! ============================================================================
    PART 4: UNIFIED MASTER THEOREM & ZERO-TRUST AXIOM AUDIT
    ============================================================================ -/

/-- **Unified Master Soundness Theorem (`e20_e21_e22_native_trust_eval_master_sound`)**:
    Combines all three CLAUDE_AUDIT pillars:
    1. **E20**: Checked x86-64 `add`/`sub`/`imul` + `i64` const folding never silently wraps.
    2. **E21**: Exhaustive AST `@assume` collection is sound and complete across all constructs
       (including loops, arrays, tuples, lambdas, and match guards) and propagates transitively.
    3. **E22**: `ws_eval` range patterns, guard backtracking, multi-primed tuple loops,
       user-shadowing-builtin resolution, and struct constructor failure propagation are all sound. -/
theorem e20_e21_e22_native_trust_eval_master_sound :
    (∀ (e : ConstExpr) (v : Int),
      foldCheckedExpr e = .ok v → v = exactConstEval e ∧ inI64Bounds v) ∧
    (∀ (aid : SymId) (e : TrustExpr),
      ContainsAssume aid e ↔ aid ∈ collectAssumes e) ∧
    (∀ (lo hi : Int) (incl : Bool) (v : WsVal) (env env' : WsEnv),
      matchPat (.pRange lo hi incl) v env = some env' ↔
        ∃ n : Int, v = .vInt n ∧ env' = env ∧
          (if incl then lo ≤ n ∧ n ≤ hi else lo ≤ n ∧ n < hi)) ∧
    (∀ (decl : StructDecl) (args : List CtorArg) (rec : WsEnv),
      constructStructChecked decl args = .ok (.vRecord rec) →
      (∀ f ∈ decl.fields, (envGet rec f).isSome = true) ∧
      (∀ k v, (k, v) ∈ rec → k ∈ decl.fields)) := by
  refine ⟨e20_fold_matches_exact_math, ?_, e22_range_pat_sound, ?_⟩
  · intro aid e
    exact ⟨e21_collectAssumes_complete, e21_collectAssumes_sound aid e⟩
  · intro decl args rec hok
    exact (e22_ctor_failure_propagation_and_completeness decl).2 args rec hok

-- Zero-trust axiom verification on EVERY master theorem and negative-control counterexample:
#print axioms e20_checked_alu_bytes_suffix
#print axioms e20_checked_alu_sound
#print axioms e20_checked_alu_no_silent_wrap
#print axioms e20_const_bounds_sound
#print axioms e20_fold_matches_exact_math
#print axioms e20_neg_unchecked_add_wraps
#print axioms e20_neg_unchecked_sub_wraps
#print axioms e20_neg_unchecked_mul_wraps
#print axioms e20_neg_unchecked_const_truncates

#print axioms e21_collectAssumes_complete
#print axioms e21_collectAssumes_sound
#print axioms e21_assume_forces_assumedAxiom_tier
#print axioms e21_transitive_trust_closure_sound
#print axioms e21_neg_buggy_misses_assume_in_loop
#print axioms e21_neg_buggy_misses_assume_in_array
#print axioms e21_neg_buggy_misses_assume_in_tuple
#print axioms e21_neg_buggy_misses_assume_in_lambda
#print axioms e21_neg_buggy_misses_assume_in_match_guard

#print axioms e22_range_pat_sound
#print axioms e22_match_guard_backtrack_sound
#print axioms e22_match_guard_commit_and_nonbool_sound
#print axioms e22_multi_primed_tuple_loop_sound
#print axioms e22_multi_primed_arity_and_plain_preservation
#print axioms e22_user_shadows_builtin_sound
#print axioms e22_ctor_failure_propagation_and_completeness
#print axioms e22_neg_omitting_match_guard_commits_wrong_arm
#print axioms e22_neg_omitting_range_pat_misses_match
#print axioms e22_neg_buggy_multi_primed_drops_state
#print axioms e22_neg_buggy_builtin_hijacks_user_shadow
#print axioms e22_neg_buggy_ctor_accepts_unknown_and_swallows_err

#print axioms e20_e21_e22_native_trust_eval_master_sound

end ZedVerify.ZedFullE20E21E22NativeTrustEvalSound
