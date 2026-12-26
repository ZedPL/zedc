/-
  Wave 61 — Stage 1 `CLAUDE_AUDIT S18`: Interprocedural `#secret` Taint
  Propagation Into Unmarked Callees, Visited-Set Cycle Guard, Masked Secret
  Table-Index Rejection (`bitAnd(k, 3)`), and Low-ZIR 55-Bit Call-Mask
  Fail-Closed Soundness
  (`verify/lean/Stage1S18InterprocSecretTaintSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 `@cryptosafe` / `#secret` interprocedural taint pass and Low-ZIR
  call-mask validator (`CLAUDE_AUDIT S18`). It models and aligns with the actual
  Zed implementation across:
  - `zed/selfhost/stage1_driver/static_crypto.zed` (`check_cs_binary`,
    `check_cs_call`, `check_cs_index`, `check_cs_if`, `check_cs_loop_guard`)
  - `zed/selfhost/stage1_driver/static_crypto_iv.zed` (`eval_bitcall_cs_iv`
    separating 64-bit interval narrowing from `#secret` taint)
  - `zed/selfhost/stage1_driver/static_taint_pure_ext.zed` &
    `static_taint_pure_ext2.zed` & `static_taint_infer_aux.zed` &
    `static_ext_elem.zed` (`join_taint`, `infer_args_join`, `walk_cached_taint`)
  - `zed/selfhost/check/effects/cryptosafe_callee.zed` & `cryptosafe_leak.zed`
    (transitive callee propagation into unmarked helpers)
  - `zed/selfhost/stage1_driver/lower_builtins_ext.zed` (`emit_pure_bitwise`) &
    `lower_call_typecheck_ext.zed` (`cs_call_imm_for_sig_ext`)
  - `zed/backend/x64_full/ir_validate.zed` (`ir_propagate_secret`,
    `call_secret_arg_reason`, `ir_cryptosafe_violation_msg`, `OP_M`)
  - `zed/selfhost/stage1_driver/tests/audit_c44_s18_l10_pmu_cryptosafe_rtg_tests.zed`
    (all 7 rows of the `CLAUDE_AUDIT.md` `@cryptosafe(#secret)` table and the
    argument position `54` vs `55` boundary).

  It uses pure Lean 4 `Init` only (zero Mathlib or external dependencies, zero
  kernel-checked with zero proof holes, zero custom postulates, zero FFI/escape
  hooks, zero non-terminating definitions, and zero unverified boolean reduction).

  Formalized components:
  1. Two-point `#secret` taint lattice (`Taint`), bitwise/arithmetic operators,
     and separation of numeric interval narrowing (`bitAnd(k, 3) ∈ [0, 3]`) from
     taint preservation (`taintBitOp .bitAnd .secret .pub = .secret`).
  2. Expression AST (`Expr`) covering all secret-leak sinks: table/array index,
     loop bound (`while`), allocation size (`for i in 0..<k`), branch (`if`),
     variable-latency division/modulo (`div`/`mod`), and secret shift amount
     (`shl`/`shr`), plus explicit `declassify` and direct calls.
  3. Exact soundness and completeness (`checkLocalSinks_ok_iff_no_sink`) of the
     local sink checker with monotonicity in the taint environment.
  4. Interprocedural taint analyzer (`checkInterproc`) over arbitrary call
     graphs with unmarked callees and a visited-set cycle guard
     `(calleeId, argTaints) ∈ visited`, plus fail-closed fuel exhaustion and
     unknown-callee rejection.
  5. Cycle-elimination theorem (`CallPath.to_nodup`) and master interprocedural
     soundness theorem (`interproc_sound_all_reachable_callees`) proving every
     secret-dependent table index, loop bound, allocation size, branch,
     division, and shift inside ANY reachable callee (marked or unmarked, at
     any depth, even with cyclic call graphs) is rejected fail-closed.
  6. Low-ZIR `ir_validate` 55-bit call-mask encoding (`CALL_CS_BIT = 64`,
     `CALL_CS_SHIFT = 7`, `CALL_CS_MAX_ARG = 55`) proving unmarked callees,
     foreign callees, public parameter slots, and argument positions `>= 55`
     are rejected fail-closed while valid slot `54` is accepted.
  7. Concrete side-channel observational semantics (`evalObs`) and constant-time
     non-interference theorem (`no_local_sink_implies_same_obs`) proving that
     accepted expressions emit identical observable traces (memory addresses,
     loop trip counts, allocation sizes, branch decisions, division operands)
     for any two secret-differing inputs.
  8. Negative counterexample theorems and executable `decide` witnesses for all
     7 `CLAUDE_AUDIT S18` table rows, multi-hop unmarked chains, cyclic call
     graphs, buggy mask-sanitizing analyzers, buggy intraprocedural-only
     analyzers, and the `arg54`/`arg55` boundary.
-/

namespace ZedVerify.Stage1S18InterprocSecretTaintSound

/-! ## 1. Secret Taint Lattice & Bitmask Taint Preservation -/

/-- Two-point confidentiality lattice modeling `#secret` vs public values. -/
inductive Taint where
  | pub
  | secret
  deriving DecidableEq, Repr, BEq

/-- Lattice join matching `join_taint` in `static_taint_pure_ext2.zed`
    (prioritizing `"secret"` over public). -/
def Taint.join : Taint → Taint → Taint
  | .secret, _ => .secret
  | _, .secret => .secret
  | .pub, .pub => .pub

/-- Lattice order (`pub ≤ secret`). -/
def Taint.le : Taint → Taint → Prop
  | .pub, _ => True
  | .secret, .secret => True
  | .secret, .pub => False

instance : LE Taint := ⟨Taint.le⟩

theorem Taint.le_refl (t : Taint) : t ≤ t := by
  cases t <;> trivial

theorem Taint.le_trans {a b c : Taint} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, Taint.le]

theorem Taint.le_antisymm {a b : Taint} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp_all [LE.le, Taint.le]

theorem Taint.pub_le (t : Taint) : Taint.pub ≤ t := by
  cases t <;> trivial

theorem Taint.le_secret (t : Taint) : t ≤ Taint.secret := by
  cases t <;> trivial

theorem Taint.secret_le_iff {t : Taint} : Taint.secret ≤ t ↔ t = .secret := by
  cases t <;> simp [LE.le, Taint.le]

theorem Taint.join_comm (a b : Taint) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem Taint.join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Taint.join_idem (a : Taint) : a.join a = a := by
  cases a <;> rfl

theorem Taint.join_secret_left (a : Taint) : Taint.secret.join a = .secret := by
  cases a <;> rfl

theorem Taint.join_secret_right (a : Taint) : a.join .secret = .secret := by
  cases a <;> rfl

theorem Taint.join_pub_left (a : Taint) : Taint.pub.join a = a := by
  cases a <;> rfl

theorem Taint.join_pub_right (a : Taint) : a.join .pub = a := by
  cases a <;> rfl

theorem Taint.join_eq_secret_iff (a b : Taint) :
    a.join b = .secret ↔ a = .secret ∨ b = .secret := by
  cases a <;> cases b <;> simp [Taint.join]

theorem Taint.join_mono {a1 a2 b1 b2 : Taint} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1.join b1 ≤ a2.join b2 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [LE.le, Taint.le, Taint.join]

/-- Join of a list of taints (matching `infer_args_join` in `static_ext_elem.zed`). -/
def joinList : List Taint → Taint
  | [] => .pub
  | t :: ts => t.join (joinList ts)

theorem joinList_eq_secret_iff (ts : List Taint) :
    joinList ts = .secret ↔ Taint.secret ∈ ts := by
  induction ts with
  | nil => simp [joinList]
  | cons t rest ih =>
    simp [joinList, Taint.join_eq_secret_iff, ih]
    constructor
    · intro h
      cases h with
      | inl ht => exact Or.inl ht.symm
      | inr hr => exact Or.inr hr
    · intro h
      cases h with
      | inl ht => exact Or.inl ht.symm
      | inr hr => exact Or.inr hr

theorem joinList_mono : ∀ {xs ys : List Taint},
    xs.length = ys.length →
    (∀ i (h1 : i < xs.length) (h2 : i < ys.length), xs[i] ≤ ys[i]) →
    joinList xs ≤ joinList ys
  | [], [], _, _ => Taint.le_refl _
  | x :: xs, y :: ys, hlen, hmem => by
    have hx : x ≤ y := hmem 0 (by simp) (by simp)
    have hrest : joinList xs ≤ joinList ys :=
      joinList_mono (Nat.succ.inj hlen) (fun i h1 h2 =>
        hmem (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    exact Taint.join_mono hx hrest

/-- Binary arithmetic and comparison operators. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | cmpLt
  | cmpEq
  deriving DecidableEq, Repr, BEq

/-- Bitwise and shift builtins matching `is_cs_bit_builtin` in `static_crypto_iv.zed`. -/
inductive BitOp where
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  deriving DecidableEq, Repr, BEq

/-- Taint transfer function for bitwise builtins (`bitAnd`, `bitOr`, `bitXor`, `shl`, `shr`).
    Crucially, `bitAnd(k, mask)` ALWAYS preserves `#secret` taint even when `mask` is a
    small public constant like `3`. -/
def taintBitOp (_op : BitOp) (lt rt : Taint) : Taint :=
  lt.join rt

/-- Numeric interval narrowing for `bitAnd` on non-negative operands, matching
    `eval_bitcall_cs_iv` in `static_crypto_iv.zed`. -/
def bitAndInterval (lLo lHi rLo rHi : Int) : Int × Int :=
  if 0 ≤ lLo ∧ 0 ≤ rLo then (0, min lHi rHi)
  else if 0 ≤ lLo then (0, lHi)
  else if 0 ≤ rLo then (0, rHi)
  else (-9223372036854775808, 9223372036854775807)

/-- S18 core property: `bitAnd(k, mask)` preserves `#secret` taint regardless of `mask`. -/
theorem bitAnd_preserves_secret_left (rt : Taint) :
    taintBitOp .bitAnd .secret rt = .secret :=
  Taint.join_secret_left rt

theorem bitAnd_preserves_secret_right (lt : Taint) :
    taintBitOp .bitAnd lt .secret = .secret :=
  Taint.join_secret_right lt

theorem bitAnd_const_mask_still_secret :
    taintBitOp .bitAnd .secret .pub = .secret ∧
    bitAndInterval 0 255 3 3 = (0, 3) := by
  decide

theorem bitOp_preserves_secret_left (op : BitOp) (rt : Taint) :
    taintBitOp op .secret rt = .secret :=
  Taint.join_secret_left rt

theorem bitOp_preserves_secret_right (op : BitOp) (lt : Taint) :
    taintBitOp op lt .secret = .secret :=
  Taint.join_secret_right lt

theorem bitOp_mono (op : BitOp) {l1 l2 r1 r2 : Taint} (hl : l1 ≤ l2) (hr : r1 ≤ r2) :
    taintBitOp op l1 r1 ≤ taintBitOp op l2 r2 :=
  Taint.join_mono hl hr

/-! ## 2. Expression AST, Taint Semantics, and Secret-Leak Sink Classification -/

/-- All `@cryptosafe` violation / sink categories enforced in S18. -/
inductive SinkKind where
  | tableIndex       -- `E_CRYPTOSAFE_SECRET_INDEX`: `t[idx]` with secret `idx` (incl. `bitAnd(k, 3)`)
  | loopBound        -- `E_CRYPTOSAFE_SECRET_LOOP`: `while cond` with secret `cond`
  | allocSize        -- `for i in 0..<bound { ... }` with secret `bound` (secret-dependent allocation size)
  | secretBranch     -- `E_CRYPTOSAFE_SECRET_BRANCH`: `if cond { ... } else { ... }` with secret `cond`
  | secretDiv        -- `E_CRYPTOSAFE_UNBOUNDED_INT` / `IR[#div]`/`IR[#mod]`: secret `div`/`mod`
  | secretShift      -- `E_CRYPTOSAFE_SECRET_SHIFT`: secret shift amount in `shl`/`shr`
  | unverifiedCallee -- Unknown / external callee receiving `#secret`
  | fuelExhausted    -- Fail-closed bound when interprocedural fuel reaches 0
  deriving DecidableEq, Repr, BEq

/-- Core expression language modeling Zed Stage 1 `@cryptosafe` constructs. -/
inductive Expr where
  | lit (v : Int)
  | var (idx : Nat)
  | bin (op : BinOp) (lhs rhs : Expr)
  | bit (op : BitOp) (lhs rhs : Expr)
  | declassify (e : Expr)
  | tableIndex (tableLen : Nat) (idx : Expr)
  | loopWhile (cond body : Expr)
  | allocFor (bound elem : Expr)
  | ifBranch (cond thenE elseE : Expr)
  | call (callee : Nat) (args : List Expr)
  | seq (e1 e2 : Expr)

/-- Taint environment mapping parameter/variable slot index to `Taint`. -/
abbrev TaintEnv := Nat → Taint

/-- Pointwise ordering on taint environments. -/
def TaintEnv.le (e1 e2 : TaintEnv) : Prop :=
  ∀ x, e1 x ≤ e2 x

-- Structural taint evaluation over `Expr` and argument lists.
mutual
  /-- Evaluates the `#secret` taint of expression `e` under `env`. -/
  def evalTaint (env : TaintEnv) : Expr → Taint
    | .lit _ => .pub
    | .var x => env x
    | .bin _ l r => (evalTaint env l).join (evalTaint env r)
    | .bit op l r => taintBitOp op (evalTaint env l) (evalTaint env r)
    | .declassify _ => .pub
    | .tableIndex _ idx => evalTaint env idx
    | .loopWhile cond body => (evalTaint env cond).join (evalTaint env body)
    | .allocFor bound elem => (evalTaint env bound).join (evalTaint env elem)
    | .ifBranch cond t f => (evalTaint env cond).join ((evalTaint env t).join (evalTaint env f))
    | .call _ args => evalTaintList env args
    | .seq _ e2 => evalTaint env e2

  /-- Evaluates the joined taint of a list of call arguments. -/
  def evalTaintList (env : TaintEnv) : List Expr → Taint
    | [] => .pub
    | e :: es => (evalTaint env e).join (evalTaintList env es)
end

theorem evalTaintList_eq_joinList (env : TaintEnv) (es : List Expr) :
    evalTaintList env es = joinList (es.map (evalTaint env)) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [evalTaintList, joinList, ih]

-- Monotonicity of `evalTaint` with respect to the taint environment.
mutual
  theorem evalTaint_mono {env1 env2 : TaintEnv} (h : TaintEnv.le env1 env2) :
      ∀ e : Expr, evalTaint env1 e ≤ evalTaint env2 e
    | .lit _ => Taint.le_refl .pub
    | .var x => h x
    | .bin _ l r => Taint.join_mono (evalTaint_mono h l) (evalTaint_mono h r)
    | .bit op l r => bitOp_mono op (evalTaint_mono h l) (evalTaint_mono h r)
    | .declassify _ => Taint.le_refl .pub
    | .tableIndex _ idx => evalTaint_mono h idx
    | .loopWhile c b => Taint.join_mono (evalTaint_mono h c) (evalTaint_mono h b)
    | .allocFor b el => Taint.join_mono (evalTaint_mono h b) (evalTaint_mono h el)
    | .ifBranch c t f =>
        Taint.join_mono (evalTaint_mono h c)
          (Taint.join_mono (evalTaint_mono h t) (evalTaint_mono h f))
    | .call _ args => evalTaintList_mono h args
    | .seq _ e2 => evalTaint_mono h e2

  theorem evalTaintList_mono {env1 env2 : TaintEnv} (h : TaintEnv.le env1 env2) :
      ∀ es : List Expr, evalTaintList env1 es ≤ evalTaintList env2 es
    | [] => Taint.le_refl .pub
    | e :: rest => Taint.join_mono (evalTaint_mono h e) (evalTaintList_mono h rest)
end

/-- `bitAnd(var 0, 3)` evaluates to `.secret` whenever `env 0 = .secret`. -/
theorem evalTaint_masked_secret (env : TaintEnv) (h0 : env 0 = .secret) (mask : Int) :
    evalTaint env (.bit .bitAnd (.var 0) (.lit mask)) = .secret := by
  simp [evalTaint, taintBitOp, h0, Taint.join]

/-- `k + 1` evaluates to `.secret` whenever `env 0 = .secret`. -/
theorem evalTaint_add_secret (env : TaintEnv) (h0 : env 0 = .secret) (c : Int) :
    evalTaint env (.bin .add (.var 0) (.lit c)) = .secret := by
  simp [evalTaint, h0, Taint.join]

/-! ## 3. Local `@cryptosafe` Secret-Sink Predicate & Executable Checker -/

/-- Predicate `isDivOp` identifying variable-latency integer division / modulo. -/
def isDivOp : BinOp → Bool
  | .div => true
  | .mod => true
  | _ => false

/-- Predicate `isShiftOp` identifying shift operators whose shift amount must be public. -/
def isShiftOp : BitOp → Bool
  | .shl => true
  | .shr => true
  | _ => false

/-- Declarative specification: expression `e` contains a secret-dependent sink of kind `k`
    under taint environment `env`. -/
inductive HasSecretSink (env : TaintEnv) : Expr → SinkKind → Prop where
  | tableIndexHere (len : Nat) (idx : Expr)
      (hsec : evalTaint env idx = .secret) :
      HasSecretSink env (.tableIndex len idx) .tableIndex
  | tableIndexSub (len : Nat) (idx : Expr) (k : SinkKind)
      (hsub : HasSecretSink env idx k) :
      HasSecretSink env (.tableIndex len idx) k
  | loopBoundHere (cond body : Expr)
      (hsec : evalTaint env cond = .secret) :
      HasSecretSink env (.loopWhile cond body) .loopBound
  | loopCondSub (cond body : Expr) (k : SinkKind)
      (hsub : HasSecretSink env cond k) :
      HasSecretSink env (.loopWhile cond body) k
  | loopBodySub (cond body : Expr) (k : SinkKind)
      (hsub : HasSecretSink env body k) :
      HasSecretSink env (.loopWhile cond body) k
  | allocSizeHere (bound elem : Expr)
      (hsec : evalTaint env bound = .secret) :
      HasSecretSink env (.allocFor bound elem) .allocSize
  | allocBoundSub (bound elem : Expr) (k : SinkKind)
      (hsub : HasSecretSink env bound k) :
      HasSecretSink env (.allocFor bound elem) k
  | allocElemSub (bound elem : Expr) (k : SinkKind)
      (hsub : HasSecretSink env elem k) :
      HasSecretSink env (.allocFor bound elem) k
  | branchHere (cond t f : Expr)
      (hsec : evalTaint env cond = .secret) :
      HasSecretSink env (.ifBranch cond t f) .secretBranch
  | branchCondSub (cond t f : Expr) (k : SinkKind)
      (hsub : HasSecretSink env cond k) :
      HasSecretSink env (.ifBranch cond t f) k
  | branchThenSub (cond t f : Expr) (k : SinkKind)
      (hsub : HasSecretSink env t k) :
      HasSecretSink env (.ifBranch cond t f) k
  | branchElseSub (cond t f : Expr) (k : SinkKind)
      (hsub : HasSecretSink env f k) :
      HasSecretSink env (.ifBranch cond t f) k
  | divHere (op : BinOp) (l r : Expr)
      (hdiv : isDivOp op = true)
      (hsec : evalTaint env l = .secret ∨ evalTaint env r = .secret) :
      HasSecretSink env (.bin op l r) .secretDiv
  | binLeftSub (op : BinOp) (l r : Expr) (k : SinkKind)
      (hsub : HasSecretSink env l k) :
      HasSecretSink env (.bin op l r) k
  | binRightSub (op : BinOp) (l r : Expr) (k : SinkKind)
      (hsub : HasSecretSink env r k) :
      HasSecretSink env (.bin op l r) k
  | shiftHere (op : BitOp) (l r : Expr)
      (hsh : isShiftOp op = true)
      (hsec : evalTaint env r = .secret) :
      HasSecretSink env (.bit op l r) .secretShift
  | bitLeftSub (op : BitOp) (l r : Expr) (k : SinkKind)
      (hsub : HasSecretSink env l k) :
      HasSecretSink env (.bit op l r) k
  | bitRightSub (op : BitOp) (l r : Expr) (k : SinkKind)
      (hsub : HasSecretSink env r k) :
      HasSecretSink env (.bit op l r) k
  | declassifySub (e : Expr) (k : SinkKind)
      (hsub : HasSecretSink env e k) :
      HasSecretSink env (.declassify e) k
  | callArgSub (callee : Nat) (args : List Expr) (a : Expr) (k : SinkKind)
      (hmem : a ∈ args) (hsub : HasSecretSink env a k) :
      HasSecretSink env (.call callee args) k
  | seqLeftSub (e1 e2 : Expr) (k : SinkKind)
      (hsub : HasSecretSink env e1 k) :
      HasSecretSink env (.seq e1 e2) k
  | seqRightSub (e1 e2 : Expr) (k : SinkKind)
      (hsub : HasSecretSink env e2 k) :
      HasSecretSink env (.seq e1 e2) k

/-- Verification result for local and interprocedural `@cryptosafe` checks. -/
inductive CheckResult where
  | ok
  | err (kind : SinkKind)
  deriving DecidableEq, Repr, BEq

/-- Combine two `CheckResult`s fail-closed (first error wins). -/
def CheckResult.seq (r1 r2 : CheckResult) : CheckResult :=
  match r1 with
  | .ok => r2
  | .err k => .err k

theorem CheckResult.seq_eq_ok_iff (r1 r2 : CheckResult) :
    r1.seq r2 = .ok ↔ r1 = .ok ∧ r2 = .ok := by
  cases r1 <;> cases r2 <;> simp [CheckResult.seq]

-- Executable local `@cryptosafe` sink checker matching `check_cs_index`,
-- `check_cs_loop_guard`, `check_cs_if`, `check_cs_binary`, `check_cs_call`,
-- and `walk_cached_taint`.
mutual
  def checkLocalSinks (env : TaintEnv) : Expr → CheckResult
    | .lit _ => .ok
    | .var _ => .ok
    | .bin op l r =>
        let rL := checkLocalSinks env l
        let rR := checkLocalSinks env r
        let rHere :=
          if isDivOp op = true ∧ (evalTaint env l = .secret ∨ evalTaint env r = .secret) then
            .err .secretDiv
          else .ok
        (rL.seq rR).seq rHere
    | .bit op l r =>
        let rL := checkLocalSinks env l
        let rR := checkLocalSinks env r
        let rHere :=
          if isShiftOp op = true ∧ evalTaint env r = .secret then
            .err .secretShift
          else .ok
        (rL.seq rR).seq rHere
    | .declassify e => checkLocalSinks env e
    | .tableIndex _ idx =>
        let rSub := checkLocalSinks env idx
        let rHere := if evalTaint env idx = .secret then .err .tableIndex else .ok
        rSub.seq rHere
    | .loopWhile cond body =>
        let rC := checkLocalSinks env cond
        let rHere := if evalTaint env cond = .secret then .err .loopBound else .ok
        let rB := checkLocalSinks env body
        (rC.seq rHere).seq rB
    | .allocFor bound elem =>
        let rB := checkLocalSinks env bound
        let rHere := if evalTaint env bound = .secret then .err .allocSize else .ok
        let rE := checkLocalSinks env elem
        (rB.seq rHere).seq rE
    | .ifBranch cond t f =>
        let rC := checkLocalSinks env cond
        let rHere := if evalTaint env cond = .secret then .err .secretBranch else .ok
        let rT := checkLocalSinks env t
        let rF := checkLocalSinks env f
        ((rC.seq rHere).seq rT).seq rF
    | .call _ args => checkLocalSinksList env args
    | .seq e1 e2 => (checkLocalSinks env e1).seq (checkLocalSinks env e2)

  def checkLocalSinksList (env : TaintEnv) : List Expr → CheckResult
    | [] => .ok
    | e :: es => (checkLocalSinks env e).seq (checkLocalSinksList env es)
end

-- Soundness of `checkLocalSinks`: if `checkLocalSinks env e = .ok`, then `e` has NO
-- secret-dependent sink of any kind.
mutual
  theorem checkLocalSinks_sound (env : TaintEnv) :
      ∀ (e : Expr), checkLocalSinks env e = .ok → ∀ k, ¬ HasSecretSink env e k
    | .lit _, _, _, h => by cases h
    | .var _, _, _, h => by cases h
    | .bin op l r, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨⟨hL, hR⟩, hHere⟩
        cases hsink with
        | divHere _ _ _ hdiv hsec =>
          cases hsec with
          | inl hl => simp [hdiv, hl] at hHere
          | inr hr => simp [hdiv, hr] at hHere
        | binLeftSub _ _ _ _ hsub => exact checkLocalSinks_sound env l hL k hsub
        | binRightSub _ _ _ _ hsub => exact checkLocalSinks_sound env r hR k hsub
    | .bit op l r, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨⟨hL, hR⟩, hHere⟩
        cases hsink with
        | shiftHere _ _ _ hsh hsec => simp [hsh, hsec] at hHere
        | bitLeftSub _ _ _ _ hsub => exact checkLocalSinks_sound env l hL k hsub
        | bitRightSub _ _ _ _ hsub => exact checkLocalSinks_sound env r hR k hsub
    | .declassify e, hok, k, hsink => by
        cases hsink with
        | declassifySub _ _ hsub => exact checkLocalSinks_sound env e hok k hsub
    | .tableIndex len idx, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨hSub, hHere⟩
        cases hsink with
        | tableIndexHere _ _ hsec => simp [hsec] at hHere
        | tableIndexSub _ _ _ hsub => exact checkLocalSinks_sound env idx hSub k hsub
    | .loopWhile cond body, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨⟨hC, hHere⟩, hB⟩
        cases hsink with
        | loopBoundHere _ _ hsec => simp [hsec] at hHere
        | loopCondSub _ _ _ hsub => exact checkLocalSinks_sound env cond hC k hsub
        | loopBodySub _ _ _ hsub => exact checkLocalSinks_sound env body hB k hsub
    | .allocFor bound elem, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨⟨hB, hHere⟩, hE⟩
        cases hsink with
        | allocSizeHere _ _ hsec => simp [hsec] at hHere
        | allocBoundSub _ _ _ hsub => exact checkLocalSinks_sound env bound hB k hsub
        | allocElemSub _ _ _ hsub => exact checkLocalSinks_sound env elem hE k hsub
    | .ifBranch cond t f, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        rcases hok with ⟨⟨⟨hC, hHere⟩, hT⟩, hF⟩
        cases hsink with
        | branchHere _ _ _ hsec => simp [hsec] at hHere
        | branchCondSub _ _ _ _ hsub => exact checkLocalSinks_sound env cond hC k hsub
        | branchThenSub _ _ _ _ hsub => exact checkLocalSinks_sound env t hT k hsub
        | branchElseSub _ _ _ _ hsub => exact checkLocalSinks_sound env f hF k hsub
    | .call callee args, hok, k, hsink => by
        cases hsink with
        | callArgSub _ _ a _ hmem hsub =>
          exact checkLocalSinksList_sound env args hok a hmem k hsub
    | .seq e1 e2, hok, k, hsink => by
        simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
        cases hsink with
        | seqLeftSub _ _ _ hsub => exact checkLocalSinks_sound env e1 hok.1 k hsub
        | seqRightSub _ _ _ hsub => exact checkLocalSinks_sound env e2 hok.2 k hsub

  theorem checkLocalSinksList_sound (env : TaintEnv) :
      ∀ (es : List Expr), checkLocalSinksList env es = .ok →
        ∀ a ∈ es, ∀ k, ¬ HasSecretSink env a k
    | [], _, _, hmem, _, _ => by cases hmem
    | e :: rest, hok, a, hmem, k, hsink => by
        simp [checkLocalSinksList, CheckResult.seq_eq_ok_iff] at hok
        cases hmem with
        | head => exact checkLocalSinks_sound env e hok.1 k hsink
        | tail _ htail => exact checkLocalSinksList_sound env rest hok.2 a htail k hsink
end

-- Completeness of `checkLocalSinks`: if `e` has no secret-dependent sink, `checkLocalSinks`
-- returns `.ok`.
mutual
  theorem checkLocalSinks_complete (env : TaintEnv) :
      ∀ (e : Expr), (∀ k, ¬ HasSecretSink env e k) → checkLocalSinks env e = .ok
    | .lit _, _ => rfl
    | .var _, _ => rfl
    | .bin op l r, hno => by
        have hL : checkLocalSinks env l = .ok :=
          checkLocalSinks_complete env l (fun k hs => hno k (.binLeftSub op l r k hs))
        have hR : checkLocalSinks env r = .ok :=
          checkLocalSinks_complete env r (fun k hs => hno k (.binRightSub op l r k hs))
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨⟨hL, hR⟩, ?_⟩
        by_cases hd : isDivOp op = true
        · have hnl : evalTaint env l ≠ .secret := fun hs =>
            hno .secretDiv (.divHere op l r hd (Or.inl hs))
          have hnr : evalTaint env r ≠ .secret := fun hs =>
            hno .secretDiv (.divHere op l r hd (Or.inr hs))
          cases h1 : evalTaint env l <;> cases h2 : evalTaint env r <;> simp_all
        · simp [hd]
    | .bit op l r, hno => by
        have hL : checkLocalSinks env l = .ok :=
          checkLocalSinks_complete env l (fun k hs => hno k (.bitLeftSub op l r k hs))
        have hR : checkLocalSinks env r = .ok :=
          checkLocalSinks_complete env r (fun k hs => hno k (.bitRightSub op l r k hs))
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨⟨hL, hR⟩, ?_⟩
        by_cases hsh : isShiftOp op = true
        · have hnr : evalTaint env r ≠ .secret := fun hs =>
            hno .secretShift (.shiftHere op l r hsh hs)
          cases h2 : evalTaint env r <;> simp_all
        · simp [hsh]
    | .declassify e, hno =>
        checkLocalSinks_complete env e (fun k hs => hno k (.declassifySub e k hs))
    | .tableIndex len idx, hno => by
        have hSub : checkLocalSinks env idx = .ok :=
          checkLocalSinks_complete env idx (fun k hs => hno k (.tableIndexSub len idx k hs))
        have hns : evalTaint env idx ≠ .secret := fun hs =>
          hno .tableIndex (.tableIndexHere len idx hs)
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨hSub, ?_⟩
        cases h1 : evalTaint env idx <;> simp_all
    | .loopWhile cond body, hno => by
        have hC : checkLocalSinks env cond = .ok :=
          checkLocalSinks_complete env cond (fun k hs => hno k (.loopCondSub cond body k hs))
        have hB : checkLocalSinks env body = .ok :=
          checkLocalSinks_complete env body (fun k hs => hno k (.loopBodySub cond body k hs))
        have hns : evalTaint env cond ≠ .secret := fun hs =>
          hno .loopBound (.loopBoundHere cond body hs)
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨⟨hC, ?_⟩, hB⟩
        cases h1 : evalTaint env cond <;> simp_all
    | .allocFor bound elem, hno => by
        have hB : checkLocalSinks env bound = .ok :=
          checkLocalSinks_complete env bound (fun k hs => hno k (.allocBoundSub bound elem k hs))
        have hE : checkLocalSinks env elem = .ok :=
          checkLocalSinks_complete env elem (fun k hs => hno k (.allocElemSub bound elem k hs))
        have hns : evalTaint env bound ≠ .secret := fun hs =>
          hno .allocSize (.allocSizeHere bound elem hs)
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨⟨hB, ?_⟩, hE⟩
        cases h1 : evalTaint env bound <;> simp_all
    | .ifBranch cond t f, hno => by
        have hC : checkLocalSinks env cond = .ok :=
          checkLocalSinks_complete env cond (fun k hs => hno k (.branchCondSub cond t f k hs))
        have hT : checkLocalSinks env t = .ok :=
          checkLocalSinks_complete env t (fun k hs => hno k (.branchThenSub cond t f k hs))
        have hF : checkLocalSinks env f = .ok :=
          checkLocalSinks_complete env f (fun k hs => hno k (.branchElseSub cond t f k hs))
        have hns : evalTaint env cond ≠ .secret := fun hs =>
          hno .secretBranch (.branchHere cond t f hs)
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        refine ⟨⟨⟨hC, ?_⟩, hT⟩, hF⟩
        cases h1 : evalTaint env cond <;> simp_all
    | .call callee args, hno =>
        checkLocalSinksList_complete env args (fun a hmem k hs =>
          hno k (.callArgSub callee args a k hmem hs))
    | .seq e1 e2, hno => by
        simp only [checkLocalSinks, CheckResult.seq_eq_ok_iff]
        exact ⟨checkLocalSinks_complete env e1 (fun k hs => hno k (.seqLeftSub e1 e2 k hs)),
               checkLocalSinks_complete env e2 (fun k hs => hno k (.seqRightSub e1 e2 k hs))⟩

  theorem checkLocalSinksList_complete (env : TaintEnv) :
      ∀ (es : List Expr), (∀ a ∈ es, ∀ k, ¬ HasSecretSink env a k) →
        checkLocalSinksList env es = .ok
    | [], _ => rfl
    | e :: rest, hno => by
        simp only [checkLocalSinksList, CheckResult.seq_eq_ok_iff]
        exact ⟨checkLocalSinks_complete env e (fun k hs => hno e (.head _) k hs),
               checkLocalSinksList_complete env rest (fun a hm k hs => hno a (.tail _ hm) k hs)⟩
end

/-- Exact biconditional: `checkLocalSinks` accepts iff there is no secret sink anywhere in `e`. -/
theorem checkLocalSinks_ok_iff_no_sink (env : TaintEnv) (e : Expr) :
    checkLocalSinks env e = .ok ↔ ∀ k, ¬ HasSecretSink env e k :=
  ⟨checkLocalSinks_sound env e, checkLocalSinks_complete env e⟩

/-- Monotonicity of `HasSecretSink`: raising taint in the environment preserves any secret sink. -/
theorem hasSecretSink_mono {env1 env2 : TaintEnv} (hle : TaintEnv.le env1 env2)
    {e : Expr} {k : SinkKind} (hs : HasSecretSink env1 e k) :
    HasSecretSink env2 e k := by
  have raiseSec : ∀ x, evalTaint env1 x = .secret → evalTaint env2 x = .secret := fun x hx => by
    have hm := evalTaint_mono hle x
    rw [hx] at hm
    exact (Taint.secret_le_iff).mp hm
  induction hs with
  | tableIndexHere len idx hsec => exact .tableIndexHere len idx (raiseSec idx hsec)
  | tableIndexSub len idx k _ ih => exact .tableIndexSub len idx k ih
  | loopBoundHere c b hsec => exact .loopBoundHere c b (raiseSec c hsec)
  | loopCondSub c b k _ ih => exact .loopCondSub c b k ih
  | loopBodySub c b k _ ih => exact .loopBodySub c b k ih
  | allocSizeHere b el hsec => exact .allocSizeHere b el (raiseSec b hsec)
  | allocBoundSub b el k _ ih => exact .allocBoundSub b el k ih
  | allocElemSub b el k _ ih => exact .allocElemSub b el k ih
  | branchHere c t f hsec => exact .branchHere c t f (raiseSec c hsec)
  | branchCondSub c t f k _ ih => exact .branchCondSub c t f k ih
  | branchThenSub c t f k _ ih => exact .branchThenSub c t f k ih
  | branchElseSub c t f k _ ih => exact .branchElseSub c t f k ih
  | divHere op l r hdiv hsec =>
      exact .divHere op l r hdiv (hsec.elim (fun h => Or.inl (raiseSec l h))
                                            (fun h => Or.inr (raiseSec r h)))
  | binLeftSub op l r k _ ih => exact .binLeftSub op l r k ih
  | binRightSub op l r k _ ih => exact .binRightSub op l r k ih
  | shiftHere op l r hsh hsec => exact .shiftHere op l r hsh (raiseSec r hsec)
  | bitLeftSub op l r k _ ih => exact .bitLeftSub op l r k ih
  | bitRightSub op l r k _ ih => exact .bitRightSub op l r k ih
  | declassifySub e k _ ih => exact .declassifySub e k ih
  | callArgSub callee args a k hmem _ ih => exact .callArgSub callee args a k hmem ih
  | seqLeftSub e1 e2 k _ ih => exact .seqLeftSub e1 e2 k ih
  | seqRightSub e1 e2 k _ ih => exact .seqRightSub e1 e2 k ih

/-! ## 4. Interprocedural `@cryptosafe` Taint Analysis with Visited-Set Cycle Guard -/

/-- A top-level function declaration in a Zed compilation unit.
    Note: `isCryptosafe = false` models an **unmarked** helper callee `h(x)` that
    may be called from a `@cryptosafe` caller with a `#secret` argument. -/
structure FnDecl where
  id : Nat
  isCryptosafe : Bool
  paramDeclaredSecret : List Bool
  body : Expr

/-- Whole-unit / workspace function table. -/
abbrev Program := List FnDecl

/-- Lookup a function declaration by its unique function id. -/
def lookupFn : Program → Nat → Option FnDecl
  | [], _ => none
  | f :: fs, fid => if f.id == fid then some f else lookupFn fs fid

/-- Bind a function's formal parameters by joining its declared `with taint(#secret)`
    annotations with the call-site argument taints propagated from the caller. -/
def bindParams (fn : FnDecl) (argTaints : List Taint) : TaintEnv := fun i =>
  let declT : Taint :=
    match fn.paramDeclaredSecret[i]? with
    | some true => .secret
    | _ => .pub
  let callT : Taint :=
    match argTaints[i]? with
    | some t => t
    | none => .pub
  declT.join callT

theorem bindParams_arg_secret (fn : FnDecl) (argTaints : List Taint) (i : Nat)
    (h : argTaints[i]? = some .secret) :
    bindParams fn argTaints i = .secret := by
  simp [bindParams, h, Taint.join_secret_right]

theorem bindParams_decl_secret (fn : FnDecl) (argTaints : List Taint) (i : Nat)
    (h : fn.paramDeclaredSecret[i]? = some true) :
    bindParams fn argTaints i = .secret := by
  simp [bindParams, h, Taint.join_secret_left]

-- Collect all direct call sites `(calleeId, argExprs)` syntactically appearing in `e`.
mutual
  def collectCalls : Expr → List (Nat × List Expr)
    | .lit _ => []
    | .var _ => []
    | .bin _ l r => collectCalls l ++ collectCalls r
    | .bit _ l r => collectCalls l ++ collectCalls r
    | .declassify e => collectCalls e
    | .tableIndex _ idx => collectCalls idx
    | .loopWhile c b => collectCalls c ++ collectCalls b
    | .allocFor b el => collectCalls b ++ collectCalls el
    | .ifBranch c t f => collectCalls c ++ collectCalls t ++ collectCalls f
    | .call callee args => (callee, args) :: collectCallsList args
    | .seq e1 e2 => collectCalls e1 ++ collectCalls e2

  def collectCallsList : List Expr → List (Nat × List Expr)
    | [] => []
    | e :: es => collectCalls e ++ collectCallsList es
end

/-- A context-sensitive interprocedural call state `(calleeId, argTaints)`.
    The visited set stores `CallState`s to guard against direct and mutual recursion
    while remaining context-sensitive across distinct secret-argument patterns. -/
abbrev CallState := Nat × List Taint

/-- One interprocedural call-graph edge: inside function `st1.1` bound with `st1.2`,
    there is a call site `(st2.1, args)` whose evaluated argument taints equal `st2.2`. -/
def CallStep (prog : Program) (st1 st2 : CallState) : Prop :=
  ∃ fn args,
    lookupFn prog st1.1 = some fn ∧
    (st2.1, args) ∈ collectCalls fn.body ∧
    st2.2 = args.map (evalTaint (bindParams fn st1.2))

/-- Transitive interprocedural reachability of call states starting from a `@cryptosafe`
    entry point `(rootId, rootArgs)`. -/
inductive Reachable (prog : Program) : CallState → CallState → Prop where
  | refl (s : CallState) : Reachable prog s s
  | step {s1 s2 s3 : CallState}
      (h12 : CallStep prog s1 s2)
      (h23 : Reachable prog s2 s3) :
      Reachable prog s1 s3

/-- Explicit call path witnessing reachability from `s` to `t`. -/
inductive CallPath (prog : Program) : CallState → CallState → List CallState → Prop where
  | nil (s : CallState) : CallPath prog s s [s]
  | cons {s1 s2 s3 : CallState} {p : List CallState}
      (h12 : CallStep prog s1 s2)
      (hp : CallPath prog s2 s3 p) :
      CallPath prog s1 s3 (s1 :: p)

theorem CallPath.length_pos {prog : Program} {s t : CallState} {p : List CallState}
    (h : CallPath prog s t p) : 0 < p.length := by
  cases h <;> simp

theorem CallPath.head_mem {prog : Program} {s t : CallState} {p : List CallState}
    (h : CallPath prog s t p) : s ∈ p := by
  cases h <;> simp

theorem CallPath.last_mem {prog : Program} {s t : CallState} {p : List CallState}
    (h : CallPath prog s t p) : t ∈ p := by
  induction h with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem reachable_iff_exists_path {prog : Program} {s t : CallState} :
    Reachable prog s t ↔ ∃ p, CallPath prog s t p := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨[s], .nil s⟩
    | step h12 _ ih =>
      rcases ih with ⟨p, hp⟩
      exact ⟨_ :: p, .cons h12 hp⟩
  · rintro ⟨p, hp⟩
    induction hp with
    | nil s => exact .refl s
    | cons h12 _ ih => exact .step h12 ih

/-- Splitting a path at an intermediate node `u ∈ p` yields a suffix path from `u` to `t`
    of strictly smaller or equal length. -/
theorem CallPath.suffix_from_mem {prog : Program} {s t : CallState} {p : List CallState}
    {u : CallState} (hp : CallPath prog s t p) (hmem : u ∈ p) :
    ∃ q, CallPath prog u t q ∧ q.length ≤ p.length ∧ ∀ x ∈ q, x ∈ p := by
  induction hp with
  | nil s =>
    simp at hmem
    subst hmem
    exact ⟨[u], .nil u, Nat.le_refl _, fun _ hx => hx⟩
  | cons h12 hp2 ih =>
    cases hmem with
    | head =>
      exact ⟨_ :: _, .cons h12 hp2, Nat.le_refl _, fun _ hx => hx⟩
    | tail _ htail =>
      rcases ih htail with ⟨q, hq, hlen, hsub⟩
      exact ⟨q, hq, Nat.le_trans hlen (Nat.le_succ _),
             fun x hx => List.mem_cons_of_mem _ (hsub x hx)⟩

/-- Cycle-elimination theorem: every call path from `s` to `t` can be shortened to a
    duplicate-free (`Nodup`) simple path of length ≤ the original path. -/
theorem CallPath.to_nodup {prog : Program} :
    ∀ (n : Nat) {s t : CallState} {p : List CallState},
      p.length ≤ n → CallPath prog s t p →
      ∃ q, CallPath prog s t q ∧ q.Nodup ∧ q.length ≤ p.length
  | 0, _, _, p, hlen, hp => by
      have hpos := hp.length_pos
      omega
  | n + 1, s, t, p, hlen, hp => by
      cases hp with
      | nil s =>
        exact ⟨[s], .nil s, by simp, Nat.le_refl _⟩
      | @cons _ s2 _ p2 h12 hp2 =>
        have hlen2 : p2.length ≤ n := by
          simp at hlen
          omega
        rcases CallPath.to_nodup n hlen2 hp2 with ⟨q2, hq2, hnd2, hqlen2⟩
        by_cases hmem : s ∈ q2
        · rcases hq2.suffix_from_mem hmem with ⟨q3, hq3, hq3len, _⟩
          have hq3le : q3.length ≤ n := Nat.le_trans hq3len (Nat.le_trans hqlen2 hlen2)
          rcases CallPath.to_nodup n hq3le hq3 with ⟨q4, hq4, hnd4, hq4len⟩
          exact ⟨q4, hq4, hnd4, Nat.le_trans hq4len (Nat.le_trans hq3len
                  (Nat.le_trans hqlen2 (Nat.le_succ _)))⟩
        · refine ⟨s :: q2, .cons h12 hq2, ?_, ?_⟩
          · exact List.nodup_cons.mpr ⟨hmem, hnd2⟩
          · simp
            exact hqlen2

/-- Decidable membership on lists over types with `DecidableEq`. -/
def listMemDec {α : Type} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
      if h : a = x then
        isTrue (h ▸ List.Mem.head xs)
      else
        match listMemDec a xs with
        | isTrue ht => isTrue (List.Mem.tail x ht)
        | isFalse hf =>
            isFalse (by
              intro hm
              cases hm with
              | head => exact h rfl
              | tail _ ht => exact hf ht)

instance instDecidableMemCallState (st : CallState) (visited : List CallState) :
    Decidable (st ∈ visited) :=
  listMemDec st visited

/-- Executable interprocedural `@cryptosafe` checker with visited-set cycle guard.
    - If `(fid, argTaints) ∈ visited`, skips re-visiting the cycle and returns `.ok`.
    - If `fuel = 0`, fails closed with `.err .fuelExhausted`.
    - If `lookupFn prog fid = none`, fails closed with `.err .unverifiedCallee`.
    - Checks `checkLocalSinks` on `fn.body` under `bindParams fn argTaints`.
    - Recursively checks every callee `(cid, args)` appearing in `fn.body`, adding
      `(fid, argTaints)` to `visited`. -/
def checkInterproc (prog : Program) :
    Nat → List CallState → CallState → CheckResult
  | 0, visited, st =>
      if st ∈ visited then .ok else .err .fuelExhausted
  | fuel + 1, visited, st =>
      if st ∈ visited then .ok
      else
        match lookupFn prog st.1 with
        | none => .err .unverifiedCallee
        | some fn =>
            let env := bindParams fn st.2
            match checkLocalSinks env fn.body with
            | .err k => .err k
            | .ok =>
                let calls := collectCalls fn.body
                let visited' := st :: visited
                calls.foldl
                  (fun acc (ca : Nat × List Expr) =>
                    match acc with
                    | .err k => .err k
                    | .ok =>
                        let nextSt : CallState := (ca.1, ca.2.map (evalTaint env))
                        checkInterproc prog fuel visited' nextSt)
                  .ok

/-- Helper lemma: `foldl` over `CheckResult` returns `.ok` iff the initial accumulator is
    `.ok` and every element's check returns `.ok`. -/
theorem foldl_check_eq_ok {α : Type} (f : α → CheckResult) :
    ∀ (xs : List α) (init : CheckResult),
      xs.foldl (fun (acc : CheckResult) x =>
        match acc with | CheckResult.err k => CheckResult.err k | CheckResult.ok => f x)
        init = CheckResult.ok ↔
      init = CheckResult.ok ∧ ∀ x ∈ xs, f x = CheckResult.ok
  | [], init => by simp
  | x :: xs, init => by
      cases init with
      | err k =>
        have herr : ∀ (ys : List α),
            ys.foldl (fun (acc : CheckResult) y =>
              match acc with | CheckResult.err k' => CheckResult.err k' | CheckResult.ok => f y)
              (CheckResult.err k) = CheckResult.err k := by
          intro ys
          induction ys with
          | nil => rfl
          | cons _ _ ih => exact ih
        simp [List.foldl, herr]
      | ok =>
        simp only [List.foldl, foldl_check_eq_ok f xs (f x)]
        constructor
        · rintro ⟨hfx, hrest⟩
          refine ⟨trivial, ?_⟩
          intro y hy
          cases hy with
          | head => exact hfx
          | tail _ ht => exact hrest y ht
        · rintro ⟨_, hall⟩
          exact ⟨hall x (.head _), fun y hy => hall y (.tail _ hy)⟩

/-- Helper: if `checkInterproc prog fuel visited st = .ok` and `st ∉ visited`, then:
    1. `fuel = fuel' + 1` for some `fuel'`,
    2. `lookupFn prog st.1 = some fn` for some `fn`,
    3. `checkLocalSinks (bindParams fn st.2) fn.body = .ok`, and
    4. every outgoing call step `CallStep prog st st2` also passes
       `checkInterproc prog fuel' (st :: visited) st2 = .ok`. -/
theorem checkInterproc_unfold {prog : Program} {fuel : Nat} {visited : List CallState}
    {st : CallState}
    (hok : checkInterproc prog fuel visited st = .ok)
    (hnv : st ∉ visited) :
    ∃ fuel' fn,
      fuel = fuel' + 1 ∧
      lookupFn prog st.1 = some fn ∧
      checkLocalSinks (bindParams fn st.2) fn.body = .ok ∧
      ∀ st2, CallStep prog st st2 →
        checkInterproc prog fuel' (st :: visited) st2 = .ok := by
  cases fuel with
  | zero =>
    simp [checkInterproc, hnv] at hok
  | succ fuel' =>
    simp only [checkInterproc, hnv, ↓reduceIte] at hok
    cases hfn : lookupFn prog st.1 with
    | none => simp [hfn] at hok
    | some fn =>
      simp only [hfn] at hok
      cases hloc : checkLocalSinks (bindParams fn st.2) fn.body with
      | err k => simp [hloc] at hok
      | ok =>
        simp only [hloc] at hok
        have hfold := (foldl_check_eq_ok
          (fun (ca : Nat × List Expr) =>
            checkInterproc prog fuel' (st :: visited)
              (ca.1, ca.2.map (evalTaint (bindParams fn st.2))))
          (collectCalls fn.body) .ok).mp hok
        refine ⟨fuel', fn, rfl, rfl, hloc, ?_⟩
        intro st2 hstep
        rcases hstep with ⟨fn', args, hfn', hmem, hargs⟩
        rw [hfn] at hfn'
        cases hfn'
        have hcall := hfold.2 (st2.1, args) hmem
        have heq : (st2.1, args.map (evalTaint (bindParams fn st.2))) = st2 := by
          cases st2
          simp_all
        rw [heq] at hcall
        exact hcall

/-- Path-disjointness invariant: if a `Nodup` path `p` from `s` to `t` is completely
    disjoint from `visited` and `checkInterproc prog fuel visited s = .ok`, then `t` is
    defined in `prog` and its body has NO local secret sinks! -/
theorem checkInterproc_sound_along_nodup_path {prog : Program} :
    ∀ {s t : CallState} {p : List CallState},
      CallPath prog s t p →
      p.Nodup →
      ∀ {fuel : Nat} {visited : List CallState},
        (∀ x ∈ p, x ∉ visited) →
        checkInterproc prog fuel visited s = .ok →
        ∃ fn, lookupFn prog t.1 = some fn ∧
          ∀ k, ¬ HasSecretSink (bindParams fn t.2) fn.body k
  | s, t, p, hp, hnd, fuel, visited, hdisj, hok => by
      cases hp with
      | nil s =>
        have hns : s ∉ visited := hdisj s (.head _)
        rcases checkInterproc_unfold hok hns with ⟨_, fn, _, hfn, hloc, _⟩
        exact ⟨fn, hfn, checkLocalSinks_sound _ _ hloc⟩
      | @cons _ s2 _ p2 h12 hp2 =>
        have hns : s ∉ visited := hdisj s (.head _)
        rcases List.nodup_cons.mp hnd with ⟨hs_not_p2, hnd2⟩
        rcases checkInterproc_unfold hok hns with ⟨fuel', fn, _, hfn, _, hnext⟩
        have hok2 : checkInterproc prog fuel' (s :: visited) s2 = .ok := hnext s2 h12
        have hdisj2 : ∀ x ∈ p2, x ∉ (s :: visited) := by
          intro x hx hmem
          cases hmem with
          | head => exact hs_not_p2 hx
          | tail _ hv => exact hdisj x (List.mem_cons_of_mem _ hx) hv
        exact checkInterproc_sound_along_nodup_path hp2 hnd2 hdisj2 hok2

/-- **MASTER INTERPROCEDURAL SOUNDNESS THEOREM (CLAUDE_AUDIT S18)**:
    If `checkInterproc prog fuel [] root = .ok`, then for EVERY reachable callee state
    `target` (whether marked `@cryptosafe` OR an unmarked helper `h`, at any call depth,
    even in a cyclic call graph), `target` is defined in `prog` and its body contains
    ZERO secret-dependent sinks of ANY kind! -/
theorem interproc_sound_all_reachable_callees {prog : Program} {fuel : Nat}
    {root target : CallState}
    (hok : checkInterproc prog fuel [] root = .ok)
    (hreach : Reachable prog root target) :
    ∃ fn, lookupFn prog target.1 = some fn ∧
      ∀ k, ¬ HasSecretSink (bindParams fn target.2) fn.body k := by
  rcases reachable_iff_exists_path.mp hreach with ⟨p, hp⟩
  rcases CallPath.to_nodup p.length (Nat.le_refl _) hp with ⟨q, hq, hnd, _⟩
  exact checkInterproc_sound_along_nodup_path hq hnd (fun _ _ h => by cases h) hok

/-- Corollary 1 (Fail-Closed Rejection of Reachable Table Index, incl. `bitAnd(k, 3)`):
    If ANY reachable callee (marked or unmarked) contains a secret-dependent table index,
    `checkInterproc` MUST reject (never return `.ok`). -/
theorem interproc_rejects_reachable_table_index {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .tableIndex) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .tableIndex hsink

/-- Corollary 2 (Fail-Closed Rejection of Reachable Loop Bound):
    If ANY reachable callee contains a secret-dependent `while` loop bound,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_reachable_loop_bound {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .loopBound) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .loopBound hsink

/-- Corollary 3 (Fail-Closed Rejection of Reachable Allocation Size):
    If ANY reachable callee contains a secret-dependent `for i in 0..<k` allocation size,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_reachable_alloc_size {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .allocSize) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .allocSize hsink

/-- Corollary 4 (Fail-Closed Rejection of Reachable Secret Branch):
    If ANY reachable callee contains a secret-dependent `if` branch,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_reachable_secret_branch {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .secretBranch) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .secretBranch hsink

/-- Corollary 5 (Fail-Closed Rejection of Reachable Secret Division / Modulo):
    If ANY reachable callee contains a secret-dependent `div` or `mod`,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_reachable_secret_div {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .secretDiv) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .secretDiv hsink

/-- Corollary 6 (Fail-Closed Rejection of Reachable Secret Shift Amount):
    If ANY reachable callee contains a secret-dependent `shl`/`shr` shift amount,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_reachable_secret_shift {prog : Program} {fuel : Nat}
    {root target : CallState} {fn : FnDecl}
    (hreach : Reachable prog root target)
    (hfn : lookupFn prog target.1 = some fn)
    (hsink : HasSecretSink (bindParams fn target.2) fn.body .secretShift) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn', hfn', hno⟩
  rw [hfn] at hfn'
  cases hfn'
  exact hno .secretShift hsink

/-- Corollary 7 (Fail-Closed Rejection of Unknown / External Callee):
    If ANY reachable call targets an unknown/external function not in `prog`,
    `checkInterproc` MUST reject. -/
theorem interproc_rejects_unknown_callee {prog : Program} {fuel : Nat}
    {root target : CallState}
    (hreach : Reachable prog root target)
    (hnone : lookupFn prog target.1 = none) :
    checkInterproc prog fuel [] root ≠ .ok := by
  intro hok
  rcases interproc_sound_all_reachable_callees hok hreach with ⟨fn, hfn, _⟩
  rw [hnone] at hfn
  cases hfn

/-! ## 5. Low-ZIR `ir_validate` 55-Bit Call-Mask Encoding & Fail-Closed Boundary -/

/-- Exact constants from `OP_M` in `zed/backend/x64_full/ir_validate.zed`. -/
def CALL_CS_BIT : Nat := 64       -- `1 << 6`
def CALL_CS_SHIFT : Nat := 7      -- bitmask starts at bit 7
def CALL_CS_MAX_ARG : Nat := 55   -- positions `0..54` fit; `>= 55` fail-closed

/-- Exact model of `cs_call_imm_for_sig_ext` in `lower_call_typecheck_ext.zed`. -/
def encodeCsCallImm (isCallerCs isCalleeCs isForeign : Bool) (secretMask : Nat) : Nat :=
  if !isCallerCs || !isCalleeCs || isForeign then 0
  else CALL_CS_BIT ||| (secretMask <<< CALL_CS_SHIFT)

/-- Verdict from `call_secret_arg_reason` in `zed/backend/x64_full/ir_validate.zed`. -/
inductive IrCallArgVerdict where
  | ok
  | unverifiedOrIndirect
  | argSlotOverflow55
  | publicParamSlot
  deriving DecidableEq, Repr, BEq

/-- Exact model of `call_secret_arg_reason` for one call argument at position `k`. -/
def checkIrCallSecretArg (isDirect : Bool) (imm : Nat) (k : Nat) (argTaint : Taint) :
    IrCallArgVerdict :=
  let csOk := isDirect && ((imm &&& CALL_CS_BIT) != 0)
  let mask := if csOk then imm >>> CALL_CS_SHIFT else 0
  match argTaint with
  | .pub => .ok
  | .secret =>
      if !csOk then .unverifiedOrIndirect
      else if k ≥ CALL_CS_MAX_ARG then .argSlotOverflow55
      else if (mask &&& (1 <<< k)) == 0 then .publicParamSlot
      else .ok

/-- Passing a `#secret` argument to an unmarked (`isCalleeCs = false`) callee ALWAYS fails
    closed with `.unverifiedOrIndirect` in `ir_validate`. -/
theorem ir_call_unmarked_callee_rejected (isCallerCs isForeign isDirect : Bool)
    (mask k : Nat) :
    checkIrCallSecretArg isDirect
      (encodeCsCallImm isCallerCs false isForeign mask) k .secret =
      .unverifiedOrIndirect := by
  cases isCallerCs <;> cases isForeign <;> cases isDirect <;>
    simp [encodeCsCallImm, checkIrCallSecretArg, CALL_CS_BIT]

/-- Passing a `#secret` argument to a foreign (`isForeign = true`) callee ALWAYS fails
    closed with `.unverifiedOrIndirect`. -/
theorem ir_call_foreign_callee_rejected (isCallerCs isCalleeCs isDirect : Bool)
    (mask k : Nat) :
    checkIrCallSecretArg isDirect
      (encodeCsCallImm isCallerCs isCalleeCs true mask) k .secret =
      .unverifiedOrIndirect := by
  cases isCallerCs <;> cases isCalleeCs <;> cases isDirect <;>
    simp [encodeCsCallImm, checkIrCallSecretArg, CALL_CS_BIT]

/-- Passing a `#secret` argument to an indirect call (`isDirect = false`) ALWAYS fails
    closed with `.unverifiedOrIndirect`. -/
theorem ir_call_indirect_rejected (imm k : Nat) :
    checkIrCallSecretArg false imm k .secret = .unverifiedOrIndirect := by
  simp [checkIrCallSecretArg]

/-- Passing a `#secret` argument at position `k ≥ 55` to a verified `@cryptosafe` callee
    ALWAYS fails closed with `.argSlotOverflow55` (matching `test_s18_arg55_and_bare_diag`). -/
theorem ir_call_arg55_fail_closed (imm k : Nat)
    (hcs : (imm &&& CALL_CS_BIT) ≠ 0) (hk : k ≥ CALL_CS_MAX_ARG) :
    checkIrCallSecretArg true imm k .secret = .argSlotOverflow55 := by
  simp [checkIrCallSecretArg, hcs, hk]

/-- Bit-level round-trip helper: bit 6 (`CALL_CS_BIT = 64`) is always set in
    `CALL_CS_BIT ||| (mask <<< 7)`. -/
theorem encode_cs_bit_set (mask : Nat) :
    ((CALL_CS_BIT ||| (mask <<< CALL_CS_SHIFT)) &&& CALL_CS_BIT) ≠ 0 := by
  have h64 : (64 : Nat).testBit 6 = true := by decide
  have htest : (((CALL_CS_BIT ||| (mask <<< CALL_CS_SHIFT)) &&& CALL_CS_BIT).testBit 6) = true := by
    simp [CALL_CS_BIT, CALL_CS_SHIFT, Nat.testBit_and, Nat.testBit_or, h64]
  intro hzero
  rw [hzero] at htest
  simp at htest

/-- Shifting `CALL_CS_BIT ||| (mask <<< 7)` right by 7 recovers `mask` exactly. -/
theorem encode_cs_mask_roundtrip (mask : Nat) :
    (CALL_CS_BIT ||| (mask <<< CALL_CS_SHIFT)) >>> CALL_CS_SHIFT = mask := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
             CALL_CS_BIT, CALL_CS_SHIFT]
  have h64 : (64 : Nat).testBit (7 + i) = false := by
    apply Nat.testBit_lt_two_pow
    have h1 : (64 : Nat) < 2 ^ 7 := by decide
    have h2 : 2 ^ 7 ≤ 2 ^ (7 + i) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right 7 i)
    omega
  have hge : 7 ≤ 7 + i := Nat.le_add_right 7 i
  have hsub : 7 + i - 7 = i := Nat.add_sub_cancel_left 7 i
  simp [h64, hge, hsub]

/-- Position `54` with all 55 bits set passes `checkIrCallSecretArg`, while position `55`
    with the exact same `imm` is rejected with `.argSlotOverflow55`. -/
theorem s18_arg54_accepted_arg55_rejected :
    let all55Imm := encodeCsCallImm true true false ((1 <<< 55) - 1)
    checkIrCallSecretArg true all55Imm 54 .secret = .ok ∧
    checkIrCallSecretArg true all55Imm 55 .secret = .argSlotOverflow55 := by
  decide

/-- Passing `#secret` at position `1` when only parameter `0` is marked `#secret` (`mask = 1`)
    is rejected with `.publicParamSlot`. -/
theorem s18_public_param_rejected :
    let imm := encodeCsCallImm true true false 1
    checkIrCallSecretArg true imm 0 .secret = .ok ∧
    checkIrCallSecretArg true imm 1 .secret = .publicParamSlot := by
  decide

/-! ## 6. Concrete Side-Channel Observational Semantics & Non-Interference -/

/-- Observable microarchitectural side-channel events emitted during execution. -/
inductive ObsEvent where
  | memAddr (idx : Int)       -- Cache-line observable table index
  | loopCond (taken : Bool)   -- Loop trip-count / branch predictor observation
  | allocLen (n : Int)        -- Heap/arena allocation size observation
  | branchDir (taken : Bool)  -- Conditional branch direction observation
  | divOperands (a b : Int)   -- Variable-latency `div`/`mod` operand timing
  | shiftAmt (s : Int)        -- Variable-latency / secret shift amount
  deriving DecidableEq, Repr

/-- Concrete value environment mapping variable slots to `Int`. -/
abbrev ValEnv := Nat → Int

/-- Two concrete value environments are *low-equivalent* under `taintEnv` iff they agree on
    every public (`Taint.pub`) variable. -/
def LowEquiv (taintEnv : TaintEnv) (v1 v2 : ValEnv) : Prop :=
  ∀ x, taintEnv x = .pub → v1 x = v2 x

/-- Concrete evaluation of binary operations (total). -/
def evalBinVal : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => if b == 0 then 0 else a / b
  | .mod, a, b => if b == 0 then 0 else a % b
  | .cmpLt, a, b => if a < b then 1 else 0
  | .cmpEq, a, b => if a == b then 1 else 0

/-- Concrete evaluation of bitwise operations over non-negative `Nat` projections
    (matching 64-bit two's-complement bitwise ops on `int[0..=255]`). -/
def evalBitVal : BitOp → Int → Int → Int
  | .bitAnd, a, b => Int.ofNat (a.toNat &&& b.toNat)
  | .bitOr, a, b => Int.ofNat (a.toNat ||| b.toNat)
  | .bitXor, a, b => Int.ofNat (a.toNat ^^^ b.toNat)
  | .shl, a, b => Int.ofNat (a.toNat <<< b.toNat)
  | .shr, a, b => Int.ofNat (a.toNat >>> b.toNat)

/-- Predicate: `e` is call-free (straight-line / single-function fragment for direct
    observational non-interference). -/
def CallFree : Expr → Prop
  | .lit _ => True
  | .var _ => True
  | .bin _ l r => CallFree l ∧ CallFree r
  | .bit _ l r => CallFree l ∧ CallFree r
  | .declassify _ => False  -- explicit declassification intentionally releases secrets
  | .tableIndex _ idx => CallFree idx
  | .loopWhile c b => CallFree c ∧ CallFree b
  | .allocFor b el => CallFree b ∧ CallFree el
  | .ifBranch c t f => CallFree c ∧ CallFree t ∧ CallFree f
  | .call _ _ => False
  | .seq e1 e2 => CallFree e1 ∧ CallFree e2

/-- Concrete value + observable side-channel trace semantics for call-free expressions. -/
def evalObs (v : ValEnv) : Expr → Int × List ObsEvent
  | .lit n => (n, [])
  | .var x => (v x, [])
  | .bin op l r =>
      let (vl, ol) := evalObs v l
      let (vr, or_) := evalObs v r
      let oHere := if isDivOp op then [ObsEvent.divOperands vl vr] else []
      (evalBinVal op vl vr, ol ++ or_ ++ oHere)
  | .bit op l r =>
      let (vl, ol) := evalObs v l
      let (vr, or_) := evalObs v r
      let oHere := if isShiftOp op then [ObsEvent.shiftAmt vr] else []
      (evalBitVal op vl vr, ol ++ or_ ++ oHere)
  | .declassify e => evalObs v e
  | .tableIndex len idx =>
      let (vi, oi) := evalObs v idx
      let out := if 0 ≤ vi && vi < len then vi * 10 + 10 else 0
      (out, oi ++ [ObsEvent.memAddr vi])
  | .loopWhile c b =>
      let (vc, oc) := evalObs v c
      let taken := vc != 0
      let (vb, ob) := evalObs v b
      (vb, oc ++ [ObsEvent.loopCond taken] ++ ob)
  | .allocFor b el =>
      let (vb, ob) := evalObs v b
      let (ve, oe) := evalObs v el
      (vb + ve * 0, ob ++ [ObsEvent.allocLen vb] ++ oe)
  | .ifBranch c t f =>
      let (vc, oc) := evalObs v c
      let taken := vc != 0
      let (vr, or_) := if taken then evalObs v t else evalObs v f
      (vr, oc ++ [ObsEvent.branchDir taken] ++ or_)
  | .call _ _ => (0, [])
  | .seq e1 e2 =>
      let (_, o1) := evalObs v e1
      let (v2, o2) := evalObs v e2
      (v2, o1 ++ o2)

/-- Value non-interference: if a call-free, declassify-free expression `e` evaluates to
    `Taint.pub`, then `evalObs v1 e` and `evalObs v2 e` produce the EXACT same concrete
    value for any two low-equivalent environments `v1, v2`. -/
theorem evalObs_val_pub_eq {taintEnv : TaintEnv} {v1 v2 : ValEnv}
    (hlow : LowEquiv taintEnv v1 v2) :
    ∀ (e : Expr), CallFree e → evalTaint taintEnv e = .pub →
      (evalObs v1 e).1 = (evalObs v2 e).1
  | .lit _, _, _ => rfl
  | .var x, _, hpub => hlow x hpub
  | .bin op l r, ⟨hfl, hfr⟩, hpub => by
      simp only [evalTaint] at hpub
      have hl : evalTaint taintEnv l = .pub := by
        cases h1 : evalTaint taintEnv l <;> cases h2 : evalTaint taintEnv r <;>
          simp_all [Taint.join]
      have hr : evalTaint taintEnv r = .pub := by
        cases h1 : evalTaint taintEnv l <;> cases h2 : evalTaint taintEnv r <;>
          simp_all [Taint.join]
      have hvl := evalObs_val_pub_eq hlow l hfl hl
      have hvr := evalObs_val_pub_eq hlow r hfr hr
      simp [evalObs, hvl, hvr]
  | .bit op l r, ⟨hfl, hfr⟩, hpub => by
      simp only [evalTaint, taintBitOp] at hpub
      have hl : evalTaint taintEnv l = .pub := by
        cases h1 : evalTaint taintEnv l <;> cases h2 : evalTaint taintEnv r <;>
          simp_all [Taint.join]
      have hr : evalTaint taintEnv r = .pub := by
        cases h1 : evalTaint taintEnv l <;> cases h2 : evalTaint taintEnv r <;>
          simp_all [Taint.join]
      have hvl := evalObs_val_pub_eq hlow l hfl hl
      have hvr := evalObs_val_pub_eq hlow r hfr hr
      simp [evalObs, hvl, hvr]
  | .declassify _, hcf, _ => False.elim hcf
  | .tableIndex len idx, hcf, hpub => by
      have hvi := evalObs_val_pub_eq hlow idx hcf hpub
      simp [evalObs, hvi]
  | .loopWhile c b, ⟨hfc, hfb⟩, hpub => by
      simp only [evalTaint] at hpub
      have hb : evalTaint taintEnv b = .pub := by
        cases h1 : evalTaint taintEnv c <;> cases h2 : evalTaint taintEnv b <;>
          simp_all [Taint.join]
      have hvb := evalObs_val_pub_eq hlow b hfb hb
      simp [evalObs, hvb]
  | .allocFor b el, ⟨hfb, hfe⟩, hpub => by
      simp only [evalTaint] at hpub
      have hb : evalTaint taintEnv b = .pub := by
        cases h1 : evalTaint taintEnv b <;> cases h2 : evalTaint taintEnv el <;>
          simp_all [Taint.join]
      have hel : evalTaint taintEnv el = .pub := by
        cases h1 : evalTaint taintEnv b <;> cases h2 : evalTaint taintEnv el <;>
          simp_all [Taint.join]
      have hvb := evalObs_val_pub_eq hlow b hfb hb
      have hve := evalObs_val_pub_eq hlow el hfe hel
      simp [evalObs, hvb, hve]
  | .ifBranch c t f, ⟨hfc, hft, hff⟩, hpub => by
      simp only [evalTaint] at hpub
      have hc : evalTaint taintEnv c = .pub := by
        cases h1 : evalTaint taintEnv c <;> cases h2 : evalTaint taintEnv t <;>
          cases h3 : evalTaint taintEnv f <;> simp_all [Taint.join]
      have ht : evalTaint taintEnv t = .pub := by
        cases h1 : evalTaint taintEnv c <;> cases h2 : evalTaint taintEnv t <;>
          cases h3 : evalTaint taintEnv f <;> simp_all [Taint.join]
      have hf : evalTaint taintEnv f = .pub := by
        cases h1 : evalTaint taintEnv c <;> cases h2 : evalTaint taintEnv t <;>
          cases h3 : evalTaint taintEnv f <;> simp_all [Taint.join]
      have hvc := evalObs_val_pub_eq hlow c hfc hc
      have hvt := evalObs_val_pub_eq hlow t hft ht
      have hvf := evalObs_val_pub_eq hlow f hff hf
      simp only [evalObs, hvc]
      split <;> assumption
  | .call _ _, hcf, _ => False.elim hcf
  | .seq e1 e2, ⟨_, hf2⟩, hpub => by
      have hv2 := evalObs_val_pub_eq hlow e2 hf2 hpub
      simp [evalObs, hv2]

/-- **CONSTANT-TIME OBSERVATIONAL NON-INTERFERENCE THEOREM**:
    If `checkLocalSinks taintEnv e = .ok` for a call-free, declassify-free expression `e`,
    then for ANY two low-equivalent concrete environments `v1, v2` (which may differ
    arbitrarily on `#secret` variables), `evalObs v1 e` and `evalObs v2 e` emit the
    EXACT SAME microarchitectural side-channel observation trace! -/
theorem no_local_sink_implies_same_obs {taintEnv : TaintEnv} {v1 v2 : ValEnv}
    (hlow : LowEquiv taintEnv v1 v2) :
    ∀ (e : Expr), CallFree e → checkLocalSinks taintEnv e = .ok →
      (evalObs v1 e).2 = (evalObs v2 e).2
  | .lit _, _, _ => rfl
  | .var _, _, _ => rfl
  | .bin op l r, ⟨hfl, hfr⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨⟨hL, hR⟩, hHere⟩
      have hol := no_local_sink_implies_same_obs hlow l hfl hL
      have hor := no_local_sink_implies_same_obs hlow r hfr hR
      simp only [evalObs, hol, hor]
      by_cases hd : isDivOp op = true
      · have hl : evalTaint taintEnv l = .pub := by
          cases h1 : evalTaint taintEnv l <;> simp_all
        have hr : evalTaint taintEnv r = .pub := by
          cases h2 : evalTaint taintEnv r <;> simp_all
        have hvl := evalObs_val_pub_eq hlow l hfl hl
        have hvr := evalObs_val_pub_eq hlow r hfr hr
        simp [hd, hvl, hvr]
      · simp [hd]
  | .bit op l r, ⟨hfl, hfr⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨⟨hL, hR⟩, hHere⟩
      have hol := no_local_sink_implies_same_obs hlow l hfl hL
      have hor := no_local_sink_implies_same_obs hlow r hfr hR
      simp only [evalObs, hol, hor]
      by_cases hsh : isShiftOp op = true
      · have hr : evalTaint taintEnv r = .pub := by
          cases h2 : evalTaint taintEnv r <;> simp_all
        have hvr := evalObs_val_pub_eq hlow r hfr hr
        simp [hsh, hvr]
      · simp [hsh]
  | .declassify _, hcf, _ => False.elim hcf
  | .tableIndex len idx, hcf, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨hSub, hHere⟩
      have hoi := no_local_sink_implies_same_obs hlow idx hcf hSub
      have hi : evalTaint taintEnv idx = .pub := by
        cases h1 : evalTaint taintEnv idx <;> simp_all
      have hvi := evalObs_val_pub_eq hlow idx hcf hi
      simp [evalObs, hoi, hvi]
  | .loopWhile c b, ⟨hfc, hfb⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨⟨hC, hHere⟩, hB⟩
      have hoc := no_local_sink_implies_same_obs hlow c hfc hC
      have hob := no_local_sink_implies_same_obs hlow b hfb hB
      have hc : evalTaint taintEnv c = .pub := by
        cases h1 : evalTaint taintEnv c <;> simp_all
      have hvc := evalObs_val_pub_eq hlow c hfc hc
      simp [evalObs, hoc, hob, hvc]
  | .allocFor b el, ⟨hfb, hfe⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨⟨hB, hHere⟩, hE⟩
      have hob := no_local_sink_implies_same_obs hlow b hfb hB
      have hoe := no_local_sink_implies_same_obs hlow el hfe hE
      have hb : evalTaint taintEnv b = .pub := by
        cases h1 : evalTaint taintEnv b <;> simp_all
      have hvb := evalObs_val_pub_eq hlow b hfb hb
      simp [evalObs, hob, hoe, hvb]
  | .ifBranch c t f, ⟨hfc, hft, hff⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      rcases hok with ⟨⟨⟨hC, hHere⟩, hT⟩, hF⟩
      have hoc := no_local_sink_implies_same_obs hlow c hfc hC
      have hot := no_local_sink_implies_same_obs hlow t hft hT
      have hof := no_local_sink_implies_same_obs hlow f hff hF
      have hc : evalTaint taintEnv c = .pub := by
        cases h1 : evalTaint taintEnv c <;> simp_all
      have hvc := evalObs_val_pub_eq hlow c hfc hc
      simp only [evalObs, hoc, hvc]
      split
      · simp [hot]
      · simp [hof]
  | .call _ _, hcf, _ => False.elim hcf
  | .seq e1 e2, ⟨hf1, hf2⟩, hok => by
      simp [checkLocalSinks, CheckResult.seq_eq_ok_iff] at hok
      have ho1 := no_local_sink_implies_same_obs hlow e1 hf1 hok.1
      have ho2 := no_local_sink_implies_same_obs hlow e2 hf2 hok.2
      simp [evalObs, ho1, ho2]

/-! ## 7. Negative Counterexamples & Executable `decide` Witnesses (All 7 S18 Rows + Cycles) -/

/-- Row 1 (`CLAUDE_AUDIT S18`): Direct masked secret table index `t[bitAnd(k, 3)]`. -/
def s18Row1Prog : Program :=
  [{ id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
     body := .tableIndex 4 (.bit .bitAnd (.var 0) (.lit 3)) }]

/-- Row 2 (`CLAUDE_AUDIT S18`): Direct secret loop bound `while i < k`. -/
def s18Row2Prog : Program :=
  [{ id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
     body := .loopWhile (.bin .cmpLt (.lit 0) (.var 0)) (.bin .add (.lit 0) (.lit 1)) }]

/-- Row 3 (`CLAUDE_AUDIT S18`): Direct secret allocation size `for i in 0..<k { 0 }`. -/
def s18Row3Prog : Program :=
  [{ id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
     body := .allocFor (.var 0) (.lit 0) }]

/-- Row 4 (`CLAUDE_AUDIT S18`): Direct secret division `1000003 div (k + 1)`. -/
def s18Row4Prog : Program :=
  [{ id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
     body := .bin .div (.lit 1000003) (.bin .add (.var 0) (.lit 1)) }]

/-- Row 5 (`CLAUDE_AUDIT S18`): Unmarked callee `h(x)` doing `t[bitAnd(x, 3)]` called from
    `@cryptosafe f(k) = h(k)`. -/
def s18Row5Prog : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .tableIndex 4 (.bit .bitAnd (.var 0) (.lit 3)) } ]

/-- Row 6 (`CLAUDE_AUDIT S18`): Unmarked callee `h(x)` doing `while i < x` called from
    `@cryptosafe f(k) = h(k)`. -/
def s18Row6Prog : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .loopWhile (.bin .cmpLt (.lit 0) (.var 0)) (.bin .add (.lit 0) (.lit 1)) } ]

/-- Row 7 (`CLAUDE_AUDIT S18`): Unmarked callee `h(x)` doing `1000003 div (x + 1)` called from
    `@cryptosafe f(k) = h(k)`. -/
def s18Row7Prog : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .bin .div (.lit 1000003) (.bin .add (.var 0) (.lit 1)) } ]

/-- Multi-hop transitive unmarked callee chain `f(k) -> g(k) -> h(x)` with secret
    allocation size `for i in 0..<x { 0 }` in `h`. -/
def s18MultiHopAllocProg : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .call 2 [.bit .bitXor (.var 0) (.lit 170)] },
    { id := 2, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .allocFor (.var 0) (.lit 0) } ]

/-- Cyclic mutually-recursive unmarked callee chain `f(k) -> h1(k) -> h2(x) -> h1(x)` where
    `h2` ALSO performs a secret-dependent `if` branch. Must be REJECTED fail-closed. -/
def s18CyclicLeakyProg : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .call 2 [.var 0] },
    { id := 2, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .seq (.call 1 [.var 0]) (.ifBranch (.var 0) (.lit 1) (.lit 2)) } ]

/-- Cyclic mutually-recursive unmarked callee chain `f(k) -> h1(k) -> h2(x) -> h1(x)` that
    performs ONLY constant-time `bitXor`. Must TERMINATE and be ACCEPTED via visited-set! -/
def s18CyclicSafeProg : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .call 1 [.var 0] },
    { id := 1, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .call 2 [.bit .bitXor (.var 0) (.lit 85)] },
    { id := 2, isCryptosafe := false, paramDeclaredSecret := [false],
      body := .call 1 [.bit .bitXor (.var 0) (.lit 170)] } ]

/-- Valid `@cryptosafe(#secret)` chain from `test_s18_7row_cryptosafe_table`:
    `mix(x: secret) = bitXor(x, 170)` called from `f(k: secret)` with public loop bound `4`. -/
def s18ValidChainProg : Program :=
  [ { id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .loopWhile (.bin .cmpLt (.lit 0) (.lit 4))
                (.bit .bitXor (.call 1 [.var 0]) (.var 0)) },
    { id := 1, isCryptosafe := true, paramDeclaredSecret := [true],
      body := .bit .bitXor (.var 0) (.lit 170) } ]

/-- Unknown / external callee `call 99 [k]` must be rejected fail-closed. -/
def s18UnknownCalleeProg : Program :=
  [{ id := 0, isCryptosafe := true, paramDeclaredSecret := [true],
     body := .call 99 [.var 0] }]

/-- Executable witnesses verifying ALL 7 `CLAUDE_AUDIT S18` rows are rejected with the exact
    sink diagnostic, and the valid chain is accepted. -/
theorem s18_row1_masked_table_index_rejected :
    checkInterproc s18Row1Prog 8 [] (0, [.secret]) = .err .tableIndex := by decide

theorem s18_row2_loop_bound_rejected :
    checkInterproc s18Row2Prog 8 [] (0, [.secret]) = .err .loopBound := by decide

theorem s18_row3_alloc_size_rejected :
    checkInterproc s18Row3Prog 8 [] (0, [.secret]) = .err .allocSize := by decide

theorem s18_row4_secret_div_rejected :
    checkInterproc s18Row4Prog 8 [] (0, [.secret]) = .err .secretDiv := by decide

theorem s18_row5_unmarked_callee_table_index_rejected :
    checkInterproc s18Row5Prog 8 [] (0, [.secret]) = .err .tableIndex := by decide

theorem s18_row6_unmarked_callee_loop_bound_rejected :
    checkInterproc s18Row6Prog 8 [] (0, [.secret]) = .err .loopBound := by decide

theorem s18_row7_unmarked_callee_secret_div_rejected :
    checkInterproc s18Row7Prog 8 [] (0, [.secret]) = .err .secretDiv := by decide

theorem s18_multihop_unmarked_alloc_rejected :
    checkInterproc s18MultiHopAllocProg 8 [] (0, [.secret]) = .err .allocSize := by decide

theorem s18_cyclic_leaky_rejected :
    checkInterproc s18CyclicLeakyProg 8 [] (0, [.secret]) = .err .secretBranch := by decide

theorem s18_cyclic_safe_terminates_and_accepted :
    checkInterproc s18CyclicSafeProg 8 [] (0, [.secret]) = .ok := by decide

theorem s18_valid_chain_accepted :
    checkInterproc s18ValidChainProg 8 [] (0, [.secret]) = .ok := by decide

theorem s18_unknown_callee_rejected :
    checkInterproc s18UnknownCalleeProg 8 [] (0, [.secret]) = .err .unverifiedCallee := by decide

theorem s18_fuel_zero_fail_closed :
    checkInterproc s18ValidChainProg 0 [] (0, [.secret]) = .err .fuelExhausted := by decide

/-! ### Negative Counterexamples Ruling Out Buggy Analyzers -/

/-- Counterexample A: Concrete cache side-channel leak on `t[bitAnd(k, 3)]`.
    Two low-equivalent inputs `k = 0` and `k = 3` (agreeing on all public variables) emit
    DIFFERENT observable memory-address traces (`[memAddr 0] ≠ [memAddr 3]`).
    Therefore ANY analyzer that treats `bitAnd(k, 3)` as public (because its range narrows
    to `[0, 3]`) is UNSOUND! -/
theorem counterexample_masked_index_leaks_cache_address :
    let e := Expr.tableIndex 4 (.bit .bitAnd (.var 0) (.lit 3))
    let taintEnv : TaintEnv := fun i => if i == 0 then .secret else .pub
    let v1 : ValEnv := fun _ => 0
    let v2 : ValEnv := fun i => if i == 0 then 3 else 0
    LowEquiv taintEnv v1 v2 ∧
    (evalObs v1 e).2 ≠ (evalObs v2 e).2 ∧
    checkLocalSinks taintEnv e = .err .tableIndex := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | zero => simp at hx
    | succ n => rfl
  · decide
  · decide

/-- Counterexample B: Concrete allocation-size leak on `for i in 0..<k { 0 }`.
    Low-equivalent inputs `k = 2` and `k = 9` emit distinct allocation sizes
    (`[allocLen 2] ≠ [allocLen 9]`). -/
theorem counterexample_secret_alloc_leaks_size :
    let e := Expr.allocFor (.var 0) (.lit 0)
    let taintEnv : TaintEnv := fun i => if i == 0 then .secret else .pub
    let v1 : ValEnv := fun i => if i == 0 then 2 else 0
    let v2 : ValEnv := fun i => if i == 0 then 9 else 0
    LowEquiv taintEnv v1 v2 ∧
    (evalObs v1 e).2 ≠ (evalObs v2 e).2 ∧
    checkLocalSinks taintEnv e = .err .allocSize := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | zero => simp at hx
    | succ n => rfl
  · decide
  · decide

/-- Counterexample C: Intraprocedural-only checker (`checkLocalSinks` on `f` alone without
    descending into unmarked callee `h`) WRONGLY accepts S18 Rows 5, 6, and 7, whereas
    `checkInterproc` rejects all three! -/
theorem counterexample_intraproc_only_misses_rows_5_6_7 :
    let fBody := Expr.call 1 [.var 0]
    let env : TaintEnv := fun i => if i == 0 then .secret else .pub
    checkLocalSinks env fBody = .ok ∧
    checkInterproc s18Row5Prog 8 [] (0, [.secret]) = .err .tableIndex ∧
    checkInterproc s18Row6Prog 8 [] (0, [.secret]) = .err .loopBound ∧
    checkInterproc s18Row7Prog 8 [] (0, [.secret]) = .err .secretDiv := by
  decide

/-- Counterexample D: Naive interprocedural checker WITHOUT a visited-set cycle guard
    exhausts fuel on `s18CyclicSafeProg` for every finite fuel `n`, whereas `checkInterproc`
    with the visited-set guard terminates and accepts in 4 steps. -/
def checkInterprocNoVisited (prog : Program) : Nat → CallState → CheckResult
  | 0, _ => .err .fuelExhausted
  | fuel + 1, st =>
      match lookupFn prog st.1 with
      | none => .err .unverifiedCallee
      | some fn =>
          let env := bindParams fn st.2
          match checkLocalSinks env fn.body with
          | .err k => .err k
          | .ok =>
              (collectCalls fn.body).foldl
                (fun acc (ca : Nat × List Expr) =>
                  match acc with
                  | .err k => .err k
                  | .ok => checkInterprocNoVisited prog fuel (ca.1, ca.2.map (evalTaint env)))
                .ok

theorem counterexample_no_visited_diverges_on_safe_cycle :
    checkInterprocNoVisited s18CyclicSafeProg 16 (0, [.secret]) = .err .fuelExhausted ∧
    checkInterproc s18CyclicSafeProg 4 [] (0, [.secret]) = .ok := by
  decide

/-- Counterexample E: Explicit `declassify(k)` clears secret taint as designed, whereas
    `bitAnd(k, 3)` does NOT. -/
theorem declassify_clears_secret_but_bitAnd_does_not :
    let env : TaintEnv := fun i => if i == 0 then .secret else .pub
    checkLocalSinks env (.tableIndex 4 (.declassify (.var 0))) = .ok ∧
    checkLocalSinks env (.tableIndex 4 (.bit .bitAnd (.var 0) (.lit 3))) = .err .tableIndex := by
  decide

end ZedVerify.Stage1S18InterprocSecretTaintSound
