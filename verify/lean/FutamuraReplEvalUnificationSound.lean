/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Futamura-Unified `zedi` REPL Evaluation Semantic Equivalence to Compiled `zedc`
  Execution (No Divergent Evaluator Path)

  Mirrors:
    - `zed/selfhost/zedc/repl/session.zed` (transactional incremental `ReplSession`,
      domain-separated `revision` digest, revision-bound query cache, synthetic
      `__zed_repl_value` wrapper)
    - `zed/selfhost/zedc/repl_cmd.zed` (4-mode inverse-Futamura tiering `#auto`/`#interp`/`#jit`,
      `default_jit_threshold = 3`, `futamura_check_four_mode_parity`)
    - `design/05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md`
      (Normative Rules 1–3: Four-Mode Exact Semantic Equivalence M1–M4, Adaptive
      Break-Even Tiering `N*_jit`, Capability Isolation & Pre-Splice Verification,
      and W^X Epoch-Reclaimed `LiveFnSlot`)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FutamuraReplEvalUnificationSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Canonical Shared Frontend & Bit-Exact Value/Effect Semantics**:
       - `Val` with exact `Int`, `Bool`, bit-exact IEEE-754 Binary64 (`UInt64`, distinguishing
         `-0.0` vs `+0.0` and distinct NaN payloads), canonical failure atoms (`#divByZero`,
         `#invalidZir`, `#capDenied`, `#fnRemoved`, `#typeErr`), and Perceus RC handles.
       - Parameterized non-contracting `IeeeF64Ops` oracle.
       - Observable `Outcome` capturing return value or failure atom, deterministic
         `TraceOrderCert` port trace log, and teardown Perceus `liveObjs` count.

    2. **Canonical ZIR Evaluator (`evalZir`) & Native Lowering Soundness (`codegen` / `runNative`)**:
       - Fail-closed pre-splice verification (`verifyZir`) enforcing module validity,
         Perceus RC balance, `TraceOrderCert`, capability containment (`grants(Z) <= grants(cap)`),
         and `@cryptosafe` / `#untrusted` security facet isolation.
       - Native code lowering (`codegenExpr`, `codegenModule`) producing W^X-sealed
         (`wxSealed = true`) `NativeImage` artifacts executed by `runNative`.
       - Exact compiler correctness theorem (`codegen_expr_sound`, `runNative_codegen_eq_evalZir`):
         compiled native execution produces the bit-identical `Outcome` (value/failure atom,
         port trace, and live RC object count) as canonical ZIR evaluation.

    3. **Inverse-Futamura Four-Mode Equivalence (M1 == M2 == M3 == M4)**:
       - Formalizes `M1` (Interpret Source), `M2` (Compile Source to Native),
         `M3` (Interpret ZIR), and `M4` (Compile ZIR to Native).
       - Proves `four_mode_exact_semantic_equivalence`: all four modes agree identically
         for every source unit, capability mask, and input.
       - Proves `zedi_repl_eq_zedc_compiled`: every `zedi` REPL policy (`#auto`, `#interp`,
         `#jit`) executes through the single unified `compileZir` pipeline with zero
         divergent evaluator path.

    4. **Transactional REPL Session, Revision-Keyed Cache, Adaptive Tiering & Perceus RC**:
       - Atomic declaration rollback on parse/verify failure (`repl_failed_decl_preserves_session`).
       - Revision-keyed cache soundness (`repl_eval_query_eq_zedc_and_preserves_cacheSound`).
       - Break-even tier promotion (`M3 -> M4` when `callCount >= jitThreshold`) preserving
         exact semantics, W^X sealing, and monotonic slot version/epoch.
       - Perceus zero-leak balance (`rc_balanced_zero_leak`) across both `evalZir` and `runNative`.

    5. **Five Concrete Negative-Control Refutation Theorems**:
       - `neg_ctrl_1_divergent_ast_eval_breaks_parity`: a separate AST-walking REPL
         evaluator with total `0`-on-div-by-zero diverges from compiled `zedc` (`#divByZero`).
       - `neg_ctrl_2_stale_cache_without_revision_key_unsound`: caching by expression
         alone (without revision digest) returns stale results after a declaration update.
       - `neg_ctrl_3_unverified_zir_bypass_breaks_cap_isolation`: skipping `verifyZir`
         executes capability-violating ZIR instead of failing closed with `#capDenied`.
       - `neg_ctrl_4_signed_zero_and_nan_collapse_breaks_f64_parity`: collapsing `-0.0`
         to `+0.0` or canonicalizing NaN payloads breaks bit-exact IEEE-754 parity.
       - `neg_ctrl_5_unbalanced_rc_leaks_objects`: omitting `rcDrop` leaves `liveObjs = 1 != 0`.
-/

namespace ZedVerify.FutamuraReplEvalUnificationSound

-- ============================================================================
-- Section 1: Canonical Atoms, IEEE-754 Bit Patterns, Values, and Outcomes
-- ============================================================================

/-- Canonical structured failure atom tags matching Zed runtime failure atoms. -/
abbrev AtomTag := Nat

def atomDivByZero : AtomTag := 1
def atomInvalidZir : AtomTag := 2
def atomCapDenied : AtomTag := 3
def atomFnRemoved : AtomTag := 4
def atomTypeErr : AtomTag := 5
def atomSecretLeak : AtomTag := 6
def atomParseErr : AtomTag := 7
def atomUnboundVar : AtomTag := 8
def atomStackUnderflow : AtomTag := 9

/-- Bit-exact IEEE-754 Binary64 constants distinguishing `+0.0`, `-0.0`, and NaN payloads. -/
def f64PosZero : UInt64 := 0x0000000000000000
def f64NegZero : UInt64 := 0x8000000000000000
def f64QNaN1 : UInt64 := 0x7ff8000000000001
def f64QNaN2 : UInt64 := 0x7ff8000000000002

/-- Parameterized non-contracting IEEE-754 Binary64 arithmetic oracle. -/
structure IeeeF64Ops where
  fadd : UInt64 → UInt64 → UInt64
  fmul : UInt64 → UInt64 → UInt64

/-- Canonical runtime values shared across `evalZir` (M1/M3) and `runNative` (M2/M4). -/
inductive Val where
  | i64 (v : Int)
  | bool (b : Bool)
  | f64 (bits : UInt64)
  | atom (tag : AtomTag)
  | rcObj (handle : Nat)
  deriving DecidableEq, Repr

/-- Observable execution outcome: value or structured failure atom, plus deterministic
    `TraceOrderCert` port trace and teardown Perceus live-object count. -/
inductive Outcome where
  | ok (val : Val) (trace : List Nat) (liveObjs : Nat)
  | fail (tag : AtomTag) (trace : List Nat) (liveObjs : Nat)
  deriving DecidableEq, Repr

/-- Capability grant mask (bitmask of granted authority: `evalCap`, `livePatchCap`, etc.). -/
structure CapMask where
  bits : Nat
  deriving DecidableEq, Repr

/-- Capability containment: every capability bit required by `req` is granted by `granted`. -/
def capSubset (req granted : CapMask) : Bool :=
  (req.bits &&& granted.bits) == req.bits

/-- Security facet enforcing `#untrusted` / `#secret` / `@cryptosafe` isolation. -/
inductive SecFacet where
  | publicFacet
  | secretFacet
  | untrustedFacet
  deriving DecidableEq, Repr

/-- Security facet check: `#untrusted` code must not access `#secret` bindings. -/
def secFacetAllowed (codeFacet dataFacet : SecFacet) : Bool :=
  match codeFacet, dataFacet with
  | .untrustedFacet, .secretFacet => false
  | _, _ => true

-- ============================================================================
-- Section 2: Canonical ZIR Expressions, Modules, and Verification Gate
-- ============================================================================

/-- Canonical ZIR expression IR emitted by the single shared `compileZir` frontend.
    De Bruijn / named-slot environment lookup uses `Nat` variable indices. -/
inductive ZirExpr where
  | const (v : Val)
  | var (idx : Nat)
  | iAdd (a b : ZirExpr)
  | iSub (a b : ZirExpr)
  | iMul (a b : ZirExpr)
  | iEq (a b : ZirExpr)
  | iLt (a b : ZirExpr)
  | iDivTrap (a b : ZirExpr)
  | fAdd (a b : ZirExpr)
  | fMul (a b : ZirExpr)
  | ifElse (cond thenBr elseBr : ZirExpr)
  | letBind (rhs body : ZirExpr)
  | emitTrace (evId : Nat) (inner : ZirExpr)
  | rcAlloc (handle : Nat)
  | rcDrop (target : ZirExpr) (cont : ZirExpr)
  deriving DecidableEq, Repr

/-- Canonical compiled ZIR module produced by `compileZir`. -/
structure ZirModule where
  entryBody : ZirExpr
  requiredCaps : CapMask
  codeFacet : SecFacet
  dataFacet : SecFacet
  isCryptoSafe : Bool
  validated : Bool
  rcBalanced : Bool
  traceCertOk : Bool
  sigHash : Nat
  alphaHash : Nat
  deriving DecidableEq, Repr

/-- Pre-execution / pre-splice verification result (Normative Rule 3). -/
inductive VerifyResult where
  | verified (m : ZirModule)
  | rejected (tag : AtomTag)
  deriving DecidableEq, Repr

/-- Mandatory fail-closed pre-splice/pre-eval verifier shared by all four modes (M1–M4). -/
def verifyZir (cap : CapMask) (m : ZirModule) : VerifyResult :=
  if !m.validated || !m.rcBalanced || !m.traceCertOk then
    .rejected atomInvalidZir
  else if !capSubset m.requiredCaps cap then
    .rejected atomCapDenied
  else if !secFacetAllowed m.codeFacet m.dataFacet then
    .rejected atomSecretLeak
  else
    .verified m

/-- Surface source unit submitted to either `zedc` or `zedi`. -/
structure SourceUnit where
  sourceText : String
  dotAssign : Bool
  deriving DecidableEq, Repr

/-- Single shared semantic frontend `compileZir : SourceUnit -> Option ZirModule`.
    Both `zedc` and `zedi` invoke this exact frontend with zero duplicate elaborator. -/
structure SharedFrontend where
  compileZir : SourceUnit → Option ZirModule

-- ============================================================================
-- Section 3: Canonical ZIR Evaluator (`evalZir`)
-- ============================================================================

/-- Mutable evaluation effect state: deterministic port trace and live Perceus RC count. -/
structure EffectState where
  trace : List Nat
  liveObjs : Nat
  deriving DecidableEq, Repr

/-- Lookup a variable by De Bruijn index `idx` in lexical environment `env`. -/
def lookupEnv (env : List Val) (idx : Nat) : Option Val :=
  env[idx]?

/-- Internal result of evaluating a ZIR expression: either a value with updated effect state,
    or a structured failure atom with the exact prefix trace and live RC count at failure. -/
inductive EvalRes where
  | ok (v : Val) (st : EffectState)
  | fail (tag : AtomTag) (st : EffectState)
  deriving DecidableEq, Repr

/-- Canonical ZIR expression evaluator (`eval_zir`). -/
def evalZirExpr (fp : IeeeF64Ops) (env : List Val) (st : EffectState) : ZirExpr → EvalRes
  | .const v => .ok v st
  | .var idx =>
      match lookupEnv env idx with
      | some v => .ok v st
      | none => .fail atomUnboundVar st
  | .iAdd a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y => .ok (.i64 (x + y)) st2
              | _, _ => .fail atomTypeErr st2
  | .iSub a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y => .ok (.i64 (x - y)) st2
              | _, _ => .fail atomTypeErr st2
  | .iMul a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y => .ok (.i64 (x * y)) st2
              | _, _ => .fail atomTypeErr st2
  | .iEq a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y => .ok (.bool (decide (x = y))) st2
              | _, _ => .fail atomTypeErr st2
  | .iLt a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y => .ok (.bool (decide (x < y))) st2
              | _, _ => .fail atomTypeErr st2
  | .iDivTrap a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .i64 x, .i64 y =>
                  if y == 0 then .fail atomDivByZero st2
                  else .ok (.i64 (x / y)) st2
              | _, _ => .fail atomTypeErr st2
  | .fAdd a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .f64 x, .f64 y => .ok (.f64 (fp.fadd x y)) st2
              | _, _ => .fail atomTypeErr st2
  | .fMul a b =>
      match evalZirExpr fp env st a with
      | .fail t st1 => .fail t st1
      | .ok va st1 =>
          match evalZirExpr fp env st1 b with
          | .fail t st2 => .fail t st2
          | .ok vb st2 =>
              match va, vb with
              | .f64 x, .f64 y => .ok (.f64 (fp.fmul x y)) st2
              | _, _ => .fail atomTypeErr st2
  | .ifElse cond thenBr elseBr =>
      match evalZirExpr fp env st cond with
      | .fail t st1 => .fail t st1
      | .ok vc st1 =>
          match vc with
          | .bool true => evalZirExpr fp env st1 thenBr
          | .bool false => evalZirExpr fp env st1 elseBr
          | _ => .fail atomTypeErr st1
  | .letBind rhs body =>
      match evalZirExpr fp env st rhs with
      | .fail t st1 => .fail t st1
      | .ok vr st1 => evalZirExpr fp (vr :: env) st1 body
  | .emitTrace evId inner =>
      let st' : EffectState := { st with trace := st.trace ++ [evId] }
      evalZirExpr fp env st' inner
  | .rcAlloc handle =>
      .ok (.rcObj handle) { st with liveObjs := st.liveObjs + 1 }
  | .rcDrop target cont =>
      match evalZirExpr fp env st target with
      | .fail t st1 => .fail t st1
      | .ok vt st1 =>
          match vt with
          | .rcObj _ =>
              let st2 : EffectState := { st1 with liveObjs := st1.liveObjs - 1 }
              evalZirExpr fp env st2 cont
          | _ => .fail atomTypeErr st1

/-- Convert an internal `EvalRes` into an observable `Outcome`. -/
def evalResToOutcome : EvalRes → Outcome
  | .ok v st => .ok v st.trace st.liveObjs
  | .fail tag st => .fail tag st.trace st.liveObjs

/-- Execute a verified `ZirModule` via the canonical ZIR evaluator (`eval_zir`). -/
def evalVerifiedZir (fp : IeeeF64Ops) (m : ZirModule) (input : Val) : Outcome :=
  evalResToOutcome (evalZirExpr fp [input] { trace := [], liveObjs := 0 } m.entryBody)

-- ============================================================================
-- Section 4: Native Lowering (`codegen`) and Native Machine Execution (`runNative`)
-- ============================================================================

/-- Structured native machine instructions emitted by `codegen` into a W^X `NativeImage`. -/
inductive NativeInstr where
  | pushConst (v : Val)
  | loadVar (idx : Nat)
  | opIAdd
  | opISub
  | opIMul
  | opIEq
  | opILt
  | opIDivTrap
  | opFAdd
  | opFMul
  | branch (thenCode elseCode : List NativeInstr)
  | bindLocal
  | popLocal
  | emitTrace (evId : Nat)
  | opRcAlloc (handle : Nat)
  | opRcDrop

/-- Immutable W^X-sealed native executable image produced by `codegen`. -/
structure NativeImage where
  code : List NativeInstr
  wxSealed : Bool
  sigHash : Nat
  alphaHash : Nat

/-- Lower a canonical `ZirExpr` into a flat sequence of `NativeInstr`s. -/
def codegenExpr : ZirExpr → List NativeInstr
  | .const v => [.pushConst v]
  | .var idx => [.loadVar idx]
  | .iAdd a b => codegenExpr a ++ codegenExpr b ++ [.opIAdd]
  | .iSub a b => codegenExpr a ++ codegenExpr b ++ [.opISub]
  | .iMul a b => codegenExpr a ++ codegenExpr b ++ [.opIMul]
  | .iEq a b => codegenExpr a ++ codegenExpr b ++ [.opIEq]
  | .iLt a b => codegenExpr a ++ codegenExpr b ++ [.opILt]
  | .iDivTrap a b => codegenExpr a ++ codegenExpr b ++ [.opIDivTrap]
  | .fAdd a b => codegenExpr a ++ codegenExpr b ++ [.opFAdd]
  | .fMul a b => codegenExpr a ++ codegenExpr b ++ [.opFMul]
  | .ifElse c t e => codegenExpr c ++ [.branch (codegenExpr t) (codegenExpr e)]
  | .letBind rhs body => codegenExpr rhs ++ [.bindLocal] ++ codegenExpr body ++ [.popLocal]
  | .emitTrace evId inner => [.emitTrace evId] ++ codegenExpr inner
  | .rcAlloc handle => [.opRcAlloc handle]
  | .rcDrop target cont => codegenExpr target ++ [.opRcDrop] ++ codegenExpr cont

/-- Compile a verified `ZirModule` into a W^X-sealed (`wxSealed = true`) `NativeImage`. -/
def codegenModule (m : ZirModule) : NativeImage :=
  { code := codegenExpr m.entryBody
  , wxSealed := true
  , sigHash := m.sigHash
  , alphaHash := m.alphaHash }

/-- Native execution machine state: operand stack, lexical frame, and effect state. -/
structure NativeState where
  stack : List Val
  env : List Val
  eff : EffectState

/-- Result of executing a native instruction or sequence. -/
inductive NativeRes where
  | ok (st : NativeState)
  | fail (tag : AtomTag) (eff : EffectState)

mutual
  /-- Execute a single `NativeInstr` on `NativeState`. -/
  def stepNativeInstr (fp : IeeeF64Ops) (st : NativeState) : NativeInstr → NativeRes
    | .pushConst v => .ok { st with stack := v :: st.stack }
    | .loadVar idx =>
        match lookupEnv st.env idx with
        | some v => .ok { st with stack := v :: st.stack }
        | none => .fail atomUnboundVar st.eff
    | .opIAdd =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y => .ok { st with stack := .i64 (x + y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opISub =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y => .ok { st with stack := .i64 (x - y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opIMul =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y => .ok { st with stack := .i64 (x * y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opIEq =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y => .ok { st with stack := .bool (decide (x = y)) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opILt =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y => .ok { st with stack := .bool (decide (x < y)) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opIDivTrap =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .i64 x, .i64 y =>
                if y == 0 then .fail atomDivByZero st.eff
                else .ok { st with stack := .i64 (x / y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opFAdd =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .f64 x, .f64 y => .ok { st with stack := .f64 (fp.fadd x y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .opFMul =>
        match st.stack with
        | vb :: va :: rest =>
            match va, vb with
            | .f64 x, .f64 y => .ok { st with stack := .f64 (fp.fmul x y) :: rest }
            | _, _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .branch thenCode elseCode =>
        match st.stack with
        | vc :: rest =>
            match vc with
            | .bool true => runNativeSeq fp { st with stack := rest } thenCode
            | .bool false => runNativeSeq fp { st with stack := rest } elseCode
            | _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff
    | .bindLocal =>
        match st.stack with
        | v :: rest => .ok { st with stack := rest, env := v :: st.env }
        | _ => .fail atomStackUnderflow st.eff
    | .popLocal =>
        match st.env with
        | _ :: envRest => .ok { st with env := envRest }
        | [] => .fail atomStackUnderflow st.eff
    | .emitTrace evId =>
        .ok { st with eff := { st.eff with trace := st.eff.trace ++ [evId] } }
    | .opRcAlloc handle =>
        .ok { st with
              stack := .rcObj handle :: st.stack
              eff := { st.eff with liveObjs := st.eff.liveObjs + 1 } }
    | .opRcDrop =>
        match st.stack with
        | vt :: rest =>
            match vt with
            | .rcObj _ =>
                .ok { st with
                      stack := rest
                      eff := { st.eff with liveObjs := st.eff.liveObjs - 1 } }
            | _ => .fail atomTypeErr st.eff
        | _ => .fail atomStackUnderflow st.eff

  /-- Execute a list of `NativeInstr`s sequentially. -/
  def runNativeSeq (fp : IeeeF64Ops) (st : NativeState) : List NativeInstr → NativeRes
    | [] => .ok st
    | instr :: rest =>
        match stepNativeInstr fp st instr with
        | .fail tag eff => .fail tag eff
        | .ok st' => runNativeSeq fp st' rest
end

/-- Sequential composition lemma for native instruction sequences. -/
theorem runNativeSeq_append (fp : IeeeF64Ops) (c1 c2 : List NativeInstr) (st : NativeState) :
    runNativeSeq fp st (c1 ++ c2) =
      match runNativeSeq fp st c1 with
      | .fail tag eff => .fail tag eff
      | .ok st' => runNativeSeq fp st' c2 := by
  induction c1 generalizing st with
  | nil => rfl
  | cons instr rest ih =>
      simp only [List.cons_append, runNativeSeq]
      cases h : stepNativeInstr fp st instr with
      | fail tag eff => rfl
      | ok st' => exact ih st'

/-- Execute a W^X-sealed `NativeImage` with a single argument `input`.
    Unsealed images fail closed with `#invalidZir`. -/
def runNativeImage (fp : IeeeF64Ops) (img : NativeImage) (input : Val) : Outcome :=
  if !img.wxSealed then
    .fail atomInvalidZir [] 0
  else
    match runNativeSeq fp { stack := [], env := [input], eff := { trace := [], liveObjs := 0 } } img.code with
    | .fail tag eff => .fail tag eff.trace eff.liveObjs
    | .ok st =>
        match st.stack with
        | v :: _ => .ok v st.eff.trace st.eff.liveObjs
        | [] => .fail atomStackUnderflow st.eff.trace st.eff.liveObjs

-- ============================================================================
-- Section 5: Core Compiler Soundness (`runNative ∘ codegen == evalZir`)
-- ============================================================================

/-- Exact simulation between `codegenExpr` on `NativeState` and `evalZirExpr` on `EffectState`.
    For every expression `e`, arbitrary operand stack `stk`, lexical `env`, and `eff`:
    - If `evalZirExpr` succeeds with `(v, eff')`, native execution succeeds with
      `stack = v :: stk`, unchanged `env`, and identical `eff'`.
    - If `evalZirExpr` fails with `(tag, eff')`, native execution fails with the exact
      same `(tag, eff')`. -/
theorem codegen_expr_sound (fp : IeeeF64Ops) (e : ZirExpr) :
    ∀ (stk env : List Val) (eff : EffectState),
      runNativeSeq fp { stack := stk, env := env, eff := eff } (codegenExpr e) =
        match evalZirExpr fp env eff e with
        | .ok v eff' => .ok { stack := v :: stk, env := env, eff := eff' }
        | .fail tag eff' => .fail tag eff' := by
  induction e with
  | const v =>
      intro stk env eff
      rfl
  | var idx =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq, stepNativeInstr, evalZirExpr]
      cases lookupEnv env idx <;> rfl
  | iAdd a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | iSub a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | iMul a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | iEq a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | iLt a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | iDivTrap a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> simp only [runNativeSeq, stepNativeInstr]
              rename_i x y
              by_cases hy : (y == 0) = true <;> simp [hy]
  | fAdd a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | fMul a b iha ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iha, evalZirExpr]
      cases evalZirExpr fp env eff a with
      | fail t eff1 => rfl
      | ok va eff1 =>
          simp only [ihb]
          cases evalZirExpr fp env eff1 b with
          | fail t eff2 => rfl
          | ok vb eff2 =>
              cases va <;> cases vb <;> rfl
  | ifElse c t e ihc iht ihe =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, ihc, evalZirExpr]
      cases evalZirExpr fp env eff c with
      | fail tag eff1 => rfl
      | ok vc eff1 =>
          cases vc with
          | bool b =>
              cases b with
              | true =>
                  simp only [runNativeSeq, stepNativeInstr]
                  rw [iht stk env eff1]
                  cases evalZirExpr fp env eff1 t <;> rfl
              | false =>
                  simp only [runNativeSeq, stepNativeInstr]
                  rw [ihe stk env eff1]
                  cases evalZirExpr fp env eff1 e <;> rfl
          | i64 _ => rfl
          | f64 _ => rfl
          | atom _ => rfl
          | rcObj _ => rfl
  | letBind rhs body ihr ihb =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, ihr, evalZirExpr]
      cases evalZirExpr fp env eff rhs with
      | fail tag eff1 => rfl
      | ok vr eff1 =>
          simp only [runNativeSeq, stepNativeInstr]
          rw [ihb stk (vr :: env) eff1]
          cases evalZirExpr fp (vr :: env) eff1 body <;> rfl
  | emitTrace evId inner ih =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, runNativeSeq, stepNativeInstr, evalZirExpr]
      exact ih stk env { eff with trace := eff.trace ++ [evId] }
  | rcAlloc handle =>
      intro stk env eff
      rfl
  | rcDrop target cont iht ihc =>
      intro stk env eff
      simp only [codegenExpr, runNativeSeq_append, iht, evalZirExpr]
      cases evalZirExpr fp env eff target with
      | fail tag eff1 => rfl
      | ok vt eff1 =>
          cases vt with
          | rcObj _ =>
              simp only [runNativeSeq, stepNativeInstr]
              exact ihc stk env { eff1 with liveObjs := eff1.liveObjs - 1 }
          | i64 _ => rfl
          | bool _ => rfl
          | f64 _ => rfl
          | atom _ => rfl

/-- Module-level compiler correctness: running `codegenModule m` yields the exact
    same `Outcome` as canonical `evalVerifiedZir m`. -/
theorem runNative_codegen_eq_evalZir (fp : IeeeF64Ops) (m : ZirModule) (input : Val) :
    runNativeImage fp (codegenModule m) input = evalVerifiedZir fp m input := by
  unfold runNativeImage codegenModule evalVerifiedZir evalResToOutcome
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [codegen_expr_sound fp m.entryBody [] [input] { trace := [], liveObjs := 0 }]
  cases evalZirExpr fp [input] { trace := [], liveObjs := 0 } m.entryBody <;> rfl

-- ============================================================================
-- Section 6: Inverse-Futamura Four-Mode Unification (M1 == M2 == M3 == M4)
-- ============================================================================

/-- M3 — Interpret ZIR: `verify(zir) -> eval_zir(zir, input)`. -/
def execM3_interpretZir (fp : IeeeF64Ops) (cap : CapMask) (m : ZirModule) (input : Val) : Outcome :=
  match verifyZir cap m with
  | .rejected tag => .fail tag [] 0
  | .verified vm => evalVerifiedZir fp vm input

/-- M4 — Compile ZIR to Native: `verify(zir) -> codegen -> W^X seal -> run_native`. -/
def execM4_compileZirToNative (fp : IeeeF64Ops) (cap : CapMask) (m : ZirModule) (input : Val) : Outcome :=
  match verifyZir cap m with
  | .rejected tag => .fail tag [] 0
  | .verified vm => runNativeImage fp (codegenModule vm) input

/-- M1 — Interpret Source: `src -> compile_zir -> verify -> eval_zir`. -/
def execM1_interpretSource
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask) (src : SourceUnit) (input : Val) : Outcome :=
  match fe.compileZir src with
  | none => .fail atomParseErr [] 0
  | some m => execM3_interpretZir fp cap m input

/-- M2 — Compile Source to Native (`zedc` compiled execution):
    `src -> compile_zir -> verify -> codegen -> W^X seal -> run_native`. -/
def execM2_compileSourceToNative
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask) (src : SourceUnit) (input : Val) : Outcome :=
  match fe.compileZir src with
  | none => .fail atomParseErr [] 0
  | some m => execM4_compileZirToNative fp cap m input

/-- M3 == M4: interpreting ZIR and compiling ZIR to native produce identical outcomes. -/
theorem m3_eq_m4 (fp : IeeeF64Ops) (cap : CapMask) (m : ZirModule) (input : Val) :
    execM3_interpretZir fp cap m input = execM4_compileZirToNative fp cap m input := by
  unfold execM3_interpretZir execM4_compileZirToNative
  cases verifyZir cap m with
  | rejected _ => rfl
  | verified vm => exact (runNative_codegen_eq_evalZir fp vm input).symm

/-- M1 == M2: interpreting source and compiling source to native produce identical outcomes. -/
theorem m1_eq_m2
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask) (src : SourceUnit) (input : Val) :
    execM1_interpretSource fe fp cap src input = execM2_compileSourceToNative fe fp cap src input := by
  unfold execM1_interpretSource execM2_compileSourceToNative
  cases fe.compileZir src with
  | none => rfl
  | some m => exact m3_eq_m4 fp cap m input

/-- **Normative Rule 1 — Four-Mode Exact Semantic Equivalence**:
    For every source unit `src` compiling to canonical `zir`, capability mask `cap`,
    `IeeeF64Ops`, and input `x`, all four modes (`M1`, `M2`, `M3`, `M4`) return the
    exact bit-identical `Outcome`. -/
theorem four_mode_exact_semantic_equivalence
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (src : SourceUnit) (zir : ZirModule) (input : Val)
    (hCompile : fe.compileZir src = some zir) :
    execM1_interpretSource fe fp cap src input = execM3_interpretZir fp cap zir input ∧
    execM3_interpretZir fp cap zir input = execM4_compileZirToNative fp cap zir input ∧
    execM4_compileZirToNative fp cap zir input = execM2_compileSourceToNative fe fp cap src input := by
  refine ⟨?_, ?_, ?_⟩
  · simp [execM1_interpretSource, hCompile]
  · exact m3_eq_m4 fp cap zir input
  · simp [execM2_compileSourceToNative, hCompile]

-- ============================================================================
-- Section 7: Unified `zedi` REPL Policies (`#auto`, `#interp`, `#jit`),
--            LiveFnSlot Tier Promotion, and Transactional Session State Machine
-- ============================================================================

/-- Execution tiering policy mirroring `zed/selfhost/zedc/repl_cmd.zed` (`FutamuraMode`). -/
inductive FutamuraPolicy where
  | auto
  | interp
  | jit
  deriving DecidableEq, Repr

/-- Execution tier of a `LiveFnSlot` (Chapter 5.8 §2.1). -/
inductive SlotTier where
  | interpretedZir
  | nativeCodePage
  deriving DecidableEq, Repr

/-- Versioned W^X `LiveFnSlot` holding canonical ZIR and optional sealed native page. -/
structure LiveFnSlot where
  version : Nat
  epoch : Nat
  callCount : Nat
  tier : SlotTier
  zir : ZirModule
  codePage : Option NativeImage

/-- Slot well-formedness invariant: if a `NativeImage` is installed, it is the exact
    `codegenModule` lowering of `slot.zir` and is W^X-sealed (`wxSealed = true`). -/
def SlotWellFormed (slot : LiveFnSlot) : Prop :=
  match slot.codePage with
  | none => slot.tier = .interpretedZir
  | some img => img = codegenModule slot.zir ∧ img.wxSealed = true

/-- Create an initial `LiveFnSlot` in `InterpretedZir` (`M3`) tier. -/
def mkInitialSlot (m : ZirModule) (epoch : Nat) : LiveFnSlot :=
  { version := 1
  , epoch := epoch
  , callCount := 0
  , tier := .interpretedZir
  , zir := m
  , codePage := none }

theorem mkInitialSlot_wellFormed (m : ZirModule) (epoch : Nat) :
    SlotWellFormed (mkInitialSlot m epoch) := rfl

/-- Decide whether `promoteSlot` should promote to `NativeCodePage` on `nextCalls`. -/
def shouldPromoteTier (policy : FutamuraPolicy) (jitThreshold nextCalls : Nat) : Bool :=
  match policy with
  | .interp => false
  | .jit => true
  | .auto => decide (nextCalls ≥ jitThreshold)

/-- Adaptive tier promotion: promote a `LiveFnSlot` from `M3` (`InterpretedZir`) to
    `M4` (`NativeCodePage`) once `callCount >= jitThreshold` (or under `#jit`),
    compiling a fresh W^X-sealed `NativeImage` and bumping `version` and `epoch`
    without mutating any prior RX page in place. -/
def promoteSlot (policy : FutamuraPolicy) (jitThreshold : Nat) (slot : LiveFnSlot) : LiveFnSlot :=
  let nextCalls := slot.callCount + 1
  if shouldPromoteTier policy jitThreshold nextCalls then
    match slot.codePage with
    | some _ => { slot with callCount := nextCalls, tier := .nativeCodePage }
    | none =>
        { slot with
          version := slot.version + 1
          epoch := slot.epoch + 1
          callCount := nextCalls
          tier := .nativeCodePage
          codePage := some (codegenModule slot.zir) }
  else
    { slot with callCount := nextCalls }

/-- `promoteSlot` preserves `slot.zir` unchanged. -/
theorem promoteSlot_zir_eq
    (policy : FutamuraPolicy) (jitThreshold : Nat) (slot : LiveFnSlot) :
    (promoteSlot policy jitThreshold slot).zir = slot.zir := by
  unfold promoteSlot
  dsimp only
  by_cases hP : shouldPromoteTier policy jitThreshold (slot.callCount + 1) = true
  · simp only [hP, ↓reduceIte]
    cases slot.codePage <;> rfl
  · simp [hP]

/-- `promoteSlot` preserves `SlotWellFormed` for every policy and threshold. -/
theorem promoteSlot_preserves_wellFormed
    (policy : FutamuraPolicy) (jitThreshold : Nat) (slot : LiveFnSlot)
    (hwf : SlotWellFormed slot) :
    SlotWellFormed (promoteSlot policy jitThreshold slot) := by
  unfold promoteSlot
  dsimp only
  by_cases hP : shouldPromoteTier policy jitThreshold (slot.callCount + 1) = true
  · simp only [hP, ↓reduceIte]
    cases hcp : slot.codePage with
    | none =>
        unfold SlotWellFormed
        exact ⟨rfl, rfl⟩
    | some img =>
        unfold SlotWellFormed at hwf ⊢
        rw [hcp] at hwf
        exact hwf
  · simp [hP]
    exact hwf

/-- `promoteSlot` monotonically advances `(version, epoch)` on fresh native publication. -/
theorem promoteSlot_monotonic_version_epoch
    (policy : FutamuraPolicy) (jitThreshold : Nat) (slot : LiveFnSlot) :
    slot.version ≤ (promoteSlot policy jitThreshold slot).version ∧
    slot.epoch ≤ (promoteSlot policy jitThreshold slot).epoch := by
  unfold promoteSlot
  dsimp only
  by_cases hP : shouldPromoteTier policy jitThreshold (slot.callCount + 1) = true
  · simp only [hP, ↓reduceIte]
    cases slot.codePage with
    | none => exact ⟨Nat.le_succ _, Nat.le_succ _⟩
    | some _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · simp [hP]

/-- Execute a `LiveFnSlot` according to its current tier (`M3` or `M4`). -/
def execSlot (fp : IeeeF64Ops) (cap : CapMask) (slot : LiveFnSlot) (input : Val) : Outcome :=
  match verifyZir cap slot.zir with
  | .rejected tag => .fail tag [] 0
  | .verified vm =>
      match slot.tier, slot.codePage with
      | .nativeCodePage, some img => runNativeImage fp img input
      | _, _ => evalVerifiedZir fp vm input

/-- Helper: `verifyZir cap m = .verified vm` implies `vm = m`. -/
theorem verifyZir_eq_of_verified {cap : CapMask} {m vm : ZirModule}
    (hV : verifyZir cap m = .verified vm) : vm = m := by
  unfold verifyZir at hV
  split at hV
  · cases hV
  · split at hV
    · cases hV
    · split at hV
      · cases hV
      · injection hV with hEq
        exact hEq.symm

/-- Executing a well-formed `LiveFnSlot` at either tier equals `execM4_compileZirToNative`. -/
theorem execSlot_eq_m4
    (fp : IeeeF64Ops) (cap : CapMask) (slot : LiveFnSlot) (input : Val)
    (hwf : SlotWellFormed slot) :
    execSlot fp cap slot input = execM4_compileZirToNative fp cap slot.zir input := by
  unfold execSlot execM4_compileZirToNative
  cases hV : verifyZir cap slot.zir with
  | rejected _ => rfl
  | verified vm =>
      have hvm : vm = slot.zir := verifyZir_eq_of_verified hV
      subst hvm
      cases slot.tier with
      | interpretedZir =>
          exact (runNative_codegen_eq_evalZir fp slot.zir input).symm
      | nativeCodePage =>
          cases hcp : slot.codePage with
          | none =>
              exact (runNative_codegen_eq_evalZir fp slot.zir input).symm
          | some img =>
              unfold SlotWellFormed at hwf
              rw [hcp] at hwf
              rw [hwf.1]

/-- Tier promotion is semantically invisible: executing a slot before or after `promoteSlot`
    produces the exact same `Outcome`. -/
theorem tier_promote_semantics_invariant
    (fp : IeeeF64Ops) (cap : CapMask) (policy : FutamuraPolicy) (jitThreshold : Nat)
    (slot : LiveFnSlot) (input : Val) (hwf : SlotWellFormed slot) :
    execSlot fp cap (promoteSlot policy jitThreshold slot) input =
      execSlot fp cap slot input := by
  have hwf' := promoteSlot_preserves_wellFormed policy jitThreshold slot hwf
  rw [execSlot_eq_m4 fp cap _ input hwf', promoteSlot_zir_eq, execSlot_eq_m4 fp cap slot input hwf]

/-- Unified `zedi` REPL evaluation entry point under any `FutamuraPolicy` (`#auto`/`#interp`/`#jit`).
    Crucially, there is NO separate AST-walking evaluator: every policy compiles through
    the single shared `fe.compileZir` frontend and dispatches to `M1`/`M2`/`M3`/`M4`. -/
def zediReplEval
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (policy : FutamuraPolicy) (jitThreshold : Nat) (priorCalls : Nat)
    (src : SourceUnit) (input : Val) : Outcome :=
  match fe.compileZir src with
  | none => .fail atomParseErr [] 0
  | some m =>
      let slot0 : LiveFnSlot := { mkInitialSlot m 0 with callCount := priorCalls }
      let slot1 : LiveFnSlot := promoteSlot policy jitThreshold slot0
      execSlot fp cap slot1 input

/-- **No Divergent Evaluator Path**:
    For EVERY `FutamuraPolicy` (`#auto`, `#interp`, `#jit`), ANY `jitThreshold`, and ANY
    invocation count `priorCalls`, `zediReplEval` returns the exact bit-identical `Outcome`
    as compiled `zedc` execution (`execM2_compileSourceToNative`). -/
theorem zedi_repl_eq_zedc_compiled
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (policy : FutamuraPolicy) (jitThreshold : Nat) (priorCalls : Nat)
    (src : SourceUnit) (input : Val) :
    zediReplEval fe fp cap policy jitThreshold priorCalls src input =
      execM2_compileSourceToNative fe fp cap src input := by
  unfold zediReplEval execM2_compileSourceToNative
  cases fe.compileZir src with
  | none => rfl
  | some m =>
      dsimp only
      have hwf0 : SlotWellFormed { mkInitialSlot m 0 with callCount := priorCalls } := rfl
      have hwf1 := promoteSlot_preserves_wellFormed policy jitThreshold _ hwf0
      rw [execSlot_eq_m4 fp cap _ input hwf1, promoteSlot_zir_eq]
      rfl

-- ============================================================================
-- Section 8: Transactional `ReplSession` & Revision-Keyed Cache Soundness
-- ============================================================================

/-- Committed REPL declaration entry (name + source text). -/
structure ReplDecl where
  name : String
  declSrc : String
  deriving DecidableEq, Repr

/-- Revision-bound query cache key mirroring `repl_session_query_key(sess.revision, expr)`. -/
structure CacheKey where
  revision : Nat
  querySrc : String
  input : Val
  deriving DecidableEq, Repr

/-- Synthesize the canonical module source for `(defs, query)` wrapping the query in
    `__zed_repl_value` (mirroring `zed/selfhost/zedc/repl/session.zed`). -/
def synthQuerySource (defs : List ReplDecl) (querySrc : String) (dotAssign : Bool) : SourceUnit :=
  let prefixSrc := defs.foldl (fun acc d => acc ++ d.declSrc ++ "\n") ""
  { sourceText := prefixSrc ++ "__zed_repl_value(x) = " ++ querySrc
  , dotAssign := dotAssign }

/-- Transactional incremental REPL session state (`ReplSession`). -/
structure ReplSession where
  dotAssign : Bool
  defs : List ReplDecl
  revision : Nat
  policy : FutamuraPolicy
  jitThreshold : Nat
  cache : List (CacheKey × Outcome)
  deriving DecidableEq, Repr

/-- Lookup a `(revision, querySrc, input)` entry in the session cache. -/
def cacheLookup (cache : List (CacheKey × Outcome)) (k : CacheKey) : Option Outcome :=
  match cache with
  | [] => none
  | (k', out) :: rest => if k' == k then some out else cacheLookup rest k

/-- Session cache soundness invariant: every entry cached under the current `sess.revision`
    equals compiled `zedc` execution of `synthQuerySource sess.defs querySrc sess.dotAssign`. -/
def CacheSound (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask) (sess : ReplSession) : Prop :=
  ∀ (k : CacheKey) (out : Outcome),
    k.revision = sess.revision →
    cacheLookup sess.cache k = some out →
    out = execM2_compileSourceToNative fe fp cap
            (synthQuerySource sess.defs k.querySrc sess.dotAssign) k.input

/-- Submit a declaration update transactionally: commit and advance `revision` (invalidating
    stale cache entries via the new revision key) ONLY if `compileZir` and `verifyZir` succeed;
    otherwise roll back atomically leaving `sess` untouched. -/
def replCommitDecl
    (fe : SharedFrontend) (cap : CapMask) (sess : ReplSession) (d : ReplDecl) :
    ReplSession × Bool :=
  let candidateDefs := sess.defs ++ [d]
  let checkSrc := synthQuerySource candidateDefs "0" sess.dotAssign
  match fe.compileZir checkSrc with
  | none => (sess, false)
  | some m =>
      match verifyZir cap m with
      | .rejected _ => (sess, false)
      | .verified _ =>
          ({ sess with
             defs := candidateDefs
             revision := sess.revision + 1
             cache := [] }, true)

/-- **Transactional Atomicity**: a rejected declaration leaves `ReplSession` bit-for-bit
    identical (zero partial state mutation). -/
theorem repl_failed_decl_preserves_session
    (fe : SharedFrontend) (cap : CapMask) (sess : ReplSession) (d : ReplDecl)
    (hFail : (replCommitDecl fe cap sess d).2 = false) :
    (replCommitDecl fe cap sess d).1 = sess := by
  unfold replCommitDecl at hFail ⊢
  dsimp only at hFail ⊢
  cases hC : fe.compileZir (synthQuerySource (sess.defs ++ [d]) "0" sess.dotAssign) with
  | none => rfl
  | some m =>
      rw [hC] at hFail
      dsimp only at hFail ⊢
      cases hV : verifyZir cap m with
      | rejected _ => rfl
      | verified _ =>
          rw [hV] at hFail
          cases hFail

/-- **Commit Preserves Cache Soundness**: committing a valid declaration clears the old
    revision cache and preserves `CacheSound`. -/
theorem repl_commit_preserves_cacheSound
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (sess : ReplSession) (d : ReplDecl)
    (hSound : CacheSound fe fp cap sess) :
    CacheSound fe fp cap (replCommitDecl fe cap sess d).1 := by
  unfold replCommitDecl
  dsimp only
  cases fe.compileZir (synthQuerySource (sess.defs ++ [d]) "0" sess.dotAssign) with
  | none => exact hSound
  | some m =>
      dsimp only
      cases verifyZir cap m with
      | rejected _ => exact hSound
      | verified _ =>
          intro k out _ hLook
          cases hLook

/-- Submit a query expression to `ReplSession`: on cache hit, return cached `Outcome`;
    on miss, evaluate via `zediReplEval` and insert under `(sess.revision, querySrc, input)`. -/
def replEvalQuery
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (sess : ReplSession) (priorCalls : Nat) (querySrc : String) (input : Val) :
    ReplSession × Outcome × Bool :=
  let key : CacheKey := { revision := sess.revision, querySrc := querySrc, input := input }
  match cacheLookup sess.cache key with
  | some out => (sess, out, true)
  | none =>
      let src := synthQuerySource sess.defs querySrc sess.dotAssign
      let out := zediReplEval fe fp cap sess.policy sess.jitThreshold priorCalls src input
      ({ sess with cache := (key, out) :: sess.cache }, out, false)

/-- **Revision-Keyed Cache Hit & Miss Soundness**:
    Whether a REPL query hits or misses the cache, its returned `Outcome` equals fresh
    compiled `zedc` execution, and the updated session preserves `CacheSound`. -/
theorem repl_eval_query_eq_zedc_and_preserves_cacheSound
    (fe : SharedFrontend) (fp : IeeeF64Ops) (cap : CapMask)
    (sess : ReplSession) (priorCalls : Nat) (querySrc : String) (input : Val)
    (hSound : CacheSound fe fp cap sess) :
    (replEvalQuery fe fp cap sess priorCalls querySrc input).2.1 =
      execM2_compileSourceToNative fe fp cap
        (synthQuerySource sess.defs querySrc sess.dotAssign) input ∧
    CacheSound fe fp cap (replEvalQuery fe fp cap sess priorCalls querySrc input).1 := by
  unfold replEvalQuery
  dsimp only
  cases hHit : cacheLookup sess.cache { revision := sess.revision, querySrc := querySrc, input := input } with
  | some out =>
      refine ⟨hSound _ out rfl hHit, hSound⟩
  | none =>
      have hEq := zedi_repl_eq_zedc_compiled fe fp cap sess.policy sess.jitThreshold priorCalls
                    (synthQuerySource sess.defs querySrc sess.dotAssign) input
      refine ⟨hEq, ?_⟩
      intro k out hkRev hLook
      simp only [cacheLookup] at hLook
      by_cases hKey : ({ revision := sess.revision, querySrc := querySrc, input := input } == k) = true
      · simp only [hKey, ↓reduceIte] at hLook
        have hkEq : { revision := sess.revision, querySrc := querySrc, input := input } = k :=
          eq_of_beq hKey
        cases hkEq
        injection hLook with hOut
        rw [← hOut]
        exact hEq
      · simp only [hKey, Bool.false_eq_true, ↓reduceIte] at hLook
        exact hSound k out hkRev hLook

-- ============================================================================
-- Section 9: Fail-Closed Verification & Perceus Zero-Leak RC Balance
-- ============================================================================

/-- Unverified or RC-unbalanced ZIR fails closed with `#invalidZir` in all ZIR modes. -/
theorem unverified_zir_fails_closed
    (fp : IeeeF64Ops) (cap : CapMask) (m : ZirModule) (input : Val)
    (hBad : m.validated = false ∨ m.rcBalanced = false ∨ m.traceCertOk = false) :
    execM3_interpretZir fp cap m input = .fail atomInvalidZir [] 0 ∧
    execM4_compileZirToNative fp cap m input = .fail atomInvalidZir [] 0 := by
  have hCond : (!m.validated || !m.rcBalanced || !m.traceCertOk) = true := by
    rcases hBad with h | h | h <;> simp [h]
  have hRej : verifyZir cap m = .rejected atomInvalidZir := by
    unfold verifyZir
    simp [hCond]
  simp [execM3_interpretZir, execM4_compileZirToNative, hRej]

/-- Capability-exceeding ZIR fails closed with `#capDenied` in all ZIR modes. -/
theorem cap_denied_fails_closed
    (fp : IeeeF64Ops) (cap : CapMask) (m : ZirModule) (input : Val)
    (hVal : m.validated = true) (hRc : m.rcBalanced = true) (hTr : m.traceCertOk = true)
    (hNoCap : capSubset m.requiredCaps cap = false) :
    execM3_interpretZir fp cap m input = .fail atomCapDenied [] 0 ∧
    execM4_compileZirToNative fp cap m input = .fail atomCapDenied [] 0 := by
  have hRej : verifyZir cap m = .rejected atomCapDenied := by
    unfold verifyZir
    simp [hVal, hRc, hTr, hNoCap]
  simp [execM3_interpretZir, execM4_compileZirToNative, hRej]

/-- Static syntactic Perceus zero-leak balance predicate (`RcZeroDelta`):
    every `rcAlloc` is paired with a matching `rcDrop` and no branch leaks handles. -/
inductive RcZeroDelta : ZirExpr → Prop where
  | const (v : Val) : RcZeroDelta (.const v)
  | var (idx : Nat) : RcZeroDelta (.var idx)
  | iAdd {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iAdd a b)
  | iSub {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iSub a b)
  | iMul {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iMul a b)
  | iEq {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iEq a b)
  | iLt {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iLt a b)
  | iDivTrap {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.iDivTrap a b)
  | fAdd {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.fAdd a b)
  | fMul {a b} : RcZeroDelta a → RcZeroDelta b → RcZeroDelta (.fMul a b)
  | ifElse {c t e} : RcZeroDelta c → RcZeroDelta t → RcZeroDelta e → RcZeroDelta (.ifElse c t e)
  | letBind {rhs body} : RcZeroDelta rhs → RcZeroDelta body → RcZeroDelta (.letBind rhs body)
  | emitTrace {evId inner} : RcZeroDelta inner → RcZeroDelta (.emitTrace evId inner)
  | scopedAllocDrop (handle : Nat) {cont} :
      RcZeroDelta cont → RcZeroDelta (.rcDrop (.rcAlloc handle) cont)

/-- Helper: live object count extracted from `EvalRes`. -/
def evalResLiveObjs : EvalRes → Nat
  | .ok _ st => st.liveObjs
  | .fail _ st => st.liveObjs

/-- Helper: live object count extracted from `Outcome`. -/
def outcomeLiveObjs : Outcome → Nat
  | .ok _ _ n => n
  | .fail _ _ n => n

/-- Every `RcZeroDelta` expression preserves `liveObjs` identically on both success and failure. -/
theorem rcZeroDelta_preserves_liveObjs (fp : IeeeF64Ops) {e : ZirExpr} (hBal : RcZeroDelta e) :
    ∀ (env : List Val) (st : EffectState),
      evalResLiveObjs (evalZirExpr fp env st e) = st.liveObjs := by
  induction hBal with
  | const _ => intro _ _; rfl
  | var _ =>
      intro env st
      simp only [evalZirExpr]
      cases lookupEnv env _ <;> rfl
  | iAdd _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | iSub _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | iMul _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | iEq _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | iLt _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | iDivTrap _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb
              all_goals try exact hb.trans ha
              rename_i x y
              by_cases hy : (y == 0) = true <;> simp only [hy, ↓reduceIte, evalResLiveObjs] <;> exact hb.trans ha
  | fAdd _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | fMul _ _ iha ihb =>
      intro env st
      simp only [evalZirExpr]
      have ha := iha env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at ha; exact ha
      | ok va st1 =>
          rw [h1] at ha
          have hb := ihb env st1
          dsimp only
          cases h2 : evalZirExpr fp env st1 _ with
          | fail _ st2 => rw [h2] at hb; exact hb.trans ha
          | ok vb st2 =>
              rw [h2] at hb
              dsimp only
              cases va <;> cases vb <;> exact hb.trans ha
  | ifElse _ _ _ ihc iht ihe =>
      intro env st
      simp only [evalZirExpr]
      have hc := ihc env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at hc; exact hc
      | ok vc st1 =>
          rw [h1] at hc
          dsimp only
          cases vc with
          | bool b =>
              cases b with
              | true => exact (iht env st1).trans hc
              | false => exact (ihe env st1).trans hc
          | i64 _ => exact hc
          | f64 _ => exact hc
          | atom _ => exact hc
          | rcObj _ => exact hc
  | letBind _ _ ihr ihb =>
      intro env st
      simp only [evalZirExpr]
      have hr := ihr env st
      cases h1 : evalZirExpr fp env st _ with
      | fail _ st1 => rw [h1] at hr; exact hr
      | ok vr st1 =>
          rw [h1] at hr
          dsimp only
          exact (ihb (vr :: env) st1).trans hr
  | emitTrace _ ih =>
      intro env st
      simp only [evalZirExpr]
      exact ih env { st with trace := st.trace ++ [_] }
  | scopedAllocDrop handle _ ihc =>
      intro env st
      simp only [evalZirExpr, Nat.add_sub_cancel]
      exact ihc env { trace := st.trace, liveObjs := st.liveObjs }

/-- **Perceus Zero-Leak Teardown Theorem**:
    For any `ZirModule` whose body satisfies `RcZeroDelta`, both `evalVerifiedZir` (M1/M3)
    and `runNativeImage (codegenModule m)` (M2/M4) terminate with `liveObjs = 0`. -/
theorem rc_balanced_zero_leak (fp : IeeeF64Ops) (m : ZirModule) (input : Val)
    (hBal : RcZeroDelta m.entryBody) :
    outcomeLiveObjs (evalVerifiedZir fp m input) = 0 ∧
    outcomeLiveObjs (runNativeImage fp (codegenModule m) input) = 0 := by
  have hEval : outcomeLiveObjs (evalVerifiedZir fp m input) = 0 := by
    unfold evalVerifiedZir
    have h := rcZeroDelta_preserves_liveObjs fp hBal [input] { trace := [], liveObjs := 0 }
    cases hr : evalZirExpr fp [input] { trace := [], liveObjs := 0 } m.entryBody with
    | ok _ st =>
        rw [hr] at h
        exact h
    | fail _ st =>
        rw [hr] at h
        exact h
  refine ⟨hEval, ?_⟩
  rw [runNative_codegen_eq_evalZir]
  exact hEval

-- ============================================================================
-- Section 10: Concrete Negative-Control Counterexample / Refutation Theorems
-- ============================================================================

/-- Reference IEEE-754 witness oracle (bit-preserving xor/or placeholder for concrete tests). -/
def witnessF64Ops : IeeeF64Ops :=
  { fadd := fun a b => if a == f64PosZero then b else a
  , fmul := fun a b => a ^^^ b }

/-- **Negative Control 1 — Divergent AST-Walking REPL Evaluator Breaks Parity**:
    Suppose a naive separate REPL evaluator (`divergentAstEvalDivZeroTotal`) evaluates
    `iDivTrap x 0` to total `0` instead of trapping with canonical `#divByZero`.
    Then it strictly diverges from compiled `zedc` execution (`execM4_compileZirToNative`). -/
def divergentAstEvalDivZeroTotal (e : ZirExpr) : Outcome :=
  match e with
  | .iDivTrap (.const (.i64 x)) (.const (.i64 y)) =>
      if y == 0 then .ok (.i64 0) [] 0 else .ok (.i64 (x / y)) [] 0
  | _ => .fail atomInvalidZir [] 0

def witnessDivZeroModule : ZirModule :=
  { entryBody := .iDivTrap (.const (.i64 42)) (.const (.i64 0))
  , requiredCaps := { bits := 1 }
  , codeFacet := .publicFacet
  , dataFacet := .publicFacet
  , isCryptoSafe := false
  , validated := true
  , rcBalanced := true
  , traceCertOk := true
  , sigHash := 101
  , alphaHash := 202 }

theorem neg_ctrl_1_divergent_ast_eval_breaks_parity :
    divergentAstEvalDivZeroTotal witnessDivZeroModule.entryBody ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } witnessDivZeroModule (.i64 0) := by
  decide

/-- **Negative Control 2 — Stale Cache Without Revision Key Breaks Parity**:
    A naive REPL cache keyed only by `querySrc` (omitting `revision`) returns the old
    binding's value `10` after a declaration redefines `x = 20`, diverging from `zedc`. -/
def naiveUnversionedCacheLookup (cache : List (String × Outcome)) (q : String) : Option Outcome :=
  match cache with
  | [] => none
  | (q', out) :: rest => if q' == q then some out else naiveUnversionedCacheLookup rest q

def staleCacheExample : List (String × Outcome) :=
  [("x", .ok (.i64 10) [] 0)]

def updatedModuleX20 : ZirModule :=
  { entryBody := .const (.i64 20)
  , requiredCaps := { bits := 1 }
  , codeFacet := .publicFacet
  , dataFacet := .publicFacet
  , isCryptoSafe := false
  , validated := true
  , rcBalanced := true
  , traceCertOk := true
  , sigHash := 301
  , alphaHash := 302 }

theorem neg_ctrl_2_stale_cache_without_revision_key_unsound :
    naiveUnversionedCacheLookup staleCacheExample "x" ≠
      some (execM4_compileZirToNative witnessF64Ops { bits := 1 } updatedModuleX20 (.i64 0)) := by
  decide

/-- **Negative Control 3 — Bypassing `verifyZir` Breaks Capability Isolation**:
    If a REPL path skips `verifyZir` and directly calls `evalVerifiedZir`, a module
    requiring capability bit `2` (`livePatchCap`) succeeds under capability bit `1`
    instead of failing closed with `#capDenied`. -/
def capExceedingModule : ZirModule :=
  { entryBody := .const (.i64 7)
  , requiredCaps := { bits := 2 }
  , codeFacet := .publicFacet
  , dataFacet := .publicFacet
  , isCryptoSafe := false
  , validated := true
  , rcBalanced := true
  , traceCertOk := true
  , sigHash := 401
  , alphaHash := 402 }

theorem neg_ctrl_3_unverified_zir_bypass_breaks_cap_isolation :
    evalVerifiedZir witnessF64Ops capExceedingModule (.i64 0) ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } capExceedingModule (.i64 0) ∧
    execM4_compileZirToNative witnessF64Ops { bits := 1 } capExceedingModule (.i64 0) =
      .fail atomCapDenied [] 0 := by
  decide

/-- **Negative Control 4 — Signed-Zero / NaN Canonicalization Breaks Bit-Exact `f64` Parity**:
    A divergent REPL float evaluator that normalizes `-0.0` to `+0.0` or collapses distinct
    quiet-NaN payloads (`f64QNaN1` vs `f64QNaN2`) diverges bit-for-bit from compiled `zedc`. -/
def buggyNormalizeF64 (bits : UInt64) : UInt64 :=
  if bits == f64NegZero then f64PosZero else bits

def negZeroModule : ZirModule :=
  { entryBody := .const (.f64 f64NegZero)
  , requiredCaps := { bits := 1 }
  , codeFacet := .publicFacet
  , dataFacet := .publicFacet
  , isCryptoSafe := false
  , validated := true
  , rcBalanced := true
  , traceCertOk := true
  , sigHash := 501
  , alphaHash := 502 }

theorem neg_ctrl_4_signed_zero_and_nan_collapse_breaks_f64_parity :
    Outcome.ok (.f64 (buggyNormalizeF64 f64NegZero)) [] 0 ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } negZeroModule (.i64 0) ∧
    Val.f64 f64QNaN1 ≠ Val.f64 f64QNaN2 := by
  decide

/-- **Negative Control 5 — Unbalanced `rcAlloc` Leaks Heap Objects**:
    Evaluating an unbalanced `rcAlloc` without a matching `rcDrop` leaves `liveObjs = 1 ≠ 0`
    on teardown, proving that `rcBalanced` verification is necessary for zero-leak balance. -/
def leakyRcModule : ZirModule :=
  { entryBody := .rcAlloc 99
  , requiredCaps := { bits := 1 }
  , codeFacet := .publicFacet
  , dataFacet := .publicFacet
  , isCryptoSafe := false
  , validated := true
  , rcBalanced := false
  , traceCertOk := true
  , sigHash := 601
  , alphaHash := 602 }

theorem neg_ctrl_5_unbalanced_rc_leaks_objects :
    outcomeLiveObjs (evalVerifiedZir witnessF64Ops leakyRcModule (.i64 0)) = 1 ∧
    outcomeLiveObjs (runNativeImage witnessF64Ops (codegenModule leakyRcModule) (.i64 0)) = 1 ∧
    execM4_compileZirToNative witnessF64Ops { bits := 1 } leakyRcModule (.i64 0) =
      .fail atomInvalidZir [] 0 := by
  decide

-- ============================================================================
-- Section 11: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- **Master Soundness Theorem**:
    Unifies:
    (1) Compiler correctness (`runNative ∘ codegen == evalZir`),
    (2) Four-mode inverse-Futamura equivalence (`M1 == M3 == M4 == M2`),
    (3) No divergent evaluator path (`zediReplEval == zedc` across `#auto`/`#interp`/`#jit`),
    (4) Adaptive break-even tier promotion semantic invariance (`M3 -> M4`),
    (5) Transactional declaration rollback atomicity,
    (6) Revision-keyed REPL query cache soundness & preservation,
    (7) Perceus zero-leak balance (`liveObjs = 0`) across both `evalZir` and `runNative`,
    (8) Fail-closed capability isolation (`#capDenied`) and unverified ZIR rejection (`#invalidZir`),
    (9) All five concrete negative-control refutations. -/
theorem futamura_repl_eval_unification_master_sound :
    -- (1) Compiler correctness: native lowering equals canonical ZIR evaluation
    (∀ fp m input, runNativeImage fp (codegenModule m) input = evalVerifiedZir fp m input) ∧
    -- (2) Four-mode exact semantic equivalence (M1 == M3 == M4 == M2)
    (∀ fe fp cap src zir input, fe.compileZir src = some zir →
      execM1_interpretSource fe fp cap src input = execM3_interpretZir fp cap zir input ∧
      execM3_interpretZir fp cap zir input = execM4_compileZirToNative fp cap zir input ∧
      execM4_compileZirToNative fp cap zir input = execM2_compileSourceToNative fe fp cap src input) ∧
    -- (3) Unified `zedi` REPL equals compiled `zedc` across all policies & call counts
    (∀ fe fp cap policy jitThreshold priorCalls src input,
      zediReplEval fe fp cap policy jitThreshold priorCalls src input =
        execM2_compileSourceToNative fe fp cap src input) ∧
    -- (4) Adaptive tier promotion preserves exact semantics
    (∀ fp cap policy jitThreshold slot input, SlotWellFormed slot →
      execSlot fp cap (promoteSlot policy jitThreshold slot) input =
        execSlot fp cap slot input) ∧
    -- (5) Transactional declaration rollback atomicity
    (∀ fe cap sess d, (replCommitDecl fe cap sess d).2 = false →
      (replCommitDecl fe cap sess d).1 = sess) ∧
    -- (6) Revision-keyed query cache soundness & preservation
    (∀ fe fp cap sess priorCalls querySrc input, CacheSound fe fp cap sess →
      (replEvalQuery fe fp cap sess priorCalls querySrc input).2.1 =
        execM2_compileSourceToNative fe fp cap
          (synthQuerySource sess.defs querySrc sess.dotAssign) input ∧
      CacheSound fe fp cap (replEvalQuery fe fp cap sess priorCalls querySrc input).1) ∧
    -- (7) Perceus zero-leak balance across `evalZir` and `runNative`
    (∀ fp m input, RcZeroDelta m.entryBody →
      outcomeLiveObjs (evalVerifiedZir fp m input) = 0 ∧
      outcomeLiveObjs (runNativeImage fp (codegenModule m) input) = 0) ∧
    -- (8) Fail-closed capability & unverified ZIR isolation
    (∀ fp cap m input, m.validated = false ∨ m.rcBalanced = false ∨ m.traceCertOk = false →
      execM3_interpretZir fp cap m input = .fail atomInvalidZir [] 0 ∧
      execM4_compileZirToNative fp cap m input = .fail atomInvalidZir [] 0) ∧
    -- (9) Concrete negative-control refutations
    (divergentAstEvalDivZeroTotal witnessDivZeroModule.entryBody ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } witnessDivZeroModule (.i64 0) ∧
     naiveUnversionedCacheLookup staleCacheExample "x" ≠
      some (execM4_compileZirToNative witnessF64Ops { bits := 1 } updatedModuleX20 (.i64 0)) ∧
     evalVerifiedZir witnessF64Ops capExceedingModule (.i64 0) ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } capExceedingModule (.i64 0) ∧
     Outcome.ok (.f64 (buggyNormalizeF64 f64NegZero)) [] 0 ≠
      execM4_compileZirToNative witnessF64Ops { bits := 1 } negZeroModule (.i64 0) ∧
     outcomeLiveObjs (evalVerifiedZir witnessF64Ops leakyRcModule (.i64 0)) = 1) := by
  exact ⟨ runNative_codegen_eq_evalZir
        , fun fe fp cap src zir input h => four_mode_exact_semantic_equivalence fe fp cap src zir input h
        , zedi_repl_eq_zedc_compiled
        , fun fp cap policy jitThreshold slot input hwf =>
            tier_promote_semantics_invariant fp cap policy jitThreshold slot input hwf
        , fun fe cap sess d hFail => repl_failed_decl_preserves_session fe cap sess d hFail
        , fun fe fp cap sess priorCalls querySrc input hS =>
            repl_eval_query_eq_zedc_and_preserves_cacheSound fe fp cap sess priorCalls querySrc input hS
        , fun fp m input hBal => rc_balanced_zero_leak fp m input hBal
        , fun fp cap m input hBad => unverified_zir_fails_closed fp cap m input hBad
        , ⟨ neg_ctrl_1_divergent_ast_eval_breaks_parity
          , neg_ctrl_2_stale_cache_without_revision_key_unsound
          , neg_ctrl_3_unverified_zir_bypass_breaks_cap_isolation.1
          , neg_ctrl_4_signed_zero_and_nan_collapse_breaks_f64_parity.1
          , neg_ctrl_5_unbalanced_rc_leaks_objects.1 ⟩ ⟩

#print axioms futamura_repl_eval_unification_master_sound

end ZedVerify.FutamuraReplEvalUnificationSound
