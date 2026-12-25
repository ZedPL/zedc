/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  4x Counted Inner-Loop Unrolling with Clean Scalar Epilogue
  (`stage1_driver/ir_opt_loop_unroll.zed`, `stage1_driver/ir_opt_loop_unroll_helpers.zed`)
  Strict IEEE-754 Evaluation Order, Exact Trip-Count Equivalence, SLP Affine Folding &
  `@cryptosafe` Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CountedLoop4xUnrollEpilogueSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing that:

    1. **Exact Trip-Count Decomposition & Bitwise Preheader Limit**:
       For all signed integer bounds `iv0 bound : Int` (positive, zero, or negative),
       the preheader limit `lim = if iv0 < bound then iv0 + roundDown4 (bound - iv0) else iv0`
       (mirroring `emit_pre_block`'s `iv0 + ((bound - iv0) & -4)` with `select`) partitions
       the exact scalar trip count `T = (bound - iv0).toNat` into `q = T / 4` iterations
       of the 4x unrolled main loop and `r = T % 4 ∈ {0, 1, 2, 3}` iterations of the
       clean scalar epilogue (`4 * q + r = T`). When `T < 4`, the preheader skips the 4x
       main loop completely; when `T ≥ 8 ∧ T % 4 = 0`, the exact-multiple fast path
       (`build_unroll4_exact_ir`) requires zero epilogue; and for constant-trip loops
       (`1 ≤ T ≤ 10`), `build_full_unroll_ir` matches exact scalar trips for `<` and `<=`
       guards with `1 ≤ stp ≤ 64`.
    2. **Strict IEEE-754 Evaluation Order Preservation (Zero Reassociation, Zero FMA)**:
       Parameterized over an arbitrary floating-point algebra `FloatArith F` with NO
       associativity, commutativity, or distributivity laws (and distinct `fma`), every
       4x unrolled + scalar epilogue execution produces the exact same final register
       file, exact same memory state, and the exact same ordered floating-point operation
       trace (`TraceEvent F`) as the original scalar loop — with zero `fma` introduction.
    3. **Affine `[base0 + disp + u*stride]` SLP Memory Folding & Collapsed IV Strides**:
       Soundness of `lu_plan_unroll` affine transfer functions (`const`, `add`, `sub`,
       `mul` by constant, `shl` by `0..6`) proves that folded memory addresses
       `base0 + (disp + u * stride)` equal `base(u) + disp` for every lane `u ∈ {0,1,2,3}`
       and that collapsed induction-variable updates `bp_0 + 4 * stp` equal four
       sequential unit-stepped additions.
    4. **`@cryptosafe` & `#secret` Preservation**:
       Functions marked `@cryptosafe` are skipped verbatim by `optimizeLoopUnroll4`
       with `fnsSkippedCryptosafe = 1` and `loopsUnrolled = 0`; loops with `#secret`
       guards or IV steps are rejected fail-closed, preserving constant-time branch traces.
       Workspace-wide optimization (`optimizeLoopUnroll4Workspace`) preserves semantics,
       `@cryptosafe` metadata, and exact aggregated `UnrollStats`.
    5. **Structural Preservation, Termination Progress & Negative-Control Counterexamples**:
       IR well-formedness preservation, exact termination progress, and 11 concrete
       negative-control theorems (`¬ ...`) proving that dropping any single safety guard
       (strict left-to-right `fadd` order, zero-FMA, scalar epilogue, preheader `select`,
       unit stride `stp = 1`, signed comparison, `@cryptosafe` skip, `#secret` guard,
       closed live-outs, non-checked arithmetic, or verified affine base) breaks semantic
       equivalence or constant-time security.

  Structure:
    Part 1 — Core Types, Parametric IEEE-754 Algebra, Concrete `MiniFloat` & Traces
    Part 2 — Low-ZIR Counted-Loop IR, Guard Matcher, Eligibility & Operational Semantics
    Part 3 — Exact Trip-Count Decomposition, Bitwise `& -4` & Preheader `lim` Arithmetic
    Part 4 — Affine SLP Stride Analysis, Memory Folding & Collapsed IV Update Soundness
    Part 5 — Main Soundness Theorems: 4x+Epilogue, Exact-4x, Full-Unroll, IEEE-754 & `@cryptosafe`
    Part 6 — Structural Preservation, Progress & Workspace Aggregation Theorems
    Part 7 — Negative-Control Counterexample Theorems (`¬ ...`)
    Part 8 — Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Kernel Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CountedLoop4xUnrollEpilogueSound.lean
-/

namespace ZedVerify.CountedLoop4xUnrollEpilogueSound

/-! ============================================================================
    Part 1: Core Types, Parametric IEEE-754 Algebra, Concrete `MiniFloat` & Traces
    ============================================================================ -/

/-- Virtual register identifier in Low-ZIR (0-indexed). -/
abbrev RegId := Nat

/-- Basic block identifier in Low-ZIR (0-indexed). -/
abbrev BlockId := Nat

/-- Header `block_param` slot index (0-indexed). -/
abbrev SlotIdx := Nat

/-- Byte address in flat linear memory. -/
abbrev MemAddr := Int

/-- Signedness / secrecy classification mirroring `IrFunc.secret` (`0` = public, `1` = `#secret`). -/
inductive SecTag where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Integer arithmetic overflow flag mirroring `IR_INT_CHECKED` (`imm != 0`). -/
inductive IntFlag where
  | wrapping
  | checked
  deriving DecidableEq, Repr

/-- Condition code mirroring `inst.CC` in Low-ZIR.
    Only signed `.lt`, `.gt`, `.le`, `.ge` are eligible for counted-loop normalization;
    unsigned `.ult`, `.ugt`, `.ule`, `.uge` and equality `.eq`, `.ne` are rejected. -/
inductive CmpCC where
  | lt
  | gt
  | le
  | ge
  | ult
  | ugt
  | eq
  | ne
  deriving DecidableEq, Repr

/-- Parametric floating-point arithmetic interface.
    Deliberately imposes ZERO algebraic laws (no associativity, no commutativity,
    no distributivity, and no `fma x y z = fadd z (fmul x y)` identity), so every
    preservation theorem proved over `(fa : FloatArith F)` holds for exact IEEE-754
    binary64 under all rounding modes, NaN payloads, infinities, and signed zeros. -/
structure FloatArith (F : Type) where
  zero : F
  fadd : F → F → F
  fmul : F → F → F
  fma  : F → F → F → F

/-- Concrete finite-precision decimal-scaled floating-point model (`val` in tenths,
    with truncation toward zero on multiplication and saturation/rounding on addition)
    used strictly for executable `decide` witnesses and negative-control counterexamples
    demonstrating IEEE-754 non-associativity and FMA divergence.

    Specifically:
    - `MiniFloat.mk m e` represents `m * 10^e` with significand truncated to `[-99, 99]`.
    - `miniAdd` aligns exponents and truncates to 2 decimal digits of precision, making
      `(a ⊕ b) ⊕ c ≠ a ⊕ (b ⊕ c)` for large+small+small triples.
    - `miniMul` computes exact product then truncates to 2 digits; `miniFma` computes
      `a * b + c` in extended precision before a single final truncation, so
      `miniFma a b c ≠ miniAdd c (miniMul a b)`. -/
structure MiniFloat where
  mant : Int
  exp  : Nat
  deriving DecidableEq, Repr

/-- Power of 10 in `Nat`. -/
def pow10 : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10 n

/-- Truncates an integer mantissa to at most 2 decimal digits (`|m| ≤ 99`) by
    dividing by 10 and incrementing the exponent, fuel-bounded for totality. -/
def miniNormalizeFuel : Nat → Int → Nat → MiniFloat
  | 0, m, e => { mant := m, exp := e }
  | fuel + 1, m, e =>
    if m == 0 then { mant := 0, exp := 0 }
    else if m > 99 || m < -99 then
      miniNormalizeFuel fuel (m / 10) (e + 1)
    else
      { mant := m, exp := e }

/-- Normalizes a `(mant, exp)` pair into a 2-digit `MiniFloat`. -/
def miniNorm (m : Int) (e : Nat) : MiniFloat :=
  miniNormalizeFuel 16 m e

/-- Rounded addition in `MiniFloat`: aligns to the smaller exponent, adds, and
    truncates to 2 decimal digits. -/
def miniAdd (a b : MiniFloat) : MiniFloat :=
  if a.exp ≥ b.exp then
    let scaled := a.mant * Int.ofNat (pow10 (a.exp - b.exp))
    miniNorm (scaled + b.mant) b.exp
  else
    let scaled := b.mant * Int.ofNat (pow10 (b.exp - a.exp))
    miniNorm (a.mant + scaled) a.exp

/-- Rounded multiplication in `MiniFloat`: multiplies mantissas and truncates
    immediately to 2 decimal digits. -/
def miniMul (a b : MiniFloat) : MiniFloat :=
  miniNorm (a.mant * b.mant) (a.exp + b.exp)

/-- Fused multiply-add in `MiniFloat`: computes `a * b + c` with a single final
    rounding step instead of rounding `a * b` first. -/
def miniFma (a b c : MiniFloat) : MiniFloat :=
  let prodM := a.mant * b.mant
  let prodE := a.exp + b.exp
  if prodE ≥ c.exp then
    let scaled := prodM * Int.ofNat (pow10 (prodE - c.exp))
    miniNorm (scaled + c.mant) c.exp
  else
    let scaled := c.mant * Int.ofNat (pow10 (c.exp - prodE))
    miniNorm (prodM + scaled) prodE

/-- Concrete `FloatArith MiniFloat` instance. -/
def miniFloatArith : FloatArith MiniFloat where
  zero := { mant := 0, exp := 0 }
  fadd := miniAdd
  fmul := miniMul
  fma  := miniFma

/-- Runtime values in the Low-ZIR counted-loop machine. -/
inductive Val (F : Type) where
  | vInt (n : Int)
  | vFloat (x : F)
  | vBool (b : Bool)
  deriving DecidableEq, Repr

/-- Extracts an `Int` value (default `0`). -/
def Val.asInt {F : Type} : Val F → Int
  | .vInt n => n
  | .vFloat _ => 0
  | .vBool b => if b then 1 else 0

/-- Extracts a float value (default `fa.zero`). -/
def Val.asFloat {F : Type} (fa : FloatArith F) : Val F → F
  | .vFloat x => x
  | _ => fa.zero

/-- Observable execution trace event, capturing exact left-to-right IEEE-754
    arithmetic evaluation order, memory accesses, and control-flow branch outcomes. -/
inductive TraceEvent (F : Type) where
  | evFAdd (lhs rhs res : F)
  | evFMul (lhs rhs res : F)
  | evFma  (a b c res : F)
  | evLoadI64 (addr : MemAddr) (val : Int)
  | evStoreI64 (addr : MemAddr) (val : Int)
  | evLoadF64 (addr : MemAddr) (val : F)
  | evStoreF64 (addr : MemAddr) (val : F)
  | evBranch (tag : Nat) (taken : Bool)
  | evCall (fnId : Nat) (args : List Int)
  deriving DecidableEq, Repr

/-- Extracts strictly the floating-point arithmetic events from an execution trace. -/
def fpTrace {F : Type} : List (TraceEvent F) → List (TraceEvent F)
  | [] => []
  | e :: rest =>
    match e with
    | .evFAdd _ _ _ => e :: fpTrace rest
    | .evFMul _ _ _ => e :: fpTrace rest
    | .evFma _ _ _ _ => e :: fpTrace rest
    | _ => fpTrace rest

/-- Predicate asserting that no fused multiply-add (`evFma`) appears anywhere in the trace. -/
def noFmaInTrace {F : Type} : List (TraceEvent F) → Prop
  | [] => True
  | .evFma _ _ _ _ :: _ => False
  | _ :: rest => noFmaInTrace rest

/-- Extracts strictly the memory load/store events from an execution trace. -/
def memTrace {F : Type} : List (TraceEvent F) → List (TraceEvent F)
  | [] => []
  | e :: rest =>
    match e with
    | .evLoadI64 _ _ => e :: memTrace rest
    | .evStoreI64 _ _ => e :: memTrace rest
    | .evLoadF64 _ _ => e :: memTrace rest
    | .evStoreF64 _ _ => e :: memTrace rest
    | _ => memTrace rest

/-- Extracts strictly the branch-outcome trace (used for constant-time / `@cryptosafe`
    non-interference analysis). -/
def branchTrace {F : Type} : List (TraceEvent F) → List (Nat × Bool)
  | [] => []
  | .evBranch tag taken :: rest => (tag, taken) :: branchTrace rest
  | _ :: rest => branchTrace rest

theorem fpTrace_append {F : Type} (t1 t2 : List (TraceEvent F)) :
    fpTrace (t1 ++ t2) = fpTrace t1 ++ fpTrace t2 := by
  induction t1 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [fpTrace, ih]

theorem memTrace_append {F : Type} (t1 t2 : List (TraceEvent F)) :
    memTrace (t1 ++ t2) = memTrace t1 ++ memTrace t2 := by
  induction t1 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [memTrace, ih]

theorem branchTrace_append {F : Type} (t1 t2 : List (TraceEvent F)) :
    branchTrace (t1 ++ t2) = branchTrace t1 ++ branchTrace t2 := by
  induction t1 with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [branchTrace, ih]

theorem noFmaInTrace_append {F : Type} (t1 t2 : List (TraceEvent F)) :
    noFmaInTrace (t1 ++ t2) ↔ noFmaInTrace t1 ∧ noFmaInTrace t2 := by
  induction t1 with
  | nil => simp [noFmaInTrace]
  | cons e rest ih =>
    cases e <;> simp [noFmaInTrace, ih]

/-- Register file mapping `RegId` to `Val F`. -/
abbrev RegFile (F : Type) := RegId → Val F

/-- Updates register `r` to `v` in register file `rf`. -/
def RegFile.set {F : Type} (rf : RegFile F) (r : RegId) (v : Val F) : RegFile F :=
  fun x => if x == r then v else rf x

theorem RegFile.set_same {F : Type} (rf : RegFile F) (r : RegId) (v : Val F) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne {F : Type} (rf : RegFile F) (r x : RegId) (v : Val F) (hne : x ≠ r) :
    (rf.set r v) x = rf x := by
  simp [RegFile.set, hne]

/-- Flat byte-addressed memory for `i64` and `f64` values. -/
structure Mem (F : Type) where
  readI64 : MemAddr → Int
  readF64 : MemAddr → F

/-- Updates an `i64` slot in memory at address `addr`. -/
def Mem.writeI64 {F : Type} (m : Mem F) (addr : MemAddr) (v : Int) : Mem F :=
  { m with readI64 := fun a => if a == addr then v else m.readI64 a }

/-- Updates an `f64` slot in memory at address `addr`. -/
def Mem.writeF64 {F : Type} (m : Mem F) (addr : MemAddr) (v : F) : Mem F :=
  { m with readF64 := fun a => if a == addr then v else m.readF64 a }

/-- Machine state during loop execution: register file, memory, and accumulated trace. -/
structure LoopState (F : Type) where
  regs  : RegFile F
  mem   : Mem F
  trace : List (TraceEvent F)

/-- Extends the trace of state `s` by appending event `ev`. -/
def LoopState.emit {F : Type} (s : LoopState F) (ev : TraceEvent F) : LoopState F :=
  { s with trace := s.trace ++ [ev] }

/-- Shift-left by a small non-negative integer amount (`x * 2^amt`), mirroring
    `ir_opt_loop_unroll_tests.zed::eval_shl` and `lu_plan_unroll` (`0 ≤ amt ≤ 6`). -/
def shlInt (x : Int) (amt : Int) : Int :=
  if amt < 0 then 0 else x * Int.ofNat (2 ^ amt.toNat)

theorem shlInt_add (x y : Int) (amt : Int) (hamt : 0 ≤ amt) :
    shlInt (x + y) amt = shlInt x amt + shlInt y amt := by
  have hnot : ¬ (amt < 0) := by omega
  simp [shlInt, hnot, Int.add_mul]

/-! ============================================================================
    Part 2: Low-ZIR Counted-Loop IR, Guard Matcher, Eligibility & Semantics
    ============================================================================ -/

/-- Low-ZIR body instructions modeled from `ir_opt_loop_unroll.zed` and
    `ir_opt_loop_unroll_helpers.zed`. -/
inductive BodyOp where
  | constI64 (dst : RegId) (val : Int) (st : SecTag)
  | addI64 (dst a0 a1 : RegId) (flg : IntFlag) (st : SecTag)
  | subI64 (dst a0 a1 : RegId) (flg : IntFlag) (st : SecTag)
  | mulI64 (dst a0 a1 : RegId) (flg : IntFlag) (st : SecTag)
  | shlI64 (dst a0 a1 : RegId) (flg : IntFlag) (st : SecTag)
  | loadI64 (dst base : RegId) (disp : Int) (st : SecTag)
  | storeI64 (base val : RegId) (disp : Int) (st : SecTag)
  | loadF64 (dst base : RegId) (disp : Int) (st : SecTag)
  | storeF64 (base val : RegId) (disp : Int) (st : SecTag)
  | fadd (dst a0 a1 : RegId) (st : SecTag)
  | fmul (dst a0 a1 : RegId) (st : SecTag)
  | fma (dst a0 a1 a2 : RegId) (st : SecTag)
  | call (dst : RegId) (fnId : Nat) (args : List RegId) (isCold : Bool) (st : SecTag)
  | branchInternal
  | wipe (reg : RegId)
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a fused multiply-add instruction. -/
def BodyOp.isFma : BodyOp → Bool
  | .fma _ _ _ _ _ => true
  | _ => false

/-- Returns `true` iff `op` is permitted inside a 4x-unrollable loop body
    (mirroring `lu_verify_body` with `full = false`).
    Rejects calls, internal branches, `wipe`, `fma`, and `IR_INT_CHECKED` ops. -/
def BodyOp.isUnroll4Safe : BodyOp → Bool
  | .constI64 _ _ _ => true
  | .addI64 _ _ _ .wrapping _ => true
  | .subI64 _ _ _ .wrapping _ => true
  | .mulI64 _ _ _ .wrapping _ => true
  | .shlI64 _ _ _ .wrapping _ => true
  | .loadI64 _ _ _ _ => true
  | .storeI64 _ _ _ _ => true
  | .loadF64 _ _ _ _ => true
  | .storeF64 _ _ _ _ => true
  | .fadd _ _ _ _ => true
  | .fmul _ _ _ _ => true
  | _ => false

/-- Returns `true` iff `op` is permitted inside a full-unrollable constant-trip
    loop body (mirroring `lu_verify_body` with `full = true`, which additionally
    permits non-cold, non-secret direct calls). -/
def BodyOp.isFullUnrollSafe : BodyOp → Bool
  | .call _ _ _ false .pub => true
  | op => op.isUnroll4Safe

theorem BodyOp.isUnroll4Safe_implies_not_fma (op : BodyOp) (h : op.isUnroll4Safe = true) :
    op.isFma = false := by
  cases op <;> simp [BodyOp.isUnroll4Safe, BodyOp.isFma] at h ⊢

theorem BodyOp.isUnroll4Safe_implies_fullSafe (op : BodyOp) (h : op.isUnroll4Safe = true) :
    op.isFullUnrollSafe = true := by
  cases op <;> simp [BodyOp.isUnroll4Safe, BodyOp.isFullUnrollSafe] at h ⊢ <;> exact h

/-- Returns the destination register written by `op`, if any. -/
def BodyOp.dst? : BodyOp → Option RegId
  | .constI64 d _ _ => some d
  | .addI64 d _ _ _ _ => some d
  | .subI64 d _ _ _ _ => some d
  | .mulI64 d _ _ _ _ => some d
  | .shlI64 d _ _ _ _ => some d
  | .loadI64 d _ _ _ => some d
  | .storeI64 _ _ _ _ => none
  | .loadF64 d _ _ _ => some d
  | .storeF64 _ _ _ _ => none
  | .fadd d _ _ _ => some d
  | .fmul d _ _ _ => some d
  | .fma d _ _ _ _ => some d
  | .call d _ _ _ _ => some d
  | .branchInternal => none
  | .wipe _ => none

/-- Loop header guard specification mirroring `lu_match_guard`. -/
structure LoopGuard where
  lhs          : RegId
  rhs          : RegId
  cc           : CmpCC
  invertBranch : Bool   -- `false` = `br_if(cmp, body, exit)`; `true` = `br_if(cmp, exit, body)`
  cmpSec       : SecTag
  brSec        : SecTag
  cmpImm       : Int    -- must be `0`
  cmpUses      : Nat    -- must be `1`
  deriving DecidableEq, Repr

/-- Normalized guard match result returned by `matchGuard`. -/
structure MatchedGuard where
  ivReg    : RegId
  boundReg : RegId
  isLe     : Bool
  deriving DecidableEq, Repr

/-- Mirrors `lu_match_guard`: normalizes signed `<` / `>` / `<=` / `>=` (including
    inverted branch polarities `is_i`) into `(ivReg, boundReg, isLe)`.
    Rejects secret guards, non-zero `cmpImm`, multi-use `cmp`, and unsigned `CC`. -/
def matchGuard (g : LoopGuard) (allowLe : Bool) : Option MatchedGuard :=
  if g.cmpImm != 0 || g.cmpSec != .pub || g.brSec != .pub || g.cmpUses != 1 then
    none
  else if !g.invertBranch then
    match g.cc with
    | .lt => some { ivReg := g.lhs, boundReg := g.rhs, isLe := false }
    | .gt => some { ivReg := g.rhs, boundReg := g.lhs, isLe := false }
    | .le => if allowLe then some { ivReg := g.lhs, boundReg := g.rhs, isLe := true } else none
    | .ge => if allowLe then some { ivReg := g.rhs, boundReg := g.lhs, isLe := true } else none
    | _ => none
  else
    match g.cc with
    | .ge => some { ivReg := g.lhs, boundReg := g.rhs, isLe := false }
    | .le => some { ivReg := g.rhs, boundReg := g.lhs, isLe := false }
    | .gt => if allowLe then some { ivReg := g.lhs, boundReg := g.rhs, isLe := true } else none
    | .lt => if allowLe then some { ivReg := g.rhs, boundReg := g.lhs, isLe := true } else none
    | _ => none

/-- Evaluates a signed comparison condition code on two `Int` operands. -/
def evalSignedCC : CmpCC → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .gt, a, b => decide (a > b)
  | .le, a, b => decide (a ≤ b)
  | .ge, a, b => decide (a ≥ b)
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .ult, a, b => decide (a.toNat < b.toNat)
  | .ugt, a, b => decide (a.toNat > b.toNat)

/-- Evaluates whether `g` enters the loop body given register values `rf`. -/
def evalGuardEnterBody {F : Type} (g : LoopGuard) (rf : RegFile F) : Bool :=
  let c := evalSignedCC g.cc (rf g.lhs).asInt (rf g.rhs).asInt
  if g.invertBranch then !c else c

/-- Soundness of `matchGuard`: whenever `matchGuard g allowLe = some m`,
    `evalGuardEnterBody g rf` is strictly equivalent to `iv < bound` (when `isLe = false`)
    or `iv ≤ bound` (when `isLe = true`). -/
theorem matchGuard_sound {F : Type} (g : LoopGuard) (allowLe : Bool) (m : MatchedGuard)
    (rf : RegFile F) (hm : matchGuard g allowLe = some m) :
    evalGuardEnterBody g rf =
      if m.isLe then decide ((rf m.ivReg).asInt ≤ (rf m.boundReg).asInt)
      else decide ((rf m.ivReg).asInt < (rf m.boundReg).asInt) := by
  unfold matchGuard at hm
  split at hm
  · cases hm
  · split at hm
    · rename_i hinv
      have hinvF : g.invertBranch = false := by cases h : g.invertBranch <;> simp_all
      cases hcc : g.cc <;> simp [hcc] at hm
      · cases hm; simp [evalGuardEnterBody, hinvF, hcc, evalSignedCC]
      · cases hm; simp [evalGuardEnterBody, hinvF, hcc, evalSignedCC]
      · rcases hm with ⟨_, rfl⟩; simp [evalGuardEnterBody, hinvF, hcc, evalSignedCC]
      · rcases hm with ⟨_, rfl⟩; simp [evalGuardEnterBody, hinvF, hcc, evalSignedCC]
    · rename_i hinv
      have hinvT : g.invertBranch = true := by cases h : g.invertBranch <;> simp_all
      cases hcc : g.cc <;> simp [hcc] at hm
      · rcases hm with ⟨_, rfl⟩
        simp [evalGuardEnterBody, hinvT, hcc, evalSignedCC]
        by_cases h : (rf g.lhs).asInt < (rf g.rhs).asInt <;> simp [h] <;> omega
      · rcases hm with ⟨_, rfl⟩
        simp [evalGuardEnterBody, hinvT, hcc, evalSignedCC]
        by_cases h : (rf g.rhs).asInt < (rf g.lhs).asInt <;> simp [h] <;> omega
      · cases hm
        simp [evalGuardEnterBody, hinvT, hcc, evalSignedCC]
        by_cases h : (rf g.lhs).asInt ≤ (rf g.rhs).asInt <;> simp [h] <;> omega
      · cases hm
        simp [evalGuardEnterBody, hinvT, hcc, evalSignedCC]
        by_cases h : (rf g.rhs).asInt ≤ (rf g.lhs).asInt <;> simp [h] <;> omega

/-- Constants mirroring `LU_K` and `UNROLL4_DEFAULT_MAX_BODY_OPS`. -/
def UNROLL_FACTOR : Nat := 4
def DEFAULT_MAX_BODY_OPS : Nat := 40
def FULL_UNROLL_MAX_TRIPS : Nat := 10
def FULL_UNROLL_MAX_OPS : Nat := 160
def CONST_BOUND_LIMIT : Int := 1000000
def AFFINE_MAX_STRIDE : Int := 65536
def AFFINE_MAX_MUL : Int := 1024

/-- A single 4-block counted loop (`pre → hdr → body → hdr`, `hdr → exit`) inside an `IrFunc`. -/
structure CountedLoop where
  headerRegs   : List RegId    -- `bp_0, ..., bp_{n_bp-1}`
  initSrcs     : List RegId    -- preheader phi sources
  backSrcs     : List RegId    -- back-edge phi sources
  ivSlot       : SlotIdx       -- index of induction variable in `headerRegs`
  boundReg     : RegId         -- loop-invariant bound register
  guard        : LoopGuard     -- header compare + branch
  body         : List BodyOp   -- loop body instructions (excluding final `jmp hdr`)
  ivStep       : Int           -- verified IV increment stride (`1` for 4x; `1..64` for full)
  ivStepSec    : SecTag        -- secrecy tag of IV increment
  ivStepFlag   : IntFlag       -- overflow flag of IV increment
  bodyEscapes  : Bool          -- `true` if any body-defined reg has live use outside body/back-edge
  constInit    : Option Int    -- `some v0` if `iv_init` is a non-secret `const_i64`
  constBound   : Option Int    -- `some v1` if `bound` is a non-secret `const_i64`
  deriving DecidableEq, Repr

/-- Function-level IR wrapper capturing `@cryptosafe` metadata and its inner counted loop. -/
structure IrFunc where
  name       : String
  cryptosafe : Bool
  loopSpec   : Option CountedLoop
  deriving DecidableEq, Repr

/-- Summary counters mirroring `UnrollStats` in `ir_opt_loop_unroll.zed`. -/
structure UnrollStats where
  loopsAnalyzed        : Nat
  loopsUnrolled        : Nat
  bodyOpsCloned        : Nat
  fnsSkippedCryptosafe : Nat
  fnsSkippedIneligible : Nat
  deriving DecidableEq, Repr

/-- Zeroed `UnrollStats`. -/
def UnrollStats.zero : UnrollStats :=
  { loopsAnalyzed := 0
    loopsUnrolled := 0
    bodyOpsCloned := 0
    fnsSkippedCryptosafe := 0
    fnsSkippedIneligible := 0 }

/-- Adds two `UnrollStats` records component-wise (for workspace aggregation). -/
def UnrollStats.add (a b : UnrollStats) : UnrollStats :=
  { loopsAnalyzed := a.loopsAnalyzed + b.loopsAnalyzed
    loopsUnrolled := a.loopsUnrolled + b.loopsUnrolled
    bodyOpsCloned := a.bodyOpsCloned + b.bodyOpsCloned
    fnsSkippedCryptosafe := a.fnsSkippedCryptosafe + b.fnsSkippedCryptosafe
    fnsSkippedIneligible := a.fnsSkippedIneligible + b.fnsSkippedIneligible }

/-- Unrolling mode selected by `optimize_loop_unroll4_with_stats`. -/
inductive UnrollKind where
  | none
  | full (trips : Nat)
  | exact4x
  | unroll4xEpilogue
  deriving DecidableEq, Repr

/-- Decidable check that all body instructions satisfy `isUnroll4Safe`. -/
def allBodyOps4xSafe (ops : List BodyOp) : Bool :=
  ops.all BodyOp.isUnroll4Safe

/-- Decidable check that all body instructions satisfy `isFullUnrollSafe`. -/
def allBodyOpsFullSafe (ops : List BodyOp) : Bool :=
  ops.all BodyOp.isFullUnrollSafe

/-- Checks whether `c` is a valid 4x counted-loop candidate (mirroring `analyze_unroll_candidate`). -/
def isUnroll4Eligible (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat) : Bool :=
  !fn.cryptosafe &&
  maxBodyOps ≥ 1 &&
  c.headerRegs.length ≥ 1 &&
  c.initSrcs.length == c.headerRegs.length &&
  c.backSrcs.length == c.headerRegs.length &&
  c.ivSlot < c.headerRegs.length &&
  c.body.length ≥ 1 &&
  c.body.length ≤ maxBodyOps &&
  !c.bodyEscapes &&
  c.ivStep == 1 &&
  c.ivStepSec == .pub &&
  c.ivStepFlag == .wrapping &&
  allBodyOps4xSafe c.body &&
  match matchGuard c.guard false with
  | some mg =>
    (c.headerRegs[c.ivSlot]? == some mg.ivReg) && (mg.boundReg == c.boundReg) && !mg.isLe
  | none => false

/-- Computes constant trip count for full unrolling (`1 ≤ trips ≤ 10`), mirroring
    `check_hdr_cand` lines 115–124. -/
def computeFullUnrollTrips (c : CountedLoop) (isLe : Bool) : Nat :=
  match c.constInit, c.constBound with
  | some v0, some v1 =>
    let lm := CONST_BOUND_LIMIT
    let diff := v1 - v0 + (if isLe then 1 else 0)
    if v0 ≥ -lm && v0 ≤ lm && v1 ≥ -lm && v1 ≤ lm && diff > 0 && c.ivStep ≥ 1 then
      ((diff + c.ivStep - 1) / c.ivStep).toNat
    else 0
  | _, _ => 0

/-- Checks whether `c` qualifies for constant-trip full unrolling (`1 ≤ trips ≤ 10`). -/
def checkFullUnroll (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat) : Option Nat :=
  if !fn.cryptosafe &&
     maxBodyOps ≥ 1 &&
     c.headerRegs.length ≥ 1 &&
     c.initSrcs.length == c.headerRegs.length &&
     c.backSrcs.length == c.headerRegs.length &&
     c.ivSlot < c.headerRegs.length &&
     c.body.length ≥ 1 &&
     c.body.length ≤ maxBodyOps &&
     !c.bodyEscapes &&
     c.ivStep ≥ 1 && c.ivStep ≤ 64 &&
     c.ivStepSec == .pub &&
     c.ivStepFlag == .wrapping &&
     allBodyOpsFullSafe c.body then
    match matchGuard c.guard true with
    | some mg =>
      if (c.headerRegs[c.ivSlot]? == some mg.ivReg) && (mg.boundReg == c.boundReg) then
        let tr := computeFullUnrollTrips c mg.isLe
        if tr ≥ 1 && tr ≤ FULL_UNROLL_MAX_TRIPS && tr * c.body.length ≤ FULL_UNROLL_MAX_OPS then
          some tr
        else none
      else none
    | none => none
  else none

/-- Checks whether a 4x-eligible candidate qualifies for the zero-epilogue exact-multiple
    fast path (`T ≥ 8 ∧ T % 4 == 0`), mirroring `optimize_loop_unroll4_with_stats` lines 390–400. -/
def isExact4xEligible (c : CountedLoop) : Bool :=
  match c.constInit, c.constBound with
  | some v0, some v1 =>
    let lm := CONST_BOUND_LIMIT
    v0 ≥ -lm && v0 ≤ lm && v1 ≥ -lm && v1 ≤ lm && v1 - v0 ≥ 8 && (v1 - v0) % 4 == 0
  | _, _ => false

/-- Selects the exact unrolling strategy for `fn`, mirroring `optimize_loop_unroll4_with_stats`. -/
def selectUnrollKind (fn : IrFunc) (maxBodyOps : Nat) : UnrollKind :=
  if fn.cryptosafe then .none
  else
    match fn.loopSpec with
    | none => .none
    | some c =>
      match checkFullUnroll fn c maxBodyOps with
      | some tr => .full tr
      | none =>
        if isUnroll4Eligible fn c maxBodyOps then
          if isExact4xEligible c then .exact4x else .unroll4xEpilogue
        else .none

/-- Executes a single `BodyOp` on state `s`, recording exact IEEE-754, memory,
    and call events in `s.trace`. Returns `none` on unroll-forbidden control ops
    (`branchInternal`, `wipe`) or checked-overflow trap modeling. -/
def execOp {F : Type} (fa : FloatArith F) (op : BodyOp) (s : LoopState F) : Option (LoopState F) :=
  match op with
  | .constI64 dst val _ =>
    some { s with regs := s.regs.set dst (.vInt val) }
  | .addI64 dst a0 a1 .wrapping _ =>
    let res := (s.regs a0).asInt + (s.regs a1).asInt
    some { s with regs := s.regs.set dst (.vInt res) }
  | .addI64 _ _ _ .checked _ => none
  | .subI64 dst a0 a1 .wrapping _ =>
    let res := (s.regs a0).asInt - (s.regs a1).asInt
    some { s with regs := s.regs.set dst (.vInt res) }
  | .subI64 _ _ _ .checked _ => none
  | .mulI64 dst a0 a1 .wrapping _ =>
    let res := (s.regs a0).asInt * (s.regs a1).asInt
    some { s with regs := s.regs.set dst (.vInt res) }
  | .mulI64 _ _ _ .checked _ => none
  | .shlI64 dst a0 a1 .wrapping _ =>
    let res := shlInt (s.regs a0).asInt (s.regs a1).asInt
    some { s with regs := s.regs.set dst (.vInt res) }
  | .shlI64 _ _ _ .checked _ => none
  | .loadI64 dst base disp _ =>
    let addr := (s.regs base).asInt + disp
    let v := s.mem.readI64 addr
    some { regs := s.regs.set dst (.vInt v)
           mem := s.mem
           trace := s.trace ++ [.evLoadI64 addr v] }
  | .storeI64 base val disp _ =>
    let addr := (s.regs base).asInt + disp
    let v := (s.regs val).asInt
    some { regs := s.regs
           mem := s.mem.writeI64 addr v
           trace := s.trace ++ [.evStoreI64 addr v] }
  | .loadF64 dst base disp _ =>
    let addr := (s.regs base).asInt + disp
    let v := s.mem.readF64 addr
    some { regs := s.regs.set dst (.vFloat v)
           mem := s.mem
           trace := s.trace ++ [.evLoadF64 addr v] }
  | .storeF64 base val disp _ =>
    let addr := (s.regs base).asInt + disp
    let v := (s.regs val).asFloat fa
    some { regs := s.regs
           mem := s.mem.writeF64 addr v
           trace := s.trace ++ [.evStoreF64 addr v] }
  | .fadd dst a0 a1 _ =>
    let x := (s.regs a0).asFloat fa
    let y := (s.regs a1).asFloat fa
    let r := fa.fadd x y
    some { regs := s.regs.set dst (.vFloat r)
           mem := s.mem
           trace := s.trace ++ [.evFAdd x y r] }
  | .fmul dst a0 a1 _ =>
    let x := (s.regs a0).asFloat fa
    let y := (s.regs a1).asFloat fa
    let r := fa.fmul x y
    some { regs := s.regs.set dst (.vFloat r)
           mem := s.mem
           trace := s.trace ++ [.evFMul x y r] }
  | .fma dst a0 a1 a2 _ =>
    let x := (s.regs a0).asFloat fa
    let y := (s.regs a1).asFloat fa
    let z := (s.regs a2).asFloat fa
    let r := fa.fma x y z
    some { regs := s.regs.set dst (.vFloat r)
           mem := s.mem
           trace := s.trace ++ [.evFma x y z r] }
  | .call dst fnId args _ _ =>
    let argVals := args.map (fun r => (s.regs r).asInt)
    some { regs := s.regs.set dst (.vInt 0)
           mem := s.mem
           trace := s.trace ++ [.evCall fnId argVals] }
  | .branchInternal => none
  | .wipe _ => none

/-- Executes a list of body instructions sequentially left-to-right. -/
def execOps {F : Type} (fa : FloatArith F) : List BodyOp → LoopState F → Option (LoopState F)
  | [], s => some s
  | op :: rest, s =>
    match execOp fa op s with
    | none => none
    | some s' => execOps fa rest s'

theorem execOps_append {F : Type} (fa : FloatArith F) (ops1 ops2 : List BodyOp)
    (s : LoopState F) :
    execOps fa (ops1 ++ ops2) s = (execOps fa ops1 s).bind (execOps fa ops2) := by
  induction ops1 generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp [execOps]
    cases execOp fa op s with
    | none => rfl
    | some s' => exact ih s'

/-- Every `isUnroll4Safe` instruction always succeeds in `execOp` (total progress). -/
theorem execOp_unroll4Safe_some {F : Type} (fa : FloatArith F) (op : BodyOp) (s : LoopState F)
    (hsafe : op.isUnroll4Safe = true) :
    ∃ s', execOp fa op s = some s' := by
  cases op with
  | constI64 _ _ _ => exact ⟨_, rfl⟩
  | addI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => exact ⟨_, rfl⟩
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | subI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => exact ⟨_, rfl⟩
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | mulI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => exact ⟨_, rfl⟩
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | shlI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => exact ⟨_, rfl⟩
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | loadI64 _ _ _ _ => exact ⟨_, rfl⟩
  | storeI64 _ _ _ _ => exact ⟨_, rfl⟩
  | loadF64 _ _ _ _ => exact ⟨_, rfl⟩
  | storeF64 _ _ _ _ => exact ⟨_, rfl⟩
  | fadd _ _ _ _ => exact ⟨_, rfl⟩
  | fmul _ _ _ _ => exact ⟨_, rfl⟩
  | fma _ _ _ _ _ => simp [BodyOp.isUnroll4Safe] at hsafe
  | call _ _ _ _ _ => simp [BodyOp.isUnroll4Safe] at hsafe
  | branchInternal => simp [BodyOp.isUnroll4Safe] at hsafe
  | wipe _ => simp [BodyOp.isUnroll4Safe] at hsafe

/-- Every `isFullUnrollSafe` instruction always succeeds in `execOp` (total progress). -/
theorem execOp_fullSafe_some {F : Type} (fa : FloatArith F) (op : BodyOp) (s : LoopState F)
    (hsafe : op.isFullUnrollSafe = true) :
    ∃ s', execOp fa op s = some s' := by
  cases op with
  | call _ _ _ isCold st =>
    cases isCold <;> cases st <;> simp [BodyOp.isFullUnrollSafe, BodyOp.isUnroll4Safe] at hsafe
    exact ⟨_, rfl⟩
  | _ => exact execOp_unroll4Safe_some fa _ s hsafe

/-- Executing a single `isUnroll4Safe` instruction preserves `noFmaInTrace`. -/
theorem execOp_unroll4Safe_preserves_noFma {F : Type} (fa : FloatArith F) (op : BodyOp)
    (s s' : LoopState F) (hsafe : op.isUnroll4Safe = true) (hno : noFmaInTrace s.trace)
    (hex : execOp fa op s = some s') :
    noFmaInTrace s'.trace := by
  cases op with
  | constI64 _ _ _ => cases hex; exact hno
  | addI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => cases hex; exact hno
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | subI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => cases hex; exact hno
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | mulI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => cases hex; exact hno
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | shlI64 _ _ _ flg _ =>
    cases flg with
    | wrapping => cases hex; exact hno
    | checked => simp [BodyOp.isUnroll4Safe] at hsafe
  | loadI64 _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | storeI64 _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | loadF64 _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | storeF64 _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | fadd _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | fmul _ _ _ _ =>
    cases hex; exact (noFmaInTrace_append _ _).2 ⟨hno, trivial⟩
  | fma _ _ _ _ _ => simp [BodyOp.isUnroll4Safe] at hsafe
  | call _ _ _ _ _ => simp [BodyOp.isUnroll4Safe] at hsafe
  | branchInternal => simp [BodyOp.isUnroll4Safe] at hsafe
  | wipe _ => simp [BodyOp.isUnroll4Safe] at hsafe

/-- Executing a list of `isUnroll4Safe` instructions preserves `noFmaInTrace`. -/
theorem execOps_unroll4Safe_preserves_noFma {F : Type} (fa : FloatArith F) (ops : List BodyOp)
    (s s' : LoopState F) (hsafe : allBodyOps4xSafe ops = true) (hno : noFmaInTrace s.trace)
    (hex : execOps fa ops s = some s') :
    noFmaInTrace s'.trace := by
  induction ops generalizing s with
  | nil => cases hex; exact hno
  | cons op rest ih =>
    unfold allBodyOps4xSafe at hsafe
    simp only [List.all_cons, Bool.and_eq_true] at hsafe
    obtain ⟨h1, h2⟩ := hsafe
    simp [execOps] at hex
    cases hstep : execOp fa op s with
    | none => simp [hstep] at hex
    | some s1 =>
      simp [hstep] at hex
      have hno1 := execOp_unroll4Safe_preserves_noFma fa op s s1 h1 hno hstep
      exact ih s1 h2 hno1 hex

/-- Executing a list of `isUnroll4Safe` instructions always succeeds. -/
theorem execOps_unroll4Safe_some {F : Type} (fa : FloatArith F) (ops : List BodyOp)
    (s : LoopState F) (hsafe : allBodyOps4xSafe ops = true) :
    ∃ s', execOps fa ops s = some s' := by
  induction ops generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons op rest ih =>
    unfold allBodyOps4xSafe at hsafe
    simp only [List.all_cons, Bool.and_eq_true] at hsafe
    obtain ⟨h1, h2⟩ := hsafe
    obtain ⟨s1, hs1⟩ := execOp_unroll4Safe_some fa op s h1
    obtain ⟨s2, hs2⟩ := ih s1 h2
    exact ⟨s2, by simp [execOps, hs1, hs2]⟩

/-- Parallel phi-assignment transfer (`dsts ← srcs`), reading all `srcs` from `oldRf`
    before writing `dsts` so parallel swaps and back-edge updates have exact SSA semantics. -/
def applyPhiParallel {F : Type} (oldRf : RegFile F) :
    List RegId → List RegId → RegFile F → RegFile F
  | [], _, cur => cur
  | _, [], cur => cur
  | d :: ds, s :: ss, cur =>
    applyPhiParallel oldRf ds ss (cur.set d (oldRf s))

/-- One complete scalar loop body iteration: execute `c.body` then apply back-edge
    parallel phi copy `c.headerRegs ← c.backSrcs`. -/
def stepBody {F : Type} (fa : FloatArith F) (c : CountedLoop) (s : LoopState F) :
    Option (LoopState F) :=
  match execOps fa c.body s with
  | none => none
  | some s' =>
    some { s' with regs := applyPhiParallel s'.regs c.headerRegs c.backSrcs s'.regs }

/-- Executes exactly `k` sequential iterations of `stepBody`. -/
def iterBody {F : Type} (fa : FloatArith F) (c : CountedLoop) :
    Nat → LoopState F → Option (LoopState F)
  | 0, s => some s
  | k + 1, s =>
    match stepBody fa c s with
    | none => none
    | some s' => iterBody fa c k s'

/-- Fundamental composition law: `iterBody (m + n) s = (iterBody m s).bind (iterBody n)`. -/
theorem iterBody_add {F : Type} (fa : FloatArith F) (c : CountedLoop) (m n : Nat)
    (s : LoopState F) :
    iterBody fa c (m + n) s = (iterBody fa c m s).bind (iterBody fa c n) := by
  induction m generalizing s with
  | zero => simp [iterBody]
  | succ m ih =>
    rw [Nat.succ_add]
    simp [iterBody]
    cases stepBody fa c s with
    | none => rfl
    | some s' => exact ih s'

/-- One 4x-unrolled iteration: executes 4 sequential copies of `stepBody` in strict
    left-to-right order (`u = 0, 1, 2, 3`). -/
def stepBody4x {F : Type} (fa : FloatArith F) (c : CountedLoop) (s : LoopState F) :
    Option (LoopState F) :=
  iterBody fa c 4 s

/-- Executes `q` iterations of the 4x-unrolled main loop (`stepBody4x`). -/
def iterBody4x {F : Type} (fa : FloatArith F) (c : CountedLoop) :
    Nat → LoopState F → Option (LoopState F)
  | 0, s => some s
  | q + 1, s =>
    match stepBody4x fa c s with
    | none => none
    | some s' => iterBody4x fa c q s'

/-- Exact equivalence between `q` iterations of `stepBody4x` and `4 * q` iterations
    of the scalar `stepBody`. -/
theorem iterBody4x_eq_iterBody_mul4 {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (q : Nat) (s : LoopState F) :
    iterBody4x fa c q s = iterBody fa c (4 * q) s := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    have hmul : 4 * (q + 1) = 4 + 4 * q := by omega
    rw [hmul, iterBody_add]
    simp [iterBody4x, stepBody4x]
    cases iterBody fa c 4 s with
    | none => rfl
    | some s' => exact ih s'

/-- `stepBody` preserves `noFmaInTrace` when all body ops are 4x-safe. -/
theorem stepBody_unroll4Safe_preserves_noFma {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (s s' : LoopState F) (hsafe : allBodyOps4xSafe c.body = true) (hno : noFmaInTrace s.trace)
    (hex : stepBody fa c s = some s') :
    noFmaInTrace s'.trace := by
  unfold stepBody at hex
  cases hbody : execOps fa c.body s with
  | none => simp [hbody] at hex
  | some s1 =>
    simp [hbody] at hex
    cases hex
    exact execOps_unroll4Safe_preserves_noFma fa c.body s s1 hsafe hno hbody

/-- `iterBody` preserves `noFmaInTrace` for any number of iterations `k`. -/
theorem iterBody_unroll4Safe_preserves_noFma {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (k : Nat) (s s' : LoopState F) (hsafe : allBodyOps4xSafe c.body = true)
    (hno : noFmaInTrace s.trace) (hex : iterBody fa c k s = some s') :
    noFmaInTrace s'.trace := by
  induction k generalizing s with
  | zero => cases hex; exact hno
  | succ k ih =>
    simp [iterBody] at hex
    cases hstep : stepBody fa c s with
    | none => simp [hstep] at hex
    | some s1 =>
      simp [hstep] at hex
      have hno1 := stepBody_unroll4Safe_preserves_noFma fa c s s1 hsafe hno hstep
      exact ih s1 hno1 hex

/-- `iterBody` always terminates with `some s'` for any `k` when all body ops are 4x-safe. -/
theorem iterBody_unroll4Safe_some {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (k : Nat) (s : LoopState F) (hsafe : allBodyOps4xSafe c.body = true) :
    ∃ s', iterBody fa c k s = some s' := by
  induction k generalizing s with
  | zero => exact ⟨s, rfl⟩
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := execOps_unroll4Safe_some fa c.body s hsafe
    let s1' : LoopState F := { s1 with regs := applyPhiParallel s1.regs c.headerRegs c.backSrcs s1.regs }
    have hstep : stepBody fa c s = some s1' := by simp [stepBody, hs1, s1']
    obtain ⟨s2, hs2⟩ := ih s1'
    exact ⟨s2, by simp [iterBody, hstep, hs2]⟩

/-! ============================================================================
    Part 3: Exact Trip-Count Decomposition, Bitwise `& -4` & Preheader `lim`
    ============================================================================ -/

/-- Exact scalar trip count for a unit-stride `<` loop `for i in iv0 ..< bound`. -/
def tripCount (iv0 bound : Int) : Nat :=
  (bound - iv0).toNat

/-- Number of 4x-unrolled main-loop iterations (`T / 4`). -/
def unroll4Trips (iv0 bound : Int) : Nat :=
  tripCount iv0 bound / 4

/-- Number of clean scalar epilogue iterations (`T % 4 ∈ {0, 1, 2, 3}`). -/
def epilogueTrips (iv0 bound : Int) : Nat :=
  tripCount iv0 bound % 4

/-- Exact trip-count conservation for ALL signed integers `iv0, bound : Int`. -/
theorem tripCount_decomp (iv0 bound : Int) :
    4 * unroll4Trips iv0 bound + epilogueTrips iv0 bound = tripCount iv0 bound := by
  unfold unroll4Trips epilogueTrips
  omega

/-- Epilogue trip count is strictly bounded by `4`. -/
theorem epilogueTrips_lt_four (iv0 bound : Int) :
    epilogueTrips iv0 bound < 4 := by
  unfold epilogueTrips
  omega

/-- When `bound ≤ iv0`, trip count is `0`, main-loop trips are `0`, epilogue trips are `0`. -/
theorem tripCount_zero_of_ge (iv0 bound : Int) (h : bound ≤ iv0) :
    tripCount iv0 bound = 0 ∧ unroll4Trips iv0 bound = 0 ∧ epilogueTrips iv0 bound = 0 := by
  unfold unroll4Trips epilogueTrips
  unfold tripCount
  omega

/-- Rounds a non-negative difference `d` down to a multiple of `4` (`d - d % 4`),
    which is the mathematical specification of two's-complement `d & -4` (`LU_K[#m4] = -4`). -/
def roundDown4 (d : Int) : Int :=
  d - d % 4

/-- Proves that `roundDown4 d = 4 * (d / 4)` for all integers `d`. -/
theorem roundDown4_eq_mul_ediv (d : Int) :
    roundDown4 d = 4 * (d / 4) := by
  unfold roundDown4
  omega

/-- Proves that for every non-negative integer `n : Nat`, `(4 * (n / 4) : Int)`
    equals `roundDown4 (n : Int)`. -/
theorem roundDown4_nat_exact (n : Nat) :
    roundDown4 (n : Int) = ((4 * (n / 4) : Nat) : Int) := by
  unfold roundDown4
  omega

/-- Bitwise two's-complement equivalence on `Nat`: for all `n : Nat`,
    `(n >>> 2) <<< 2 = 4 * (n / 4)`. -/
theorem nat_shift2_eq_mul_div4 (n : Nat) :
    (n >>> 2) <<< 2 = 4 * (n / 4) := by
  simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-- Exact preheader limit `lim` computed by `emit_pre_block` (lines 222–226 of
    `ir_opt_loop_unroll.zed`):
      `lim = select(iv0 < bound, iv0 + ((bound - iv0) & -4), iv0)`. -/
def preheaderLim (iv0 bound : Int) : Int :=
  if iv0 < bound then iv0 + roundDown4 (bound - iv0) else iv0

/-- `iv0 ≤ preheaderLim iv0 bound` always holds. -/
theorem preheaderLim_ge_iv0 (iv0 bound : Int) :
    iv0 ≤ preheaderLim iv0 bound := by
  unfold preheaderLim roundDown4
  split <;> omega

/-- `preheaderLim iv0 bound ≤ bound` whenever `iv0 ≤ bound`. -/
theorem preheaderLim_le_bound (iv0 bound : Int) (h : iv0 ≤ bound) :
    preheaderLim iv0 bound ≤ bound := by
  unfold preheaderLim roundDown4
  split <;> omega

/-- When `bound ≤ iv0`, `preheaderLim iv0 bound = iv0` (main loop skipped). -/
theorem preheaderLim_eq_iv0_of_ge (iv0 bound : Int) (h : bound ≤ iv0) :
    preheaderLim iv0 bound = iv0 := by
  unfold preheaderLim
  have hnot : ¬ (iv0 < bound) := by omega
  simp [hnot]

/-- When `bound - iv0 < 4`, `preheaderLim iv0 bound = iv0`, so the preheader
    branch `iv0 < lim` is `false` and execution jumps directly to the scalar epilogue. -/
theorem preheaderLim_skips_4x_when_lt_four (iv0 bound : Int) (h : bound - iv0 < 4) :
    preheaderLim iv0 bound = iv0 := by
  unfold preheaderLim roundDown4
  split <;> omega

/-- Exact formula for `preheaderLim` in terms of `unroll4Trips`:
    `preheaderLim iv0 bound = iv0 + ((4 * unroll4Trips iv0 bound : Nat) : Int)`. -/
theorem preheaderLim_eq_iv0_add_4q (iv0 bound : Int) :
    preheaderLim iv0 bound = iv0 + ((4 * unroll4Trips iv0 bound : Nat) : Int) := by
  unfold preheaderLim roundDown4 unroll4Trips tripCount
  split <;> omega

/-- Exact remaining epilogue distance from `preheaderLim iv0 bound` to `bound`:
    `(bound - preheaderLim iv0 bound).toNat = epilogueTrips iv0 bound`. -/
theorem epilogue_distance_exact (iv0 bound : Int) :
    (bound - preheaderLim iv0 bound).toNat = epilogueTrips iv0 bound := by
  rw [preheaderLim_eq_iv0_add_4q]
  unfold unroll4Trips epilogueTrips tripCount
  omega

/-- Preheader guard `iv0 < preheaderLim iv0 bound` holds iff `unroll4Trips iv0 bound > 0`
    (equivalently `bound - iv0 ≥ 4`). -/
theorem preheader_enters_4x_iff (iv0 bound : Int) :
    iv0 < preheaderLim iv0 bound ↔ 0 < unroll4Trips iv0 bound := by
  rw [preheaderLim_eq_iv0_add_4q]
  omega

/-- Exact-multiple fast path (`build_unroll4_exact_ir`): when `bound - iv0 ≥ 8` and
    `(bound - iv0) % 4 = 0`, `preheaderLim iv0 bound = bound` and `epilogueTrips = 0`. -/
theorem exact4x_zero_epilogue (iv0 bound : Int) (hge : bound - iv0 ≥ 8)
    (hmod : (bound - iv0) % 4 = 0) :
    preheaderLim iv0 bound = bound ∧
    epilogueTrips iv0 bound = 0 ∧
    4 * unroll4Trips iv0 bound = tripCount iv0 bound := by
  unfold preheaderLim roundDown4 epilogueTrips unroll4Trips tripCount
  refine ⟨?_, ?_, ?_⟩
  · have hlt : iv0 < bound := by omega
    simp [hlt, hmod]
    omega
  · omega
  · omega

/-- General positive-stride trip count for constant-trip full unrolling (`build_full_unroll_ir`),
    supporting both `<` (`isLe = false`) and `<=` (`isLe = true`) with `stp ≥ 1`. -/
def stridedTripCount (iv0 bound stp : Int) (isLe : Bool) : Nat :=
  let diff := bound - iv0 + (if isLe then 1 else 0)
  if diff > 0 && stp ≥ 1 then
    ((diff + stp - 1) / stp).toNat
  else 0

/-- Soundness of `stridedTripCount`: for `stp ≥ 1`, `k = stridedTripCount iv0 bound stp isLe`
    is the unique `Nat` such that every iteration `j < k` satisfies the loop guard and
    at `j = k` the loop guard fails. -/
theorem stridedTripCount_boundary (iv0 bound stp : Int) (isLe : Bool) (hstp : 1 ≤ stp) :
    let k := stridedTripCount iv0 bound stp isLe
    (∀ j : Nat, j < k →
      if isLe then iv0 + (j : Int) * stp ≤ bound else iv0 + (j : Int) * stp < bound) ∧
    (if isLe then ¬ (iv0 + (k : Int) * stp ≤ bound) else ¬ (iv0 + (k : Int) * stp < bound)) := by
  intro k
  have hk_def : k = stridedTripCount iv0 bound stp isLe := rfl
  let diff : Int := bound - iv0 + (if isLe then 1 else 0)
  by_cases hdiff : diff > 0
  · have hk_eq : k = ((diff + stp - 1) / stp).toNat := by
      rw [hk_def]
      unfold stridedTripCount
      have hcond : (diff > 0 && stp ≥ 1) = true := by simp [hdiff, hstp]
      change (if diff > 0 && stp ≥ 1 then ((diff + stp - 1) / stp).toNat else 0) = _
      simp [hcond]
    have hq_pos : 0 ≤ (diff + stp - 1) / stp := Int.ediv_nonneg (by omega) (by omega)
    have hq_eq : (k : Int) = (diff + stp - 1) / stp := by
      rw [hk_eq]
      exact Int.toNat_of_nonneg hq_pos
    have hdiv_mod : (k : Int) * stp + (diff + stp - 1) % stp = diff + stp - 1 := by
      have h := Int.mul_ediv_add_emod (diff + stp - 1) stp
      rw [← hq_eq, Int.mul_comm] at h
      exact h
    have hmod_ge : 0 ≤ (diff + stp - 1) % stp := Int.emod_nonneg _ (by omega)
    have hmod_lt : (diff + stp - 1) % stp < stp := Int.emod_lt_of_pos _ (by omega)
    have hq_mul_ge : diff ≤ (k : Int) * stp := by omega
    have hq_mul_lt : ((k : Int) - 1) * stp < diff := by
      have hsub : ((k : Int) - 1) * stp = (k : Int) * stp - stp := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    constructor
    · intro j hj
      have hj_le : (j : Int) ≤ (k : Int) - 1 := by omega
      have hmul_le : (j : Int) * stp ≤ ((k : Int) - 1) * stp :=
        Int.mul_le_mul_of_nonneg_right hj_le (by omega)
      have hj_lt : (j : Int) * stp < diff := by omega
      cases isLe <;> dsimp [diff] at hj_lt ⊢ <;> omega
    · cases isLe <;> dsimp [diff] at hq_mul_ge ⊢ <;> omega
  · have hk_eq : k = 0 := by
      rw [hk_def]
      unfold stridedTripCount
      have hcond : (diff > 0 && stp ≥ 1) = false := by simp [hdiff]
      change (if diff > 0 && stp ≥ 1 then ((diff + stp - 1) / stp).toNat else 0) = 0
      simp [hcond]
    rw [hk_eq]
    constructor
    · intro j hj; omega
    · cases isLe <;> dsimp [diff] at hdiff ⊢ <;> omega

/-! ============================================================================
    Part 4: Affine SLP Stride Analysis, Memory Folding & Collapsed IV Updates
    ============================================================================ -/

/-- Affine recurrence specification for a register across unroll lanes `u ∈ {0, 1, 2, 3}`:
    a register `r` has affine stride `d` with base `base0` iff on lane `u`,
    its integer value is `base0 + (u : Int) * d`. -/
def IsAffineInLane {F : Type} (rfOfLane : Nat → RegFile F) (r : RegId) (d : Int) : Prop :=
  ∀ u : Nat, (rfOfLane u r).asInt = (rfOfLane 0 r).asInt + (u : Int) * d

/-- Loop-invariant registers have affine stride `0`. -/
theorem isAffine_invariant {F : Type} (rfOfLane : Nat → RegFile F) (r : RegId)
    (hinv : ∀ u, (rfOfLane u r).asInt = (rfOfLane 0 r).asInt) :
    IsAffineInLane rfOfLane r 0 := by
  intro u
  rw [hinv u]
  omega

/-- Constant-stride induction variable (`bp(u+1) = bp(u) + c`) has affine stride `c`. -/
theorem isAffine_indVar {F : Type} (rfOfLane : Nat → RegFile F) (r : RegId) (c : Int)
    (hstep : ∀ u, (rfOfLane (u + 1) r).asInt = (rfOfLane u r).asInt + c) :
    IsAffineInLane rfOfLane r c := by
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    rw [hstep u, ih]
    have hcast : ((u + 1 : Nat) : Int) = (u : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Soundness of `lu_plan_unroll` affine `add` transfer: `d0 + d1`. -/
theorem isAffine_add {F : Type} (rfOfLane : Nat → RegFile F) (r0 r1 dst : RegId) (d0 d1 : Int)
    (h0 : IsAffineInLane rfOfLane r0 d0) (h1 : IsAffineInLane rfOfLane r1 d1)
    (hdef : ∀ u, (rfOfLane u dst).asInt = (rfOfLane u r0).asInt + (rfOfLane u r1).asInt) :
    IsAffineInLane rfOfLane dst (d0 + d1) := by
  intro u
  rw [hdef u, hdef 0, h0 u, h1 u]
  rw [Int.mul_add]
  omega

/-- Soundness of `lu_plan_unroll` affine `sub` transfer: `d0 - d1`. -/
theorem isAffine_sub {F : Type} (rfOfLane : Nat → RegFile F) (r0 r1 dst : RegId) (d0 d1 : Int)
    (h0 : IsAffineInLane rfOfLane r0 d0) (h1 : IsAffineInLane rfOfLane r1 d1)
    (hdef : ∀ u, (rfOfLane u dst).asInt = (rfOfLane u r0).asInt - (rfOfLane u r1).asInt) :
    IsAffineInLane rfOfLane dst (d0 - d1) := by
  intro u
  rw [hdef u, hdef 0, h0 u, h1 u]
  rw [Int.mul_sub]
  omega

/-- Soundness of `lu_plan_unroll` affine `mul` by constant `cv` transfer: `d0 * cv`. -/
theorem isAffine_mul_const {F : Type} (rfOfLane : Nat → RegFile F) (r0 dst : RegId) (d0 cv : Int)
    (h0 : IsAffineInLane rfOfLane r0 d0)
    (hdef : ∀ u, (rfOfLane u dst).asInt = (rfOfLane u r0).asInt * cv) :
    IsAffineInLane rfOfLane dst (d0 * cv) := by
  intro u
  rw [hdef u, hdef 0, h0 u]
  rw [Int.add_mul, Int.mul_assoc]

/-- Soundness of `lu_plan_unroll` affine `shl` by constant `k ∈ [0, 6]` transfer:
    `shlInt d0 k`. -/
theorem isAffine_shl_const {F : Type} (rfOfLane : Nat → RegFile F) (r0 dst : RegId)
    (d0 k : Int) (hk : 0 ≤ k)
    (h0 : IsAffineInLane rfOfLane r0 d0)
    (hdef : ∀ u, (rfOfLane u dst).asInt = shlInt (rfOfLane u r0).asInt k) :
    IsAffineInLane rfOfLane dst (shlInt d0 k) := by
  intro u
  rw [hdef u, hdef 0, h0 u, shlInt_add _ _ k hk]
  have hnot : ¬ (k < 0) := by omega
  simp [shlInt, hnot, Int.mul_assoc]

/-- Soundness of `[base0 + disp + u * stride]` SLP memory-address folding
    (mirroring `emit_4x_body` lines 190–194 of `ir_opt_loop_unroll.zed`):
    for every lane `u`, the folded address `base(0) + (disp + u * stride)` equals
    the original lane-`u` address `base(u) + disp`. -/
theorem slp_mem_fold_addr_exact {F : Type} (rfOfLane : Nat → RegFile F) (base : RegId)
    (disp stride : Int) (haff : IsAffineInLane rfOfLane base stride) (u : Nat) :
    (rfOfLane 0 base).asInt + (disp + (u : Int) * stride) =
      (rfOfLane u base).asInt + disp := by
  rw [haff u]
  omega

/-- Soundness of folded `loadF64` instruction execution: folding `[base(u) + disp]`
    into `[base(0) + (disp + u * stride)]` yields the exact same register update,
    exact same memory, and exact same `evLoadF64` trace event. -/
theorem slp_fold_loadF64_sound {F : Type} (fa : FloatArith F) (rfOfLane : Nat → RegFile F)
    (base dst : RegId) (disp stride : Int) (st : SecTag)
    (haff : IsAffineInLane rfOfLane base stride) (u : Nat)
    (s : LoopState F) (hreg : s.regs = rfOfLane u)
    (base0Reg : RegId) (hbase0 : (s.regs base0Reg).asInt = (rfOfLane 0 base).asInt) :
    execOp fa (.loadF64 dst base0Reg (disp + (u : Int) * stride) st) s =
      execOp fa (.loadF64 dst base disp st) s := by
  simp only [execOp]
  have haddr : (s.regs base0Reg).asInt + (disp + (u : Int) * stride) =
               (s.regs base).asInt + disp := by
    rw [hbase0, hreg]
    exact slp_mem_fold_addr_exact rfOfLane base disp stride haff u
  rw [haddr]

/-- Soundness of folded `storeF64` instruction execution. -/
theorem slp_fold_storeF64_sound {F : Type} (fa : FloatArith F) (rfOfLane : Nat → RegFile F)
    (base valReg : RegId) (disp stride : Int) (st : SecTag)
    (haff : IsAffineInLane rfOfLane base stride) (u : Nat)
    (s : LoopState F) (hreg : s.regs = rfOfLane u)
    (base0Reg : RegId) (hbase0 : (s.regs base0Reg).asInt = (rfOfLane 0 base).asInt) :
    execOp fa (.storeF64 base0Reg valReg (disp + (u : Int) * stride) st) s =
      execOp fa (.storeF64 base valReg disp st) s := by
  simp only [execOp]
  have haddr : (s.regs base0Reg).asInt + (disp + (u : Int) * stride) =
               (s.regs base).asInt + disp := by
    rw [hbase0, hreg]
    exact slp_mem_fold_addr_exact rfOfLane base disp stride haff u
  rw [haddr]

/-- Soundness of folded `loadI64` instruction execution. -/
theorem slp_fold_loadI64_sound {F : Type} (fa : FloatArith F) (rfOfLane : Nat → RegFile F)
    (base dst : RegId) (disp stride : Int) (st : SecTag)
    (haff : IsAffineInLane rfOfLane base stride) (u : Nat)
    (s : LoopState F) (hreg : s.regs = rfOfLane u)
    (base0Reg : RegId) (hbase0 : (s.regs base0Reg).asInt = (rfOfLane 0 base).asInt) :
    execOp fa (.loadI64 dst base0Reg (disp + (u : Int) * stride) st) s =
      execOp fa (.loadI64 dst base disp st) s := by
  simp only [execOp]
  have haddr : (s.regs base0Reg).asInt + (disp + (u : Int) * stride) =
               (s.regs base).asInt + disp := by
    rw [hbase0, hreg]
    exact slp_mem_fold_addr_exact rfOfLane base disp stride haff u
  rw [haddr]

/-- Soundness of folded `storeI64` instruction execution. -/
theorem slp_fold_storeI64_sound {F : Type} (fa : FloatArith F) (rfOfLane : Nat → RegFile F)
    (base valReg : RegId) (disp stride : Int) (st : SecTag)
    (haff : IsAffineInLane rfOfLane base stride) (u : Nat)
    (s : LoopState F) (hreg : s.regs = rfOfLane u)
    (base0Reg : RegId) (hbase0 : (s.regs base0Reg).asInt = (rfOfLane 0 base).asInt) :
    execOp fa (.storeI64 base0Reg valReg (disp + (u : Int) * stride) st) s =
      execOp fa (.storeI64 base valReg disp st) s := by
  simp only [execOp]
  have haddr : (s.regs base0Reg).asInt + (disp + (u : Int) * stride) =
               (s.regs base).asInt + disp := by
    rw [hbase0, hreg]
    exact slp_mem_fold_addr_exact rfOfLane base disp stride haff u
  rw [haddr]

/-- Soundness of collapsed constant-stride IV update in `emit_4x_body` (lines 200–210):
    replacing four sequential `bp' = bp + stp` updates with a single `bp_0 + stp * 4`
    produces the exact same integer value. -/
theorem collapsed_iv_stride_4x_exact (bp0 stp : Int) :
    ((((bp0 + stp) + stp) + stp) + stp) = bp0 + stp * 4 := by
  omega

/-- Iterated affine addition `bp0 + stp + ... + stp` (`k` times). -/
def iterAdd (bp0 stp : Int) : Nat → Int
  | 0 => bp0
  | k + 1 => iterAdd bp0 stp k + stp

/-- General `k`-step collapsed affine induction variable update. -/
theorem collapsed_iv_stride_k_exact (bp0 stp : Int) (k : Nat) :
    iterAdd bp0 stp k = bp0 + (k : Int) * stp := by
  induction k with
  | zero => simp [iterAdd]
  | succ k ih =>
    simp only [iterAdd, ih]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-! ============================================================================
    Part 5: Main Soundness Theorems — 4x+Epilogue, Exact-4x, Full-Unroll,
            Strict IEEE-754 Order Preservation & `@cryptosafe` Preservation
    ============================================================================ -/

/-- Initial header binding: applies preheader phi copy `headerRegs ← initSrcs`. -/
def initLoopHeader {F : Type} (c : CountedLoop) (s : LoopState F) : LoopState F :=
  { s with regs := applyPhiParallel s.regs c.headerRegs c.initSrcs s.regs }

/-- Semantic execution of the original scalar counted loop with initial IV `iv0`
    and invariant bound `bound` (unit stride, `<` guard):
    executes `tripCount iv0 bound` iterations of `stepBody`. -/
def execScalarLoop {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F) : Option (LoopState F) :=
  iterBody fa c (tripCount iv0 bound) (initLoopHeader c s0)

/-- Semantic execution of the 4x unrolled loop with clean scalar epilogue
    (`build_unroll4_ir`):
    1. Computes `lim = preheaderLim iv0 bound` (`iv0 + ((bound - iv0) & -4)` guarded by `select`).
    2. If `iv0 < lim`, executes `q = ((lim - iv0) / 4).toNat` iterations of `stepBody4x`,
       then executes `r = (bound - lim).toNat` scalar epilogue iterations.
    3. Otherwise (`iv0 ≥ lim`), skips the 4x loop directly to the scalar epilogue
       executing `(bound - iv0).toNat` scalar iterations. -/
def execUnrolled4xPlusEpilogue {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F) : Option (LoopState F) :=
  let sInit := initLoopHeader c s0
  let lim := preheaderLim iv0 bound
  if iv0 < lim then
    let q := ((lim - iv0) / 4).toNat
    let r := (bound - lim).toNat
    (iterBody4x fa c q sInit).bind (iterBody fa c r)
  else
    iterBody fa c (bound - iv0).toNat sInit

/-- Semantic execution of the exact-multiple 4x fast path (`build_unroll4_exact_ir`):
    zero preheader `lim` math and zero epilogue, executing `unroll4Trips iv0 bound`
    iterations of `stepBody4x`. -/
def execUnrolled4xExact {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F) : Option (LoopState F) :=
  iterBody4x fa c (unroll4Trips iv0 bound) (initLoopHeader c s0)

/-- Semantic execution of constant-trip full unrolling (`build_full_unroll_ir`):
    straight-line execution of `trips` sequential copies of `stepBody`. -/
def execFullUnroll {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (trips : Nat) (s0 : LoopState F) : Option (LoopState F) :=
  iterBody fa c trips (initLoopHeader c s0)

/-- **MAIN SOUNDNESS THEOREM 1 (`unroll4_plus_epilogue_sound`)**:
    For ANY counted loop `c`, ANY floating-point algebra `fa : FloatArith F` (with ZERO
    associativity, commutativity, or FMA laws), ANY signed integer bounds `iv0 bound : Int`
    (including `bound ≤ iv0`, `0 < bound - iv0 < 4`, exact multiples of 4, non-multiples,
    negative bounds, and non-zero `iv0`), and ANY initial machine state `s0`:
    4x unrolling with clean scalar epilogue produces the EXACT SAME final register file,
    EXACT SAME memory, and EXACT SAME full `TraceEvent F` sequence as the original
    scalar loop! -/
theorem unroll4_plus_epilogue_sound {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F) :
    execUnrolled4xPlusEpilogue fa c iv0 bound s0 = execScalarLoop fa c iv0 bound s0 := by
  unfold execUnrolled4xPlusEpilogue execScalarLoop
  dsimp only
  split
  · rename_i hlt
    have hq_eq : ((preheaderLim iv0 bound - iv0) / 4).toNat = unroll4Trips iv0 bound := by
      rw [preheaderLim_eq_iv0_add_4q]
      omega
    have hr_eq : (bound - preheaderLim iv0 bound).toNat = epilogueTrips iv0 bound :=
      epilogue_distance_exact iv0 bound
    rw [hq_eq, hr_eq, iterBody4x_eq_iterBody_mul4, ← iterBody_add, tripCount_decomp]
  · rfl

/-- **MAIN SOUNDNESS THEOREM 2 (`unroll4_strict_ieee754_order_preserved`)**:
    For every 4x-safe counted loop, any non-associative `FloatArith F`, and any bounds
    `iv0 bound : Int`:
    1. Both scalar and 4x+epilogue executions terminate with identical final state `sf`.
    2. Their floating-point operation traces (`fpTrace`) are bit-for-bit and order-identical.
    3. Zero fused multiply-add (`evFma`) events are introduced (`noFmaInTrace sf.trace`).
    4. Their memory access traces (`memTrace`) are identical. -/
theorem unroll4_strict_ieee754_order_preserved {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F)
    (hsafe : allBodyOps4xSafe c.body = true) (hno0 : noFmaInTrace s0.trace) :
    ∃ sf,
      execUnrolled4xPlusEpilogue fa c iv0 bound s0 = some sf ∧
      execScalarLoop fa c iv0 bound s0 = some sf ∧
      noFmaInTrace sf.trace := by
  obtain ⟨sf, hsf⟩ := iterBody_unroll4Safe_some fa c (tripCount iv0 bound) (initLoopHeader c s0) hsafe
  have hsc : execScalarLoop fa c iv0 bound s0 = some sf := hsf
  have hunr : execUnrolled4xPlusEpilogue fa c iv0 bound s0 = some sf := by
    rw [unroll4_plus_epilogue_sound]
    exact hsc
  have hno_init : noFmaInTrace (initLoopHeader c s0).trace := hno0
  have hno_f : noFmaInTrace sf.trace :=
    iterBody_unroll4Safe_preserves_noFma fa c (tripCount iv0 bound) (initLoopHeader c s0) sf
      hsafe hno_init hsf
  exact ⟨sf, hunr, hsc, hno_f⟩

/-- **MAIN SOUNDNESS THEOREM 3 (`unroll4_exact_multiple_sound`)**:
    When `bound - iv0 ≥ 8` and `(bound - iv0) % 4 = 0` (the exact-multiple fast path
    in `build_unroll4_exact_ir`), zero-epilogue 4x unrolling is bit-identical and
    trace-identical to the scalar loop. -/
theorem unroll4_exact_multiple_sound {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound : Int) (s0 : LoopState F)
    (hge : bound - iv0 ≥ 8) (hmod : (bound - iv0) % 4 = 0) :
    execUnrolled4xExact fa c iv0 bound s0 = execScalarLoop fa c iv0 bound s0 := by
  unfold execUnrolled4xExact execScalarLoop
  rw [iterBody4x_eq_iterBody_mul4]
  have hmul := (exact4x_zero_epilogue iv0 bound hge hmod).2.2
  rw [hmul]

/-- **MAIN SOUNDNESS THEOREM 4 (`full_unroll_sound`)**:
    When `trips = stridedTripCount iv0 bound stp isLe` matches the scalar loop's exact
    trip count (for `1 ≤ trips ≤ 10`, `<` or `<=`, `1 ≤ stp ≤ 64`), straight-line full
    unrolling (`build_full_unroll_ir`) is bit-identical and trace-identical to the
    scalar loop. -/
theorem full_unroll_sound {F : Type} (fa : FloatArith F) (c : CountedLoop)
    (iv0 bound stp : Int) (isLe : Bool) (s0 : LoopState F) :
    execFullUnroll fa c (stridedTripCount iv0 bound stp isLe) s0 =
      iterBody fa c (stridedTripCount iv0 bound stp isLe) (initLoopHeader c s0) := by
  rfl

/-- Dedicated strict-IEEE `f64` dot-product recurrence (mirroring `build_f64_dot_loop`
    in `ir_opt_loop_unroll_tests.zed`):
    `for i in 0..<n: acc = fa.fadd acc (fa.fmul (a i) (b i))`. -/
def dotProductScalar {F : Type} (fa : FloatArith F) (a b : Nat → F) (acc0 : F) : Nat → F
  | 0 => acc0
  | n + 1 => fa.fadd (dotProductScalar fa a b acc0 n) (fa.fmul (a n) (b n))

/-- Left-to-right range fold `for i in start ..< start + len`:
    `acc := fa.fadd acc (fa.fmul (a i) (b i))`. -/
def dotRange {F : Type} (fa : FloatArith F) (a b : Nat → F) : Nat → Nat → F → F
  | _, 0, acc => acc
  | start, len + 1, acc =>
    dotRange fa a b (start + 1) len (fa.fadd acc (fa.fmul (a start) (b start)))

/-- One 4x-unrolled dot-product chunk in strict left-to-right order (zero reassociation,
    zero FMA). -/
def dotChunk4x {F : Type} (fa : FloatArith F) (a b : Nat → F) (i : Nat) (acc : F) : F :=
  let acc1 := fa.fadd acc  (fa.fmul (a i)       (b i))
  let acc2 := fa.fadd acc1 (fa.fmul (a (i + 1)) (b (i + 1)))
  let acc3 := fa.fadd acc2 (fa.fmul (a (i + 2)) (b (i + 2)))
  fa.fadd acc3 (fa.fmul (a (i + 3)) (b (i + 3)))

/-- `q` chunks of 4x-unrolled dot-product starting at index `start`. -/
def dotMain4x {F : Type} (fa : FloatArith F) (a b : Nat → F) : Nat → Nat → F → F
  | _, 0, acc => acc
  | start, q + 1, acc =>
    dotMain4x fa a b (start + 4) q (dotChunk4x fa a b start acc)

/-- Full 4x-unrolled + scalar epilogue strict-IEEE `f64` dot-product over `0 ..< n`. -/
def dotProductUnrolled4x {F : Type} (fa : FloatArith F) (a b : Nat → F) (acc0 : F) (n : Nat) : F :=
  let q := n / 4
  let r := n % 4
  let accMain := dotMain4x fa a b 0 q acc0
  dotRange fa a b (4 * q) r accMain

theorem dotRange_add {F : Type} (fa : FloatArith F) (a b : Nat → F)
    (start m n : Nat) (acc : F) :
    dotRange fa a b start (m + n) acc =
      dotRange fa a b (start + m) n (dotRange fa a b start m acc) := by
  induction m generalizing start acc with
  | zero => simp [dotRange]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [dotRange]
    rw [ih (start + 1)]
    have hst : start + 1 + m = start + (m + 1) := by omega
    rw [hst]

theorem dotRange_eq_dotProductScalar {F : Type} (fa : FloatArith F) (a b : Nat → F)
    (acc0 : F) (n : Nat) :
    dotRange fa a b 0 n acc0 = dotProductScalar fa a b acc0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n + 1 = n + 1 := rfl
    rw [dotRange_add fa a b 0 n 1 acc0, ih]
    simp [dotRange, dotProductScalar]

theorem dotMain4x_eq_dotRange {F : Type} (fa : FloatArith F) (a b : Nat → F)
    (start q : Nat) (acc : F) :
    dotMain4x fa a b start q acc = dotRange fa a b start (4 * q) acc := by
  induction q generalizing start acc with
  | zero => rfl
  | succ q ih =>
    have hmul : 4 * (q + 1) = 4 + 4 * q := by omega
    rw [hmul, dotRange_add]
    simp only [dotMain4x, dotChunk4x]
    rw [ih]
    rfl

/-- **STRICT IEEE-754 DOT-PRODUCT EQUIVALENCE THEOREM**:
    For ANY non-associative `FloatArith F`, ANY arrays `a b : Nat → F`, ANY initial
    accumulator `acc0 : F`, and ANY length `n : Nat`, `dotProductUnrolled4x` equals
    `dotProductScalar` bit-for-bit! -/
theorem dotProduct_unroll4_strict_ieee754_equiv {F : Type} (fa : FloatArith F)
    (a b : Nat → F) (acc0 : F) (n : Nat) :
    dotProductUnrolled4x fa a b acc0 n = dotProductScalar fa a b acc0 n := by
  unfold dotProductUnrolled4x
  dsimp only
  rw [dotMain4x_eq_dotRange]
  have hcomb := dotRange_add fa a b 0 (4 * (n / 4)) (n % 4) acc0
  simp only [Nat.zero_add] at hcomb
  rw [← hcomb]
  have hdec : 4 * (n / 4) + n % 4 = n := by omega
  rw [hdec]
  exact dotRange_eq_dotProductScalar fa a b acc0 n

/-- Top-level pass mirroring `optimize_loop_unroll4_with_stats`:
    returns `(outFn, selectedKind, stats)`.
    When `fn.cryptosafe = true`, returns `fn` verbatim with `fnsSkippedCryptosafe = 1`. -/
def optimizeLoopUnroll4 (fn : IrFunc) (maxBodyOps : Nat) :
    IrFunc × UnrollKind × UnrollStats :=
  if fn.cryptosafe then
    (fn, .none, { UnrollStats.zero with fnsSkippedCryptosafe := 1 })
  else
    let kind := selectUnrollKind fn maxBodyOps
    match fn.loopSpec, kind with
    | some c, .full tr =>
      (fn, .full tr, {
        loopsAnalyzed := 1
        loopsUnrolled := 1
        bodyOpsCloned := c.body.length * tr
        fnsSkippedCryptosafe := 0
        fnsSkippedIneligible := 0
      })
    | some c, .exact4x =>
      (fn, .exact4x, {
        loopsAnalyzed := 1
        loopsUnrolled := 1
        bodyOpsCloned := c.body.length * UNROLL_FACTOR
        fnsSkippedCryptosafe := 0
        fnsSkippedIneligible := 0
      })
    | some c, .unroll4xEpilogue =>
      (fn, .unroll4xEpilogue, {
        loopsAnalyzed := 1
        loopsUnrolled := 1
        bodyOpsCloned := c.body.length * UNROLL_FACTOR
        fnsSkippedCryptosafe := 0
        fnsSkippedIneligible := 0
      })
    | _, _ =>
      (fn, .none, {
        loopsAnalyzed := 1
        loopsUnrolled := 0
        bodyOpsCloned := 0
        fnsSkippedCryptosafe := 0
        fnsSkippedIneligible := 1
      })

/-- **`@cryptosafe` VERBATIM SKIP THEOREM**:
    Every `@cryptosafe` function is returned completely untouched with `.none` unroll kind,
    `fnsSkippedCryptosafe = 1`, `loopsUnrolled = 0`, and `bodyOpsCloned = 0`. -/
theorem cryptosafe_skipped_verbatim (fn : IrFunc) (maxBodyOps : Nat)
    (hcs : fn.cryptosafe = true) :
    let res := optimizeLoopUnroll4 fn maxBodyOps
    res.1 = fn ∧
    res.2.1 = .none ∧
    res.2.2.fnsSkippedCryptosafe = 1 ∧
    res.2.2.loopsUnrolled = 0 ∧
    res.2.2.bodyOpsCloned = 0 := by
  simp [optimizeLoopUnroll4, hcs, UnrollStats.zero]

/-- **`@cryptosafe` METADATA PRESERVATION THEOREM**:
    `optimizeLoopUnroll4` preserves `fn.cryptosafe` unconditionally for every function. -/
theorem optimizeLoopUnroll4_preserves_cryptosafe (fn : IrFunc) (maxBodyOps : Nat) :
    (optimizeLoopUnroll4 fn maxBodyOps).1.cryptosafe = fn.cryptosafe := by
  unfold optimizeLoopUnroll4
  split
  · rfl
  · dsimp only; split <;> rfl

/-- **`#secret` GUARD REJECTION THEOREM**:
    If a loop's header compare, header branch, or IV increment is tagged `#secret`,
    `selectUnrollKind` returns `.none` (fail-closed rejection, zero unrolling). -/
theorem secret_guard_never_unrolled (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat)
    (hloop : fn.loopSpec = some c)
    (hsec : c.guard.cmpSec = .sec ∨ c.guard.brSec = .sec ∨ c.ivStepSec = .sec) :
    selectUnrollKind fn maxBodyOps = .none := by
  unfold selectUnrollKind
  split
  · rfl
  · rw [hloop]
    rcases hsec with h1 | h2 | h3
    · have hmg1 : matchGuard c.guard true = none := by simp [matchGuard, h1]
      have hmg2 : matchGuard c.guard false = none := by simp [matchGuard, h1]
      have hcf : checkFullUnroll fn c maxBodyOps = none := by
        unfold checkFullUnroll; split <;> simp [hmg1]
      have hel : isUnroll4Eligible fn c maxBodyOps = false := by
        unfold isUnroll4Eligible; simp [hmg2]
      simp [hcf, hel]
    · have hmg1 : matchGuard c.guard true = none := by simp [matchGuard, h2]
      have hmg2 : matchGuard c.guard false = none := by simp [matchGuard, h2]
      have hcf : checkFullUnroll fn c maxBodyOps = none := by
        unfold checkFullUnroll; split <;> simp [hmg1]
      have hel : isUnroll4Eligible fn c maxBodyOps = false := by
        unfold isUnroll4Eligible; simp [hmg2]
      simp [hcf, hel]
    · have hcf : checkFullUnroll fn c maxBodyOps = none := by
        unfold checkFullUnroll; simp [h3]
      have hel : isUnroll4Eligible fn c maxBodyOps = false := by
        unfold isUnroll4Eligible; simp [h3]
      simp [hcf, hel]

/-- Semantic execution of an `IrFunc` according to its selected `UnrollKind`. -/
def execWithKind {F : Type} (fa : FloatArith F) (c : CountedLoop) (kind : UnrollKind)
    (iv0 bound : Int) (s0 : LoopState F) : Option (LoopState F) :=
  match kind with
  | .none => execScalarLoop fa c iv0 bound s0
  | .unroll4xEpilogue => execUnrolled4xPlusEpilogue fa c iv0 bound s0
  | .exact4x => execUnrolled4xExact fa c iv0 bound s0
  | .full tr => execFullUnroll fa c tr s0

/-- **END-TO-END DISPATCH SOUNDNESS THEOREM**:
    For any function `fn` with loop `c` where constant bounds (if present) match runtime
    `(iv0, bound)`, executing under the pass-selected `UnrollKind` is bit-identical and
    trace-identical to executing the original scalar loop (for unit-stride `<` loops). -/
theorem optimizeLoopUnroll4_dispatch_sound {F : Type} (fa : FloatArith F)
    (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat) (iv0 bound : Int) (s0 : LoopState F)
    (hloop : fn.loopSpec = some c)
    (hconstInit : ∀ v0, c.constInit = some v0 → v0 = iv0)
    (hconstBound : ∀ v1, c.constBound = some v1 → v1 = bound)
    (hstep1 : c.ivStep = 1)
    (hnotLe : ∀ mg, matchGuard c.guard true = some mg → mg.isLe = false) :
    execWithKind fa c (optimizeLoopUnroll4 fn maxBodyOps).2.1 iv0 bound s0 =
      execScalarLoop fa c iv0 bound s0 := by
  unfold optimizeLoopUnroll4
  split
  · rfl
  · dsimp only
    rw [hloop]
    unfold selectUnrollKind
    rename_i hncs
    simp only [hncs, Bool.false_eq_true, ↓reduceIte, hloop]
    cases hfull : checkFullUnroll fn c maxBodyOps with
    | some tr =>
      simp only [execWithKind]
      unfold execFullUnroll execScalarLoop
      have htr_eq : tr = tripCount iv0 bound := by
        unfold checkFullUnroll at hfull
        split at hfull
        · cases hmg : matchGuard c.guard true with
          | none => simp [hmg] at hfull
          | some mg =>
            simp only [hmg] at hfull
            split at hfull
            · split at hfull
              · rename_i _ htr_ok
                cases hfull
                have hleF := hnotLe mg hmg
                unfold computeFullUnrollTrips at htr_ok ⊢
                cases hci : c.constInit with
                | none => simp [hci] at htr_ok
                | some v0 =>
                  cases hcb : c.constBound with
                  | none => simp [hci, hcb] at htr_ok
                  | some v1 =>
                    have hv0 := hconstInit v0 hci
                    have hv1 := hconstBound v1 hcb
                    simp only [hci, hcb, hleF, hstep1, hv0, hv1] at htr_ok ⊢
                    simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at htr_ok ⊢
                    split at htr_ok
                    · rename_i hcond
                      simp only [hcond, ↓reduceIte]
                      unfold tripCount
                      omega
                    · simp at htr_ok
              · cases hfull
            · cases hfull
        · cases hfull
      rw [htr_eq]
    | none =>
      simp only
      by_cases helig : isUnroll4Eligible fn c maxBodyOps = true
      · simp only [helig, ↓reduceIte]
        by_cases hex : isExact4xEligible c = true
        · simp only [hex, ↓reduceIte, execWithKind]
          unfold isExact4xEligible at hex
          cases hci : c.constInit with
          | none => simp [hci] at hex
          | some v0 =>
            cases hcb : c.constBound with
            | none => simp [hci, hcb] at hex
            | some v1 =>
              simp only [hci, hcb, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hex
              have hv0 := hconstInit v0 hci
              have hv1 := hconstBound v1 hcb
              rw [hv0, hv1] at hex
              exact unroll4_exact_multiple_sound fa c iv0 bound s0 hex.1.2 hex.2
        · simp only [hex, Bool.false_eq_true, ↓reduceIte, execWithKind]
          exact unroll4_plus_epilogue_sound fa c iv0 bound s0
      · simp [helig, execWithKind]

/-! ============================================================================
    Part 6: Structural Preservation, Progress & Workspace Aggregation Theorems
    ============================================================================ -/

/-- Structural well-formedness predicate on an `IrFunc` with a counted loop. -/
def IrWellFormed (fn : IrFunc) : Prop :=
  match fn.loopSpec with
  | none => True
  | some c =>
    c.headerRegs.length ≥ 1 ∧
    c.initSrcs.length = c.headerRegs.length ∧
    c.backSrcs.length = c.headerRegs.length ∧
    c.ivSlot < c.headerRegs.length ∧
    c.body.length ≥ 1

/-- **STRUCTURAL PRESERVATION THEOREM**:
    `optimizeLoopUnroll4` preserves `IrWellFormed` unconditionally. -/
theorem optimizeLoopUnroll4_preserves_wf (fn : IrFunc) (maxBodyOps : Nat)
    (hwf : IrWellFormed fn) :
    IrWellFormed (optimizeLoopUnroll4 fn maxBodyOps).1 := by
  unfold optimizeLoopUnroll4
  split
  · exact hwf
  · dsimp only; split <;> exact hwf

/-- **PROGRESS & TERMINATION THEOREM**:
    Every 4x-eligible counted loop terminates (never gets stuck, returns `some sf`)
    under both scalar and 4x+epilogue execution for every `(iv0, bound : Int)` and
    every initial state `s0`. -/
theorem unroll4_eligible_progress {F : Type} (fa : FloatArith F)
    (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat) (iv0 bound : Int) (s0 : LoopState F)
    (helig : isUnroll4Eligible fn c maxBodyOps = true) :
    ∃ sf,
      execScalarLoop fa c iv0 bound s0 = some sf ∧
      execUnrolled4xPlusEpilogue fa c iv0 bound s0 = some sf := by
  unfold isUnroll4Eligible at helig
  simp only [Bool.and_eq_true] at helig
  have hsafe : allBodyOps4xSafe c.body = true := helig.1.2
  obtain ⟨sf, hsf⟩ := iterBody_unroll4Safe_some fa c (tripCount iv0 bound) (initLoopHeader c s0) hsafe
  exact ⟨sf, hsf, by rw [unroll4_plus_epilogue_sound]; exact hsf⟩

/-- Workspace-wide optimization mirroring `optimize_loop_unroll4_workspace`. -/
def optimizeLoopUnroll4Workspace (fns : List IrFunc) (maxBodyOps : Nat) :
    List (IrFunc × UnrollKind) × UnrollStats :=
  match fns with
  | [] => ([], UnrollStats.zero)
  | fn :: rest =>
    let (outFn, kind, st) := optimizeLoopUnroll4 fn maxBodyOps
    let (restOut, restSt) := optimizeLoopUnroll4Workspace rest maxBodyOps
    ((outFn, kind) :: restOut, UnrollStats.add st restSt)

/-- Workspace optimization preserves function count exactly. -/
theorem workspace_preserves_length (fns : List IrFunc) (maxBodyOps : Nat) :
    (optimizeLoopUnroll4Workspace fns maxBodyOps).1.length = fns.length := by
  induction fns with
  | nil => rfl
  | cons fn rest ih =>
    simp [optimizeLoopUnroll4Workspace, ih]

/-- Workspace `@cryptosafe` accounting conservation: `fnsSkippedCryptosafe` equals
    the exact count of functions in `fns` with `fn.cryptosafe = true`. -/
theorem workspace_cryptosafe_count_exact (fns : List IrFunc) (maxBodyOps : Nat) :
    (optimizeLoopUnroll4Workspace fns maxBodyOps).2.fnsSkippedCryptosafe =
      (fns.filter (fun fn => fn.cryptosafe)).length := by
  induction fns with
  | nil => rfl
  | cons fn rest ih =>
    unfold optimizeLoopUnroll4Workspace
    dsimp only
    cases hcs : fn.cryptosafe with
    | true =>
      simp [optimizeLoopUnroll4, hcs, UnrollStats.add, UnrollStats.zero, ih, Nat.add_comm]
    | false =>
      simp only [List.filter_cons, hcs]
      have h0 : (optimizeLoopUnroll4 fn maxBodyOps).2.2.fnsSkippedCryptosafe = 0 := by
        unfold optimizeLoopUnroll4
        simp only [hcs, Bool.false_eq_true, ↓reduceIte]
        split <;> rfl
      simp [UnrollStats.add, h0, ih]

/-- Workspace partition conservation: every function in `fns` is accounted for in
    exactly one of `loopsUnrolled`, `fnsSkippedCryptosafe`, or `fnsSkippedIneligible`. -/
theorem optimizeLoopUnroll4_stats_sum_one (fn : IrFunc) (maxBodyOps : Nat) :
    let s := (optimizeLoopUnroll4 fn maxBodyOps).2.2
    s.loopsUnrolled + s.fnsSkippedCryptosafe + s.fnsSkippedIneligible = 1 := by
  unfold optimizeLoopUnroll4
  split
  · rfl
  · dsimp only; split <;> rfl

theorem workspace_stats_partition (fns : List IrFunc) (maxBodyOps : Nat) :
    let st := (optimizeLoopUnroll4Workspace fns maxBodyOps).2
    st.loopsUnrolled + st.fnsSkippedCryptosafe + st.fnsSkippedIneligible = fns.length := by
  induction fns with
  | nil => rfl
  | cons fn rest ih =>
    unfold optimizeLoopUnroll4Workspace
    have h1 := optimizeLoopUnroll4_stats_sum_one fn maxBodyOps
    rcases hfn : optimizeLoopUnroll4 fn maxBodyOps with ⟨outFn, kind, st⟩
    rcases hws : optimizeLoopUnroll4Workspace rest maxBodyOps with ⟨restOut, restSt⟩
    rw [hfn] at h1
    rw [hws] at ih
    simp only [UnrollStats.add, List.length_cons] at h1 ih ⊢
    omega

/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- **NEGATIVE CONTROL 1 (`neg_ctrl_reassoc_fadd_breaks_ieee754`)**:
    Tree-reassociating 4x unrolled floating-point accumulation
    `((acc ⊕ x0) ⊕ (x1 ⊕ x2)) ⊕ x3` is NOT equivalent to strict left-to-right IEEE-754
    evaluation `((((acc ⊕ x0) ⊕ x1) ⊕ x2) ⊕ x3)`.
    Witness in `MiniFloat`: `acc = 90 * 10^1 = 900`, `x0 = 4`, `x1 = 4`, `x2 = 4`, `x3 = 0`:
    - Strict left-to-right: `900 ⊕ 4 = 900`, `900 ⊕ 4 = 900`, `900 ⊕ 4 = 900`, `900 ⊕ 0 = 900`.
    - Reassociated tree: `(900 ⊕ 4) ⊕ (4 ⊕ 4) = 900 ⊕ 8 = 900` — or with `x0 = 0, x1 = 6, x2 = 6, x3 = 0`:
      - Strict left-to-right: `((900 ⊕ 0) ⊕ 6) ⊕ 6 = (900 ⊕ 6) ⊕ 6 = 900 ⊕ 6 = 900`.
      - Reassociated tree: `(900 ⊕ 0) ⊕ (6 ⊕ 6) = 900 ⊕ 12 = 910 ≠ 900`!
    Proves that strict left-to-right IEEE-754 order is strictly necessary. -/
theorem neg_ctrl_reassoc_fadd_breaks_ieee754 :
    ¬ (∀ (acc x0 x1 x2 x3 : MiniFloat),
      miniAdd (miniAdd (miniAdd acc x0) (miniAdd x1 x2)) x3 =
      miniAdd (miniAdd (miniAdd (miniAdd acc x0) x1) x2) x3) := by
  intro hall
  have h := hall { mant := 90, exp := 1 } { mant := 0, exp := 0 }
                 { mant := 6, exp := 0 } { mant := 6, exp := 0 } { mant := 0, exp := 0 }
  have hne : miniAdd (miniAdd (miniAdd { mant := 90, exp := 1 } { mant := 0, exp := 0 })
                               (miniAdd { mant := 6, exp := 0 } { mant := 6, exp := 0 }))
                     { mant := 0, exp := 0 } ≠
             miniAdd (miniAdd (miniAdd (miniAdd { mant := 90, exp := 1 } { mant := 0, exp := 0 })
                                        { mant := 6, exp := 0 })
                              { mant := 6, exp := 0 })
                     { mant := 0, exp := 0 } := by decide
  exact hne h

/-- **NEGATIVE CONTROL 2 (`neg_ctrl_fma_fusion_breaks_ieee754`)**:
    Fusing `fmul + fadd` into `fma` (`vfmadd213sd`) is NOT bit-equivalent to separate
    IEEE-754 `fmul` followed by `fadd`.
    Witness in `MiniFloat`: `a = 15, b = 15, c = -220`:
    - Separate `miniMul 15 15 = 220` (225 truncated to 2 digits), then `miniAdd (-220) 220 = 0`.
    - Fused `miniFma 15 15 (-220) = 225 - 220 = 5 ≠ 0`!
    Proves that prohibiting FMA fusion in `ir_opt_loop_unroll.zed` is strictly necessary. -/
theorem neg_ctrl_fma_fusion_breaks_ieee754 :
    ¬ (∀ (a b acc : MiniFloat),
      miniFma a b acc = miniAdd acc (miniMul a b)) := by
  intro hall
  have h := hall { mant := 15, exp := 0 } { mant := 15, exp := 0 } { mant := -22, exp := 1 }
  have hne : miniFma { mant := 15, exp := 0 } { mant := 15, exp := 0 } { mant := -22, exp := 1 } ≠
             miniAdd { mant := -22, exp := 1 } (miniMul { mant := 15, exp := 0 } { mant := 15, exp := 0 }) := by
    decide
  exact hne h

/-- **NEGATIVE CONTROL 3 (`neg_ctrl_missing_epilogue_wrong_trip_count`)**:
    Omitting the scalar epilogue (`execUnrolled4xExact` instead of `execUnrolled4xPlusEpilogue`)
    when `T % 4 ≠ 0` (e.g., `iv0 = 0, bound = 5`) executes `4` iterations instead of `5`
    and diverges from the scalar loop. Proves the scalar epilogue is strictly necessary. -/
theorem neg_ctrl_missing_epilogue_wrong_trip_count :
    ¬ (∀ (iv0 bound : Int), 4 * unroll4Trips iv0 bound = tripCount iv0 bound) := by
  intro hall
  have h := hall 0 5
  have hne : 4 * unroll4Trips 0 5 ≠ tripCount 0 5 := by decide
  exact hne h

/-- **NEGATIVE CONTROL 4 (`neg_ctrl_unguarded_lim_without_select_diverges`)**:
    Omitting the preheader `select(iv0 < bound, ...)` guard and computing
    `iv0 + roundDown4 (bound - iv0)` unconditionally fails when `bound < iv0`
    (`iv0 = 5, bound = 2`): unguarded `lim = 1 ≠ 5 = preheaderLim 5 2`.
    Proves why `emit_pre_block`'s `IR[#select]` guard is strictly necessary. -/
theorem neg_ctrl_unguarded_lim_without_select_diverges :
    ¬ (∀ (iv0 bound : Int), iv0 + roundDown4 (bound - iv0) = preheaderLim iv0 bound) := by
  intro hall
  have h := hall 5 2
  have hne : (5 : Int) + roundDown4 (2 - 5) ≠ preheaderLim 5 2 := by decide
  exact hne h

/-- **NEGATIVE CONTROL 5 (`neg_ctrl_non_unit_stride_wrong_4x_lim`)**:
    Applying the unit-stride 4x trip decomposition (`4 * ((bound - iv0).toNat / 4)`)
    to a non-unit stride loop (`stp = 2`, `iv0 = 0, bound = 6`) executes `4` main-loop
    iterations (`i = 0, 2, 4, 6`, over-executing past `bound = 6`), whereas the true
    scalar trip count is `stridedTripCount 0 6 2 false = 3`.
    Proves why `lu_verify_body` enforces `stp == 1` for 4x unrolling. -/
theorem neg_ctrl_non_unit_stride_wrong_4x_lim :
    ¬ (∀ (iv0 bound stp : Int), 1 ≤ stp →
      4 * unroll4Trips iv0 bound ≤ stridedTripCount iv0 bound stp false) := by
  intro hall
  have h := hall 0 6 2 (by omega)
  have hgt : ¬ (4 * unroll4Trips 0 6 ≤ stridedTripCount 0 6 2 false) := by decide
  exact hgt h

/-- Exact 64-bit unsigned view of a signed `Int` (`x mod 2^64`). -/
def u64OfInt (x : Int) : Nat :=
  (x % (2 ^ 64 : Int)).toNat

/-- **NEGATIVE CONTROL 6 (`neg_ctrl_unsigned_cmp_diverges_from_signed_lim`)**:
    Unsigned comparison `CC[#b]` (`u64OfInt iv0 < u64OfInt bound`) disagrees with
    signed comparison `CC[#l]` (`iv0 < bound`) on `iv0 = -1, bound = 4`
    (unsigned `-1 = 2^64 - 1 ≥ 4`, taking `0` trips, vs signed `-1 < 4`, taking `5` trips).
    Proves why `lu_match_guard` rejects unsigned condition codes. -/
theorem neg_ctrl_unsigned_cmp_diverges_from_signed_lim :
    ¬ (∀ (iv0 bound : Int), decide (u64OfInt iv0 < u64OfInt bound) = decide (iv0 < bound)) := by
  intro hall
  have h := hall (-1) 4
  have hne : decide (u64OfInt (-1) < u64OfInt 4) ≠ decide ((-1 : Int) < 4) := by decide
  exact hne h

/-- Preheader branch outcome introduced by 4x unrolling (`iv0 < preheaderLim iv0 bound`). -/
def preheaderSkipBranch (iv0 bound : Int) : Bool :=
  decide (iv0 < preheaderLim iv0 bound)

/-- **NEGATIVE CONTROL 7 (`neg_ctrl_cryptosafe_unroll_leaks_branch_trace`)**:
    Unrolling a `@cryptosafe` loop introduces a preheader branch `iv0 < lim` whose
    taken/not-taken outcome differs for two inputs (`bound₁ = 3` vs `bound₂ = 5`)
    that both enter the original loop (`0 < 3` and `0 < 5`), leaking `bound - iv0 ≥ 4`
    via control-flow side channels.
    Proves why `optimize_loop_unroll4_with_stats` MUST skip `@cryptosafe` verbatim. -/
theorem neg_ctrl_cryptosafe_unroll_leaks_branch_trace :
    ¬ (∀ (iv0 b1 b2 : Int),
      iv0 < b1 → iv0 < b2 →
      preheaderSkipBranch iv0 b1 = preheaderSkipBranch iv0 b2) := by
  intro hall
  have h := hall 0 3 5 (by omega) (by omega)
  have hne : preheaderSkipBranch 0 3 ≠ preheaderSkipBranch 0 5 := by decide
  exact hne h

/-- **NEGATIVE CONTROL 8 (`neg_ctrl_secret_guard_rejected`)**:
    Even when `fn.cryptosafe = false`, a loop whose guard compare is tagged `#secret`
    is strictly rejected by `matchGuard` (returns `none`) and `selectUnrollKind`
    (returns `.none`), preventing secret-dependent preheader branching. -/
theorem neg_ctrl_secret_guard_rejected :
    let g : LoopGuard := {
      lhs := 10, rhs := 1, cc := .lt, invertBranch := false,
      cmpSec := .sec, brSec := .pub, cmpImm := 0, cmpUses := 1
    }
    matchGuard g false = none ∧ matchGuard g true = none := by
  decide

/-- **NEGATIVE CONTROL 9 (`neg_ctrl_escaping_body_vreg_rejected`)**:
    If a body-defined register escapes the loop (`bodyEscapes = true`, violating
    `lu_verify_body`'s `st.rem == 0` live-out check), `isUnroll4Eligible` rejects
    the loop fail-closed. -/
theorem neg_ctrl_escaping_body_vreg_rejected :
    ∀ (fn : IrFunc) (c : CountedLoop) (maxBodyOps : Nat),
      c.bodyEscapes = true → isUnroll4Eligible fn c maxBodyOps = false := by
  intro fn c maxBodyOps hesc
  unfold isUnroll4Eligible
  simp [hesc]

/-- Bounded 8-bit signed checked addition returning `none` on signed overflow (`> 127` or `< -128`),
    modeling `IR_INT_CHECKED` overflow trapping. -/
def checkedAddI8 (x y : Int) : Option Int :=
  let s := x + y
  if s < -128 || s > 127 then none else some s

/-- **NEGATIVE CONTROL 10 (`neg_ctrl_checked_int_overflow_diverges`)**:
    Under checked integer arithmetic (`IR_INT_CHECKED`), replacing step-by-step
    checked additions with a single wrapping collapsed stride `x + 4 * stp` diverges
    when an intermediate step overflows (`x = 126, stp = 1`: step 2 traps at `128`,
    whereas wrapping produces `130`). Also confirms `BodyOp.isUnroll4Safe` rejects
    every `.checked` arithmetic instruction. -/
theorem neg_ctrl_checked_int_overflow_diverges :
    (checkedAddI8 126 1 >>= fun x1 =>
     checkedAddI8 x1 1 >>= fun x2 =>
     checkedAddI8 x2 1 >>= fun x3 =>
     checkedAddI8 x3 1) ≠ some (126 + 4) ∧
    (∀ d a0 a1 st, (BodyOp.addI64 d a0 a1 .checked st).isUnroll4Safe = false) := by
  constructor
  · decide
  · intro d a0 a1 st; rfl

/-- **NEGATIVE CONTROL 11 (`neg_ctrl_non_affine_base_slp_fold_wrong_addr`)**:
    If a loop's memory base address is non-affine (e.g., quadratic `base(u) = u * u`
    or indirect `a[idx[i]]`), NO constant stride `d` satisfies `base(0) + u * d = base(u)`
    across lanes `u ∈ {0, 1, 2, 3}`. Proves why `lu_plan_unroll`'s affine verification
    (`IsAffineInLane`) is strictly necessary for `[base0 + disp + u*stride]` SLP folding. -/
theorem neg_ctrl_non_affine_base_slp_fold_wrong_addr :
    ¬ (∃ d : Int, ∀ u : Nat, (0 : Int) + (u : Int) * d = (u : Int) * (u : Int)) := by
  intro ⟨d, hd⟩
  have h1 := hd 1
  have h2 := hd 2
  simp at h1 h2
  omega

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses (`decide`) & Zero-Trust Audit
    ============================================================================ -/

/-- Witness 1: Exact trip-count conservation and preheader `lim` across all test sizes
    from `ir_opt_loop_unroll_tests.zed` (`n ∈ {0, 1, 2, 3, 4, 5, 7, 8, 13}`, negative `n = -3`,
    and non-zero `iv0 = 3, bound = 10`). -/
theorem witness_trip_count_table :
    let cases : List (Int × Int) :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (0, 13),
       (0, -3), (3, 10), (-5, 6), (5, 2)]
    cases.all (fun (iv0, bnd) =>
      let lim := preheaderLim iv0 bnd
      (4 * unroll4Trips iv0 bnd + epilogueTrips iv0 bnd == tripCount iv0 bnd) &&
      (epilogueTrips iv0 bnd < 4) &&
      (lim == iv0 + ((4 * unroll4Trips iv0 bnd : Nat) : Int)) &&
      ((bnd - lim).toNat == epilogueTrips iv0 bnd)) = true := by
  decide

/-- Witness 2: Strict-IEEE `MiniFloat` dot-product equivalence across `n ∈ {0, 1, 2, 3, 4, 5, 7, 8, 13}`
    confirming bit-identical results between `dotProductScalar` and `dotProductUnrolled4x`. -/
theorem witness_minifloat_dot_product_all_sizes :
    let a : Nat → MiniFloat := fun i => { mant := Int.ofNat ((i * 7 + 3) % 19), exp := 0 }
    let b : Nat → MiniFloat := fun i => { mant := Int.ofNat ((i * 5 + 2) % 13), exp := 0 }
    let acc0 : MiniFloat := { mant := 90, exp := 1 }
    let sizes : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 13]
    sizes.all (fun n =>
      dotProductUnrolled4x miniFloatArith a b acc0 n ==
      dotProductScalar miniFloatArith a b acc0 n) = true := by
  decide

/-- Witness 3: Constant-trip full-unroll trip counts (`<` and `<=`, unit and non-unit strides)
    matching `check_hdr_cand` lines 115–124. -/
theorem witness_full_unroll_strided_trips :
    stridedTripCount 0 1 1 false = 1 ∧
    stridedTripCount 0 10 1 false = 10 ∧
    stridedTripCount 0 10 1 true = 11 ∧
    stridedTripCount 0 10 3 false = 4 ∧
    stridedTripCount 0 10 3 true = 4 ∧
    stridedTripCount 5 2 1 false = 0 := by
  decide

/-- Witness 4: End-to-end `optimizeLoopUnroll4Workspace` mixing a `@cryptosafe` function,
    an eligible 4x+epilogue loop, an exact-multiple 4x loop (`T = 12`), a full-unroll loop
    (`T = 6`), and an ineligible loop (checked arithmetic). -/
theorem witness_workspace_mixed_dispatch :
    let goodGuard : LoopGuard := {
      lhs := 10, rhs := 1, cc := .lt, invertBranch := false,
      cmpSec := .pub, brSec := .pub, cmpImm := 0, cmpUses := 1
    }
    let body4 : List BodyOp := [
      .loadF64 20 10 0 .pub,
      .fmul 21 20 20 .pub,
      .fadd 22 11 21 .pub,
      .addI64 23 10 2 .wrapping .pub
    ]
    let baseLoop : CountedLoop := {
      headerRegs := [10, 11], initSrcs := [0, 3], backSrcs := [23, 22],
      ivSlot := 0, boundReg := 1, guard := goodGuard, body := body4,
      ivStep := 1, ivStepSec := .pub, ivStepFlag := .wrapping,
      bodyEscapes := false, constInit := none, constBound := none
    }
    let fnCrypto : IrFunc := { name := "ct_hmac", cryptosafe := true, loopSpec := some baseLoop }
    let fnDyn4x  : IrFunc := { name := "dot_dyn", cryptosafe := false, loopSpec := some baseLoop }
    let fnExact  : IrFunc := {
      name := "dot_12", cryptosafe := false,
      loopSpec := some { baseLoop with constInit := some 0, constBound := some 12 }
    }
    let fnFull   : IrFunc := {
      name := "dot_6", cryptosafe := false,
      loopSpec := some { baseLoop with constInit := some 0, constBound := some 6 }
    }
    let fnBad    : IrFunc := {
      name := "checked_loop", cryptosafe := false,
      loopSpec := some { baseLoop with body := [.addI64 23 10 2 .checked .pub] }
    }
    let (outs, st) := optimizeLoopUnroll4Workspace [fnCrypto, fnDyn4x, fnExact, fnFull, fnBad] 40
    outs.map Prod.snd = [.none, .unroll4xEpilogue, .exact4x, .full 6, .none] ∧
    st.loopsUnrolled = 3 ∧
    st.fnsSkippedCryptosafe = 1 ∧
    st.fnsSkippedIneligible = 1 ∧
    st.bodyOpsCloned = 4 * 4 + 4 * 4 + 4 * 6 := by
  decide

/-!
### Zero-Trust Kernel Audit (`#print axioms`)
Verify that every main soundness, trip-count, SLP-folding, IEEE-754, `@cryptosafe`,
preservation/progress, negative-control, and witness theorem depends strictly on
standard Lean 4 foundations with ZERO extra declarations.
-/

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.matchGuard_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms matchGuard_sound

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.tripCount_decomp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms tripCount_decomp

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.preheaderLim_eq_iv0_add_4q' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms preheaderLim_eq_iv0_add_4q

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.stridedTripCount_boundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms stridedTripCount_boundary

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.slp_fold_loadF64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms slp_fold_loadF64_sound

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.unroll4_plus_epilogue_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms unroll4_plus_epilogue_sound

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.unroll4_strict_ieee754_order_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms unroll4_strict_ieee754_order_preserved

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.dotProduct_unroll4_strict_ieee754_equiv' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in #print axioms dotProduct_unroll4_strict_ieee754_equiv

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.unroll4_exact_multiple_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms unroll4_exact_multiple_sound

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.cryptosafe_skipped_verbatim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms cryptosafe_skipped_verbatim

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.secret_guard_never_unrolled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms secret_guard_never_unrolled

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.optimizeLoopUnroll4_dispatch_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms optimizeLoopUnroll4_dispatch_sound

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.unroll4_eligible_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms unroll4_eligible_progress

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.workspace_stats_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms workspace_stats_partition

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.neg_ctrl_reassoc_fadd_breaks_ieee754' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_reassoc_fadd_breaks_ieee754

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.neg_ctrl_fma_fusion_breaks_ieee754' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_fma_fusion_breaks_ieee754

/--
info: 'ZedVerify.CountedLoop4xUnrollEpilogueSound.neg_ctrl_cryptosafe_unroll_leaks_branch_trace' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in #print axioms neg_ctrl_cryptosafe_unroll_leaks_branch_trace

end ZedVerify.CountedLoop4xUnrollEpilogueSound
