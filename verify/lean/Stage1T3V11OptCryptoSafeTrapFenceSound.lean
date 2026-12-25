/-
  Wave 43 — Stage 1 T3 V11 Optimization Pass Safety Invariants:
  Trapping `div`/`mod` Exclusion, RC-Element Array (`s1_arr_repeat_rc`) Skipping,
  and `@cryptosafe` + `#secret` Taint Fence Soundness.

  Models the Stage-1 V11 optimizer passes (`CLAUDE_AUDIT.md` T3):
  - `ir_opt_v11_cmov_ifconv_and_div_ifconv.zed` (if-conversion trap & secret gates)
  - `ir_opt_v11_loop_fusion_scev_fuse.zed` & `ir_opt_v11_loop_fusion_scev_fuse_rw.zed`
    (`lfs_is_fresh_farr_alloc` excluding `s1_arr_repeat_rc`, `div`/`mod`/`wipe` & `#secret` gates)
  - `ir_opt_v11_gvn_pre_hoist_helpers.zed` & `ir_opt_v11_beyond_perceus.zed`
    (LICM/GVN hoisting & Perceus RC passes skipping `@cryptosafe` verbatim and honoring `#secret`)

  Formal guarantees proved in this standalone zero-trust Lean 4.36 module:
  1. Exact operational semantics with signed 64-bit trapping (`divByZero`, `divOverflow`,
     `intOverflow`), reference-counted heap (`RcHeap`), and constant-time leakage traces.
  2. Trapping `div`/`mod` and checked-overflow exclusion preserves exception equivalence across
     if-conversion, LICM hoisting (including zero-trip loops), and producer-consumer loop fusion.
  3. Skipping RC-element arrays (`s1_arr_repeat_rc`, `s1_arr_from_words_rc`, `s1_arr_push_rc`)
     and restricting temp-array elimination to flat non-RC allocators preserves exact RC heap
     equivalence and accumulator value across all trip counts `n`.
  4. Honoring `@cryptosafe` function fences and `#secret` instruction taint fences (plus `wipe`
     zeroization barriers) preserves constant-time non-interference (`LowEq` -> identical traces).
  5. Composed V11 optimization pipeline soundness + unified master theorem.
  6. 8 constructive negative-control counterexamples proving each safety guard is strictly required.

  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core foundations only).
-/

namespace ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound

/-! ============================================================================
    PART 1: SIGNED 64-BIT ARITHMETIC, TAINT LATTICE, ALLOCATOR TAXONOMY, & IR
    ============================================================================ -/

/-- Signed 64-bit inline integer bounds (`-2^63`, `2^63 - 1`, and modulus `2^64`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def I64_MOD : Int := 18446744073709551616

/-- Exact two's-complement signed 64-bit wrapping (`Int -> [-2^63, 2^63 - 1]`). -/
def wrapI64 (z : Int) : Int :=
  ((z - I64_MIN) % I64_MOD) + I64_MIN

/-- Predicate: integer `z` fits in signed 64-bit `i64`. -/
def fitsI64 (z : Int) : Bool :=
  decide (I64_MIN ≤ z ∧ z ≤ I64_MAX)

/-- Exact trapping condition for hardware signed 64-bit `idiv` / `imod`:
    divisor is zero, or `I64_MIN / -1` overflows signed 64-bit range. -/
def divModTraps (a b : Int) : Bool :=
  (b == 0) || (a == I64_MIN && b == -1)

theorem divModTraps_zero (a : Int) : divModTraps a 0 = true := by
  simp [divModTraps]

theorem divModTraps_intMin_negOne : divModTraps I64_MIN (-1) = true := by
  simp [divModTraps]

theorem divModTraps_safe_pos {a b : Int} (hb : 0 < b) : divModTraps a b = false := by
  unfold divModTraps
  have h1 : (b == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have h2 : (b == -1) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp [h1, h2]

/-- Two-point information-flow security lattice (`public < secret`). -/
inductive Taint where
  | pub : Taint
  | sec : Taint
  deriving DecidableEq, Repr

/-- Lattice join on `Taint`. -/
def Taint.join : Taint → Taint → Taint
  | .pub, .pub => .pub
  | _, _ => .sec

/-- Convert boolean secret flag (`f.secret[i] != 0`) to `Taint`. -/
def Taint.ofBool (b : Bool) : Taint :=
  if b then .sec else .pub

theorem Taint.join_comm (a b : Taint) : Taint.join a b = Taint.join b a := by
  cases a <;> cases b <;> rfl

theorem Taint.join_pub_left (a : Taint) : Taint.join .pub a = a := by
  cases a <;> rfl

theorem Taint.join_sec_left (a : Taint) : Taint.join .sec a = .sec := by
  cases a <;> rfl

/-- Stage-1 allocator kinds modeled after `lfs_is_fresh_farr_alloc` in
    `ir_opt_v11_loop_fusion_scev_fuse_rw.zed`. -/
inductive AllocKind where
  | farrNew        -- `s1_farr_new` (flat non-RC)
  | arrNew         -- `s1_arr_new` (flat non-RC)
  | arrFill        -- `s1_arr_fill` (flat non-RC)
  | arrRepeat      -- `s1_arr_repeat` (flat non-RC)
  | heapAlloc      -- `s1_heap_alloc` (flat non-RC)
  | arrRepeatRc    -- `s1_arr_repeat_rc` (RC-element array: MUST BE SKIPPED)
  | arrFromWordsRc -- `s1_arr_from_words_rc` (RC-element array: MUST BE SKIPPED)
  | arrPushRc      -- `s1_arr_push_rc` (RC-element array: MUST BE SKIPPED)
  deriving DecidableEq, Repr

/-- Exact mirror of `lfs_is_fresh_farr_alloc`: `true` iff the allocator produces
    a flat non-RC array whose element writes/drops perform zero element RC traffic. -/
def isFlatNonRcAlloc : AllocKind → Bool
  | .farrNew   => true
  | .arrNew    => true
  | .arrFill   => true
  | .arrRepeat => true
  | .heapAlloc => true
  | .arrRepeatRc    => false
  | .arrFromWordsRc => false
  | .arrPushRc      => false

/-- True iff the allocator manages reference-counted elements. -/
def isRcElementAlloc (k : AllocKind) : Bool :=
  !isFlatNonRcAlloc k

theorem isFlatNonRcAlloc_excludes_arrRepeatRc :
    isFlatNonRcAlloc .arrRepeatRc = false := rfl

theorem isFlatNonRcAlloc_excludes_all_rc_ctors :
    isFlatNonRcAlloc .arrRepeatRc = false ∧
    isFlatNonRcAlloc .arrFromWordsRc = false ∧
    isFlatNonRcAlloc .arrPushRc = false := ⟨rfl, rfl, rfl⟩

/-- Stage-1 V11 IR opcodes covering arithmetic, trapping `div`/`mod`, branchless `select`,
    conditional branches, `wipe` zeroization barriers, and array operations. -/
inductive Op where
  | constI64 (v : Int)
  | add (r0 r1 : Nat) (checked : Bool)
  | sub (r0 r1 : Nat) (checked : Bool)
  | mul (r0 r1 : Nat) (checked : Bool)
  | div (r0 r1 : Nat)
  | mod (r0 r1 : Nat)
  | select (rc rt re : Nat)
  | brIf (rc : Nat)
  | wipe (r0 : Nat)
  | allocArr (kind : AllocKind) (len : Nat) (elemObj : Nat)
  | arrStore (arr idx val : Nat)
  | arrLoad (arr idx : Nat)
  | arrDrop (arr : Nat)
  deriving DecidableEq, Repr

/-- A single SSA instruction with its `#secret` taint flag (`f.secret[i] != 0`). -/
structure Inst where
  op     : Op
  secret : Bool
  deriving DecidableEq, Repr

/-- A Stage-1 IR function with its `@cryptosafe` attribute and instruction list. -/
structure IrFunc where
  cryptosafe : Bool
  insts      : List Inst
  deriving DecidableEq, Repr

/-! ============================================================================
    PART 2: RUNTIME STATE, RC HEAP, LEAKAGE TRACE, & OPERATIONAL SEMANTICS
    ============================================================================ -/

/-- Observable runtime trap kinds. -/
inductive TrapKind where
  | divByZero
  | divOverflow
  | intOverflow
  | oob
  | rcUnderflow
  deriving DecidableEq, Repr

/-- Observable constant-time side-channel leakage events.
    Two runs have identical side-channel behavior iff their `List LeakEvent` match. -/
inductive LeakEvent where
  | evConstOp   (tag : Nat)          -- constant-time ALU / select step (value-independent)
  | evBranch    (taken : Bool)       -- control-flow branch target
  | evDivTiming (divisor : Int)      -- variable-latency hardware `idiv`/`imod`
  | evMemAccess (idx : Nat)          -- cache-line-observable memory index
  | evWipe      (reg : Nat)          -- explicit secret zeroization barrier
  | evTrap      (tk : TrapKind)      -- observable exception / trap
  deriving DecidableEq, Repr

/-- Reference-counted heap state:
    - `rc obj` is the live reference count of heap object `obj` (`0` = freed/unallocated).
    - `wiped reg` records whether a secret slot `reg` has been zeroized by `IR[#wipe]`. -/
structure RcHeap where
  rc    : Nat → Nat
  wiped : Nat → Bool

/-- Register environment mapping SSA register IDs to `Int` values. -/
abbrev RegEnv := Nat → Int

/-- Update a register environment at `r` with value `v`. -/
def RegEnv.set (env : RegEnv) (r : Nat) (v : Int) : RegEnv :=
  fun k => if k == r then v else env k

/-- Adjust reference count of object `obj` by `+delta` (`retain`). -/
def RcHeap.retain (h : RcHeap) (obj : Nat) (delta : Nat) : RcHeap :=
  { h with rc := fun id => if id == obj then h.rc id + delta else h.rc id }

/-- Decrement reference count of object `obj` by `delta` (`release`). -/
def RcHeap.release (h : RcHeap) (obj : Nat) (delta : Nat) : RcHeap :=
  { h with rc := fun id => if id == obj then h.rc id - delta else h.rc id }

/-- Mark register/slot `r` as wiped by `IR[#wipe]`. -/
def RcHeap.markWiped (h : RcHeap) (r : Nat) : RcHeap :=
  { h with wiped := fun id => if id == r then true else h.wiped id }

/-- Pointwise equivalence of two `RcHeap` states (exact RC and wipe equality). -/
def RcHeapEquiv (h1 h2 : RcHeap) : Prop :=
  (∀ id, h1.rc id = h2.rc id) ∧ (∀ id, h1.wiped id = h2.wiped id)

theorem RcHeapEquiv.refl (h : RcHeap) : RcHeapEquiv h h :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem RcHeapEquiv.symm {h1 h2 : RcHeap} (h : RcHeapEquiv h1 h2) : RcHeapEquiv h2 h1 :=
  ⟨fun id => (h.1 id).symm, fun id => (h.2 id).symm⟩

theorem RcHeapEquiv.trans {h1 h2 h3 : RcHeap}
    (h12 : RcHeapEquiv h1 h2) (h23 : RcHeapEquiv h2 h3) : RcHeapEquiv h1 h3 :=
  ⟨fun id => (h12.1 id).trans (h23.1 id), fun id => (h12.2 id).trans (h23.2 id)⟩

theorem RcHeap.retain_release_cancel (h : RcHeap) (obj n : Nat) :
    RcHeapEquiv ((h.retain obj n).release obj n) h := by
  constructor
  · intro id
    simp only [RcHeap.retain, RcHeap.release]
    split
    · omega
    · rfl
  · intro id
    rfl

/-- Result of executing an expression / instruction / block. -/
structure ExecOutcome where
  val   : Int
  heap  : RcHeap
  trap  : Option TrapKind
  trace : List LeakEvent

/-- Semantic equivalence of two execution outcomes (value, trap, and RC heap). -/
def OutcomeEquiv (o1 o2 : ExecOutcome) : Prop :=
  o1.val = o2.val ∧ o1.trap = o2.trap ∧ RcHeapEquiv o1.heap o2.heap

/-- Full constant-time + semantic equivalence (value, trap, RC heap, AND leakage trace). -/
def FullEquiv (o1 o2 : ExecOutcome) : Prop :=
  OutcomeEquiv o1 o2 ∧ o1.trace = o2.trace

/-- Exact single-instruction evaluation semantics. -/
def evalOp (env : RegEnv) (h : RcHeap) (op : Op) : ExecOutcome :=
  match op with
  | .constI64 v =>
      { val := wrapI64 v, heap := h, trap := none, trace := [.evConstOp 0] }
  | .add r0 r1 checked =>
      let raw := env r0 + env r1
      if checked && !fitsI64 raw then
        { val := 0, heap := h, trap := some .intOverflow, trace := [.evTrap .intOverflow] }
      else
        { val := wrapI64 raw, heap := h, trap := none, trace := [.evConstOp 1] }
  | .sub r0 r1 checked =>
      let raw := env r0 - env r1
      if checked && !fitsI64 raw then
        { val := 0, heap := h, trap := some .intOverflow, trace := [.evTrap .intOverflow] }
      else
        { val := wrapI64 raw, heap := h, trap := none, trace := [.evConstOp 2] }
  | .mul r0 r1 checked =>
      let raw := env r0 * env r1
      if checked && !fitsI64 raw then
        { val := 0, heap := h, trap := some .intOverflow, trace := [.evTrap .intOverflow] }
      else
        { val := wrapI64 raw, heap := h, trap := none, trace := [.evConstOp 3] }
  | .div r0 r1 =>
      let a := env r0
      let b := env r1
      if b == 0 then
        { val := 0, heap := h, trap := some .divByZero, trace := [.evDivTiming b, .evTrap .divByZero] }
      else if a == I64_MIN && b == -1 then
        { val := 0, heap := h, trap := some .divOverflow, trace := [.evDivTiming b, .evTrap .divOverflow] }
      else
        { val := wrapI64 (Int.tdiv a b), heap := h, trap := none, trace := [.evDivTiming b] }
  | .mod r0 r1 =>
      let a := env r0
      let b := env r1
      if b == 0 then
        { val := 0, heap := h, trap := some .divByZero, trace := [.evDivTiming b, .evTrap .divByZero] }
      else if a == I64_MIN && b == -1 then
        { val := 0, heap := h, trap := some .divOverflow, trace := [.evDivTiming b, .evTrap .divOverflow] }
      else
        { val := wrapI64 (Int.tmod a b), heap := h, trap := none, trace := [.evDivTiming b] }
  | .select rc rt re =>
      let v := if env rc != 0 then env rt else env re
      { val := v, heap := h, trap := none, trace := [.evConstOp 4] }
  | .brIf rc =>
      let taken := env rc != 0
      { val := if taken then 1 else 0, heap := h, trap := none, trace := [.evBranch taken] }
  | .wipe r0 =>
      { val := 0, heap := h.markWiped r0, trap := none, trace := [.evWipe r0] }
  | .allocArr kind len elemObj =>
      if isFlatNonRcAlloc kind then
        { val := len, heap := h, trap := none, trace := [.evConstOp 5] }
      else
        -- RC-element array (`s1_arr_repeat_rc` etc.): retains `elemObj` `len` times.
        { val := len, heap := h.retain elemObj len, trap := none, trace := [.evConstOp 6] }
  | .arrStore _arr idx _val =>
      { val := 0, heap := h, trap := none, trace := [.evMemAccess (Int.toNat (env idx))] }
  | .arrLoad _arr idx =>
      { val := env idx, heap := h, trap := none, trace := [.evMemAccess (Int.toNat (env idx))] }
  | .arrDrop _arr =>
      { val := 0, heap := h, trap := none, trace := [.evConstOp 7] }

/-! ============================================================================
    PART 3: TRAPPING `div`/`mod` & CHECKED-OVERFLOW EXCLUSION (EXCEPTION EQUIV)
    ============================================================================ -/

/-- Predicate matching V11 if-conversion and LICM/GVN safety gates:
    an opcode is safe to speculatively execute or hoist iff it is a pure, unchecked,
    non-trapping, non-memory, non-barrier ALU/select operation.
    Explicitly EXCLUDES `div`, `mod`, checked `add`/`sub`/`mul`, `wipe`, `brIf`, and memory/allocs. -/
def isSpeculatableOp : Op → Bool
  | .constI64 _       => true
  | .add _ _ false    => true
  | .sub _ _ false    => true
  | .mul _ _ false    => true
  | .select _ _ _     => true
  | _                 => false

/-- Predicate matching V11 loop-fusion body safety gate (`ir_opt_v11_loop_fusion_scev_fuse.zed`):
    rejects `IR[#div]`, `IR[#mod]`, `IR[#wipe]`, and checked-overflow ops. -/
def isFusionSafeBodyOp : Op → Bool
  | .div _ _          => false
  | .mod _ _          => false
  | .wipe _           => false
  | .add _ _ true     => false
  | .sub _ _ true     => false
  | .mul _ _ true     => false
  | _                 => true

theorem isSpeculatableOp_excludes_div (r0 r1 : Nat) :
    isSpeculatableOp (.div r0 r1) = false := rfl

theorem isSpeculatableOp_excludes_mod (r0 r1 : Nat) :
    isSpeculatableOp (.mod r0 r1) = false := rfl

theorem isSpeculatableOp_excludes_wipe (r0 : Nat) :
    isSpeculatableOp (.wipe r0) = false := rfl

theorem isSpeculatableOp_excludes_checked (r0 r1 : Nat) :
    isSpeculatableOp (.add r0 r1 true) = false ∧
    isSpeculatableOp (.sub r0 r1 true) = false ∧
    isSpeculatableOp (.mul r0 r1 true) = false := ⟨rfl, rfl, rfl⟩

/-- Theorem: Any `isSpeculatableOp` instruction NEVER traps and NEVER mutates `RcHeap`
    on any register environment `env` and heap `h`. -/
theorem isSpeculatableOp_no_trap_and_heap_pure (op : Op) (hs : isSpeculatableOp op = true)
    (env : RegEnv) (h : RcHeap) :
    (evalOp env h op).trap = none ∧ (evalOp env h op).heap = h := by
  cases op with
  | constI64 v => simp [evalOp]
  | add r0 r1 checked =>
      cases checked
      · simp [evalOp]
      · simp [isSpeculatableOp] at hs
  | sub r0 r1 checked =>
      cases checked
      · simp [evalOp]
      · simp [isSpeculatableOp] at hs
  | mul r0 r1 checked =>
      cases checked
      · simp [evalOp]
      · simp [isSpeculatableOp] at hs
  | select rc rt re => simp [evalOp]
  | div _ _ => simp [isSpeculatableOp] at hs
  | mod _ _ => simp [isSpeculatableOp] at hs
  | brIf _ => simp [isSpeculatableOp] at hs
  | wipe _ => simp [isSpeculatableOp] at hs
  | allocArr _ _ _ => simp [isSpeculatableOp] at hs
  | arrStore _ _ _ => simp [isSpeculatableOp] at hs
  | arrLoad _ _ => simp [isSpeculatableOp] at hs
  | arrDrop _ => simp [isSpeculatableOp] at hs

/-- Original diamond semantics: `if (env condReg != 0) then eval(armT) else eval(armE)`.
    Only the taken arm is evaluated (so a trap in the untaken arm is NOT triggered). -/
def evalDiamond (env : RegEnv) (h : RcHeap) (condReg : Nat) (armT armE : Op) : ExecOutcome :=
  if env condReg != 0 then
    evalOp env h armT
  else
    evalOp env h armE

/-- Speculative if-converted semantics (`v11_cmov_ifconv_ir_impl`):
    evaluates BOTH `armT` and `armE` unconditionally, then selects the result.
    If either arm traps, the speculative execution traps! -/
def evalIfConvSpeculative (env : RegEnv) (h : RcHeap) (condReg : Nat) (armT armE : Op) : ExecOutcome :=
  let oT := evalOp env h armT
  match oT.trap with
  | some tk => { val := 0, heap := oT.heap, trap := some tk, trace := oT.trace }
  | none =>
      let oE := evalOp env oT.heap armE
      match oE.trap with
      | some tk => { val := 0, heap := oE.heap, trap := some tk, trace := oT.trace ++ oE.trace }
      | none =>
          let v := if env condReg != 0 then oT.val else oE.val
          { val := v, heap := oE.heap, trap := none,
            trace := oT.trace ++ oE.trace ++ [.evConstOp 4] }

/-- Gated V11 if-conversion decision:
    ONLY converts when `!fnCryptosafe ∧ !condSecret ∧ !armT.secret ∧ !armE.secret
    ∧ isSpeculatableOp armT.op ∧ isSpeculatableOp armE.op`. -/
def canIfConv (fnCryptosafe : Bool) (condSecret : Bool) (armT armE : Inst) : Bool :=
  !fnCryptosafe && !condSecret && !armT.secret && !armE.secret &&
  isSpeculatableOp armT.op && isSpeculatableOp armE.op

/-- Theorem (T3 If-Conversion Exception & Value Equivalence):
    Whenever `canIfConv` approves a diamond, speculative if-conversion preserves exact
    value, trap (`none`), and `RcHeap` on EVERY environment `env` and heap `h`. -/
theorem ifConv_gated_preserves_outcome
    (fnCs condSec : Bool) (armT armE : Inst)
    (hok : canIfConv fnCs condSec armT armE = true)
    (env : RegEnv) (h : RcHeap) :
    OutcomeEquiv
      (evalIfConvSpeculative env h condReg armT.op armE.op)
      (evalDiamond env h condReg armT.op armE.op) := by
  simp only [canIfConv, Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hT⟩, hE⟩
  have ⟨htT, hhT⟩ := isSpeculatableOp_no_trap_and_heap_pure armT.op hT env h
  have ⟨htE, hhE⟩ := isSpeculatableOp_no_trap_and_heap_pure armE.op hE env h
  simp only [OutcomeEquiv, evalIfConvSpeculative, evalDiamond, htT, hhT, htE, hhE]
  by_cases hc : (env condReg != 0) = true
  · simp [hc, htT, hhT, RcHeapEquiv.refl]
  · simp [hc, htE, hhE, RcHeapEquiv.refl]

/-- Loop semantics for evaluating a loop-invariant op `invOp` inside a loop of `n` trips
    (when `n = 0`, `invOp` is NEVER executed; when `n > 0`, it executes with `env`). -/
def evalLoopBodyWithInv (env : RegEnv) (h : RcHeap) (n : Nat) (invOp : Op) : ExecOutcome :=
  if n == 0 then
    { val := 0, heap := h, trap := none, trace := [] }
  else
    evalOp env h invOp

/-- Hoisted semantics (LICM / GVN preheader hoist):
    executes `invOp` unconditionally in the preheader BEFORE checking `n == 0`. -/
def evalHoistedPreheader (env : RegEnv) (h : RcHeap) (n : Nat) (invOp : Op) : ExecOutcome :=
  let o := evalOp env h invOp
  match o.trap with
  | some tk => { val := 0, heap := o.heap, trap := some tk, trace := o.trace }
  | none =>
      if n == 0 then
        { val := 0, heap := o.heap, trap := none, trace := o.trace }
      else
        o

/-- Gated V11 LICM/GVN hoist decision:
    ONLY hoists when `!fnCryptosafe ∧ !inst.secret ∧ isSpeculatableOp inst.op`. -/
def canHoistPreheader (fnCryptosafe : Bool) (inst : Inst) : Bool :=
  !fnCryptosafe && !inst.secret && isSpeculatableOp inst.op

/-- Theorem (T3 LICM/GVN Hoist Exception & Value Equivalence):
    Whenever `canHoistPreheader` approves an instruction, hoisting it into the loop preheader
    preserves exact value, trap (`none`), and `RcHeap` for ALL trip counts `n` (including `n = 0`). -/
theorem hoist_gated_preserves_outcome
    (fnCs : Bool) (inst : Inst) (hok : canHoistPreheader fnCs inst = true)
    (env : RegEnv) (h : RcHeap) (n : Nat) :
    OutcomeEquiv
      (evalHoistedPreheader env h n inst.op)
      (evalLoopBodyWithInv env h n inst.op) := by
  simp only [canHoistPreheader, Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨_, _⟩, hs⟩
  have ⟨ht, hh⟩ := isSpeculatableOp_no_trap_and_heap_pure inst.op hs env h
  simp only [OutcomeEquiv, evalHoistedPreheader, evalLoopBodyWithInv, ht, hh]
  by_cases hn : n = 0
  · subst hn
    simp [RcHeapEquiv.refl]
  · have hne : (n == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      exact hn
    simp [hne, RcHeapEquiv.refl]

/-! ============================================================================
    PART 4: RC-ELEMENT ARRAY (`s1_arr_repeat_rc`) EXCLUSION & LOOP FUSION RC EQUIV
    ============================================================================ -/

/-- Models a concrete producer-consumer array loop pair over trip count `n`:
    - `allocKind`: temporary array allocator (`s1_arr_new`/`s1_arr_repeat` vs `s1_arr_repeat_rc`)
    - `elemObj`: initial repeated element object ID (relevant for `s1_arr_repeat_rc`)
    - `prodFn`: pure producer value `i -> Int` (when body is free of trapping `div`/`mod`/`wipe`)
    - `consStep`: consumer accumulator step `(acc, elem) -> Int`
    - `initAcc`: initial accumulator value. -/
structure ProdConsLoop where
  allocKind   : AllocKind
  allocSecret : Bool
  bodyOps     : List Inst
  elemObj     : Nat
  prodFn      : Nat → Int
  consStep    : Int → Int → Int
  initAcc     : Int

/-- Check whether every body instruction in a loop is non-secret and free of
    trapping `div`/`mod`/`wipe`/checked-overflow ops. -/
def allBodyOpsSafe (ops : List Inst) : Bool :=
  ops.all (fun inst => !inst.secret && isFusionSafeBodyOp inst.op)

/-- Exact mirror of V11 producer-consumer fusion gate
    (`v11_fuse_producer_consumer_fn` + `lfs_is_fresh_farr_alloc`):
    requires `!fnCryptosafe`, flat non-RC temp allocator (excluding `s1_arr_repeat_rc`),
    non-secret allocation, and all body ops free of `#secret`/`div`/`mod`/`wipe`. -/
def canFuseProdCons (fnCryptosafe : Bool) (lp : ProdConsLoop) : Bool :=
  !fnCryptosafe &&
  isFlatNonRcAlloc lp.allocKind &&
  !lp.allocSecret &&
  allBodyOpsSafe lp.bodyOps

/-- Execute producer loop: fills temporary buffer of length `n` with `prodFn 0 .. prodFn (n-1)`. -/
def runProducerBuf (prodFn : Nat → Int) : Nat → List Int
  | 0     => []
  | k + 1 => runProducerBuf prodFn k ++ [prodFn k]

/-- Execute consumer loop over a materialized temporary buffer. -/
def runConsumerBuf (consStep : Int → Int → Int) (acc : Int) : List Int → Int
  | []      => acc
  | x :: xs => runConsumerBuf consStep (consStep acc x) xs

theorem runConsumerBuf_append (consStep : Int → Int → Int) (acc : Int) (xs ys : List Int) :
    runConsumerBuf consStep acc (xs ++ ys) =
    runConsumerBuf consStep (runConsumerBuf consStep acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, runConsumerBuf]
      exact ih (consStep acc x)

/-- Execute fused single loop without allocating a temporary array. -/
def runFusedLoop (prodFn : Nat → Int) (consStep : Int → Int → Int) (initAcc : Int) : Nat → Int
  | 0     => initAcc
  | k + 1 => consStep (runFusedLoop prodFn consStep initAcc k) (prodFn k)

/-- Core algebraic equivalence: consumer-of-producer-buffer equals fused single-pass loop
    for ALL trip counts `n : Nat`. -/
theorem producer_consumer_value_equiv
    (prodFn : Nat → Int) (consStep : Int → Int → Int) (initAcc : Int) (n : Nat) :
    runConsumerBuf consStep initAcc (runProducerBuf prodFn n) =
    runFusedLoop prodFn consStep initAcc n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [runProducerBuf, runFusedLoop]
      rw [runConsumerBuf_append, ih]
      rfl

/-- Unfused heap effect of allocating a temporary array of kind `k` with `n` elements
    and dropping it after the consumer loop.
    - For flat non-RC allocators (`isFlatNonRcAlloc k = true`): zero element retains/releases.
    - For RC-element allocators (`s1_arr_repeat_rc`): retains `elemObj` by `n` on alloc;
      if the producer overwrites slots without dropping or if the temp array is live at
      an observation point, the element refcount changes by `+n`. -/
def unfusedTempArrAllocHeap (h : RcHeap) (k : AllocKind) (n elemObj : Nat) : RcHeap :=
  if isFlatNonRcAlloc k then h else h.retain elemObj n

/-- Unfused execution outcome at temporary-array allocation + producer/consumer + drop. -/
def evalUnfusedProdCons (h : RcHeap) (lp : ProdConsLoop) (n : Nat) : ExecOutcome :=
  let hAlloc := unfusedTempArrAllocHeap h lp.allocKind n lp.elemObj
  let buf    := runProducerBuf lp.prodFn n
  let res    := runConsumerBuf lp.consStep lp.initAcc buf
  { val := res, heap := hAlloc, trap := none, trace := [.evConstOp 10] }

/-- Fused execution outcome (temp array eliminated, values streamed in registers). -/
def evalFusedProdCons (h : RcHeap) (lp : ProdConsLoop) (n : Nat) : ExecOutcome :=
  let res := runFusedLoop lp.prodFn lp.consStep lp.initAcc n
  { val := res, heap := h, trap := none, trace := [.evConstOp 10] }

/-- Theorem (T3 `s1_arr_repeat_rc` Skip Gate):
    `canFuseProdCons` strictly rejects any loop whose temp array is allocated via
    `s1_arr_repeat_rc`, `s1_arr_from_words_rc`, or `s1_arr_push_rc`. -/
theorem canFuseProdCons_rejects_arrRepeatRc (fnCs : Bool) (lp : ProdConsLoop)
    (hrc : lp.allocKind = .arrRepeatRc) :
    canFuseProdCons fnCs lp = false := by
  simp [canFuseProdCons, hrc, isFlatNonRcAlloc]

theorem canFuseProdCons_rejects_any_rc_alloc (fnCs : Bool) (lp : ProdConsLoop)
    (hrc : isRcElementAlloc lp.allocKind = true) :
    canFuseProdCons fnCs lp = false := by
  unfold isRcElementAlloc at hrc
  have hf : isFlatNonRcAlloc lp.allocKind = false := by
    cases h : isFlatNonRcAlloc lp.allocKind <;> simp_all
  simp [canFuseProdCons, hf]

/-- Theorem (T3 Flat Non-RC Temp-Array Elimination Preserves Value & RC Heap Equivalence):
    Whenever `canFuseProdCons` approves a producer-consumer loop pair, the fused register-only
    execution produces the EXACT same accumulator value, trap status (`none`), and `RcHeap`
    as the unfused two-loop execution for ALL trip counts `n : Nat`. -/
theorem fusion_gated_preserves_value_and_rc_equiv
    (fnCs : Bool) (lp : ProdConsLoop) (hok : canFuseProdCons fnCs lp = true)
    (h : RcHeap) (n : Nat) :
    OutcomeEquiv (evalFusedProdCons h lp n) (evalUnfusedProdCons h lp n) := by
  simp only [canFuseProdCons, Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨_, hflat⟩, _⟩, _⟩
  simp [OutcomeEquiv, evalFusedProdCons, evalUnfusedProdCons, unfusedTempArrAllocHeap,
        hflat, RcHeapEquiv.refl, producer_consumer_value_equiv]

/-! ============================================================================
    PART 5: `@cryptosafe` FUNCTION FENCE & `#secret` TAINT FENCE (CT NON-INTERFERENCE)
    ============================================================================ -/

/-- Security typing context mapping SSA register IDs to `Taint` (`pub` or `sec`). -/
abbrev TaintEnv := Nat → Taint

/-- Low-equivalence of two register environments under taint context `Γ`:
    all `pub` registers hold identical values; `sec` registers may hold arbitrary values. -/
def LowEq (Γ : TaintEnv) (env1 env2 : RegEnv) : Prop :=
  ∀ r, Γ r = .pub → env1 r = env2 r

theorem LowEq.refl (Γ : TaintEnv) (env : RegEnv) : LowEq Γ env env :=
  fun _ _ => rfl

theorem LowEq.symm {Γ : TaintEnv} {env1 env2 : RegEnv} (h : LowEq Γ env1 env2) :
    LowEq Γ env2 env1 :=
  fun r hr => (h r hr).symm

theorem LowEq.trans {Γ : TaintEnv} {e1 e2 e3 : RegEnv}
    (h12 : LowEq Γ e1 e2) (h23 : LowEq Γ e2 e3) : LowEq Γ e1 e3 :=
  fun r hr => (h12 r hr).trans (h23 r hr)

/-- Constant-time safety predicate for an instruction under taint context `Γ`:
    1. No `brIf` on a secret condition;
    2. No `div` or `mod` with a secret operand (variable-latency `idiv`);
    3. No `arrLoad` or `arrStore` with a secret index (cache-timing channel);
    4. No checked-overflow op on secret operands (overflow trap reveals secret range). -/
def isCTSafeOp (Γ : TaintEnv) : Op → Prop
  | .constI64 _        => True
  | .add _ _ false     => True
  | .sub _ _ false     => True
  | .mul _ _ false     => True
  | .add r0 r1 true    => Γ r0 = .pub ∧ Γ r1 = .pub
  | .sub r0 r1 true    => Γ r0 = .pub ∧ Γ r1 = .pub
  | .mul r0 r1 true    => Γ r0 = .pub ∧ Γ r1 = .pub
  | .div r0 r1         => Γ r0 = .pub ∧ Γ r1 = .pub
  | .mod r0 r1         => Γ r0 = .pub ∧ Γ r1 = .pub
  | .select _ _ _      => True
  | .brIf rc           => Γ rc = .pub
  | .wipe _            => True
  | .allocArr _ _ _    => True
  | .arrStore _ idx _  => Γ idx = .pub
  | .arrLoad _ idx     => Γ idx = .pub
  | .arrDrop _         => True

/-- Constant-time non-interference for a single instruction:
    any two low-equivalent register environments produce the EXACT same leakage trace. -/
def InstCTNonInterference (Γ : TaintEnv) (op : Op) : Prop :=
  ∀ env1 env2 h, LowEq Γ env1 env2 → (evalOp env1 h op).trace = (evalOp env2 h op).trace

/-- Theorem: Every `isCTSafeOp` instruction satisfies `InstCTNonInterference`. -/
theorem isCTSafeOp_implies_ct_noninterference (Γ : TaintEnv) (op : Op)
    (hsafe : isCTSafeOp Γ op) :
    InstCTNonInterference Γ op := by
  intro env1 env2 h hlow
  cases op with
  | constI64 _ => rfl
  | add r0 r1 checked =>
      cases checked
      · rfl
      · rcases hsafe with ⟨h0, h1⟩
        have e0 := hlow r0 h0
        have e1 := hlow r1 h1
        simp [evalOp, e0, e1]
  | sub r0 r1 checked =>
      cases checked
      · rfl
      · rcases hsafe with ⟨h0, h1⟩
        have e0 := hlow r0 h0
        have e1 := hlow r1 h1
        simp [evalOp, e0, e1]
  | mul r0 r1 checked =>
      cases checked
      · rfl
      · rcases hsafe with ⟨h0, h1⟩
        have e0 := hlow r0 h0
        have e1 := hlow r1 h1
        simp [evalOp, e0, e1]
  | div r0 r1 =>
      rcases hsafe with ⟨h0, h1⟩
      have e0 := hlow r0 h0
      have e1 := hlow r1 h1
      simp [evalOp, e0, e1]
  | mod r0 r1 =>
      rcases hsafe with ⟨h0, h1⟩
      have e0 := hlow r0 h0
      have e1 := hlow r1 h1
      simp [evalOp, e0, e1]
  | select _ _ _ => rfl
  | brIf rc =>
      have ec := hlow rc hsafe
      simp [evalOp, ec]
  | wipe _ => rfl
  | allocArr kind _ _ =>
      cases isFlatNonRcAlloc kind <;> rfl
  | arrStore _ idx _ =>
      have ei := hlow idx hsafe
      simp [evalOp, ei]
  | arrLoad _ idx =>
      have ei := hlow idx hsafe
      simp [evalOp, ei]
  | arrDrop _ => rfl

/-- Evaluate a list of instructions sequentially, accumulating leakage trace and stopping on trap. -/
def evalInstList (env : RegEnv) (h : RcHeap) : List Inst → ExecOutcome
  | [] => { val := 0, heap := h, trap := none, trace := [] }
  | inst :: rest =>
      let o := evalOp env h inst.op
      match o.trap with
      | some tk => { val := 0, heap := o.heap, trap := some tk, trace := o.trace }
      | none =>
          let oRest := evalInstList env o.heap rest
          { val := if rest.isEmpty then o.val else oRest.val,
            heap := oRest.heap,
            trap := oRest.trap,
            trace := o.trace ++ oRest.trace }

/-- Constant-time non-interference for an entire `IrFunc`. -/
def FuncCTNonInterference (Γ : TaintEnv) (fn : IrFunc) : Prop :=
  ∀ env1 env2 h, LowEq Γ env1 env2 →
    (evalInstList env1 h fn.insts).trace = (evalInstList env2 h fn.insts).trace

/-- Well-formedness of an `IrFunc` with respect to constant-time safety:
    every instruction satisfies `isCTSafeOp Γ inst.op`. -/
def FuncCTSafe (Γ : TaintEnv) (fn : IrFunc) : Prop :=
  ∀ inst ∈ fn.insts, isCTSafeOp Γ inst.op

/-- Helper: if `isCTSafeOp Γ inst.op`, then `evalOp` produces the same `trap` and `heap`
    on any two low-equivalent environments (secret values cannot change trap or RC heap). -/
theorem isCTSafeOp_lowEq_trap_heap (Γ : TaintEnv) (op : Op)
    (hsafe : isCTSafeOp Γ op) (env1 env2 : RegEnv) (h : RcHeap) (hlow : LowEq Γ env1 env2) :
    (evalOp env1 h op).trap = (evalOp env2 h op).trap ∧
    (evalOp env1 h op).heap = (evalOp env2 h op).heap := by
  cases op with
  | constI64 _ => exact ⟨rfl, rfl⟩
  | add r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl⟩
      · rcases hsafe with ⟨h0, h1⟩
        simp [evalOp, hlow r0 h0, hlow r1 h1]
  | sub r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl⟩
      · rcases hsafe with ⟨h0, h1⟩
        simp [evalOp, hlow r0 h0, hlow r1 h1]
  | mul r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl⟩
      · rcases hsafe with ⟨h0, h1⟩
        simp [evalOp, hlow r0 h0, hlow r1 h1]
  | div r0 r1 =>
      rcases hsafe with ⟨h0, h1⟩
      simp [evalOp, hlow r0 h0, hlow r1 h1]
  | mod r0 r1 =>
      rcases hsafe with ⟨h0, h1⟩
      simp [evalOp, hlow r0 h0, hlow r1 h1]
  | select _ _ _ => exact ⟨rfl, rfl⟩
  | brIf rc => exact ⟨rfl, rfl⟩
  | wipe _ => exact ⟨rfl, rfl⟩
  | allocArr kind _ _ =>
      cases isFlatNonRcAlloc kind <;> exact ⟨rfl, rfl⟩
  | arrStore _ _ _ => exact ⟨rfl, rfl⟩
  | arrLoad _ _ => exact ⟨rfl, rfl⟩
  | arrDrop _ => exact ⟨rfl, rfl⟩

/-- Theorem: Any `FuncCTSafe Γ fn` function satisfies whole-function `FuncCTNonInterference`. -/
theorem funcCTSafe_implies_ct_noninterference (Γ : TaintEnv) (fn : IrFunc)
    (hsafe : FuncCTSafe Γ fn) :
    FuncCTNonInterference Γ fn := by
  intro env1 env2 h hlow
  cases fn with
  | mk cs insts =>
    unfold FuncCTSafe at hsafe
    dsimp only at hsafe ⊢
    induction insts generalizing h with
    | nil => rfl
    | cons inst rest ih =>
        have hHead : isCTSafeOp Γ inst.op := hsafe inst (by simp)
        have hTail : ∀ i ∈ rest, isCTSafeOp Γ i.op := fun i hi => hsafe i (by simp [hi])
        have hTrace := isCTSafeOp_implies_ct_noninterference Γ inst.op hHead env1 env2 h hlow
        have ⟨hTrap, hHeap⟩ := isCTSafeOp_lowEq_trap_heap Γ inst.op hHead env1 env2 h hlow
        simp only [evalInstList]
        rw [hTrace, hTrap, hHeap]
        cases (evalOp env2 h inst.op).trap with
        | some tk => rfl
        | none =>
            have hRest := ih (evalOp env2 h inst.op).heap hTail
            simp [hRest]

/-! ============================================================================
    PART 6: FENCED V11 OPTIMIZATION PASSES & COMPOSED PIPELINE SOUNDNESS
    ============================================================================ -/

/-- A local instruction-level rewrite rule `rw` is **T3-compliant** iff:
    1. It never rewrites `#secret` instructions (`inst.secret = true -> rw inst = inst`);
    2. It never rewrites `IR[#wipe]` zeroization barriers;
    3. It never introduces `div`, `mod`, `brIf`, or checked-overflow ops, and preserves
       `isCTSafeOp` and exact `evalOp` semantics on non-secret instructions. -/
structure T3RewriteRule where
  apply : Inst → Inst
  respects_secret : ∀ inst, inst.secret = true → apply inst = inst
  respects_wipe   : ∀ r0 sec, apply { op := .wipe r0, secret := sec } = { op := .wipe r0, secret := sec }
  preserves_ct    : ∀ Γ inst, isCTSafeOp Γ inst.op → isCTSafeOp Γ (apply inst).op
  preserves_sem   : ∀ inst env h, inst.secret = false →
                      OutcomeEquiv (evalOp env h (apply inst).op) (evalOp env h inst.op)

/-- Apply a T3-compliant rewrite rule to a function WITH the `@cryptosafe` function fence:
    if `fn.cryptosafe = true`, skip the function verbatim! -/
def runFencedPass (rule : T3RewriteRule) (fn : IrFunc) : IrFunc :=
  if fn.cryptosafe then fn
  else { fn with insts := fn.insts.map rule.apply }

/-- Concrete V11 rewrite rule 1: Canonicalizing redundant `select rc r r` only when `!secret`. -/
def v11RedundantSelectRule : T3RewriteRule where
  apply inst :=
    if inst.secret then inst
    else match inst.op with
      | .select _ rt re => if rt == re then { op := .select rt rt rt, secret := false } else inst
      | _ => inst
  respects_secret := by
    intro inst hs
    simp [hs]
  respects_wipe := by
    intro r0 sec
    cases sec <;> rfl
  preserves_ct := by
    intro Γ inst hct
    cases inst with
    | mk op sec =>
        cases sec
        · cases op with
          | select rc rt re =>
              by_cases heq : rt = re
              · subst heq; simp [isCTSafeOp]
              · have hne : (rt == re) = false := by simp [heq]
                simp [hne, isCTSafeOp]
          | _ => exact hct
        · exact hct
  preserves_sem := by
    intro inst env h hs
    cases inst with
    | mk op sec =>
        cases sec
        · cases op with
          | select rc rt re =>
              by_cases heq : rt = re
              · subst heq
                simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                unfold OutcomeEquiv evalOp
                simp [RcHeapEquiv.refl]
              · have hne : (rt == re) = false := by simp [heq]
                simp only [Bool.false_eq_true, ↓reduceIte, hne]
                exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
          | _ => exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
        · cases hs

/-- Concrete V11 rewrite rule 2: Flat-array allocator canonicalization (`arrFill -> arrNew`)
    strictly skipping `#secret` instructions and RC-element allocators (`s1_arr_repeat_rc`). -/
def v11FlatAllocCanonRule : T3RewriteRule where
  apply inst :=
    if inst.secret then inst
    else match inst.op with
      | .allocArr .arrFill len elem => { op := .allocArr .arrNew len elem, secret := false }
      | _ => inst
  respects_secret := by
    intro inst hs
    simp [hs]
  respects_wipe := by
    intro r0 sec
    cases sec <;> rfl
  preserves_ct := by
    intro Γ inst hct
    cases inst with
    | mk op sec =>
        cases sec
        · cases op with
          | allocArr k len elem =>
              cases k <;> simp [isCTSafeOp]
          | _ => exact hct
        · exact hct
  preserves_sem := by
    intro inst env h hs
    cases inst with
    | mk op sec =>
        cases sec
        · cases op with
          | allocArr k len elem =>
              cases k with
              | arrFill =>
                  unfold OutcomeEquiv evalOp isFlatNonRcAlloc
                  exact ⟨rfl, rfl, RcHeapEquiv.refl h⟩
              | _ => exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
          | _ => exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
        · cases hs

/-- Composed Stage-1 V11 optimization pipeline: runs a list of T3-compliant passes sequentially,
    each honoring the `@cryptosafe` function fence and `#secret` taint fence. -/
def runV11Pipeline (passes : List T3RewriteRule) (fn : IrFunc) : IrFunc :=
  passes.foldl (fun acc rule => runFencedPass rule acc) fn

/-- Theorem (T3 `@cryptosafe` Function Fence — Exact Identity):
    For ANY `@cryptosafe` function (`fn.cryptosafe = true`), a fenced pass returns `fn` verbatim. -/
theorem runFencedPass_cryptosafe_identity (rule : T3RewriteRule) (fn : IrFunc)
    (hcs : fn.cryptosafe = true) :
    runFencedPass rule fn = fn := by
  simp [runFencedPass, hcs]

/-- Theorem (T3 `@cryptosafe` Pipeline Identity):
    For ANY list of V11 passes, a `@cryptosafe` function is returned completely untouched. -/
theorem runV11Pipeline_cryptosafe_identity (passes : List T3RewriteRule) (fn : IrFunc)
    (hcs : fn.cryptosafe = true) :
    runV11Pipeline passes fn = fn := by
  induction passes with
  | nil => rfl
  | cons r rs ih =>
      simp only [runV11Pipeline, List.foldl_cons]
      rw [runFencedPass_cryptosafe_identity r fn hcs]
      exact ih

/-- Theorem (T3 `@cryptosafe` Full Semantic + CT Trace Preservation):
    For any `@cryptosafe` function, `runV11Pipeline` preserves exact value, trap, RC heap,
    AND constant-time leakage trace identically on all inputs. -/
theorem runV11Pipeline_cryptosafe_preserves_full_equiv (passes : List T3RewriteRule) (fn : IrFunc)
    (hcs : fn.cryptosafe = true) (env : RegEnv) (h : RcHeap) :
    FullEquiv (evalInstList env h (runV11Pipeline passes fn).insts)
              (evalInstList env h fn.insts) := by
  rw [runV11Pipeline_cryptosafe_identity passes fn hcs]
  exact ⟨⟨rfl, rfl, RcHeapEquiv.refl _⟩, rfl⟩

/-- Theorem (T3 `#secret` Taint Fence Preservation):
    In ANY function (even `cryptosafe = false`), every `#secret` instruction is untouched
    by every fenced V11 pass. -/
theorem runFencedPass_preserves_secret_insts (rule : T3RewriteRule) (fn : IrFunc)
    (inst : Inst) (hmem : inst ∈ fn.insts) (hsec : inst.secret = true) :
    inst ∈ (runFencedPass rule fn).insts := by
  unfold runFencedPass
  by_cases hcs : fn.cryptosafe = true
  · simp [hcs, hmem]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_map]
    exact ⟨inst, hmem, rule.respects_secret inst hsec⟩

/-- Theorem (T3 `IR[#wipe]` Barrier Preservation):
    Every `IR[#wipe]` zeroization barrier in `fn` is preserved verbatim by every fenced V11 pass. -/
theorem runFencedPass_preserves_wipe_barriers (rule : T3RewriteRule) (fn : IrFunc)
    (r0 : Nat) (sec : Bool)
    (hmem : { op := .wipe r0, secret := sec } ∈ fn.insts) :
    { op := .wipe r0, secret := sec } ∈ (runFencedPass rule fn).insts := by
  unfold runFencedPass
  by_cases hcs : fn.cryptosafe = true
  · simp [hcs, hmem]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte, List.mem_map]
    exact ⟨{ op := .wipe r0, secret := sec }, hmem, rule.respects_wipe r0 sec⟩

/-- Theorem (T3 Single Pass Preserves `FuncCTSafe`):
    Every fenced T3-compliant pass preserves whole-function constant-time safety. -/
theorem runFencedPass_preserves_ct_safe (rule : T3RewriteRule) (Γ : TaintEnv) (fn : IrFunc)
    (hsafe : FuncCTSafe Γ fn) :
    FuncCTSafe Γ (runFencedPass rule fn) := by
  unfold runFencedPass
  by_cases hcs : fn.cryptosafe = true
  · simpa [hcs] using hsafe
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
    intro inst' hmem'
    simp only [List.mem_map] at hmem'
    rcases hmem' with ⟨inst, hmem, rfl⟩
    exact rule.preserves_ct Γ inst (hsafe inst hmem)

/-- Theorem (T3 Full Pipeline Preserves Constant-Time Non-Interference):
    For any list of T3-compliant V11 passes, if the input function is `FuncCTSafe Γ fn`,
    then the optimized function `runV11Pipeline passes fn` satisfies `FuncCTNonInterference`. -/
theorem runV11Pipeline_preserves_ct_noninterference
    (passes : List T3RewriteRule) (Γ : TaintEnv) (fn : IrFunc)
    (hsafe : FuncCTSafe Γ fn) :
    FuncCTNonInterference Γ (runV11Pipeline passes fn) := by
  have hSafeOut : FuncCTSafe Γ (runV11Pipeline passes fn) := by
    induction passes generalizing fn with
    | nil => exact hsafe
    | cons r rs ih =>
        simp only [runV11Pipeline, List.foldl_cons]
        exact ih (runFencedPass r fn) (runFencedPass_preserves_ct_safe r Γ fn hsafe)
  exact funcCTSafe_implies_ct_noninterference Γ (runV11Pipeline passes fn) hSafeOut

/-- Helper: `evalOp` preserves `OutcomeEquiv` under `RcHeapEquiv`. -/
theorem evalOp_respects_heapEquiv (env : RegEnv) {h1 h2 : RcHeap} (hh : RcHeapEquiv h1 h2) (op : Op) :
    OutcomeEquiv (evalOp env h1 op) (evalOp env h2 op) := by
  cases op with
  | constI64 _ => exact ⟨rfl, rfl, hh⟩
  | add r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl, hh⟩
      · simp only [evalOp]
        split <;> exact ⟨rfl, rfl, hh⟩
  | sub r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl, hh⟩
      · simp only [evalOp]
        split <;> exact ⟨rfl, rfl, hh⟩
  | mul r0 r1 checked =>
      cases checked
      · exact ⟨rfl, rfl, hh⟩
      · simp only [evalOp]
        split <;> exact ⟨rfl, rfl, hh⟩
  | div r0 r1 =>
      simp only [evalOp]
      split
      · exact ⟨rfl, rfl, hh⟩
      · split <;> exact ⟨rfl, rfl, hh⟩
  | mod r0 r1 =>
      simp only [evalOp]
      split
      · exact ⟨rfl, rfl, hh⟩
      · split <;> exact ⟨rfl, rfl, hh⟩
  | select _ _ _ => exact ⟨rfl, rfl, hh⟩
  | brIf _ => exact ⟨rfl, rfl, hh⟩
  | wipe r0 =>
      refine ⟨rfl, rfl, hh.1, ?_⟩
      intro id
      simp only [evalOp, RcHeap.markWiped]
      split
      · rfl
      · exact hh.2 id
  | allocArr kind len elemObj =>
      simp only [evalOp]
      split
      · exact ⟨rfl, rfl, hh⟩
      · refine ⟨rfl, rfl, ?_, hh.2⟩
        intro id
        simp only [RcHeap.retain]
        split
        · rw [hh.1 id]
        · exact hh.1 id
  | arrStore _ _ _ => exact ⟨rfl, rfl, hh⟩
  | arrLoad _ _ => exact ⟨rfl, rfl, hh⟩
  | arrDrop _ => exact ⟨rfl, rfl, hh⟩

/-- Helper: mapping a T3-compliant rule over an instruction list preserves `OutcomeEquiv`
    (exact value, exact trap, and exact `RcHeapEquiv`). -/
theorem evalInstList_map_rule_equiv (rule : T3RewriteRule) (env : RegEnv)
    (insts : List Inst) {h1 h2 : RcHeap} (hh : RcHeapEquiv h1 h2) :
    OutcomeEquiv (evalInstList env h1 (insts.map rule.apply)) (evalInstList env h2 insts) := by
  induction insts generalizing h1 h2 with
  | nil => exact ⟨rfl, rfl, hh⟩
  | cons inst rest ih =>
      have hStep1 : OutcomeEquiv (evalOp env h1 (rule.apply inst).op) (evalOp env h1 inst.op) := by
        by_cases hs : inst.secret = true
        · rw [rule.respects_secret inst hs]
          exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
        · have hf : inst.secret = false := by cases h' : inst.secret <;> simp_all
          exact rule.preserves_sem inst env h1 hf
      have hStep2 : OutcomeEquiv (evalOp env h1 inst.op) (evalOp env h2 inst.op) :=
        evalOp_respects_heapEquiv env hh inst.op
      have hVal : (evalOp env h1 (rule.apply inst).op).val = (evalOp env h2 inst.op).val :=
        hStep1.1.trans hStep2.1
      have hTrap : (evalOp env h1 (rule.apply inst).op).trap = (evalOp env h2 inst.op).trap :=
        hStep1.2.1.trans hStep2.2.1
      have hHeap : RcHeapEquiv (evalOp env h1 (rule.apply inst).op).heap (evalOp env h2 inst.op).heap :=
        hStep1.2.2.trans hStep2.2.2
      simp only [List.map_cons, evalInstList]
      rw [hTrap]
      cases (evalOp env h2 inst.op).trap with
      | some tk =>
          exact ⟨rfl, rfl, hHeap⟩
      | none =>
          have hRest := ih hHeap
          refine ⟨?_, hRest.2.1, hRest.2.2⟩
          cases rest with
          | nil => simpa using hVal
          | cons _ _ => simpa using hRest.1

/-- Theorem (T3 Full Pipeline Preserves Exception, Value, & RC Equivalence):
    Running any list of T3-compliant V11 passes preserves exact value, exact trap status,
    and exact `RcHeapEquiv` on every input environment and heap. -/
theorem runV11Pipeline_preserves_outcome_equiv
    (passes : List T3RewriteRule) (fn : IrFunc) (env : RegEnv) (h : RcHeap) :
    OutcomeEquiv (evalInstList env h (runV11Pipeline passes fn).insts)
                 (evalInstList env h fn.insts) := by
  induction passes generalizing fn with
  | nil => exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
  | cons r rs ih =>
      simp only [runV11Pipeline, List.foldl_cons]
      have h1 : OutcomeEquiv (evalInstList env h (runFencedPass r fn).insts)
                             (evalInstList env h fn.insts) := by
        unfold runFencedPass
        by_cases hcs : fn.cryptosafe = true
        · simp [hcs]
          exact ⟨rfl, rfl, RcHeapEquiv.refl _⟩
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
          exact evalInstList_map_rule_equiv r env fn.insts (RcHeapEquiv.refl h)
      have h2 := ih (runFencedPass r fn)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-! ============================================================================
    PART 7: UNIFIED MASTER SOUNDNESS THEOREM (`CLAUDE_AUDIT.md` T3)
    ============================================================================ -/

/-- Unified Master Theorem for Stage-1 T3 V11 Optimization Pass Safety Invariants:
    Simultaneously certifies all five T3 invariants:
    (1) Gated if-conversion (excluding `div`/`mod`/checked/`#secret`/`@cryptosafe`) preserves
        exact exception, value, and RC heap equivalence;
    (2) Gated LICM/GVN preheader hoisting preserves exact exception, value, and RC heap
        equivalence across all trip counts `n` (including `n = 0`);
    (3) Gated producer-consumer loop fusion (excluding `s1_arr_repeat_rc` and all RC-element
        allocators) preserves exact value and RC heap equivalence across all trip counts `n`;
    (4) `@cryptosafe` functions are preserved verbatim with identical semantics and CT traces;
    (5) Any composed pipeline of T3-compliant V11 passes preserves both `OutcomeEquiv`
        (value + exception + RC heap) and `FuncCTNonInterference` (constant-time execution). -/
theorem master_stage1_t3_v11_opt_soundness
    (passes : List T3RewriteRule) (Γ : TaintEnv) (fn : IrFunc)
    (hsafe : FuncCTSafe Γ fn) :
    -- (1) If-conversion exception/value/RC equivalence
    (∀ fnCs condSec condReg armT armE env h,
      canIfConv fnCs condSec armT armE = true →
      OutcomeEquiv (evalIfConvSpeculative env h condReg armT.op armE.op)
                   (evalDiamond env h condReg armT.op armE.op)) ∧
    -- (2) LICM/GVN hoist exception/value/RC equivalence (including 0-trip loops)
    (∀ fnCs inst env h n,
      canHoistPreheader fnCs inst = true →
      OutcomeEquiv (evalHoistedPreheader env h n inst.op)
                   (evalLoopBodyWithInv env h n inst.op)) ∧
    -- (3) Producer-consumer fusion value/RC equivalence (skipping `s1_arr_repeat_rc`)
    (∀ fnCs lp h n,
      canFuseProdCons fnCs lp = true →
      OutcomeEquiv (evalFusedProdCons h lp n) (evalUnfusedProdCons h lp n)) ∧
    -- (4) `@cryptosafe` function verbatim identity + full CT/semantic equivalence
    (fn.cryptosafe = true →
      runV11Pipeline passes fn = fn ∧
      ∀ env h, FullEquiv (evalInstList env h (runV11Pipeline passes fn).insts)
                         (evalInstList env h fn.insts)) ∧
    -- (5) Composed V11 pipeline preserves exception/value/RC equivalence AND CT non-interference
    ((∀ env h, OutcomeEquiv (evalInstList env h (runV11Pipeline passes fn).insts)
                            (evalInstList env h fn.insts)) ∧
     FuncCTNonInterference Γ (runV11Pipeline passes fn)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro fnCs condSec condReg armT armE env h hok
    exact ifConv_gated_preserves_outcome fnCs condSec armT armE hok env h
  · intro fnCs inst env h n hok
    exact hoist_gated_preserves_outcome fnCs inst hok env h n
  · intro fnCs lp h n hok
    exact fusion_gated_preserves_value_and_rc_equiv fnCs lp hok h n
  · intro hcs
    exact ⟨runV11Pipeline_cryptosafe_identity passes fn hcs,
           fun env h => runV11Pipeline_cryptosafe_preserves_full_equiv passes fn hcs env h⟩
  · exact ⟨fun env h => runV11Pipeline_preserves_outcome_equiv passes fn env h,
           runV11Pipeline_preserves_ct_noninterference passes Γ fn hsafe⟩

/-! ============================================================================
    PART 8: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES (8 IMPOSSIBILITY PROOFS)
    ============================================================================ -/

/-- Helper empty heap for constructive counterexamples. -/
def zeroHeap : RcHeap :=
  { rc := fun _ => 0, wiped := fun _ => false }

/-- NEGATIVE CONTROL 1: Dropping the `div` exclusion in if-conversion introduces a
    spurious `divByZero` trap on an untaken arm (`if 1 != 0 then 42 else (10 / 0)`). -/
theorem neg_speculative_div_zero_ifconv_introduces_trap :
    let env : RegEnv := fun r => if r == 0 then 1 else if r == 1 then 10 else 0
    let armT : Op := .constI64 42
    let armE : Op := .div 1 2
    (evalDiamond env zeroHeap 0 armT armE).trap = none ∧
    (evalIfConvSpeculative env zeroHeap 0 armT armE).trap = some .divByZero ∧
    ¬ OutcomeEquiv (evalIfConvSpeculative env zeroHeap 0 armT armE)
                   (evalDiamond env zeroHeap 0 armT armE) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have htrap := h.2.1
    have h1 : (evalIfConvSpeculative (fun r => if r == 0 then 1 else if r == 1 then 10 else 0)
                zeroHeap 0 (.constI64 42) (.div 1 2)).trap = some .divByZero := by decide
    have h2 : (evalDiamond (fun r => if r == 0 then 1 else if r == 1 then 10 else 0)
                zeroHeap 0 (.constI64 42) (.div 1 2)).trap = none := by decide
    rw [h1, h2] at htrap
    cases htrap

/-- NEGATIVE CONTROL 2: Dropping the `div` overflow exclusion introduces a spurious
    `divOverflow` trap (`I64_MIN / -1`) on an untaken arm. -/
theorem neg_speculative_div_intMin_overflow_introduces_trap :
    let env : RegEnv := fun r => if r == 0 then 1 else if r == 1 then I64_MIN else -1
    let armT : Op := .constI64 7
    let armE : Op := .div 1 2
    (evalDiamond env zeroHeap 0 armT armE).trap = none ∧
    (evalIfConvSpeculative env zeroHeap 0 armT armE).trap = some .divOverflow ∧
    ¬ OutcomeEquiv (evalIfConvSpeculative env zeroHeap 0 armT armE)
                   (evalDiamond env zeroHeap 0 armT armE) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have htrap := h.2.1
    have h1 : (evalIfConvSpeculative (fun r => if r == 0 then 1 else if r == 1 then I64_MIN else -1)
                zeroHeap 0 (.constI64 7) (.div 1 2)).trap = some .divOverflow := by decide
    have h2 : (evalDiamond (fun r => if r == 0 then 1 else if r == 1 then I64_MIN else -1)
                zeroHeap 0 (.constI64 7) (.div 1 2)).trap = none := by decide
    rw [h1, h2] at htrap
    cases htrap

/-- NEGATIVE CONTROL 3: Dropping the `mod` exclusion in LICM preheader hoisting turns a
    trap-free zero-trip loop (`n = 0`) into a `divByZero` trap. -/
theorem neg_hoist_mod_zero_trip_introduces_trap :
    let env : RegEnv := fun r => if r == 0 then 10 else 0
    let invOp : Op := .mod 0 1
    (evalLoopBodyWithInv env zeroHeap 0 invOp).trap = none ∧
    (evalHoistedPreheader env zeroHeap 0 invOp).trap = some .divByZero ∧
    ¬ OutcomeEquiv (evalHoistedPreheader env zeroHeap 0 invOp)
                   (evalLoopBodyWithInv env zeroHeap 0 invOp) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have htrap := h.2.1
    have h1 : (evalHoistedPreheader (fun r => if r == 0 then 10 else 0)
                zeroHeap 0 (.mod 0 1)).trap = some .divByZero := by decide
    have h2 : (evalLoopBodyWithInv (fun r => if r == 0 then 10 else 0)
                zeroHeap 0 (.mod 0 1)).trap = none := by decide
    rw [h1, h2] at htrap
    cases htrap

/-- NEGATIVE CONTROL 4: Dropping the checked-overflow (`IR_INT_CHECKED`) exclusion in
    if-conversion introduces a spurious `intOverflow` trap (`I64_MAX + 1`) on an untaken arm. -/
theorem neg_speculative_checked_add_overflow_introduces_trap :
    let env : RegEnv := fun r => if r == 0 then 1 else if r == 1 then I64_MAX else 1
    let armT : Op := .constI64 0
    let armE : Op := .add 1 2 true
    (evalDiamond env zeroHeap 0 armT armE).trap = none ∧
    (evalIfConvSpeculative env zeroHeap 0 armT armE).trap = some .intOverflow ∧
    ¬ OutcomeEquiv (evalIfConvSpeculative env zeroHeap 0 armT armE)
                   (evalDiamond env zeroHeap 0 armT armE) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    have htrap := h.2.1
    have h1 : (evalIfConvSpeculative (fun r => if r == 0 then 1 else if r == 1 then I64_MAX else 1)
                zeroHeap 0 (.constI64 0) (.add 1 2 true)).trap = some .intOverflow := by decide
    have h2 : (evalDiamond (fun r => if r == 0 then 1 else if r == 1 then I64_MAX else 1)
                zeroHeap 0 (.constI64 0) (.add 1 2 true)).trap = none := by decide
    rw [h1, h2] at htrap
    cases htrap

/-- NEGATIVE CONTROL 5: Ignoring the `s1_arr_repeat_rc` skip guard breaks `RcHeapEquiv`!
    Constructive witness with `n = 2`, `elemObj = 5`, initial `rc(5) = 1`:
    unfused `s1_arr_repeat_rc` retains `elemObj` twice (`rc(5) = 3`), whereas naive flat
    elimination leaves `rc(5) = 1`, violating `RcHeapEquiv` (`1 ≠ 3`). -/
theorem neg_arr_repeat_rc_elision_breaks_rc_equiv :
    let h0 : RcHeap := { rc := fun id => if id == 5 then 1 else 0, wiped := fun _ => false }
    let lp : ProdConsLoop := {
      allocKind := .arrRepeatRc, allocSecret := false, bodyOps := [],
      elemObj := 5, prodFn := fun i => Int.ofNat i,
      consStep := fun a x => a + x, initAcc := 0
    }
    (evalFusedProdCons h0 lp 2).heap.rc 5 = 1 ∧
    (evalUnfusedProdCons h0 lp 2).heap.rc 5 = 3 ∧
    ¬ OutcomeEquiv (evalFusedProdCons h0 lp 2) (evalUnfusedProdCons h0 lp 2) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hrc := h.2.2.1 5
  simp [evalFusedProdCons, evalUnfusedProdCons, unfusedTempArrAllocHeap,
        isFlatNonRcAlloc, RcHeap.retain] at hrc

/-- NEGATIVE CONTROL 6: Without the `@cryptosafe` / `#secret` fence, turning a constant-time
    `select` on a secret condition into a conditional branch `brIf` breaks `CTNonInterference`:
    two low-equivalent environments (`r0 = 0` vs `r0 = 1`) produce distinct leakage traces. -/
theorem neg_secret_branch_breaks_ct_noninterference :
    let Γ : TaintEnv := fun r => if r == 0 then .sec else .pub
    let env1 : RegEnv := fun _ => 0
    let env2 : RegEnv := fun r => if r == 0 then 1 else 0
    LowEq Γ env1 env2 ∧
    (evalOp env1 zeroHeap (.select 0 1 2)).trace = (evalOp env2 zeroHeap (.select 0 1 2)).trace ∧
    (evalOp env1 zeroHeap (.brIf 0)).trace ≠ (evalOp env2 zeroHeap (.brIf 0)).trace ∧
    ¬ InstCTNonInterference Γ (.brIf 0) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro r hr
    by_cases h0 : r = 0
    · subst h0; simp at hr
    · have hne : (r == 0) = false := by simp [h0]
      simp [hne]
  · intro heq
    simp [evalOp] at heq
  · intro hct
    have hlow : LowEq (fun r => if r == 0 then .sec else .pub)
                      (fun _ => 0) (fun r => if r == 0 then 1 else 0) := by
      intro r hr
      by_cases h0 : r = 0
      · subst h0; simp at hr
      · have hne : (r == 0) = false := by simp [h0]
        simp [hne]
    have heq := hct (fun _ => 0) (fun r => if r == 0 then 1 else 0) zeroHeap hlow
    simp [evalOp] at heq

/-- NEGATIVE CONTROL 7: Without the `#secret` taint fence, emitting a hardware `div` on a
    secret divisor breaks `CTNonInterference` via operand-dependent `evDivTiming` traces. -/
theorem neg_secret_div_breaks_ct_noninterference :
    let Γ : TaintEnv := fun r => if r == 1 then .sec else .pub
    let env1 : RegEnv := fun r => if r == 0 then 100 else if r == 1 then 3 else 0
    let env2 : RegEnv := fun r => if r == 0 then 100 else if r == 1 then 7 else 0
    LowEq Γ env1 env2 ∧
    (evalOp env1 zeroHeap (.div 0 1)).trace ≠ (evalOp env2 zeroHeap (.div 0 1)).trace ∧
    ¬ InstCTNonInterference Γ (.div 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases h1 : r = 1
    · subst h1; simp at hr
    · have hne : (r == 1) = false := by simp [h1]
      simp [hne]
  · intro heq
    simp [evalOp, I64_MIN] at heq
  · intro hct
    have hlow : LowEq (fun r => if r == 1 then .sec else .pub)
                      (fun r => if r == 0 then 100 else if r == 1 then 3 else 0)
                      (fun r => if r == 0 then 100 else if r == 1 then 7 else 0) := by
      intro r hr
      by_cases h1 : r = 1
      · subst h1; simp at hr
      · have hne : (r == 1) = false := by simp [h1]
        simp [hne]
    have heq := hct _ _ zeroHeap hlow
    simp [evalOp, I64_MIN] at heq

/-- NEGATIVE CONTROL 8: Eliding an `IR[#wipe]` zeroization barrier breaks heap wipe equivalence
    (secret register `r0 = 3` remains unzeroized in memory: `false ≠ true`). -/
theorem neg_wipe_elision_breaks_zeroization :
    let env : RegEnv := fun _ => 42
    let orig : List Inst := [{ op := .wipe 3, secret := true }]
    let elided : List Inst := []
    (evalInstList env zeroHeap orig).heap.wiped 3 = true ∧
    (evalInstList env zeroHeap elided).heap.wiped 3 = false ∧
    ¬ OutcomeEquiv (evalInstList env zeroHeap elided) (evalInstList env zeroHeap orig) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hw := h.2.2.2 3
  simp [evalInstList, evalOp, zeroHeap, RcHeap.markWiped] at hw

/-! ============================================================================
    KERNEL FOUNDATION VERIFICATION (`#print axioms` ON ALL MASTER THEOREMS)
    ============================================================================ -/

#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.divModTraps_zero
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.divModTraps_intMin_negOne
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.divModTraps_safe_pos
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.isFlatNonRcAlloc_excludes_arrRepeatRc
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.isFlatNonRcAlloc_excludes_all_rc_ctors
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.RcHeap.retain_release_cancel
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.isSpeculatableOp_no_trap_and_heap_pure
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.ifConv_gated_preserves_outcome
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.hoist_gated_preserves_outcome
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.producer_consumer_value_equiv
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.canFuseProdCons_rejects_arrRepeatRc
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.canFuseProdCons_rejects_any_rc_alloc
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.fusion_gated_preserves_value_and_rc_equiv
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.isCTSafeOp_implies_ct_noninterference
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.funcCTSafe_implies_ct_noninterference
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runFencedPass_cryptosafe_identity
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runV11Pipeline_cryptosafe_identity
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runV11Pipeline_cryptosafe_preserves_full_equiv
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runFencedPass_preserves_secret_insts
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runFencedPass_preserves_wipe_barriers
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runFencedPass_preserves_ct_safe
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runV11Pipeline_preserves_ct_noninterference
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.runV11Pipeline_preserves_outcome_equiv
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.master_stage1_t3_v11_opt_soundness
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_speculative_div_zero_ifconv_introduces_trap
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_speculative_div_intMin_overflow_introduces_trap
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_hoist_mod_zero_trip_introduces_trap
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_speculative_checked_add_overflow_introduces_trap
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_arr_repeat_rc_elision_breaks_rc_equiv
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_secret_branch_breaks_ct_noninterference
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_secret_div_breaks_ct_noninterference
#print axioms ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound.neg_wipe_elision_breaks_zeroization

end ZedVerify.Stage1T3V11OptCryptoSafeTrapFenceSound
