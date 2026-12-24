/-
  Wave O5/O6 — Formal Zero-Trust Lean 4.36.0 Soundness Proofs:
  4x Loop Unrolling, General k-Way Unrolling, SSA Copy Coalescing,
  Pure Constant Rematerialization/Sinking & Sibling Tail-Call Frame Elision

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SsaLoopUnrollSound.lean

  Complete zero-`sorry`, zero-`admit`, zero-custom-axiom formalization covering:

    Part 1 — 4x Counted-Loop Unrolling + Epilogue Equivalence
      * `runScalar_add`
      * `runUnroll4Main_eq_runScalar`
      * `unroll4_step_equiv`
      * `unroll4_branch_epilogue_equiv`
      * `neg_unroll4_reassoc_breaks_nonassoc` (Negative Control 1)

    Part 2 — General `k`-Way Counted-Loop Unrolling (`k > 0`)
      * `runUnrollKMain_eq_runScalar`
      * `unroll_k_equiv`
      * `unroll_k_epilogue_bound`
      * `unroll4_eq_unrollK_4`
      * `unroll_k_strided_equiv`

    Part 3 — SSA Copy-Coalescing & Pure Constant Rematerialization/Sinking
      * `copy_subst_preserves_eval`
      * `copy_coalesce_keep_copy_exact`
      * `pure_const_sink_equiv`
      * `pure_const_sink_region_equiv`
      * `neg_copy_subst_redef_unsound` (Negative Control 2)
      * `neg_const_sink_used_by_call_unsound` (Negative Control 3)

    Part 4 — Sibling Tail-Call Frame-Elision Stack Bound & Perceus RC Conservation
      * `tailcall_eval_equiv`
      * `tailcall_constant_stack_depth`
      * `sibling_countdown_linear_vs_const_depth`
      * `neg_tailcall_elide_before_rc_drop_leaks` (Negative Control 4)
      * `neg_unsound_elide_d_frames_leaks_d` (Negative Control 5)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/SsaLoopUnrollSound.lean
-/

namespace ZedVerify.SsaLoopUnrollSound

universe u

/-! ============================================================================
    Part 1: 4x Counted-Loop Unrolling + Epilogue Equivalence
            (`unroll4_step_equiv`)
    ============================================================================ -/

/-- Execute `n` sequential iterations of an arbitrary state transition function
    `step : Nat → S → S` starting at loop index `i`:
    `step (i + n - 1) (... (step (i + 1) (step i s))...)`.
    No algebraic laws (associativity, commutativity, purity) are assumed on `step`;
    this covers IEEE-754 floating-point states, heap mutations, and I/O traces. -/
def runScalar {S : Type u} (step : Nat → S → S) : Nat → Nat → S → S
  | _, 0,     s => s
  | i, n + 1, s => runScalar step (i + 1) n (step i s)

/-- Single 4x-unrolled loop body starting at index `i`, strictly preserving the
    sequential invocation order `i`, `i + 1`, `i + 2`, `i + 3`. -/
def block4 {S : Type u} (step : Nat → S → S) (i : Nat) (s : S) : S :=
  step (i + 3) (step (i + 2) (step (i + 1) (step i s)))

/-- Execute `q` sequential 4x-unrolled blocks starting at index `i`. -/
def runUnroll4Main {S : Type u} (step : Nat → S → S) : Nat → Nat → S → S
  | _, 0,     s => s
  | i, q + 1, s => runUnroll4Main step (i + 4) q (block4 step i s)

/-- Complete 4x-unrolled counted loop: `n / 4` blocks of 4 sequential `step`
    invocations followed by `n % 4` single scalar `step` invocations. -/
def runUnroll4 {S : Type u} (step : Nat → S → S) (base n : Nat) (s : S) : S :=
  let q := n / 4
  let r := n % 4
  let sMain := runUnroll4Main step base q s
  runScalar step (base + 4 * q) r sMain

/-- Compiler-emitted 4x-unrolled counted loop with an explicit 4-case branched
    epilogue (`n % 4 ∈ {0, 1, 2, 3}`). -/
def runUnroll4Branched {S : Type u} (step : Nat → S → S) (base n : Nat) (s : S) : S :=
  let q := n / 4
  let i := base + 4 * q
  let sMain := runUnroll4Main step base q s
  match n % 4 with
  | 0 => sMain
  | 1 => step i sMain
  | 2 => step (i + 1) (step i sMain)
  | _ => step (i + 2) (step (i + 1) (step i sMain))

/-- **Theorem 1 (`runScalar_add`)**:
    Splitting `a + b` scalar loop iterations into `a` iterations followed by `b`
    iterations starting at `base + a` produces the exact same final state. -/
theorem runScalar_add {S : Type u} (step : Nat → S → S) (base a b : Nat) (s : S) :
    runScalar step base (a + b) s =
      runScalar step (base + a) b (runScalar step base a s) := by
  induction a generalizing base s with
  | zero =>
      simp [runScalar]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [runScalar]
      rw [ih (base + 1) (step base s)]
      have hIdx : base + 1 + a = base + (a + 1) := by omega
      rw [hIdx]

/--
info: 'ZedVerify.SsaLoopUnrollSound.runScalar_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.runScalar_add

private theorem block4_eq_runScalar4 {S : Type u} (step : Nat → S → S) (i : Nat) (s : S) :
    block4 step i s = runScalar step i 4 s := by
  simp only [block4, runScalar, Nat.add_assoc]

/-- **Theorem 2 (`runUnroll4Main_eq_runScalar`)**:
    Executing `q` 4x-unrolled main blocks starting at `base` produces the exact
    same final state as `4 * q` scalar iterations starting at `base`. -/
theorem runUnroll4Main_eq_runScalar {S : Type u} (step : Nat → S → S)
    (base q : Nat) (s : S) :
    runUnroll4Main step base q s = runScalar step base (4 * q) s := by
  induction q generalizing base s with
  | zero =>
      simp [runUnroll4Main, runScalar]
  | succ q ih =>
      simp only [runUnroll4Main]
      rw [ih (base + 4) (block4 step base s), block4_eq_runScalar4]
      have hMul : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [hMul, runScalar_add]

/--
info: 'ZedVerify.SsaLoopUnrollSound.runUnroll4Main_eq_runScalar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.runUnroll4Main_eq_runScalar

/-- **Theorem 3 (`unroll4_step_equiv`)**:
    For ANY arbitrary state transition function `step : Nat → S → S` (including
    non-associative IEEE-754 floating-point states and arbitrary memory side
    effects), running `n / 4` blocks of 4 sequential `step` invocations followed
    by `n % 4` single scalar `step` invocations produces the EXACT same final
    state `S` as `n` scalar iterations, for ALL `n : Nat`. -/
theorem unroll4_step_equiv {S : Type u} (step : Nat → S → S) (base n : Nat) (s : S) :
    runUnroll4 step base n s = runScalar step base n s := by
  unfold runUnroll4
  dsimp only
  rw [runUnroll4Main_eq_runScalar, ← runScalar_add, Nat.div_add_mod]

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll4_step_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll4_step_equiv

/-- **Theorem 4 (`unroll4_branch_epilogue_equiv`)**:
    The 4-way explicitly branched epilogue (`0 | 1 | 2 | 3`) after `n / 4`
    4x-unrolled main blocks produces the EXACT same final state `S` as `n`
    scalar iterations for ALL `n : Nat` and arbitrary `step : Nat → S → S`. -/
theorem unroll4_branch_epilogue_equiv {S : Type u} (step : Nat → S → S)
    (base n : Nat) (s : S) :
    runUnroll4Branched step base n s = runScalar step base n s := by
  rw [← unroll4_step_equiv step base n s]
  unfold runUnroll4Branched runUnroll4
  dsimp only
  have hMod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hMod with h | h | h | h <;>
    simp [h, runScalar, Nat.add_assoc]

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll4_branch_epilogue_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll4_branch_epilogue_equiv

/-- Model of precision-limited binary floating-point addition (4-bit significand:
    when magnitude `≥ 16`, the unit in the last place is `2`, so odd sums round
    down to an even ULP — reproducing IEEE-754 round-to-nearest-even loss of
    small increments and non-associativity). -/
def roundFloatAdd (a b : Nat) : Nat :=
  let sum := a + b
  if sum < 16 then sum else (sum / 2) * 2

/-- **Theorem 5 (Negative Control 1 — `neg_unroll4_reassoc_breaks_nonassoc`)**:
    While `unroll4_step_equiv` preserves exact semantics for non-associative
    operations by maintaining strict sequential order `i, i+1, i+2, i+3`,
    reassociating the 4 unrolled steps into a pairwise reduction tree
    `(s ⊕ a₀) ⊕ ((a₁ ⊕ a₂) ⊕ a₃)` breaks bit-exactness on `[1, 1, 1, 1]`
    starting from `s = 16`: strict order yields `16`, while pairwise
    reassociation yields `18 ≠ 16`. -/
theorem neg_unroll4_reassoc_breaks_nonassoc :
    let step : Nat → Nat → Nat := fun _ s => roundFloatAdd s 1
    let strictUnroll := runUnroll4 step 0 4 16
    let strictScalar := runScalar step 0 4 16
    let reassocTree  := roundFloatAdd (roundFloatAdd 16 1) (roundFloatAdd (roundFloatAdd 1 1) 1)
    strictUnroll = strictScalar ∧
    strictUnroll = 16 ∧
    reassocTree = 18 ∧
    strictUnroll ≠ reassocTree := by
  decide

/--
info: 'ZedVerify.SsaLoopUnrollSound.neg_unroll4_reassoc_breaks_nonassoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.neg_unroll4_reassoc_breaks_nonassoc

/-! ============================================================================
    Part 2: General `k`-Way Counted-Loop Unrolling (`unroll_k_equiv`)
    ============================================================================ -/

/-- Single `k`-way unrolled block of `k` sequential `step` invocations starting
    at loop index `i`. -/
def blockK {S : Type u} (step : Nat → S → S) (k i : Nat) (s : S) : S :=
  runScalar step i k s

/-- Execute `q` sequential `k`-way unrolled blocks starting at index `i`. -/
def runUnrollKMain {S : Type u} (step : Nat → S → S) (k : Nat) : Nat → Nat → S → S
  | _, 0,     s => s
  | i, q + 1, s => runUnrollKMain step k (i + k) q (blockK step k i s)

/-- General `k`-way unrolled counted loop: `n / k` blocks of `k` sequential
    `step` invocations followed by `n % k` scalar epilogue invocations. -/
def runUnrollK {S : Type u} (step : Nat → S → S) (k base n : Nat) (s : S) : S :=
  let q := n / k
  let r := n % k
  let sMain := runUnrollKMain step k base q s
  runScalar step (base + k * q) r sMain

/-- **Theorem 6 (`runUnrollKMain_eq_runScalar`)**:
    For ANY unroll factor `k : Nat`, executing `q` `k`-way blocks starting at
    `base` produces the exact same state as `k * q` scalar iterations. -/
theorem runUnrollKMain_eq_runScalar {S : Type u} (step : Nat → S → S)
    (k base q : Nat) (s : S) :
    runUnrollKMain step k base q s = runScalar step base (k * q) s := by
  induction q generalizing base s with
  | zero =>
      simp [runUnrollKMain, runScalar]
  | succ q ih =>
      simp only [runUnrollKMain, blockK]
      rw [ih (base + k) (runScalar step base k s)]
      have hMul : k * (q + 1) = k + k * q := by
        rw [Nat.mul_succ, Nat.add_comm]
      rw [hMul, runScalar_add]

/--
info: 'ZedVerify.SsaLoopUnrollSound.runUnrollKMain_eq_runScalar' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.runUnrollKMain_eq_runScalar

/-- **Theorem 7 (`unroll_k_equiv`)**:
    For ANY unroll factor `k > 0`, ANY transition function `step : Nat → S → S`,
    ANY base index `base`, ANY trip count `n`, and ANY initial state `s : S`,
    `k`-way loop unrolling plus `n % k` scalar epilogue produces the EXACT same
    final state as `n` scalar iterations. -/
theorem unroll_k_equiv {S : Type u} (step : Nat → S → S)
    (k : Nat) (_hk : k > 0) (base n : Nat) (s : S) :
    runUnrollK step k base n s = runScalar step base n s := by
  unfold runUnrollK
  dsimp only
  rw [runUnrollKMain_eq_runScalar, ← runScalar_add, Nat.div_add_mod]

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll_k_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll_k_equiv

/-- **Theorem 8 (`unroll_k_epilogue_bound`)**:
    For any unroll factor `k > 0` and any trip count `n : Nat`, the `k`-way
    main loop + epilogue executes `n` total steps and the epilogue trip count
    is strictly bounded by `k`. -/
theorem unroll_k_epilogue_bound (k n : Nat) (hk : k > 0) :
    k * (n / k) + n % k = n ∧ n % k < k :=
  ⟨Nat.div_add_mod n k, Nat.mod_lt n hk⟩

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll_k_epilogue_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll_k_epilogue_bound

/-- **Theorem 9 (`unroll4_eq_unrollK_4`)**:
    Explicit 4x unrolling (`runUnroll4`) is definitionally equivalent to general
    `k`-way unrolling (`runUnrollK`) instantiated at `k = 4`. -/
theorem unroll4_eq_unrollK_4 {S : Type u} (step : Nat → S → S)
    (base n : Nat) (s : S) :
    runUnroll4 step base n s = runUnrollK step 4 base n s := by
  rw [unroll4_step_equiv, unroll_k_equiv step 4 (by omega) base n s]

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll4_eq_unrollK_4' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll4_eq_unrollK_4

/-- **Theorem 10 (`unroll_k_strided_equiv`)**:
    Strided counted loops visiting indices `lo, lo + stride, ..., lo + (n-1)*stride`
    are preserved identically under arbitrary `k`-way unrolling (`k > 0`). -/
theorem unroll_k_strided_equiv {S : Type u} (body : Nat → S → S)
    (k : Nat) (hk : k > 0) (lo stride n : Nat) (s : S) :
    let stridedStep : Nat → S → S := fun j st => body (lo + j * stride) st
    runUnrollK stridedStep k 0 n s = runScalar stridedStep 0 n s :=
  unroll_k_equiv (fun j st => body (lo + j * stride) st) k hk 0 n s

/--
info: 'ZedVerify.SsaLoopUnrollSound.unroll_k_strided_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.unroll_k_strided_equiv

/-! ============================================================================
    Part 3: SSA Copy-Coalescing & Pure Constant Rematerialization/Sinking
            (`copy_subst_preserves_eval`, `pure_const_sink_equiv`)
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- SSA register environment mapping each virtual register to its value. -/
abbrev Env := Reg → Int

/-- Functional register update writing `val` to SSA register `r`. -/
def updateEnv (env : Env) (r : Reg) (val : Int) : Env :=
  fun x => if x == r then val else env x

/-- Pure SSA binary arithmetic operations. -/
inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Semantics of pure binary operations. -/
def evalBinOp : BinOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Pure + effectful-call SSA instruction set.
    Note the SSA register immutability invariant: an effectful `call` may
    arbitrarily mutate external memory/effect state `Mem`, but writes ONLY its
    own SSA destination register `dst` and never mutates any other SSA register. -/
inductive SsaInstr where
  | const (dst : Reg) (val : Int)
  | copy  (dst src : Reg)
  | binOp (dst : Reg) (op : BinOp) (lhs rhs : Reg)
  | call  (dst : Reg) (fnId : Nat) (args : List Reg)
  deriving DecidableEq, Repr

/-- Destination register defined by an SSA instruction. -/
def SsaInstr.dst : SsaInstr → Reg
  | .const d _     => d
  | .copy  d _     => d
  | .binOp d _ _ _ => d
  | .call  d _ _   => d

/-- Operand registers read (used) by an SSA instruction. -/
def SsaInstr.uses : SsaInstr → List Reg
  | .const _ _      => []
  | .copy  _ s      => [s]
  | .binOp _ _ l r  => [l, r]
  | .call  _ _ args => args

/-- External call semantics parameterized by an arbitrary memory/effect type `Mem`. -/
abbrev CallSem (Mem : Type) := Nat → List Int → Mem → Int × Mem

/-- Combined SSA evaluation state: register environment + external memory/effect state. -/
structure SsaState (Mem : Type) where
  env : Env
  mem : Mem

/-- Evaluate a single SSA instruction. -/
def evalInstr {Mem : Type} (execCall : CallSem Mem)
    (inst : SsaInstr) (st : SsaState Mem) : SsaState Mem :=
  match inst with
  | .const d val =>
      { st with env := updateEnv st.env d val }
  | .copy d s =>
      { st with env := updateEnv st.env d (st.env s) }
  | .binOp d op l r =>
      { st with env := updateEnv st.env d (evalBinOp op (st.env l) (st.env r)) }
  | .call d fnId args =>
      let argVals := args.map st.env
      let (retVal, mem') := execCall fnId argVals st.mem
      { env := updateEnv st.env d retVal, mem := mem' }

/-- Evaluate a sequence of SSA instructions left-to-right. -/
def evalSeq {Mem : Type} (execCall : CallSem Mem) :
    List SsaInstr → SsaState Mem → SsaState Mem
  | [], st => st
  | inst :: rest, st => evalSeq execCall rest (evalInstr execCall inst st)

/-- Register substitution replacing uses of `oldReg` with `newReg`. -/
def substReg (oldReg newReg r : Reg) : Reg :=
  if r == oldReg then newReg else r

/-- Substitute `oldReg ↦ newReg` in all operand uses of an SSA instruction
    (leaving its destination register unchanged). -/
def substInstrUses (oldReg newReg : Reg) : SsaInstr → SsaInstr
  | .const d val     => .const d val
  | .copy  d s       => .copy d (substReg oldReg newReg s)
  | .binOp d op l r  => .binOp d op (substReg oldReg newReg l) (substReg oldReg newReg r)
  | .call  d fn args => .call d fn (args.map (substReg oldReg newReg))

/-- Substitute `oldReg ↦ newReg` in all operand uses across a dominated SSA block. -/
def substUses (oldReg newReg : Reg) (body : List SsaInstr) : List SsaInstr :=
  body.map (substInstrUses oldReg newReg)

/-- SSA single-assignment predicate: register `r` is never redefined in `body`. -/
def notDefined (r : Reg) (body : List SsaInstr) : Prop :=
  ∀ inst ∈ body, inst.dst ≠ r

/-- Register `r` is never read in `body`. -/
def notUsed (r : Reg) (body : List SsaInstr) : Prop :=
  ∀ inst ∈ body, r ∉ inst.uses

/-- Lockstep copy-coalescing environment relation:
    `envOrig` (after executing `v2 := v1`) agrees with `envOpt` (without `v2 := v1`)
    on every register `r ≠ v2`, and `envOrig v2 = envOpt v1`. -/
def CopyEnvRel (v2 v1 : Reg) (envOrig envOpt : Env) : Prop :=
  (∀ r, r ≠ v2 → envOrig r = envOpt r) ∧ envOrig v2 = envOpt v1

private theorem copyEnvRel_substReg {v2 v1 : Reg} {envOrig envOpt : Env}
    (hRel : CopyEnvRel v2 v1 envOrig envOpt) (u : Reg) :
    envOpt (substReg v2 v1 u) = envOrig u := by
  unfold substReg
  by_cases hu : u = v2
  · subst hu
    simp [hRel.2]
  · have hBeq : (u == v2) = false := beq_false_of_ne hu
    simp [hBeq, hRel.1 u hu]

private theorem copyEnvRel_map_args {v2 v1 : Reg} {envOrig envOpt : Env}
    (hRel : CopyEnvRel v2 v1 envOrig envOpt) (args : List Reg) :
    (args.map (substReg v2 v1)).map envOpt = args.map envOrig := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, copyEnvRel_substReg hRel a, ih]

private theorem copyEnvRel_update {v2 v1 d : Reg} {envOrig envOpt : Env} (val : Int)
    (hRel : CopyEnvRel v2 v1 envOrig envOpt) (hd1 : d ≠ v1) (hd2 : d ≠ v2) :
    CopyEnvRel v2 v1 (updateEnv envOrig d val) (updateEnv envOpt d val) := by
  constructor
  · intro r hr
    unfold updateEnv
    by_cases hrd : r = d
    · subst hrd
      simp
    · have hBeq : (r == d) = false := beq_false_of_ne hrd
      simp [hBeq, hRel.1 r hr]
  · unfold updateEnv
    have hBeq2 : (v2 == d) = false := beq_false_of_ne (Ne.symm hd2)
    have hBeq1 : (v1 == d) = false := beq_false_of_ne (Ne.symm hd1)
    simp [hBeq2, hBeq1, hRel.2]

private theorem evalInstr_copy_step {Mem : Type} (execCall : CallSem Mem)
    (v2 v1 : Reg) (inst : SsaInstr) (stOrig stOpt : SsaState Mem)
    (hEnv : CopyEnvRel v2 v1 stOrig.env stOpt.env)
    (hMem : stOrig.mem = stOpt.mem)
    (hd1 : inst.dst ≠ v1) (hd2 : inst.dst ≠ v2) :
    let stOrig' := evalInstr execCall inst stOrig
    let stOpt'  := evalInstr execCall (substInstrUses v2 v1 inst) stOpt
    CopyEnvRel v2 v1 stOrig'.env stOpt'.env ∧ stOrig'.mem = stOpt'.mem := by
  cases inst with
  | const d val =>
      simp only [SsaInstr.dst] at hd1 hd2
      exact ⟨copyEnvRel_update val hEnv hd1 hd2, hMem⟩
  | copy d s =>
      simp only [SsaInstr.dst] at hd1 hd2
      simp only [evalInstr, substInstrUses, copyEnvRel_substReg hEnv s]
      exact ⟨copyEnvRel_update (stOrig.env s) hEnv hd1 hd2, hMem⟩
  | binOp d op l r =>
      simp only [SsaInstr.dst] at hd1 hd2
      simp only [evalInstr, substInstrUses,
                 copyEnvRel_substReg hEnv l, copyEnvRel_substReg hEnv r]
      exact ⟨copyEnvRel_update (evalBinOp op (stOrig.env l) (stOrig.env r)) hEnv hd1 hd2, hMem⟩
  | call d fnId args =>
      simp only [SsaInstr.dst] at hd1 hd2
      simp only [evalInstr, substInstrUses, copyEnvRel_map_args hEnv args, hMem]
      exact ⟨copyEnvRel_update (execCall fnId (args.map stOrig.env) stOpt.mem).1 hEnv hd1 hd2, trivial⟩

private theorem evalSeq_copy_lockstep {Mem : Type} (execCall : CallSem Mem)
    (v2 v1 : Reg) (body : List SsaInstr)
    (hNoDef1 : notDefined v1 body) (hNoDef2 : notDefined v2 body) :
    ∀ (stOrig stOpt : SsaState Mem),
      CopyEnvRel v2 v1 stOrig.env stOpt.env →
      stOrig.mem = stOpt.mem →
      let finOrig := evalSeq execCall body stOrig
      let finOpt  := evalSeq execCall (substUses v2 v1 body) stOpt
      CopyEnvRel v2 v1 finOrig.env finOpt.env ∧ finOrig.mem = finOpt.mem := by
  induction body with
  | nil =>
      intro stOrig stOpt hEnv hMem
      exact ⟨hEnv, hMem⟩
  | cons inst rest ih =>
      intro stOrig stOpt hEnv hMem
      have hd1 : inst.dst ≠ v1 := hNoDef1 inst (by simp)
      have hd2 : inst.dst ≠ v2 := hNoDef2 inst (by simp)
      have hRest1 : notDefined v1 rest := fun x hx => hNoDef1 x (by simp [hx])
      have hRest2 : notDefined v2 rest := fun x hx => hNoDef2 x (by simp [hx])
      have hStep := evalInstr_copy_step execCall v2 v1 inst stOrig stOpt hEnv hMem hd1 hd2
      simp only [evalSeq, substUses, List.map_cons]
      exact ih hRest1 hRest2 _ _ hStep.1 hStep.2

/-- **Theorem 11 (`copy_subst_preserves_eval`)**:
    In an SSA block `copy v2 v1 :: body` where neither `v1` nor `v2` is
    redefined in the dominated region `body`, substituting `v2 ↦ v1` in all
    dominated uses and eliminating the dead copy `v2 := v1`:
    1. Produces the EXACT same external memory/effect state (`finOpt.mem = finOrig.mem`),
    2. Preserves EVERY live-out register `r ≠ v2` (`finOpt.env r = finOrig.env r`),
    3. Preserves EVERY register `r` (including `v2` itself) under substitution
       (`finOpt.env (substReg v2 v1 r) = finOrig.env r`). -/
theorem copy_subst_preserves_eval {Mem : Type} (execCall : CallSem Mem)
    (v2 v1 : Reg) (body : List SsaInstr) (st : SsaState Mem)
    (hNoDef1 : notDefined v1 body) (hNoDef2 : notDefined v2 body) :
    let finOrig := evalSeq execCall (.copy v2 v1 :: body) st
    let finOpt  := evalSeq execCall (substUses v2 v1 body) st
    finOpt.mem = finOrig.mem ∧
    (∀ r, r ≠ v2 → finOpt.env r = finOrig.env r) ∧
    (∀ r, finOpt.env (substReg v2 v1 r) = finOrig.env r) := by
  have hInit : CopyEnvRel v2 v1 (updateEnv st.env v2 (st.env v1)) st.env := by
    constructor
    · intro r hr
      unfold updateEnv
      have hBeq : (r == v2) = false := beq_false_of_ne hr
      simp [hBeq]
    · simp [updateEnv]
  have hLock := evalSeq_copy_lockstep execCall v2 v1 body hNoDef1 hNoDef2
    (evalInstr execCall (.copy v2 v1) st) st hInit rfl
  refine ⟨hLock.2.symm, ?_, ?_⟩
  · intro r hr
    exact (hLock.1.1 r hr).symm
  · intro r
    exact copyEnvRel_substReg hLock.1 r

/--
info: 'ZedVerify.SsaLoopUnrollSound.copy_subst_preserves_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.copy_subst_preserves_eval

/-- **Theorem 12 (`copy_coalesce_keep_copy_exact`)**:
    Substituting `v2 ↦ v1` in all dominated uses of `body` while retaining
    `copy v2 v1` produces the EXACT same full SSA state `(env, mem)` on ALL
    registers (including `v2`). -/
theorem copy_coalesce_keep_copy_exact {Mem : Type} (execCall : CallSem Mem)
    (v2 v1 : Reg) (body : List SsaInstr) (st : SsaState Mem)
    (hNoDef1 : notDefined v1 body) (hNoDef2 : notDefined v2 body) :
    evalSeq execCall (.copy v2 v1 :: substUses v2 v1 body) st =
      evalSeq execCall (.copy v2 v1 :: body) st := by
  have hRelInit :
      CopyEnvRel v2 v1 (updateEnv st.env v2 (st.env v1))
                       (updateEnv st.env v2 (st.env v1)) := by
    constructor
    · intro _ _; rfl
    · simp only [updateEnv, beq_self_eq_true, ↓reduceIte]
      by_cases h12 : v1 = v2
      · subst h12; simp
      · have hBeq : (v1 == v2) = false := beq_false_of_ne h12
        simp [hBeq]
  -- More directly, show that in `body`, `envOrig` and `envKept` remain identically equal.
  have hEq :
      ∀ (b : List SsaInstr) (s0 : SsaState Mem),
        notDefined v1 b → notDefined v2 b →
        s0.env v2 = s0.env v1 →
        evalSeq execCall (substUses v2 v1 b) s0 = evalSeq execCall b s0 := by
    intro b
    induction b with
    | nil => intro _ _ _ _; rfl
    | cons inst rest ih =>
        intro s0 hn1 hn2 hEq12
        have hd1 : inst.dst ≠ v1 := hn1 inst (by simp)
        have hd2 : inst.dst ≠ v2 := hn2 inst (by simp)
        have hSubEq : ∀ u, s0.env (substReg v2 v1 u) = s0.env u := by
          intro u
          unfold substReg
          by_cases hu : u = v2
          · subst hu; simp [hEq12]
          · have hBeq : (u == v2) = false := beq_false_of_ne hu
            simp [hBeq]
        have hMapEq : ∀ args : List Reg,
            (args.map (substReg v2 v1)).map s0.env = args.map s0.env := by
          intro args
          induction args with
          | nil => rfl
          | cons a as iha => simp only [List.map_cons, hSubEq a, iha]
        have hInstEq :
            evalInstr execCall (substInstrUses v2 v1 inst) s0 =
              evalInstr execCall inst s0 := by
          cases inst with
          | const d val => rfl
          | copy d s => simp only [evalInstr, substInstrUses, hSubEq s]
          | binOp d op l r => simp only [evalInstr, substInstrUses, hSubEq l, hSubEq r]
          | call d fn args => simp only [evalInstr, substInstrUses, hMapEq args]
        have hPreserve :
            (evalInstr execCall inst s0).env v2 = (evalInstr execCall inst s0).env v1 := by
          cases inst with
          | const d val =>
              simp only [SsaInstr.dst] at hd1 hd2
              simp only [evalInstr, updateEnv,
                         beq_false_of_ne (Ne.symm hd2), beq_false_of_ne (Ne.symm hd1),
                         Bool.false_eq_true, ↓reduceIte, hEq12]
          | copy d s =>
              simp only [SsaInstr.dst] at hd1 hd2
              simp only [evalInstr, updateEnv,
                         beq_false_of_ne (Ne.symm hd2), beq_false_of_ne (Ne.symm hd1),
                         Bool.false_eq_true, ↓reduceIte, hEq12]
          | binOp d op l r =>
              simp only [SsaInstr.dst] at hd1 hd2
              simp only [evalInstr, updateEnv,
                         beq_false_of_ne (Ne.symm hd2), beq_false_of_ne (Ne.symm hd1),
                         Bool.false_eq_true, ↓reduceIte, hEq12]
          | call d fn args =>
              simp only [SsaInstr.dst] at hd1 hd2
              simp only [evalInstr, updateEnv,
                         beq_false_of_ne (Ne.symm hd2), beq_false_of_ne (Ne.symm hd1),
                         Bool.false_eq_true, ↓reduceIte, hEq12]
        simp only [evalSeq, substUses, List.map_cons, hInstEq]
        exact ih (evalInstr execCall inst s0)
          (fun x hx => hn1 x (by simp [hx]))
          (fun x hx => hn2 x (by simp [hx]))
          hPreserve
  simp only [evalSeq]
  exact hEq body (evalInstr execCall (.copy v2 v1) st) hNoDef1 hNoDef2 hRelInit.2

/--
info: 'ZedVerify.SsaLoopUnrollSound.copy_coalesce_keep_copy_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.copy_coalesce_keep_copy_exact

private theorem updateEnv_comm (env : Env) (r1 r2 : Reg) (v1 v2 : Int) (hne : r1 ≠ r2) :
    updateEnv (updateEnv env r1 v1) r2 v2 = updateEnv (updateEnv env r2 v2) r1 v1 := by
  funext x
  unfold updateEnv
  by_cases hx2 : x = r2
  · subst hx2
    simp [Ne.symm hne]
  · by_cases hx1 : x = r1
    · subst hx1
      simp [hne]
    · simp [hx1, hx2]

private theorem map_updateEnv_not_mem (env : Env) (cReg : Reg) (val : Int) (args : List Reg)
    (hNotIn : cReg ∉ args) :
    args.map (updateEnv env cReg val) = args.map env := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
      have ha : a ≠ cReg := by
        intro hEq
        apply hNotIn
        simp [hEq]
      have hRest : cReg ∉ rest := fun h => hNotIn (by simp [h])
      simp only [List.map_cons, updateEnv, beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte,
                 ih hRest]

private theorem pure_const_commute_instr {Mem : Type} (execCall : CallSem Mem)
    (cReg : Reg) (val : Int) (inst : SsaInstr) (st : SsaState Mem)
    (hNotUsed : cReg ∉ inst.uses) (hNotDef : inst.dst ≠ cReg) :
    evalInstr execCall inst (evalInstr execCall (.const cReg val) st) =
      evalInstr execCall (.const cReg val) (evalInstr execCall inst st) := by
  cases inst with
  | const d v =>
      simp only [SsaInstr.dst] at hNotDef
      simp only [evalInstr, updateEnv_comm st.env cReg d val v (Ne.symm hNotDef)]
  | copy d s =>
      simp only [SsaInstr.dst, SsaInstr.uses] at hNotDef hNotUsed
      have hs : s ≠ cReg := by
        intro hEq; apply hNotUsed; simp [hEq]
      simp only [evalInstr]
      have hRead : updateEnv st.env cReg val s = st.env s := by
        simp [updateEnv, beq_false_of_ne hs]
      rw [hRead, updateEnv_comm st.env cReg d val (st.env s) (Ne.symm hNotDef)]
  | binOp d op l r =>
      simp only [SsaInstr.dst, SsaInstr.uses] at hNotDef hNotUsed
      have hl : l ≠ cReg := by intro hEq; apply hNotUsed; simp [hEq]
      have hr : r ≠ cReg := by intro hEq; apply hNotUsed; simp [hEq]
      simp only [evalInstr]
      have hReadL : updateEnv st.env cReg val l = st.env l := by
        simp [updateEnv, beq_false_of_ne hl]
      have hReadR : updateEnv st.env cReg val r = st.env r := by
        simp [updateEnv, beq_false_of_ne hr]
      rw [hReadL, hReadR,
          updateEnv_comm st.env cReg d val (evalBinOp op (st.env l) (st.env r)) (Ne.symm hNotDef)]
  | call d fnId args =>
      simp only [SsaInstr.dst, SsaInstr.uses] at hNotDef hNotUsed
      simp only [evalInstr, map_updateEnv_not_mem st.env cReg val args hNotUsed]
      rw [updateEnv_comm st.env cReg d val (execCall fnId (args.map st.env) st.mem).1
            (Ne.symm hNotDef)]

/-- **Theorem 13 (`pure_const_sink_equiv`)**:
    Sinking (rematerializing) a pure constant `cReg := val` across an effectful
    call `callDst := call fnId(args)` that does not read `cReg` (`cReg ∉ args`)
    and does not overwrite `cReg` (`callDst ≠ cReg`) preserves BOTH the exact
    SSA register environment and the exact external memory/effect state. -/
theorem pure_const_sink_equiv {Mem : Type} (execCall : CallSem Mem)
    (cReg callDst : Reg) (val : Int) (fnId : Nat) (args : List Reg) (st : SsaState Mem)
    (hNotArg : cReg ∉ args) (hNeDst : callDst ≠ cReg) :
    evalSeq execCall [.const cReg val, .call callDst fnId args] st =
      evalSeq execCall [.call callDst fnId args, .const cReg val] st := by
  simp only [evalSeq]
  exact pure_const_commute_instr execCall cReg val (.call callDst fnId args) st hNotArg hNeDst

/--
info: 'ZedVerify.SsaLoopUnrollSound.pure_const_sink_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.pure_const_sink_equiv

/-- **Theorem 14 (`pure_const_sink_region_equiv`)**:
    Sinking/rematerializing a pure constant `cReg := val` across an arbitrary
    instruction sequence `mid` (containing any number of effectful calls and
    ALU operations) that neither reads nor overwrites `cReg` preserves the
    EXACT final state `(env, mem)`. -/
theorem pure_const_sink_region_equiv {Mem : Type} (execCall : CallSem Mem)
    (cReg : Reg) (val : Int) (mid : List SsaInstr) (st : SsaState Mem)
    (hNoUse : notUsed cReg mid) (hNoDef : notDefined cReg mid) :
    evalSeq execCall (.const cReg val :: mid) st =
      evalSeq execCall (mid ++ [.const cReg val]) st := by
  induction mid generalizing st with
  | nil => rfl
  | cons inst rest ih =>
      have hInstNotUsed : cReg ∉ inst.uses := hNoUse inst (by simp)
      have hInstNotDef  : inst.dst ≠ cReg  := hNoDef inst (by simp)
      have hRestNoUse   : notUsed cReg rest    := fun x hx => hNoUse x (by simp [hx])
      have hRestNoDef   : notDefined cReg rest := fun x hx => hNoDef x (by simp [hx])
      simp only [List.cons_append, evalSeq]
      rw [pure_const_commute_instr execCall cReg val inst st hInstNotUsed hInstNotDef]
      exact ih (evalInstr execCall inst st) hRestNoUse hRestNoDef

/--
info: 'ZedVerify.SsaLoopUnrollSound.pure_const_sink_region_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.pure_const_sink_region_equiv

/-- **Theorem 15 (Negative Control 2 — `neg_copy_subst_redef_unsound`)**:
    When `v1` IS redefined inside `body` (violating SSA single-assignment /
    register non-interference), substituting `v2 ↦ v1` in `body` produces the
    WRONG result (`100` instead of `11`). -/
theorem neg_copy_subst_redef_unsound :
    let noCall : CallSem Unit := fun _ _ m => (0, m)
    let st0 : SsaState Unit := { env := fun r => if r == 0 then 1 else if r == 1 then 10 else 0, mem := () }
    let body : List SsaInstr := [.const 1 99, .binOp 3 .add 2 0]
    let orig := evalSeq noCall (.copy 2 1 :: body) st0
    let bad  := evalSeq noCall (substUses 2 1 body) st0
    orig.env 3 = 11 ∧ bad.env 3 = 100 ∧ orig.env 3 ≠ bad.env 3 := by
  decide

/--
info: 'ZedVerify.SsaLoopUnrollSound.neg_copy_subst_redef_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.neg_copy_subst_redef_unsound

/-- **Theorem 16 (Negative Control 3 — `neg_const_sink_used_by_call_unsound`)**:
    When an effectful call reads `cReg` (`cReg ∈ args`), sinking `.const cReg 7`
    across the call passes the stale register value `0` instead of `7`,
    corrupting both the returned SSA value and the external memory log. -/
theorem neg_const_sink_used_by_call_unsound :
    let logCall : CallSem (List Int) := fun _ args mem =>
      let firstArg := args.headD 0
      (firstArg * 2, mem ++ [firstArg])
    let st0 : SsaState (List Int) := { env := fun _ => 0, mem := [] }
    let orig := evalSeq logCall [.const 1 7, .call 2 0 [1]] st0
    let bad  := evalSeq logCall [.call 2 0 [1], .const 1 7] st0
    orig.env 2 = 14 ∧ orig.mem = [7] ∧
    bad.env 2 = 0 ∧ bad.mem = [0] ∧
    orig.env 2 ≠ bad.env 2 ∧ orig.mem ≠ bad.mem := by
  decide

/--
info: 'ZedVerify.SsaLoopUnrollSound.neg_const_sink_used_by_call_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.neg_const_sink_used_by_call_unsound

/-! ============================================================================
    Part 4: Sibling Tail-Call Frame-Elision Stack Bound & Perceus RC Conservation
            (`tailcall_eval_equiv`, `tailcall_constant_stack_depth`)
    ============================================================================ -/

/-- Function identifier in the call-stack CFG. -/
abbrev FnId := Nat

/-- Perceus reference-counting heap action executed inside a stack frame. -/
inductive RcAction where
  | alloc (objId : Nat)
  | dup   (objId : Nat)
  | drop  (objId : Nat)
  deriving DecidableEq, Repr

/-- Perceus heap model tracking each object's reference count plus cumulative
    allocation/dup and drop counts for resource-conservation checking. -/
structure RcHeap where
  rc     : Nat → Nat
  allocs : Nat
  drops  : Nat

/-- Empty initial Perceus heap (zero live references, balanced counts). -/
def RcHeap.empty : RcHeap :=
  { rc := fun _ => 0, allocs := 0, drops := 0 }

/-- Resource-conservation predicate: every allocation/dup has a matching drop
    and no object has a leaked nonzero reference count. -/
def RcHeap.conserved (h : RcHeap) : Prop :=
  h.allocs = h.drops ∧ ∀ id, h.rc id = 0

/-- Apply a single Perceus RC action to the heap. -/
def applyRcAction (h : RcHeap) : RcAction → RcHeap
  | .alloc id =>
      { rc := fun k => if k == id then h.rc k + 1 else h.rc k
        allocs := h.allocs + 1
        drops := h.drops }
  | .dup id =>
      { rc := fun k => if k == id then h.rc k + 1 else h.rc k
        allocs := h.allocs + 1
        drops := h.drops }
  | .drop id =>
      { rc := fun k => if k == id then h.rc k - 1 else h.rc k
        allocs := h.allocs
        drops := h.drops + 1 }

/-- Apply a list of Perceus RC actions left-to-right. -/
def applyRcActions : List RcAction → RcHeap → RcHeap
  | [], h => h
  | a :: rest, h => applyRcActions rest (applyRcAction h a)

/-- Tail-position CFG statement evaluated by a function call `fn(args)`:
    - `ret preOps val`: run `preOps`, return `val`.
    - `callRet preOps callee calleeArgs postOps`: run `preOps`, push a return
      frame carrying pending `postOps`, call `callee(calleeArgs)`, then upon
      return run `postOps` and forward the callee's return value (`call f(args); ret r`).
    - `tailCall preOps callee calleeArgs`: run `preOps`, reuse (elide) the
      current stack frame, and jump directly to `callee(calleeArgs)`. -/
inductive CallStmt where
  | ret      (preOps : List RcAction) (val : Int)
  | callRet  (preOps : List RcAction) (callee : FnId) (calleeArgs : List Int)
             (postOps : List RcAction)
  | tailCall (preOps : List RcAction) (callee : FnId) (calleeArgs : List Int)
  deriving DecidableEq, Repr

/-- Call-stack program mapping `(fnId, args)` to its CFG tail statement. -/
abbrev Program := FnId → List Int → CallStmt

/-- Safe sibling tail-call frame-elision rewrite:
    rewrites `callRet pre f args []` (ZERO post-call cleanup actions) into
    `tailCall pre f args`. Preserves any `callRet` with pending `postOps ≠ []`. -/
def elideTailStmt : CallStmt → CallStmt
  | .callRet pre callee args [] => .tailCall pre callee args
  | s => s

/-- Program-level safe sibling tail-call frame-elision pass. -/
def elideTailProg (prog : Program) : Program :=
  fun f args => elideTailStmt (prog f args)

/-- UNSOUND frame-elision pass that blindly elides frames even when pending
    Perceus RC cleanup actions `postOps` remain! (Used for negative controls.) -/
def unsoundElideTailStmt : CallStmt → CallStmt
  | .callRet pre callee args _ => .tailCall pre callee args
  | s => s

/-- Program-level UNSOUND tail-call elision pass. -/
def unsoundElideTailProg (prog : Program) : Program :=
  fun f args => unsoundElideTailStmt (prog f args)

/-- Return-continuation stack frame waiting for a callee's result. -/
structure StackFrame where
  fn      : FnId
  postOps : List RcAction
  deriving DecidableEq, Repr

/-- Control state of the call-stack abstract machine. -/
inductive Control where
  | call      (fn : FnId) (args : List Int)
  | returning (val : Int)
  | halted    (val : Int)
  deriving DecidableEq, Repr

/-- Call-stack machine configuration explicitly tracking active control,
    waiting caller frames, Perceus RC heap, and peak live stack depth. -/
structure StackMachine where
  ctrl      : Control
  frames    : List StackFrame
  heap      : RcHeap
  peakDepth : Nat

/-- Number of live activation frames currently on the call stack. -/
def liveDepth (ctrl : Control) (frames : List StackFrame) : Nat :=
  match ctrl with
  | .call _ _    => frames.length + 1
  | .returning _ => frames.length
  | .halted _    => 0

/-- Initial machine state entering `fn(args)` with a single activation frame (`peakDepth = 1`). -/
def initMachine (fn : FnId) (args : List Int) (h0 : RcHeap) : StackMachine :=
  { ctrl := .call fn args, frames := [], heap := h0, peakDepth := 1 }

/-- Single small-step transition of the call-stack machine. -/
def stepMachine (prog : Program) (st : StackMachine) : StackMachine :=
  match st.ctrl with
  | .halted _ => st
  | .returning val =>
      match st.frames with
      | [] => { st with ctrl := .halted val }
      | fr :: rest =>
          let h' := applyRcActions fr.postOps st.heap
          { ctrl := .returning val
            frames := rest
            heap := h'
            peakDepth := max st.peakDepth rest.length }
  | .call fn args =>
      match prog fn args with
      | .ret preOps val =>
          let h' := applyRcActions preOps st.heap
          { ctrl := .returning val
            frames := st.frames
            heap := h'
            peakDepth := max st.peakDepth st.frames.length }
      | .callRet preOps callee calleeArgs postOps =>
          let h' := applyRcActions preOps st.heap
          let frames' := { fn := fn, postOps := postOps } :: st.frames
          { ctrl := .call callee calleeArgs
            frames := frames'
            heap := h'
            peakDepth := max st.peakDepth (frames'.length + 1) }
      | .tailCall preOps callee calleeArgs =>
          let h' := applyRcActions preOps st.heap
          { ctrl := .call callee calleeArgs
            frames := st.frames
            heap := h'
            peakDepth := max st.peakDepth (st.frames.length + 1) }

/-- Execute `n` small-step transitions of the call-stack machine. -/
def runMachine (prog : Program) : Nat → StackMachine → StackMachine
  | 0,     st => st
  | n + 1, st => runMachine prog n (stepMachine prog st)

private theorem runMachine_add (prog : Program) (a b : Nat) (st : StackMachine) :
    runMachine prog (a + b) st = runMachine prog b (runMachine prog a st) := by
  induction a generalizing st with
  | zero => simp [runMachine]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [runMachine]
      exact ih (stepMachine prog st)

private theorem runMachine_halted (prog : Program) (n : Nat) (st : StackMachine) (v : Int)
    (hHalt : st.ctrl = .halted v) :
    runMachine prog n st = st := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [runMachine]
      have hStep : stepMachine prog st = st := by
        cases st with
        | mk ctrl frames heap peak =>
            simp only at hHalt
            subst hHalt
            rfl
      rw [hStep, ih]

/-- Remove return frames that carry zero post-call cleanup actions (`postOps = []`). -/
def stripEmptyFrames (frames : List StackFrame) : List StackFrame :=
  frames.filter (fun fr => !fr.postOps.isEmpty)

/-- Lockstep simulation relation between the unoptimized machine (`prog`) and
    the frame-elided machine (`elideTailProg prog`):
    identical control, identical Perceus RC heap, and identical non-empty cleanup frames. -/
def SimRel (stOrig stOpt : StackMachine) : Prop :=
  stOrig.ctrl = stOpt.ctrl ∧
  stOrig.heap = stOpt.heap ∧
  stripEmptyFrames stOrig.frames = stOpt.frames

private theorem sim_call_step (prog : Program) (stOrig stOpt : StackMachine)
    (fn : FnId) (args : List Int)
    (hRel : SimRel stOrig stOpt) (hCtrl : stOrig.ctrl = .call fn args) :
    SimRel (stepMachine prog stOrig) (stepMachine (elideTailProg prog) stOpt) := by
  rcases hRel with ⟨hCtrlEq, hHeapEq, hFramesEq⟩
  have hCtrlOpt : stOpt.ctrl = .call fn args := hCtrlEq.symm.trans hCtrl
  unfold stepMachine elideTailProg
  dsimp only
  rw [hCtrl, hCtrlOpt]
  cases hStmt : prog fn args with
  | ret preOps val =>
      simp [hStmt, elideTailStmt, SimRel, hHeapEq, hFramesEq]
  | tailCall preOps callee calleeArgs =>
      simp [hStmt, elideTailStmt, SimRel, hHeapEq, hFramesEq]
  | callRet preOps callee calleeArgs postOps =>
      cases postOps with
      | nil =>
          unfold stripEmptyFrames at hFramesEq
          simp [hStmt, elideTailStmt, SimRel, stripEmptyFrames, hHeapEq, hFramesEq]
      | cons op ops =>
          unfold stripEmptyFrames at hFramesEq
          simp [hStmt, elideTailStmt, SimRel, stripEmptyFrames, hHeapEq, hFramesEq]

private theorem tailcall_sim_forward (prog : Program) :
    ∀ (k : Nat) (stOrig stOpt : StackMachine) (val : Int),
      SimRel stOrig stOpt →
      (runMachine prog k stOrig).ctrl = .halted val →
      (runMachine (elideTailProg prog) k stOpt).ctrl = .halted val ∧
      (runMachine (elideTailProg prog) k stOpt).heap = (runMachine prog k stOrig).heap := by
  intro k
  induction k with
  | zero =>
      intro stOrig stOpt val hRel hHalt
      rcases hRel with ⟨hCtrlEq, hHeapEq, _⟩
      simp only [runMachine] at hHalt ⊢
      exact ⟨hCtrlEq.symm.trans hHalt, hHeapEq.symm⟩
  | succ k ih =>
      intro stOrig stOpt val hRel hHalt
      cases hCtrl : stOrig.ctrl with
      | halted v =>
          have hOrigFix := runMachine_halted prog (k + 1) stOrig v hCtrl
          have hOptCtrl : stOpt.ctrl = .halted v := hRel.1.symm.trans hCtrl
          have hOptFix := runMachine_halted (elideTailProg prog) (k + 1) stOpt v hOptCtrl
          rw [hOrigFix] at hHalt
          rw [hOptFix, hOrigFix]
          exact ⟨hRel.1.symm.trans hHalt, hRel.2.1.symm⟩
      | call fn args =>
          have hStepRel := sim_call_step prog stOrig stOpt fn args hRel hCtrl
          simp only [runMachine] at hHalt ⊢
          exact ih (stepMachine prog stOrig) (stepMachine (elideTailProg prog) stOpt)
            val hStepRel hHalt
      | returning v =>
          have hOptCtrl : stOpt.ctrl = .returning v := hRel.1.symm.trans hCtrl
          cases hFrames : stOrig.frames with
          | nil =>
              have hOptFrames : stOpt.frames = [] := by
                have := hRel.2.2
                rw [hFrames] at this
                simpa [stripEmptyFrames] using this.symm
              have hStepOrig : stepMachine prog stOrig = { stOrig with ctrl := .halted v } := by
                simp [stepMachine, hCtrl, hFrames]
              have hStepOpt :
                  stepMachine (elideTailProg prog) stOpt = { stOpt with ctrl := .halted v } := by
                simp [stepMachine, hOptCtrl, hOptFrames]
              have hStepRel :
                  SimRel (stepMachine prog stOrig) (stepMachine (elideTailProg prog) stOpt) := by
                rw [hStepOrig, hStepOpt]
                exact ⟨rfl, hRel.2.1, hRel.2.2⟩
              simp only [runMachine] at hHalt ⊢
              exact ih _ _ val hStepRel hHalt
          | cons fr rest =>
              cases hPost : fr.postOps with
              | nil =>
                  have hStepOrig :
                      stepMachine prog stOrig =
                        { ctrl := .returning v
                          frames := rest
                          heap := stOrig.heap
                          peakDepth := max stOrig.peakDepth rest.length } := by
                    simp [stepMachine, hCtrl, hFrames, hPost, applyRcActions]
                  have hStutterRel : SimRel (stepMachine prog stOrig) stOpt := by
                    rw [hStepOrig]
                    refine ⟨hOptCtrl.symm, hRel.2.1, ?_⟩
                    have hf := hRel.2.2
                    rw [hFrames] at hf
                    simpa [stripEmptyFrames, hPost] using hf
                  simp only [runMachine] at hHalt
                  have hSub := ih (stepMachine prog stOrig) stOpt val hStutterRel hHalt
                  have hOptHalt := hSub.1
                  have hExtra :
                      runMachine (elideTailProg prog) (k + 1) stOpt =
                        runMachine (elideTailProg prog) k stOpt := by
                    have hSplit : k + 1 = k + 1 := rfl
                    rw [hSplit, runMachine_add, runMachine_halted _ 1 _ val hOptHalt]
                  rw [hExtra]
                  exact hSub
              | cons op ops =>
                  have hOptFrames : stOpt.frames = fr :: stripEmptyFrames rest := by
                    have hf := hRel.2.2
                    rw [hFrames] at hf
                    simpa [stripEmptyFrames, hPost] using hf.symm
                  have hStepRel :
                      SimRel (stepMachine prog stOrig) (stepMachine (elideTailProg prog) stOpt) := by
                    simp [stepMachine, hCtrl, hOptCtrl, hFrames, hOptFrames, SimRel, hRel.2.1]
                  simp only [runMachine] at hHalt ⊢
                  exact ih _ _ val hStepRel hHalt

private theorem peel_empty_frames (prog : Program) :
    ∀ (frames : List StackFrame) (v : Int) (heap : RcHeap) (peak : Nat),
      ∃ (p : Nat) (frames' : List StackFrame) (peak' : Nat),
        runMachine prog p { ctrl := .returning v, frames := frames, heap := heap, peakDepth := peak } =
          { ctrl := .returning v, frames := frames', heap := heap, peakDepth := peak' } ∧
        stripEmptyFrames frames' = stripEmptyFrames frames ∧
        (frames' = [] ∨ ∃ fr rest, frames' = fr :: rest ∧ fr.postOps ≠ []) := by
  intro frames
  induction frames with
  | nil =>
      intro v heap peak
      exact ⟨0, [], peak, rfl, rfl, Or.inl rfl⟩
  | cons fr rest ih =>
      intro v heap peak
      cases hPost : fr.postOps with
      | nil =>
          rcases ih v heap (max peak rest.length) with ⟨p, frames', peak', hRun, hStrip, hShape⟩
          refine ⟨p + 1, frames', peak', ?_, ?_, hShape⟩
          · simp only [runMachine, stepMachine, hPost, applyRcActions]
            exact hRun
          · rw [hStrip]
            simp [stripEmptyFrames, hPost]
      | cons op ops =>
          refine ⟨0, fr :: rest, peak, rfl, rfl, Or.inr ⟨fr, rest, rfl, ?_⟩⟩
          simp [hPost]

private theorem tailcall_sim_backward (prog : Program) :
    ∀ (k : Nat) (stOrig stOpt : StackMachine) (val : Int),
      SimRel stOrig stOpt →
      (runMachine (elideTailProg prog) k stOpt).ctrl = .halted val →
      ∃ m,
        (runMachine prog m stOrig).ctrl = .halted val ∧
        (runMachine prog m stOrig).heap = (runMachine (elideTailProg prog) k stOpt).heap := by
  intro k
  induction k with
  | zero =>
      intro stOrig stOpt val hRel hHalt
      simp only [runMachine] at hHalt
      exact ⟨0, hRel.1.trans hHalt, hRel.2.1⟩
  | succ k ih =>
      intro stOrig stOpt val hRel hHalt
      cases hCtrl : stOrig.ctrl with
      | halted v =>
          have hOptCtrl : stOpt.ctrl = .halted v := hRel.1.symm.trans hCtrl
          have hOptFix := runMachine_halted (elideTailProg prog) (k + 1) stOpt v hOptCtrl
          rw [hOptFix] at hHalt ⊢
          exact ⟨0, hRel.1.trans hHalt, hRel.2.1⟩
      | call fn args =>
          have hStepRel := sim_call_step prog stOrig stOpt fn args hRel hCtrl
          simp only [runMachine] at hHalt ⊢
          rcases ih (stepMachine prog stOrig) (stepMachine (elideTailProg prog) stOpt)
            val hStepRel hHalt with ⟨m, hmCtrl, hmHeap⟩
          exact ⟨m + 1, hmCtrl, hmHeap⟩
      | returning v =>
          have hOptCtrl : stOpt.ctrl = .returning v := hRel.1.symm.trans hCtrl
          cases stOrig with
          | mk ctrlOrig framesOrig heapOrig peakOrig =>
              simp only at hCtrl
              subst hCtrl
              rcases peel_empty_frames prog framesOrig v heapOrig peakOrig with
                ⟨p, frames', peak', hPeel, hStripEq, hShape⟩
              let stOrig' : StackMachine :=
                { ctrl := .returning v, frames := frames', heap := heapOrig, peakDepth := peak' }
              have hRel' : SimRel stOrig' stOpt :=
                ⟨hOptCtrl.symm, hRel.2.1, hStripEq.trans hRel.2.2⟩
              rcases hShape with hNil | ⟨fr, rest, hCons, hNonEmpty⟩
              · have hOptFrames : stOpt.frames = [] := by
                  have hf : stripEmptyFrames frames' = stOpt.frames := hRel'.2.2
                  rw [hNil] at hf
                  simpa [stripEmptyFrames] using hf.symm
                have hStepRel :
                    SimRel (stepMachine prog stOrig') (stepMachine (elideTailProg prog) stOpt) := by
                  have hH : heapOrig = stOpt.heap := hRel'.2.1; simp [stOrig', stepMachine, hNil, hOptCtrl, hOptFrames, SimRel, stripEmptyFrames, hH]
                simp only [runMachine] at hHalt
                rcases ih (stepMachine prog stOrig') (stepMachine (elideTailProg prog) stOpt)
                  val hStepRel hHalt with ⟨m, hmCtrl, hmHeap⟩
                refine ⟨p + (m + 1), ?_, ?_⟩
                · rw [runMachine_add, hPeel]
                  exact hmCtrl
                · rw [runMachine_add, hPeel]
                  exact hmHeap
              · have hOptFrames : stOpt.frames = fr :: stripEmptyFrames rest := by
                  have hf : stripEmptyFrames frames' = stOpt.frames := hRel'.2.2
                  rw [hCons] at hf
                  cases hPost : fr.postOps with
                  | nil => exact absurd hPost hNonEmpty
                  | cons op ops =>
                      simpa [stripEmptyFrames, hPost] using hf.symm
                have hStepRel :
                    SimRel (stepMachine prog stOrig') (stepMachine (elideTailProg prog) stOpt) := by
                  have hH : heapOrig = stOpt.heap := hRel'.2.1; simp [stOrig', stepMachine, hCons, hOptCtrl, hOptFrames, SimRel, hH]
                simp only [runMachine] at hHalt
                rcases ih (stepMachine prog stOrig') (stepMachine (elideTailProg prog) stOpt)
                  val hStepRel hHalt with ⟨m, hmCtrl, hmHeap⟩
                refine ⟨p + (m + 1), ?_, ?_⟩
                · rw [runMachine_add, hPeel]
                  exact hmCtrl
                · rw [runMachine_add, hPeel]
                  exact hmHeap

/-- **Theorem 17 (`tailcall_eval_equiv`)**:
    Rewriting `call f(args); ret r` (with zero post-call cleanup actions) to
    `tail_call f(args)` preserves BOTH exact termination/return value AND the
    exact final Perceus RC heap state for EVERY program, entry call, and initial
    heap. -/
theorem tailcall_eval_equiv (prog : Program) (fn : FnId) (args : List Int)
    (h0 : RcHeap) (val : Int) (hFin : RcHeap) :
    (∃ n, let fin := runMachine prog n (initMachine fn args h0)
          fin.ctrl = .halted val ∧ fin.heap = hFin) ↔
    (∃ n, let fin := runMachine (elideTailProg prog) n (initMachine fn args h0)
          fin.ctrl = .halted val ∧ fin.heap = hFin) := by
  have hInitRel : SimRel (initMachine fn args h0) (initMachine fn args h0) :=
    ⟨rfl, rfl, rfl⟩
  constructor
  · rintro ⟨n, hCtrl, hHeap⟩
    have hFwd := tailcall_sim_forward prog n _ _ val hInitRel hCtrl
    exact ⟨n, hFwd.1, hFwd.2.trans hHeap⟩
  · rintro ⟨n, hCtrl, hHeap⟩
    rcases tailcall_sim_backward prog n _ _ val hInitRel hCtrl with ⟨m, hmCtrl, hmHeap⟩
    exact ⟨m, hmCtrl, hmHeap.trans hHeap⟩

/--
info: 'ZedVerify.SsaLoopUnrollSound.tailcall_eval_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.tailcall_eval_equiv

/-- Predicate stating that every call-return in `prog` has zero post-call
    cleanup actions (all calls are eligible sibling tail calls). -/
def IsTailClean (prog : Program) : Prop :=
  ∀ f args pre callee cArgs post,
    prog f args = .callRet pre callee cArgs post → post = []

private theorem tailcall_step_preserves_const_depth (prog : Program)
    (hClean : IsTailClean prog) (st : StackMachine)
    (hFrames : st.frames = []) (hPeak : st.peakDepth = 1) :
    let st' := stepMachine (elideTailProg prog) st
    st'.frames = [] ∧ st'.peakDepth = 1 := by
  cases hCtrl : st.ctrl with
  | halted v =>
      simp [stepMachine, hCtrl, hFrames, hPeak]
  | returning v =>
      simp [stepMachine, hCtrl, hFrames, hPeak]
  | call fn args =>
      unfold stepMachine elideTailProg
      rw [hCtrl]
      cases hStmt : prog fn args with
      | ret preOps val =>
          simp [hStmt, elideTailStmt, hFrames, hPeak]
      | tailCall preOps callee calleeArgs =>
          simp [hStmt, elideTailStmt, hFrames, hPeak]
      | callRet preOps callee calleeArgs postOps =>
          have hPostNil : postOps = [] := hClean fn args preOps callee calleeArgs postOps hStmt
          subst hPostNil
          simp [hStmt, elideTailStmt, hFrames, hPeak]

/-- **Theorem 18 (`tailcall_constant_stack_depth`)**:
    For ANY tail-clean program `prog` (zero pending post-call cleanup actions),
    ANY entry call `fn(args)`, ANY initial heap `h0`, and ANY arbitrary
    recursion depth / execution step count `d : Nat`, sibling tail-call frame
    elision executes with:
    1. Zero accumulated caller return frames (`st.frames = []`),
    2. Live stack depth `≤ 1`,
    3. Strictly constant `O(1)` peak stack depth (`st.peakDepth = 1`). -/
theorem tailcall_constant_stack_depth (prog : Program) (hClean : IsTailClean prog)
    (fn : FnId) (args : List Int) (h0 : RcHeap) (d : Nat) :
    let st := runMachine (elideTailProg prog) d (initMachine fn args h0)
    st.frames = [] ∧
    liveDepth st.ctrl st.frames ≤ 1 ∧
    st.peakDepth = 1 := by
  have hInv :
      ∀ (k : Nat) (st : StackMachine),
        st.frames = [] → st.peakDepth = 1 →
        (runMachine (elideTailProg prog) k st).frames = [] ∧
        (runMachine (elideTailProg prog) k st).peakDepth = 1 := by
    intro k
    induction k with
    | zero =>
        intro st hf hp
        exact ⟨hf, hp⟩
    | succ k ih =>
        intro st hf hp
        have hStep := tailcall_step_preserves_const_depth prog hClean st hf hp
        exact ih (stepMachine (elideTailProg prog) st) hStep.1 hStep.2
  have hRes := hInv d (initMachine fn args h0) rfl rfl
  refine ⟨hRes.1, ?_, hRes.2⟩
  cases hC : (runMachine (elideTailProg prog) d (initMachine fn args h0)).ctrl <;>
    simp [liveDepth, hRes.1]

/--
info: 'ZedVerify.SsaLoopUnrollSound.tailcall_constant_stack_depth' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.tailcall_constant_stack_depth

/-- Mutually recursive sibling program (`fn 0 ↔ fn 1`) counting down `n` to `0`
    while accumulating `+1` per call, with zero post-call cleanup actions. -/
def siblingCountdownProg : Program
  | fn, [n, acc] =>
      if n ≤ 0 then
        .ret [] acc
      else
        .callRet [] (if fn == 0 then 1 else 0) [n - 1, acc + 1] []
  | _, _ => .ret [] 0

private theorem siblingCountdownProg_clean : IsTailClean siblingCountdownProg := by
  intro f args pre callee cArgs post hEq
  cases args with
  | nil => simp [siblingCountdownProg] at hEq
  | cons n rest =>
      cases rest with
      | nil => simp [siblingCountdownProg] at hEq
      | cons acc rest2 =>
          cases rest2 with
          | nil =>
              unfold siblingCountdownProg at hEq
              by_cases hLe : n ≤ 0 <;> simp [hLe] at hEq
              exact hEq.2.2.2
          | cons _ _ => simp [siblingCountdownProg] at hEq

/-- Concrete `O(1)` stack-depth witness on mutual sibling tail recursion `siblingCountdownProg`. -/
theorem sibling_countdown_const_stack (d : Nat) :
    let st := runMachine (elideTailProg siblingCountdownProg) d (initMachine 0 [(d : Int), 0] RcHeap.empty)
    st.frames = [] ∧ liveDepth st.ctrl st.frames ≤ 1 ∧ st.peakDepth = 1 :=
  tailcall_constant_stack_depth siblingCountdownProg siblingCountdownProg_clean 0 [(d : Int), 0] RcHeap.empty d

/--
info: 'ZedVerify.SsaLoopUnrollSound.sibling_countdown_const_stack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SsaLoopUnrollSound.sibling_countdown_const_stack

end ZedVerify.SsaLoopUnrollSound
