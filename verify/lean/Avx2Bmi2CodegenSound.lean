/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  AVX2 4-Wide SLP & Strict IEEE-754 Non-Contraction + BMI2 Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Avx2Bmi2CodegenSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) covering:

    Part 1 — Polymorphic 4-Lane Vector Execution (`Vec4 α`) & Abstract `FloatOp`
      - `vec4_ext`, `vec4_ofFn_get`, `vec4_get_ofFn`
      - `vec4_map_get`, `vec4_zipWith_get`, `vec4_zipWith3_get`, `vec4_splat_get`
      - `vadd4_lane_exact`, `vsub4_lane_exact`, `vmul4_lane_exact`, `vdiv4_lane_exact`
      - `vneg4_lane_exact`, `vfma4_lane_exact`, `vmulAdd4_lane_exact`

    Part 2 — 4-Wide Lane-Independent SLP Vectorization Preservation
      - `slp_expr_vec4_lane_exact`
      - `slp_vec4_lane_noninterference`
      - `slp_prog_vec4_lane_exact`
      - `slp_mem_kernel_sound`

    Part 3 — Strict IEEE-754 Non-Contraction, Non-Associativity & `@approx` Gate
      - `ieee_fadd_not_assoc`
      - `ieee_fmul_not_assoc`
      - `ieee_fma_ne_two_round`
      - `implicit_contraction_unsound_without_approx`
      - `neg_reassoc_unsound`
      - `strict_disabling_contraction_sound`
      - `approx_gate_explicit_fma_sound`
      - `slp_policy_gate_sound`

    Part 4 — 64-Bit Bitwise / BMI2 (`popcnt`, `tzcnt`, `lzcnt`, `blsr`, `blsi`) Soundness
      - `popcnt64_zero`, `popcnt64_le_64`, `popcnt64_eq_zero_iff`
      - `popcnt64_complement`, `popcnt64_or_add_and`
      - `tzcnt64_zero`, `tzcnt64_le_64`, `tzcnt64_lt_64_iff`
      - `tzcnt64_pow2`, `tzcnt64_spec_true`, `tzcnt64_spec_false`
      - `lzcnt64_zero`, `lzcnt64_le_64`, `lzcnt64_lt_64_iff`
      - `lzcnt64_pow2`, `lzcnt64_spec_true`, `lzcnt64_spec_false`
      - `blsr64_bit_spec`, `popcnt64_blsr_succ`
      - `blsi64_eq_pow2_tzcnt`, `popcnt64_blsi_eq_one`
      - `u64_tzcnt_pow2`, `u64_lzcnt_pow2`, `u64_popcnt_blsr_succ`

    Part 5 — Executable Witness Verification (`decide`, Zero `native_decide`)
    Part 6 — Kernel Axiom Footprint Audit (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Avx2Bmi2CodegenSound.lean
-/

namespace ZedVerify.Avx2Bmi2CodegenSound

/-! ============================================================================
    Part 1: Polymorphic 4-Lane Vector Execution (`Vec4 α`) & Abstract `FloatOp`
    ============================================================================ -/

/-- Lane index in a 4-wide 256-bit AVX2 `ymm` register. -/
abbrev Lane := Fin 4

/-- Polymorphic 4-lane vector register (`Vec4 α`), modeling 256-bit AVX2 `ymm`
    execution over arbitrary lane representations (e.g., `UInt64` IEEE-754 `f64` bits). -/
structure Vec4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- Extract lane `k : Fin 4` from a 4-lane vector. -/
def Vec4.get {α : Type} (v : Vec4 α) (k : Lane) : α :=
  match k with
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1
  | ⟨2, _⟩ => v.l2
  | ⟨3, _⟩ => v.l3

/-- Construct a 4-lane vector from a lane function `Fin 4 → α`. -/
def Vec4.ofFn {α : Type} (f : Lane → α) : Vec4 α :=
  { l0 := f ⟨0, by decide⟩
    l1 := f ⟨1, by decide⟩
    l2 := f ⟨2, by decide⟩
    l3 := f ⟨3, by decide⟩ }

/-- Broadcast a scalar value into all four lanes (`vbroadcastsd`). -/
def Vec4.splat {α : Type} (x : α) : Vec4 α :=
  { l0 := x, l1 := x, l2 := x, l3 := x }

/-- Lane-wise unary map over `Vec4`. -/
def Vec4.map {α β : Type} (f : α → β) (v : Vec4 α) : Vec4 β :=
  { l0 := f v.l0, l1 := f v.l1, l2 := f v.l2, l3 := f v.l3 }

/-- Lane-wise binary zip over `Vec4`. -/
def Vec4.zipWith {α β γ : Type} (f : α → β → γ) (a : Vec4 α) (b : Vec4 β) : Vec4 γ :=
  { l0 := f a.l0 b.l0
    l1 := f a.l1 b.l1
    l2 := f a.l2 b.l2
    l3 := f a.l3 b.l3 }

/-- Lane-wise ternary zip over `Vec4`. -/
def Vec4.zipWith3 {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Vec4 α) (b : Vec4 β) (c : Vec4 γ) : Vec4 δ :=
  { l0 := f a.l0 b.l0 c.l0
    l1 := f a.l1 b.l1 c.l1
    l2 := f a.l2 b.l2 c.l2
    l3 := f a.l3 b.l3 c.l3 }

/-- Extensionality for `Vec4`: two vectors are equal iff all 4 lanes agree. -/
theorem vec4_ext {α : Type} {a b : Vec4 α} (h : ∀ k : Lane, a.get k = b.get k) : a = b := by
  cases a; cases b
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  simp only [Vec4.get] at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3
  rfl

theorem vec4_get_ofFn {α : Type} (f : Lane → α) (k : Lane) :
    (Vec4.ofFn f).get k = f k := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem vec4_ofFn_get {α : Type} (v : Vec4 α) :
    Vec4.ofFn v.get = v := by
  apply vec4_ext
  intro k
  exact vec4_get_ofFn v.get k

theorem vec4_splat_get {α : Type} (x : α) (k : Lane) :
    (Vec4.splat x).get k = x := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem vec4_map_get {α β : Type} (f : α → β) (v : Vec4 α) (k : Lane) :
    (v.map f).get k = f (v.get k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem vec4_zipWith_get {α β γ : Type} (f : α → β → γ)
    (a : Vec4 α) (b : Vec4 β) (k : Lane) :
    (Vec4.zipWith f a b).get k = f (a.get k) (b.get k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem vec4_zipWith3_get {α β γ δ : Type} (f : α → β → γ → δ)
    (a : Vec4 α) (b : Vec4 β) (c : Vec4 γ) (k : Lane) :
    (Vec4.zipWith3 f a b c).get k = f (a.get k) (b.get k) (c.get k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- Abstract IEEE-754-like floating-point algebra over carrier `α`.
    Makes zero algebraic assumptions: `fadd` and `fmul` need not be associative
    or distributive, and single-rounding `fma` is distinct from two-rounding
    `fadd (fmul a b) c`. -/
structure FloatOp (α : Type) where
  fadd : α → α → α
  fsub : α → α → α
  fmul : α → α → α
  fdiv : α → α → α
  fneg : α → α
  fma  : α → α → α → α

/-- Contraction policy for multiply-add lowering:
    - `strict`: exact IEEE-754 two-rounding `fadd (fmul a b) c` (default without `@approx`).
    - `approx`: `@approx`-authorized single-rounding `fma a b c` (`vfmadd231pd`). -/
inductive ContractPolicy where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Compiler policy gate: implicit FMA contraction is disabled unless `@approx` is active. -/
def selectPolicy (hasApprox : Bool) : ContractPolicy :=
  if hasApprox then .approx else .strict

/-- Scalar strict IEEE-754 two-rounding multiply-add. -/
def mulAddTwoRound {α : Type} (ops : FloatOp α) (a b c : α) : α :=
  ops.fadd (ops.fmul a b) c

/-- Scalar multiply-add governed by `ContractPolicy`. -/
def mulAddScalar {α : Type} (ops : FloatOp α) (p : ContractPolicy) (a b c : α) : α :=
  match p with
  | .strict => mulAddTwoRound ops a b c
  | .approx => ops.fma a b c

/-- AVX2 4-wide vector floating-point instructions (`vaddpd`, `vsubpd`, `vmulpd`,
    `vdivpd`, `vxorpd` sign-bit negation, `vfmadd231pd`). -/
def vadd4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α → Vec4 α := Vec4.zipWith ops.fadd
def vsub4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α → Vec4 α := Vec4.zipWith ops.fsub
def vmul4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α → Vec4 α := Vec4.zipWith ops.fmul
def vdiv4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α → Vec4 α := Vec4.zipWith ops.fdiv
def vneg4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α := Vec4.map ops.fneg
def vfma4 {α : Type} (ops : FloatOp α) : Vec4 α → Vec4 α → Vec4 α → Vec4 α := Vec4.zipWith3 ops.fma

/-- AVX2 4-wide multiply-add lowering governed by `ContractPolicy`:
    emits `vaddpd (vmulpd a b) c` in `strict` mode and `vfmadd231pd a b c` in `approx` mode. -/
def vmulAdd4 {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (a b c : Vec4 α) : Vec4 α :=
  match p with
  | .strict => vadd4 ops (vmul4 ops a b) c
  | .approx => vfma4 ops a b c

theorem vadd4_lane_exact {α : Type} (ops : FloatOp α) (a b : Vec4 α) (k : Lane) :
    (vadd4 ops a b).get k = ops.fadd (a.get k) (b.get k) :=
  vec4_zipWith_get ops.fadd a b k

theorem vsub4_lane_exact {α : Type} (ops : FloatOp α) (a b : Vec4 α) (k : Lane) :
    (vsub4 ops a b).get k = ops.fsub (a.get k) (b.get k) :=
  vec4_zipWith_get ops.fsub a b k

theorem vmul4_lane_exact {α : Type} (ops : FloatOp α) (a b : Vec4 α) (k : Lane) :
    (vmul4 ops a b).get k = ops.fmul (a.get k) (b.get k) :=
  vec4_zipWith_get ops.fmul a b k

theorem vdiv4_lane_exact {α : Type} (ops : FloatOp α) (a b : Vec4 α) (k : Lane) :
    (vdiv4 ops a b).get k = ops.fdiv (a.get k) (b.get k) :=
  vec4_zipWith_get ops.fdiv a b k

theorem vneg4_lane_exact {α : Type} (ops : FloatOp α) (a : Vec4 α) (k : Lane) :
    (vneg4 ops a).get k = ops.fneg (a.get k) :=
  vec4_map_get ops.fneg a k

theorem vfma4_lane_exact {α : Type} (ops : FloatOp α) (a b c : Vec4 α) (k : Lane) :
    (vfma4 ops a b c).get k = ops.fma (a.get k) (b.get k) (c.get k) :=
  vec4_zipWith3_get ops.fma a b c k

theorem vmulAdd4_lane_exact {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (a b c : Vec4 α) (k : Lane) :
    (vmulAdd4 ops p a b c).get k = mulAddScalar ops p (a.get k) (b.get k) (c.get k) := by
  cases p with
  | strict =>
    simp only [vmulAdd4, mulAddScalar, mulAddTwoRound]
    rw [vadd4_lane_exact, vmul4_lane_exact]
  | approx =>
    simp only [vmulAdd4, mulAddScalar]
    exact vfma4_lane_exact ops a b c k

/-! ============================================================================
    Part 2: 4-Wide Lane-Independent SLP Vectorization Preservation
    ============================================================================ -/

/-- Lane-independent floating-point SLP expression tree over variable indices `Nat`. -/
inductive SlpExpr (α : Type) where
  | var    (id : Nat)
  | const  (c : α)
  | neg    (e : SlpExpr α)
  | add    (e₁ e₂ : SlpExpr α)
  | sub    (e₁ e₂ : SlpExpr α)
  | mul    (e₁ e₂ : SlpExpr α)
  | div    (e₁ e₂ : SlpExpr α)
  | mulAdd (a b c : SlpExpr α)
  deriving DecidableEq, Repr

/-- Scalar evaluation of an SLP expression in a single lane's register environment. -/
def evalExprScalar {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (env : Nat → α) : SlpExpr α → α
  | .var id        => env id
  | .const c       => c
  | .neg e         => ops.fneg (evalExprScalar ops p env e)
  | .add e₁ e₂     => ops.fadd (evalExprScalar ops p env e₁) (evalExprScalar ops p env e₂)
  | .sub e₁ e₂     => ops.fsub (evalExprScalar ops p env e₁) (evalExprScalar ops p env e₂)
  | .mul e₁ e₂     => ops.fmul (evalExprScalar ops p env e₁) (evalExprScalar ops p env e₂)
  | .div e₁ e₂     => ops.fdiv (evalExprScalar ops p env e₁) (evalExprScalar ops p env e₂)
  | .mulAdd a b c  =>
      mulAddScalar ops p
        (evalExprScalar ops p env a)
        (evalExprScalar ops p env b)
        (evalExprScalar ops p env c)

/-- 4-wide AVX2 vectorized evaluation of an SLP expression in a `Vec4` register environment. -/
def evalExprVec4 {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (venv : Nat → Vec4 α) : SlpExpr α → Vec4 α
  | .var id        => venv id
  | .const c       => Vec4.splat c
  | .neg e         => vneg4 ops (evalExprVec4 ops p venv e)
  | .add e₁ e₂     => vadd4 ops (evalExprVec4 ops p venv e₁) (evalExprVec4 ops p venv e₂)
  | .sub e₁ e₂     => vsub4 ops (evalExprVec4 ops p venv e₁) (evalExprVec4 ops p venv e₂)
  | .mul e₁ e₂     => vmul4 ops (evalExprVec4 ops p venv e₁) (evalExprVec4 ops p venv e₂)
  | .div e₁ e₂     => vdiv4 ops (evalExprVec4 ops p venv e₁) (evalExprVec4 ops p venv e₂)
  | .mulAdd a b c  =>
      vmulAdd4 ops p
        (evalExprVec4 ops p venv a)
        (evalExprVec4 ops p venv b)
        (evalExprVec4 ops p venv c)

/-- Extract the scalar environment for lane `k` from a 4-wide vector environment. -/
def laneEnv {α : Type} (venv : Nat → Vec4 α) (k : Lane) : Nat → α :=
  fun id => (venv id).get k

/-- Theorem: 4-wide lane-independent SLP expression vectorization preserves exact
    elementwise bit-semantics across all 4 lanes for any abstract `FloatOp α`. -/
theorem slp_expr_vec4_lane_exact {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (venv : Nat → Vec4 α) (e : SlpExpr α) (k : Lane) :
    (evalExprVec4 ops p venv e).get k = evalExprScalar ops p (laneEnv venv k) e := by
  induction e with
  | var id => rfl
  | const c => exact vec4_splat_get c k
  | neg e ih =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vneg4_lane_exact, ih]
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vadd4_lane_exact, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vsub4_lane_exact, ih₁, ih₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vmul4_lane_exact, ih₁, ih₂]
  | div e₁ e₂ ih₁ ih₂ =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vdiv4_lane_exact, ih₁, ih₂]
  | mulAdd a b c iha ihb ihc =>
    simp only [evalExprVec4, evalExprScalar]
    rw [vmulAdd4_lane_exact, iha, ihb, ihc]

/-- Lane non-interference: if two 4-wide vector environments agree on lane `k`,
    then vectorized evaluation produces the exact same bit pattern on lane `k`. -/
theorem slp_vec4_lane_noninterference {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (venv₁ venv₂ : Nat → Vec4 α) (e : SlpExpr α) (k : Lane)
    (h : ∀ id, (venv₁ id).get k = (venv₂ id).get k) :
    (evalExprVec4 ops p venv₁ e).get k = (evalExprVec4 ops p venv₂ e).get k := by
  rw [slp_expr_vec4_lane_exact, slp_expr_vec4_lane_exact]
  have hfun : laneEnv venv₁ k = laneEnv venv₂ k := funext h
  rw [hfun]

/-- An SLP SSA basic block: sequence of `(dstReg, expr)` assignments. -/
abbrev SlpProg (α : Type) := List (Nat × SlpExpr α)

/-- Functional environment update. -/
def envUpdate {β : Type} (env : Nat → β) (dst : Nat) (val : β) : Nat → β :=
  fun id => if id = dst then val else env id

/-- Scalar execution of an SLP SSA block on a single lane. -/
def execProgScalar {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (env : Nat → α) : SlpProg α → (Nat → α)
  | [] => env
  | (dst, e) :: rest =>
      execProgScalar ops p (envUpdate env dst (evalExprScalar ops p env e)) rest

/-- 4-wide AVX2 execution of an SLP SSA block. -/
def execProgVec4 {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (venv : Nat → Vec4 α) : SlpProg α → (Nat → Vec4 α)
  | [] => venv
  | (dst, e) :: rest =>
      execProgVec4 ops p (envUpdate venv dst (evalExprVec4 ops p venv e)) rest

private theorem laneEnv_update {α : Type} (venv : Nat → Vec4 α)
    (dst : Nat) (v : Vec4 α) (k : Lane) :
    laneEnv (envUpdate venv dst v) k = envUpdate (laneEnv venv k) dst (v.get k) := by
  funext id
  simp only [laneEnv, envUpdate]
  split <;> rfl

/-- End-to-end SLP basic-block soundness: executing a 4-wide vectorized SSA block
    produces the exact same lane-by-lane register state as 4 independent scalar executions. -/
theorem slp_prog_vec4_lane_exact {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (prog : SlpProg α) (venv : Nat → Vec4 α) (k : Lane) (id : Nat) :
    (execProgVec4 ops p venv prog id).get k =
      execProgScalar ops p (laneEnv venv k) prog id := by
  induction prog generalizing venv with
  | nil => rfl
  | cons stmt rest ih =>
    rcases stmt with ⟨dst, e⟩
    simp only [execProgVec4, execProgScalar]
    rw [ih, laneEnv_update, slp_expr_vec4_lane_exact]

/-- Contiguous 4-element vector memory load from a flat memory `Nat → α` at `base`. -/
def vload4Mem {α : Type} (mem : Nat → α) (base : Nat) : Vec4 α :=
  { l0 := mem base
    l1 := mem (base + 1)
    l2 := mem (base + 2)
    l3 := mem (base + 3) }

/-- Single scalar memory store at `addr`. -/
def store1Mem {α : Type} (mem : Nat → α) (addr : Nat) (val : α) : Nat → α :=
  fun a => if a = addr then val else mem a

/-- Contiguous 4-element vector memory store (`vmovupd`) at `base`. -/
def vstore4Mem {α : Type} (mem : Nat → α) (base : Nat) (v : Vec4 α) : Nat → α :=
  store1Mem (store1Mem (store1Mem (store1Mem mem base v.l0) (base + 1) v.l1)
    (base + 2) v.l2) (base + 3) v.l3

/-- Two 4-element slices `[b₁, b₁+4)` and `[b₂, b₂+4)` are disjoint (`NoAlias`). -/
def NoAlias4 (b₁ b₂ : Nat) : Prop :=
  b₁ + 4 ≤ b₂ ∨ b₂ + 4 ≤ b₁

private theorem noAlias4_addr_ne {b₁ b₂ : Nat} (h : NoAlias4 b₁ b₂)
    {i j : Nat} (hi : i < 4) (hj : j < 4) : b₁ + i ≠ b₂ + j := by
  rcases h with h | h <;> omega

/-- Scalar loop executing 4 consecutive iterations `k = 0, 1, 2, 3` of reading from
    base addresses `inBase : Nat → Nat`, evaluating `e`, and storing to `outBase + k`. -/
def execScalarLoop4 {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (inBase : Nat → Nat) (outBase : Nat) (e : SlpExpr α) (mem : Nat → α) : Nat → α :=
  let m1 := store1Mem mem (outBase + 0)
      (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
  let m2 := store1Mem m1 (outBase + 1)
      (evalExprScalar ops p (fun id => m1 (inBase id + 1)) e)
  let m3 := store1Mem m2 (outBase + 2)
      (evalExprScalar ops p (fun id => m2 (inBase id + 2)) e)
  store1Mem m3 (outBase + 3)
      (evalExprScalar ops p (fun id => m3 (inBase id + 3)) e)

/-- Vectorized 4-wide AVX2 SLP kernel: loads 4 lanes per input, evaluates `e` on `Vec4`,
    and executes a single 256-bit `vmovupd` store to `outBase`. -/
def execAvx2Kernel4 {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (inBase : Nat → Nat) (outBase : Nat) (e : SlpExpr α) (mem : Nat → α) : Nat → α :=
  vstore4Mem mem outBase (evalExprVec4 ops p (fun id => vload4Mem mem (inBase id)) e)

private theorem store1Mem_disjoint {α : Type} (mem : Nat → α) (a₁ a₂ : Nat) (v : α)
    (hne : a₂ ≠ a₁) : store1Mem mem a₁ v a₂ = mem a₂ := by
  simp [store1Mem, hne]

/-- End-to-end 4-wide SLP memory kernel soundness: under `NoAlias4` between the
    output slice and all input slices, the 4-wide AVX2 kernel produces the exact
    same final memory state as 4 sequential scalar iterations. -/
theorem slp_mem_kernel_sound {α : Type} (ops : FloatOp α) (p : ContractPolicy)
    (inBase : Nat → Nat) (outBase : Nat) (e : SlpExpr α) (mem : Nat → α)
    (hNoAlias : ∀ id, NoAlias4 outBase (inBase id)) :
    execAvx2Kernel4 ops p inBase outBase e mem =
      execScalarLoop4 ops p inBase outBase e mem := by
  unfold execAvx2Kernel4 execScalarLoop4 vstore4Mem
  let venv : Nat → Vec4 α := fun id => vload4Mem mem (inBase id)
  have hle0 : laneEnv venv ⟨0, by decide⟩ = fun id => mem (inBase id + 0) := by
    funext id; rfl
  have hle1 : laneEnv venv ⟨1, by decide⟩ = fun id => mem (inBase id + 1) := by
    funext id; rfl
  have hle2 : laneEnv venv ⟨2, by decide⟩ = fun id => mem (inBase id + 2) := by
    funext id; rfl
  have hle3 : laneEnv venv ⟨3, by decide⟩ = fun id => mem (inBase id + 3) := by
    funext id; rfl
  have hv0 : (evalExprVec4 ops p venv e).l0 =
      evalExprScalar ops p (fun id => mem (inBase id + 0)) e := by
    rw [← hle0]
    exact slp_expr_vec4_lane_exact ops p venv e ⟨0, by decide⟩
  have hv1 : (evalExprVec4 ops p venv e).l1 =
      evalExprScalar ops p (fun id => mem (inBase id + 1)) e := by
    rw [← hle1]
    exact slp_expr_vec4_lane_exact ops p venv e ⟨1, by decide⟩
  have hv2 : (evalExprVec4 ops p venv e).l2 =
      evalExprScalar ops p (fun id => mem (inBase id + 2)) e := by
    rw [← hle2]
    exact slp_expr_vec4_lane_exact ops p venv e ⟨2, by decide⟩
  have hv3 : (evalExprVec4 ops p venv e).l3 =
      evalExprScalar ops p (fun id => mem (inBase id + 3)) e := by
    rw [← hle3]
    exact slp_expr_vec4_lane_exact ops p venv e ⟨3, by decide⟩
  have hm1 : ∀ id,
      store1Mem mem (outBase + 0) (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
        (inBase id + 1) = mem (inBase id + 1) := by
    intro id
    exact store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide)))
  have hm1_2 : ∀ id,
      store1Mem mem (outBase + 0) (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
        (inBase id + 2) = mem (inBase id + 2) := by
    intro id
    exact store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide)))
  have hm2 : ∀ (m1 : Nat → α) (w1 : α) (id : Nat),
      (∀ id', m1 (inBase id' + 2) = mem (inBase id' + 2)) →
      store1Mem m1 (outBase + 1) w1 (inBase id + 2) = mem (inBase id + 2) := by
    intro m1 w1 id hprev
    rw [store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide))), hprev]
  have hm1_3 : ∀ id,
      store1Mem mem (outBase + 0) (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
        (inBase id + 3) = mem (inBase id + 3) := by
    intro id
    exact store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide)))
  have hm2_3 : ∀ (m1 : Nat → α) (w1 : α) (id : Nat),
      (∀ id', m1 (inBase id' + 3) = mem (inBase id' + 3)) →
      store1Mem m1 (outBase + 1) w1 (inBase id + 3) = mem (inBase id + 3) := by
    intro m1 w1 id hprev
    rw [store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide))), hprev]
  have hm3_3 : ∀ (m2 : Nat → α) (w2 : α) (id : Nat),
      (∀ id', m2 (inBase id' + 3) = mem (inBase id' + 3)) →
      store1Mem m2 (outBase + 2) w2 (inBase id + 3) = mem (inBase id + 3) := by
    intro m2 w2 id hprev
    rw [store1Mem_disjoint _ _ _ _
      (Ne.symm (noAlias4_addr_ne (hNoAlias id) (by decide) (by decide))), hprev]
  dsimp only
  have he1 : (fun id =>
      store1Mem mem (outBase + 0)
        (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
        (inBase id + 1)) = (fun id => mem (inBase id + 1)) := funext hm1
  have he2 : (fun id =>
      store1Mem
        (store1Mem mem (outBase + 0)
          (evalExprScalar ops p (fun id => mem (inBase id + 0)) e))
        (outBase + 1)
        (evalExprScalar ops p (fun id =>
          store1Mem mem (outBase + 0)
            (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
            (inBase id + 1)) e)
        (inBase id + 2)) = (fun id => mem (inBase id + 2)) := by
    funext id
    exact hm2 _ _ id hm1_2
  have he3 : (fun id =>
      store1Mem
        (store1Mem
          (store1Mem mem (outBase + 0)
            (evalExprScalar ops p (fun id => mem (inBase id + 0)) e))
          (outBase + 1)
          (evalExprScalar ops p (fun id =>
            store1Mem mem (outBase + 0)
              (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
              (inBase id + 1)) e))
        (outBase + 2)
        (evalExprScalar ops p (fun id =>
          store1Mem
            (store1Mem mem (outBase + 0)
              (evalExprScalar ops p (fun id => mem (inBase id + 0)) e))
            (outBase + 1)
            (evalExprScalar ops p (fun id =>
              store1Mem mem (outBase + 0)
                (evalExprScalar ops p (fun id => mem (inBase id + 0)) e)
                (inBase id + 1)) e)
            (inBase id + 2)) e)
        (inBase id + 3)) = (fun id => mem (inBase id + 3)) := by
    funext id
    exact hm3_3 _ _ id (fun id' => hm2_3 _ _ id' hm1_3)
  rw [he3, he2, he1]
  change store1Mem (store1Mem (store1Mem (store1Mem mem outBase (evalExprVec4 ops p venv e).l0)
      (outBase + 1) (evalExprVec4 ops p venv e).l1)
      (outBase + 2) (evalExprVec4 ops p venv e).l2)
      (outBase + 3) (evalExprVec4 ops p venv e).l3 = _
  rw [hv0, hv1, hv2, hv3]
  rfl

/-! ============================================================================
    Part 3: Strict IEEE-754 Non-Contraction, Non-Associativity & `@approx` Gate
    ============================================================================ -/

/-- Concrete IEEE-754-like quantized floating-point countermodel on `Int`
    (scaled by `16 = 2^4`, round-toward-zero via `Int.tdiv`):
    - `fadd` exhibits ULP absorption (`|x| ≥ 16 ∧ |y| < 2` absorbs `y`),
      making `fadd` non-associative just like IEEE-754 binary64.
    - `fmul x y = (x * y).tdiv 16` rounds after multiplication, making `fmul`
      non-associative.
    - `fma x y z = (x * y + z * 16).tdiv 16` performs a single final rounding,
      witnessing catastrophic-cancellation divergence from two-rounding
      `fadd (fmul x y) z`. -/
def ieeeCounterModel : FloatOp Int where
  fadd x y :=
    if x.natAbs ≥ 16 ∧ y.natAbs < 2 then x
    else if y.natAbs ≥ 16 ∧ x.natAbs < 2 then y
    else x + y
  fsub x y := x - y
  fmul x y := (x * y).tdiv 16
  fdiv x y := if y = 0 then 0 else (x * 16).tdiv y
  fneg x   := -x
  fma x y z := (x * y + z * 16).tdiv 16

/-- Explicit counterexample witnessing non-associativity of `fadd`:
    `fadd (fadd 1 16) (-16) = 0 ≠ 1 = fadd 1 (fadd 16 (-16))`. -/
theorem ieee_fadd_not_assoc :
    ∃ a b c : Int,
      ieeeCounterModel.fadd (ieeeCounterModel.fadd a b) c ≠
      ieeeCounterModel.fadd a (ieeeCounterModel.fadd b c) := by
  refine ⟨1, 16, -16, ?_⟩
  decide

/-- Explicit counterexample witnessing non-associativity of `fmul`:
    `fmul (fmul 5 5) 32 = 2 ≠ 3 = fmul 5 (fmul 5 32)`. -/
theorem ieee_fmul_not_assoc :
    ∃ a b c : Int,
      ieeeCounterModel.fmul (ieeeCounterModel.fmul a b) c ≠
      ieeeCounterModel.fmul a (ieeeCounterModel.fmul b c) := by
  refine ⟨5, 5, 32, ?_⟩
  decide

/-- Explicit counterexample witnessing strict non-contraction:
    single-rounding `fma 5 5 (-2) = 0` differs from two-rounding
    `fadd (fmul 5 5) (-2) = -1` due to catastrophic cancellation. -/
theorem ieee_fma_ne_two_round :
    ∃ a b c : Int,
      ieeeCounterModel.fma a b c ≠ mulAddTwoRound ieeeCounterModel a b c := by
  refine ⟨5, 5, -2, ?_⟩
  decide

/-- Negative control: implicit FMA contraction (using `.approx` when strict
    IEEE-754 semantics are required) is unsound on every lane of a 4-wide vector. -/
theorem implicit_contraction_unsound_without_approx :
    ∃ (ops : FloatOp Int) (e : SlpExpr Int) (venv : Nat → Vec4 Int),
      ∀ k : Lane,
        (evalExprVec4 ops .approx venv e).get k ≠
        evalExprScalar ops .strict (laneEnv venv k) e := by
  let e : SlpExpr Int := .mulAdd (.var 0) (.var 1) (.var 2)
  let venv : Nat → Vec4 Int := fun id =>
    match id with
    | 0 => Vec4.splat 5
    | 1 => Vec4.splat 5
    | _ => Vec4.splat (-2)
  refine ⟨ieeeCounterModel, e, venv, ?_⟩
  intro k
  rw [slp_expr_vec4_lane_exact]
  have h0 : laneEnv venv k 0 = 5 := vec4_splat_get 5 k
  have h1 : laneEnv venv k 1 = 5 := vec4_splat_get 5 k
  have h2 : laneEnv venv k 2 = -2 := vec4_splat_get (-2) k
  simp only [e, evalExprScalar, mulAddScalar, h0, h1, h2]
  decide

/-- Negative control: horizontal reassociation `(a + b) + c ↦ a + (b + c)` is
    unsound under strict IEEE-754 semantics. -/
theorem neg_reassoc_unsound :
    ∃ (ops : FloatOp Int) (venv : Nat → Vec4 Int),
      evalExprVec4 ops .strict venv (.add (.add (.var 0) (.var 1)) (.var 2)) ≠
      evalExprVec4 ops .strict venv (.add (.var 0) (.add (.var 1) (.var 2))) := by
  let venv : Nat → Vec4 Int := fun id =>
    match id with
    | 0 => Vec4.splat 1
    | 1 => Vec4.splat 16
    | _ => Vec4.splat (-16)
  refine ⟨ieeeCounterModel, venv, ?_⟩
  decide

/-- Soundness of disabling implicit contraction without `@approx`:
    when `hasApprox = false`, `selectPolicy false = .strict`, and 4-wide lowering
    of any `mulAdd` preserves exact two-rounding scalar semantics `fadd (fmul a b) c`
    for every abstract `FloatOp α` and every lane `k`. -/
theorem strict_disabling_contraction_sound {α : Type} (ops : FloatOp α)
    (a b c : Vec4 α) (k : Lane) :
    (vmulAdd4 ops (selectPolicy false) a b c).get k =
      mulAddTwoRound ops (a.get k) (b.get k) (c.get k) := by
  simp only [selectPolicy]
  exact vmulAdd4_lane_exact ops .strict a b c k

/-- Soundness of `@approx`-gated FMA lowering:
    when `hasApprox = true`, `selectPolicy true = .approx`, and 4-wide lowering
    emits exact lane-wise `vfmadd231pd` (`ops.fma`). -/
theorem approx_gate_explicit_fma_sound {α : Type} (ops : FloatOp α)
    (a b c : Vec4 α) (k : Lane) :
    (vmulAdd4 ops (selectPolicy true) a b c).get k =
      ops.fma (a.get k) (b.get k) (c.get k) := by
  simp only [selectPolicy]
  exact vmulAdd4_lane_exact ops .approx a b c k

/-- Combined policy-gate soundness theorem for arbitrary SLP expressions. -/
theorem slp_policy_gate_sound {α : Type} (ops : FloatOp α) (hasApprox : Bool)
    (venv : Nat → Vec4 α) (e : SlpExpr α) (k : Lane) :
    (evalExprVec4 ops (selectPolicy hasApprox) venv e).get k =
      evalExprScalar ops (selectPolicy hasApprox) (laneEnv venv k) e :=
  slp_expr_vec4_lane_exact ops (selectPolicy hasApprox) venv e k

/-! ============================================================================
    Part 4: 64-Bit Bitwise / BMI2 (`popcnt`, `tzcnt`, `lzcnt`, `blsr`, `blsi`)
    ============================================================================ -/

private theorem bv_getLsbD_eq_testBit {w : Nat} (x : BitVec w) (i : Nat) :
    x.getLsbD i = x.toNat.testBit i := rfl

private theorem nat_testBit_zero_eq (n : Nat) :
    n.testBit 0 = decide (n % 2 = 1) := by
  simp [Nat.testBit]
  rfl

private theorem nat_testBit_succ_eq (n k : Nat) :
    n.testBit (k + 1) = (n / 2).testBit k := by
  rw [Nat.testBit_succ]

/-- Population count of the lowest `n` bits of a `Nat` (`x.testBit 0 .. x.testBit (n - 1)`). -/
def popcntAux (n : Nat) (x : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => popcntAux n x + (if x.testBit n then 1 else 0)

/-- Trailing zero count within a `w`-bit word, scanning from bit `i` upward. -/
def tzcntAux (fuel : Nat) (i : Nat) (x : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 => if x.testBit i then 0 else 1 + tzcntAux fuel (i + 1) x

/-- Leading zero count within a `w`-bit word, scanning downward from bit `n - 1`. -/
def lzcntAux (n : Nat) (x : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => if x.testBit n then 0 else 1 + lzcntAux n x

/-- 64-bit `POPCNT` instruction semantics on `BitVec 64`. -/
def popcnt64 (x : BitVec 64) : Nat := popcntAux 64 x.toNat

/-- 64-bit `TZCNT` (BMI1) instruction semantics on `BitVec 64`. -/
def tzcnt64 (x : BitVec 64) : Nat := tzcntAux 64 0 x.toNat

/-- 64-bit `LZCNT` (ABM/BMI) instruction semantics on `BitVec 64`. -/
def lzcnt64 (x : BitVec 64) : Nat := lzcntAux 64 x.toNat

/-- 64-bit `BLSR` (BMI1): reset lowest set bit (`x &&& (x - 1)`). -/
def blsr64 (x : BitVec 64) : BitVec 64 := x &&& (x - 1)

/-- 64-bit `BLSI` (BMI1): isolate lowest set bit (`x &&& (-x)`). -/
def blsi64 (x : BitVec 64) : BitVec 64 := x &&& (-x)

-- ----------------------------------------------------------------------------
-- Section 4A: `popcntAux` & `popcnt64` General Identities
-- ----------------------------------------------------------------------------

theorem popcntAux_zero (n : Nat) : popcntAux n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popcntAux, ih]

theorem popcntAux_le (n x : Nat) : popcntAux n x ≤ n := by
  induction n with
  | zero => simp [popcntAux]
  | succ n ih =>
    simp only [popcntAux]
    split <;> omega

theorem popcntAux_congr (n x y : Nat) (h : ∀ j < n, x.testBit j = y.testBit j) :
    popcntAux n x = popcntAux n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcntAux]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem popcntAux_eq_zero_iff (n x : Nat) :
    popcntAux n x = 0 ↔ ∀ j < n, x.testBit j = false := by
  induction n with
  | zero =>
    simp [popcntAux]
  | succ n ih =>
    constructor
    · intro h j hj
      simp only [popcntAux] at h
      have h1 : popcntAux n x = 0 := by split at h <;> omega
      have h2 : x.testBit n = false := by
        cases hb : x.testBit n
        · rfl
        · rw [hb] at h; simp at h
      by_cases hlt : j < n
      · exact (ih.mp h1) j hlt
      · have heq : j = n := by omega
        subst heq; exact h2
    · intro h
      simp only [popcntAux]
      rw [ih.mpr (fun j hj => h j (by omega)), h n (by omega)]
      rfl

/-- Flipping a single bit at index `k < n` from `true` to `false` decreases `popcntAux` by 1. -/
theorem popcntAux_clear_bit (n x y k : Nat) (hk : k < n)
    (hxk : x.testBit k = true) (hyk : y.testBit k = false)
    (hother : ∀ j < n, j ≠ k → y.testBit j = x.testBit j) :
    popcntAux n y + 1 = popcntAux n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [popcntAux]
    by_cases hnk : n = k
    · subst hnk
      have hcongr : popcntAux n y = popcntAux n x :=
        popcntAux_congr n y x (fun j hj => hother j (by omega) (by omega))
      rw [hcongr, hxk, hyk]
      simp
    · have hk' : k < n := by omega
      have hrec := ih hk' (fun j hj hne => hother j (by omega) hne)
      have hn := hother n (by omega) hnk
      rw [hn]
      split <;> omega

/-- Setting only bit `k < n` yields `popcntAux n x = 1`. -/
theorem popcntAux_single_bit (n x k : Nat) (hk : k < n)
    (hxk : x.testBit k = true)
    (hother : ∀ j < n, j ≠ k → x.testBit j = false) :
    popcntAux n x = 1 := by
  have h := popcntAux_clear_bit n x 0 k hk hxk (by simp)
    (fun j hj hne => by simp [hother j hj hne])
  rw [popcntAux_zero] at h
  omega

theorem popcntAux_or_add_and (n x y : Nat) :
    popcntAux n (x ||| y) + popcntAux n (x &&& y) = popcntAux n x + popcntAux n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcntAux, Nat.testBit_or, Nat.testBit_and]
    cases x.testBit n <;> cases y.testBit n <;> simp <;> omega

theorem popcntAux_complement (n x y : Nat)
    (hcomp : ∀ j < n, y.testBit j = !(x.testBit j)) :
    popcntAux n y + popcntAux n x = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [popcntAux]
    have hrec := ih (fun j hj => hcomp j (by omega))
    rw [hcomp n (by omega)]
    cases x.testBit n <;> simp <;> omega

theorem popcnt64_zero : popcnt64 0 = 0 := popcntAux_zero 64

theorem popcnt64_le_64 (x : BitVec 64) : popcnt64 x ≤ 64 := popcntAux_le 64 x.toNat

theorem popcnt64_eq_zero_iff (x : BitVec 64) : popcnt64 x = 0 ↔ x = 0 := by
  rw [popcnt64, popcntAux_eq_zero_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bv_getLsbD_eq_testBit, bv_getLsbD_eq_testBit]
    simp [h i hi]
  · intro h j _
    subst h
    simp

theorem popcnt64_or_add_and (x y : BitVec 64) :
    popcnt64 (x ||| y) + popcnt64 (x &&& y) = popcnt64 x + popcnt64 y := by
  simp only [popcnt64, BitVec.toNat_or, BitVec.toNat_and]
  exact popcntAux_or_add_and 64 x.toNat y.toNat

theorem popcnt64_complement (x : BitVec 64) :
    popcnt64 (~~~x) + popcnt64 x = 64 := by
  apply popcntAux_complement
  intro j hj
  rw [← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit, BitVec.getLsbD_not]
  simp [hj]

-- ----------------------------------------------------------------------------
-- Section 4B: `tzcntAux` & `tzcnt64` Specification and Power-of-Two Identity
-- ----------------------------------------------------------------------------

theorem tzcntAux_le (fuel i x : Nat) : tzcntAux fuel i x ≤ fuel := by
  induction fuel generalizing i with
  | zero => simp [tzcntAux]
  | succ fuel ih =>
    simp only [tzcntAux]
    split
    · omega
    · have := ih (i + 1); omega

theorem tzcntAux_zero (fuel i : Nat) : tzcntAux fuel i 0 = fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    simp only [tzcntAux, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, ih]
    omega

theorem tzcntAux_eq_fuel_iff (fuel i x : Nat) :
    tzcntAux fuel i x = fuel ↔ ∀ d < fuel, x.testBit (i + d) = false := by
  induction fuel generalizing i with
  | zero => simp [tzcntAux]
  | succ fuel ih =>
    simp only [tzcntAux]
    cases hb : x.testBit i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h d hd
        have h' : tzcntAux fuel (i + 1) x = fuel := by omega
        cases d with
        | zero => simpa using hb
        | succ d =>
          have := (ih (i + 1)).mp h' d (by omega)
          have heq : i + (d + 1) = i + 1 + d := by omega
          rw [heq]; exact this
      · intro h
        have h' : tzcntAux fuel (i + 1) x = fuel := by
          apply (ih (i + 1)).mpr
          intro d hd
          have heq : i + 1 + d = i + (d + 1) := by omega
          rw [heq]; exact h (d + 1) (by omega)
        omega
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h
        have h0 := h 0 (by omega)
        simp [hb] at h0

theorem tzcntAux_spec_false (fuel i x : Nat) (d : Nat) (hd : d < tzcntAux fuel i x) :
    x.testBit (i + d) = false := by
  induction fuel generalizing i d with
  | zero => simp [tzcntAux] at hd
  | succ fuel ih =>
    simp only [tzcntAux] at hd
    cases hb : x.testBit i
    · rw [hb] at hd
      simp only [Bool.false_eq_true, ↓reduceIte] at hd
      cases d with
      | zero => simpa using hb
      | succ d =>
        have hrec := ih (i + 1) d (by omega)
        have heq : i + (d + 1) = i + 1 + d := by omega
        rw [heq]; exact hrec
    · rw [hb] at hd
      simp only [↓reduceIte] at hd
      omega

theorem tzcntAux_spec_true (fuel i x : Nat) (hlt : tzcntAux fuel i x < fuel) :
    x.testBit (i + tzcntAux fuel i x) = true := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    simp only [tzcntAux] at hlt ⊢
    cases hb : x.testBit i
    · rw [hb] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have hrec := ih (i + 1) (by omega)
      have heq : i + (1 + tzcntAux fuel (i + 1) x) = i + 1 + tzcntAux fuel (i + 1) x := by omega
      rw [heq]; exact hrec
    · simp only [↓reduceIte]
      simpa using hb

theorem tzcntAux_eq_of_first_bit (fuel i x d : Nat) (hd : d < fuel)
    (ht : x.testBit (i + d) = true)
    (hf : ∀ j < d, x.testBit (i + j) = false) :
    tzcntAux fuel i x = d := by
  induction d generalizing fuel i with
  | zero =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [tzcntAux]
      have ht' : x.testBit i = true := by simpa using ht
      simp [ht']
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [tzcntAux]
      have h0 : x.testBit i = false := by simpa using hf 0 (by omega)
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      have ht' : x.testBit (i + 1 + d) = true := by
        have heq : i + 1 + d = i + (d + 1) := by omega
        rw [heq]; exact ht
      have hf' : ∀ j < d, x.testBit (i + 1 + j) = false := by
        intro j hj
        have heq : i + 1 + j = i + (j + 1) := by omega
        rw [heq]; exact hf (j + 1) (by omega)
      have hrec := ih fuel (i + 1) (by omega) ht' hf'
      omega

theorem tzcnt64_zero : tzcnt64 0 = 64 := tzcntAux_zero 64 0

theorem tzcnt64_le_64 (x : BitVec 64) : tzcnt64 x ≤ 64 := tzcntAux_le 64 0 x.toNat

theorem tzcnt64_lt_64_iff (x : BitVec 64) : tzcnt64 x < 64 ↔ x ≠ 0 := by
  have hle := tzcnt64_le_64 x
  constructor
  · intro hlt hzero
    subst hzero
    rw [tzcnt64_zero] at hlt
    omega
  · intro hne
    rcases Nat.lt_or_ge (tzcnt64 x) 64 with hlt | hge
    · exact hlt
    · exfalso
      have heq : tzcnt64 x = 64 := by omega
      have hall := (tzcntAux_eq_fuel_iff 64 0 x.toNat).mp heq
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bv_getLsbD_eq_testBit, bv_getLsbD_eq_testBit]
      simpa using hall i hi

theorem tzcnt64_spec_true (x : BitVec 64) (hx : x ≠ 0) :
    x.getLsbD (tzcnt64 x) = true := by
  rw [bv_getLsbD_eq_testBit]
  have hlt := (tzcnt64_lt_64_iff x).mpr hx
  simpa [tzcnt64] using tzcntAux_spec_true 64 0 x.toNat hlt

theorem tzcnt64_spec_false (x : BitVec 64) (j : Nat) (hj : j < tzcnt64 x) :
    x.getLsbD j = false := by
  rw [bv_getLsbD_eq_testBit]
  simpa [tzcnt64] using tzcntAux_spec_false 64 0 x.toNat j hj

/-- BMI2/BMI1 `TZCNT` power-of-two identity: `tzcnt64 ((1 : BitVec 64) <<< k) = k` for `k < 64`. -/
theorem tzcnt64_pow2 (k : Nat) (hk : k < 64) :
    tzcnt64 ((1 : BitVec 64) <<< k) = k := by
  unfold tzcnt64
  apply tzcntAux_eq_of_first_bit 64 0 ((1 : BitVec 64) <<< k).toNat k hk
  · simp only [Nat.zero_add]
    rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    simp [hk]
  · intro j hj
    simp only [Nat.zero_add]
    rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    have : ¬ (k ≤ j) := by omega
    simp [this]

-- ----------------------------------------------------------------------------
-- Section 4C: `lzcntAux` & `lzcnt64` Specification and Power-of-Two Identity
-- ----------------------------------------------------------------------------

theorem lzcntAux_le (n x : Nat) : lzcntAux n x ≤ n := by
  induction n with
  | zero => simp [lzcntAux]
  | succ n ih =>
    simp only [lzcntAux]
    split <;> omega

theorem lzcntAux_zero (n : Nat) : lzcntAux n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lzcntAux, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, ih]
    omega

theorem lzcntAux_eq_n_iff (n x : Nat) :
    lzcntAux n x = n ↔ ∀ j < n, x.testBit j = false := by
  induction n with
  | zero => simp [lzcntAux]
  | succ n ih =>
    simp only [lzcntAux]
    cases hb : x.testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h j hj
        have h' : lzcntAux n x = n := by omega
        by_cases hlt : j < n
        · exact ih.mp h' j hlt
        · have heq : j = n := by omega
          subst heq; exact hb
      · intro h
        have h' : lzcntAux n x = n := ih.mpr (fun j hj => h j (by omega))
        omega
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h
        have hn := h n (by omega)
        simp [hb] at hn

theorem lzcntAux_spec_false (n x d : Nat) (hd : d < lzcntAux n x) :
    x.testBit (n - 1 - d) = false := by
  induction n generalizing d with
  | zero => simp [lzcntAux] at hd
  | succ n ih =>
    simp only [lzcntAux] at hd
    cases hb : x.testBit n
    · rw [hb] at hd
      simp only [Bool.false_eq_true, ↓reduceIte] at hd
      cases d with
      | zero => simpa using hb
      | succ d =>
        have hrec := ih d (by omega)
        have heq : n + 1 - 1 - (d + 1) = n - 1 - d := by omega
        rw [heq]; exact hrec
    · rw [hb] at hd
      simp only [↓reduceIte] at hd
      omega

theorem lzcntAux_spec_true (n x : Nat) (hlt : lzcntAux n x < n) :
    x.testBit (n - 1 - lzcntAux n x) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [lzcntAux] at hlt ⊢
    cases hb : x.testBit n
    · rw [hb] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have hrec := ih (by omega)
      have heq : n + 1 - 1 - (1 + lzcntAux n x) = n - 1 - lzcntAux n x := by omega
      rw [heq]; exact hrec
    · simp only [↓reduceIte]
      simpa using hb

theorem lzcntAux_eq_of_highest_bit (n x k : Nat) (hk : k < n)
    (ht : x.testBit k = true)
    (hf : ∀ j, k < j → j < n → x.testBit j = false) :
    lzcntAux n x = n - 1 - k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [lzcntAux]
    by_cases hkn : k = n
    · subst hkn
      simp [ht]
    · have hk' : k < n := by omega
      have hn : x.testBit n = false := hf n hk' (by omega)
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih hk' (fun j hj1 hj2 => hf j hj1 (by omega))
      omega

theorem lzcnt64_zero : lzcnt64 0 = 64 := lzcntAux_zero 64

theorem lzcnt64_le_64 (x : BitVec 64) : lzcnt64 x ≤ 64 := lzcntAux_le 64 x.toNat

theorem lzcnt64_lt_64_iff (x : BitVec 64) : lzcnt64 x < 64 ↔ x ≠ 0 := by
  have hle := lzcnt64_le_64 x
  constructor
  · intro hlt hzero
    subst hzero
    rw [lzcnt64_zero] at hlt
    omega
  · intro hne
    rcases Nat.lt_or_ge (lzcnt64 x) 64 with hlt | hge
    · exact hlt
    · exfalso
      have heq : lzcnt64 x = 64 := by omega
      have hall := (lzcntAux_eq_n_iff 64 x.toNat).mp heq
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bv_getLsbD_eq_testBit, bv_getLsbD_eq_testBit]
      simp [hall i hi]

theorem lzcnt64_spec_true (x : BitVec 64) (hx : x ≠ 0) :
    x.getLsbD (63 - lzcnt64 x) = true := by
  rw [bv_getLsbD_eq_testBit]
  have hlt := (lzcnt64_lt_64_iff x).mpr hx
  simpa [lzcnt64] using lzcntAux_spec_true 64 x.toNat hlt

theorem lzcnt64_spec_false (x : BitVec 64) (d : Nat) (hd : d < lzcnt64 x) :
    x.getLsbD (63 - d) = false := by
  rw [bv_getLsbD_eq_testBit]
  simpa [lzcnt64] using lzcntAux_spec_false 64 x.toNat d hd

/-- `LZCNT` power-of-two identity: `lzcnt64 ((1 : BitVec 64) <<< k) = 63 - k` for `k < 64`. -/
theorem lzcnt64_pow2 (k : Nat) (hk : k < 64) :
    lzcnt64 ((1 : BitVec 64) <<< k) = 63 - k := by
  unfold lzcnt64
  apply lzcntAux_eq_of_highest_bit 64 ((1 : BitVec 64) <<< k).toNat k hk
  · rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    simp [hk]
  · intro j hkj hj64
    rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    have hsub : j - k ≠ 0 := by omega
    simp [hj64, BitVec.getLsbD_one, hsub]

-- ----------------------------------------------------------------------------
-- Section 4D: `BLSR` (`x &&& (x - 1)`), `BLSI` (`x &&& (-x)`), & `POPCNT` Identity
-- ----------------------------------------------------------------------------

/-- Arithmetic bit-borrow lemma for `n - 1`: if bit `k` is the lowest set bit of `n`
    (i.e. `n.testBit k = true` and `∀ j < k, n.testBit j = false`), then subtracting `1`:
    - flips bits `0 .. k - 1` from `0` to `1`,
    - flips bit `k` from `1` to `0`, and
    - leaves all bits `j > k` unchanged. -/
private theorem nat_sub_one_testBit (n k : Nat)
    (ht : n.testBit k = true)
    (hf : ∀ j < k, n.testBit j = false) :
    (n - 1).testBit k = false ∧
    (∀ j < k, (n - 1).testBit j = true) ∧
    (∀ j, k < j → (n - 1).testBit j = n.testBit j) := by
  induction k generalizing n with
  | zero =>
    rw [nat_testBit_zero_eq] at ht
    have hmod : n % 2 = 1 := of_decide_eq_true ht
    have hpos : n ≥ 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [nat_testBit_zero_eq]
      have : (n - 1) % 2 = 0 := by omega
      simp [this]
    · intro j hj; omega
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [nat_testBit_succ_eq, nat_testBit_succ_eq]
        have hdiv : (n - 1) / 2 = n / 2 := by omega
        rw [hdiv]
  | succ k ih =>
    have h0 : n.testBit 0 = false := hf 0 (by omega)
    rw [nat_testBit_zero_eq] at h0
    have hmod : n % 2 = 0 := by
      have hne : ¬ (n % 2 = 1) := of_decide_eq_false h0
      omega
    have hht : (n / 2).testBit k = true := by
      rw [← nat_testBit_succ_eq]; exact ht
    have hhf : ∀ j < k, (n / 2).testBit j = false := by
      intro j hj
      rw [← nat_testBit_succ_eq]
      exact hf (j + 1) (by omega)
    have hdiv_pos : n / 2 ≥ 1 := by
      rcases Nat.eq_zero_or_pos (n / 2) with hzero | hpos
      · exfalso; rw [hzero] at hht; simp at hht
      · exact hpos
    have hdiv_sub : (n - 1) / 2 = n / 2 - 1 := by omega
    have hmod_sub : (n - 1) % 2 = 1 := by omega
    rcases ih (n / 2) hht hhf with ⟨ih_k, ih_lt, ih_gt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [nat_testBit_succ_eq, hdiv_sub]; exact ih_k
    · intro j hj
      cases j with
      | zero =>
        rw [nat_testBit_zero_eq, hmod_sub]; rfl
      | succ j =>
        rw [nat_testBit_succ_eq, hdiv_sub]
        exact ih_lt j (by omega)
    · intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [nat_testBit_succ_eq, nat_testBit_succ_eq, hdiv_sub]
        exact ih_gt j (by omega)

/-- Bitwise specification of `blsr64 x = x &&& (x - 1)` for `x ≠ 0`:
    clears bit `tzcnt64 x` and leaves every other bit `j < 64` identical to `x`. -/
theorem blsr64_bit_spec (x : BitVec 64) (hx : x ≠ 0) :
    (blsr64 x).getLsbD (tzcnt64 x) = false ∧
    (∀ j < 64, j ≠ tzcnt64 x → (blsr64 x).getLsbD j = x.getLsbD j) := by
  have hk_lt : tzcnt64 x < 64 := (tzcnt64_lt_64_iff x).mpr hx
  have ht : x.toNat.testBit (tzcnt64 x) = true := by
    rw [← bv_getLsbD_eq_testBit]; exact tzcnt64_spec_true x hx
  have hf : ∀ j < tzcnt64 x, x.toNat.testBit j = false := by
    intro j hj
    rw [← bv_getLsbD_eq_testBit]; exact tzcnt64_spec_false x j hj
  have hx_pos : x.toNat ≥ 1 := by
    rcases Nat.eq_zero_or_pos x.toNat with hz | hpos
    · exfalso; exact hx (BitVec.eq_of_toNat_eq hz)
    · exact hpos
  have hsub_toNat : (x - 1).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hx_lt : x.toNat < 2 ^ 64 := x.isLt
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    omega
  rcases nat_sub_one_testBit x.toNat (tzcnt64 x) ht hf with ⟨hsub_k, _, hsub_gt⟩
  constructor
  · simp only [blsr64, BitVec.getLsbD_and]
    rw [bv_getLsbD_eq_testBit (x - 1), hsub_toNat, hsub_k]
    simp
  · intro j hj hne
    simp only [blsr64, BitVec.getLsbD_and]
    by_cases hlt : j < tzcnt64 x
    · have hxj : x.getLsbD j = false := tzcnt64_spec_false x j hlt
      simp [hxj]
    · have hgt : tzcnt64 x < j := by omega
      rw [bv_getLsbD_eq_testBit (x - 1), hsub_toNat, hsub_gt j hgt,
          ← bv_getLsbD_eq_testBit]
      cases x.getLsbD j <;> rfl

/-- Brian Kernighan / BMI1 `BLSR` population-count identity on `BitVec 64`:
    for every non-zero `x : BitVec 64`, `popcnt64 (x &&& (x - 1)) + 1 = popcnt64 x`. -/
theorem popcnt64_blsr_succ (x : BitVec 64) (hx : x ≠ 0) :
    popcnt64 (x &&& (x - 1)) + 1 = popcnt64 x := by
  have hk_lt : tzcnt64 x < 64 := (tzcnt64_lt_64_iff x).mpr hx
  have ht : x.toNat.testBit (tzcnt64 x) = true := by
    rw [← bv_getLsbD_eq_testBit]; exact tzcnt64_spec_true x hx
  rcases blsr64_bit_spec x hx with ⟨hclear, hother⟩
  apply popcntAux_clear_bit 64 x.toNat (x &&& (x - 1)).toNat (tzcnt64 x) hk_lt ht
  · rw [← bv_getLsbD_eq_testBit]; exact hclear
  · intro j hj hne
    rw [← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
    exact hother j hj hne

/-- Bitwise identity for BMI1 `BLSI` (`x &&& (-x)`): isolates the lowest set bit,
    equaling `(1 : BitVec 64) <<< tzcnt64 x` for every non-zero `x`. -/
theorem blsi64_eq_pow2_tzcnt (x : BitVec 64) (hx : x ≠ 0) :
    blsi64 x = (1 : BitVec 64) <<< tzcnt64 x := by
  have hk_lt : tzcnt64 x < 64 := (tzcnt64_lt_64_iff x).mpr hx
  have ht : x.toNat.testBit (tzcnt64 x) = true := by
    rw [← bv_getLsbD_eq_testBit]; exact tzcnt64_spec_true x hx
  have hf : ∀ j < tzcnt64 x, x.toNat.testBit j = false := by
    intro j hj
    rw [← bv_getLsbD_eq_testBit]; exact tzcnt64_spec_false x j hj
  have hx_pos : x.toNat ≥ 1 := by
    rcases Nat.eq_zero_or_pos x.toNat with hz | hpos
    · exfalso; exact hx (BitVec.eq_of_toNat_eq hz)
    · exact hpos
  have hsub_toNat : (x - 1).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hx_lt : x.toNat < 2 ^ 64 := x.isLt
    have h1 : (1 : BitVec 64).toNat = 1 := rfl
    rw [h1]
    omega
  have hneg_eq : -x = ~~~(x - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_neg, BitVec.toNat_not, hsub_toNat]
    have hx_lt : x.toNat < 2 ^ 64 := x.isLt
    omega
  rcases nat_sub_one_testBit x.toNat (tzcnt64 x) ht hf with ⟨hsub_k, _, hsub_gt⟩
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [blsi64, hneg_eq, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hjk : j = tzcnt64 x
  · subst hjk
    rw [tzcnt64_spec_true x hx, bv_getLsbD_eq_testBit (x - 1), hsub_toNat, hsub_k]
    simp
  · by_cases hlt : j < tzcnt64 x
    · have hxj : x.getLsbD j = false := tzcnt64_spec_false x j hlt
      have hnotle : ¬ (tzcnt64 x ≤ j) := by omega
      simp [hxj, hnotle]
    · have hgt : tzcnt64 x < j := by omega
      have hsub_ne : j - tzcnt64 x ≠ 0 := by omega
      rw [bv_getLsbD_eq_testBit (x - 1), hsub_toNat, hsub_gt j hgt,
          ← bv_getLsbD_eq_testBit]
      simp [BitVec.getLsbD_one, hsub_ne]

/-- BMI1 `BLSI` always has population count `1` for non-zero `x`. -/
theorem popcnt64_blsi_eq_one (x : BitVec 64) (hx : x ≠ 0) :
    popcnt64 (blsi64 x) = 1 := by
  rw [blsi64_eq_pow2_tzcnt x hx]
  have hk_lt : tzcnt64 x < 64 := (tzcnt64_lt_64_iff x).mpr hx
  apply popcntAux_single_bit 64 ((1 : BitVec 64) <<< tzcnt64 x).toNat (tzcnt64 x) hk_lt
  · rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    simp [hk_lt]
  · intro j hj hne
    rw [← bv_getLsbD_eq_testBit, BitVec.getLsbD_shiftLeft]
    by_cases hle : tzcnt64 x ≤ j
    · have hsub : j - tzcnt64 x ≠ 0 := by omega
      simp [hj, BitVec.getLsbD_one, hsub]
    · simp [hle]

-- ----------------------------------------------------------------------------
-- Section 4E: `UInt64` Surface Lifting (`popcnt`, `tzcnt`, `lzcnt`)
-- ----------------------------------------------------------------------------

/-- 64-bit `popcnt` on `UInt64`. -/
def popcntU64 (x : UInt64) : Nat := popcnt64 x.toBitVec

/-- 64-bit `tzcnt` on `UInt64`. -/
def tzcntU64 (x : UInt64) : Nat := tzcnt64 x.toBitVec

/-- 64-bit `lzcnt` on `UInt64`. -/
def lzcntU64 (x : UInt64) : Nat := lzcnt64 x.toBitVec

private theorem u64_shiftLeft_one_toBitVec (k : UInt64) (hk : k.toNat < 64) :
    ((1 : UInt64) <<< k).toBitVec = (1 : BitVec 64) <<< k.toNat := by
  rw [UInt64.toBitVec_shiftLeft]
  have h1 : (1 : UInt64).toBitVec = (1 : BitVec 64) := rfl
  rw [h1]
  have hmod : (k.toBitVec % (64 : BitVec 64)).toNat = k.toNat := by
    rw [BitVec.toNat_umod]
    have h64 : (64 : BitVec 64).toNat = 64 := rfl
    rw [h64]
    exact Nat.mod_eq_of_lt hk
  change (1 : BitVec 64) <<< (k.toBitVec % (64 : BitVec 64)).toNat = (1 : BitVec 64) <<< k.toNat
  rw [hmod]

/-- `UInt64` identity: `tzcntU64 ((1 : UInt64) <<< k) = k.toNat` for `k.toNat < 64`. -/
theorem u64_tzcnt_pow2 (k : UInt64) (hk : k.toNat < 64) :
    tzcntU64 ((1 : UInt64) <<< k) = k.toNat := by
  unfold tzcntU64
  rw [u64_shiftLeft_one_toBitVec k hk]
  exact tzcnt64_pow2 k.toNat hk

/-- `UInt64` identity: `lzcntU64 ((1 : UInt64) <<< k) = 63 - k.toNat` for `k.toNat < 64`. -/
theorem u64_lzcnt_pow2 (k : UInt64) (hk : k.toNat < 64) :
    lzcntU64 ((1 : UInt64) <<< k) = 63 - k.toNat := by
  unfold lzcntU64
  rw [u64_shiftLeft_one_toBitVec k hk]
  exact lzcnt64_pow2 k.toNat hk

/-- `UInt64` identity: `popcntU64 (x &&& (x - 1)) + 1 = popcntU64 x` for `x ≠ 0`. -/
theorem u64_popcnt_blsr_succ (x : UInt64) (hx : x ≠ 0) :
    popcntU64 (x &&& (x - 1)) + 1 = popcntU64 x := by
  unfold popcntU64
  rw [UInt64.toBitVec_and, UInt64.toBitVec_sub]
  have h1 : (1 : UInt64).toBitVec = (1 : BitVec 64) := rfl
  rw [h1]
  apply popcnt64_blsr_succ x.toBitVec
  intro hzero
  apply hx
  exact UInt64.eq_of_toBitVec_eq hzero

/-! ============================================================================
    Part 5: Executable Kernel Witness Checks (`by decide`, Zero `native_decide`)
    ============================================================================ -/

theorem witness_strict_vs_approx_fma :
    ieeeCounterModel.fma 5 5 (-2) = 0 ∧
    mulAddTwoRound ieeeCounterModel 5 5 (-2) = -1 := by decide

theorem witness_fadd_non_assoc :
    ieeeCounterModel.fadd (ieeeCounterModel.fadd 1 16) (-16) = 0 ∧
    ieeeCounterModel.fadd 1 (ieeeCounterModel.fadd 16 (-16)) = 1 := by decide

theorem witness_fmul_non_assoc :
    ieeeCounterModel.fmul (ieeeCounterModel.fmul 5 5) 32 = 2 ∧
    ieeeCounterModel.fmul 5 (ieeeCounterModel.fmul 5 32) = 3 := by decide

theorem witness_bmi2_concrete :
    tzcntU64 ((1 : UInt64) <<< 0) = 0 ∧
    tzcntU64 ((1 : UInt64) <<< 37) = 37 ∧
    tzcntU64 ((1 : UInt64) <<< 63) = 63 ∧
    lzcntU64 ((1 : UInt64) <<< 0) = 63 ∧
    lzcntU64 ((1 : UInt64) <<< 37) = 26 ∧
    lzcntU64 ((1 : UInt64) <<< 63) = 0 ∧
    popcntU64 (0xF0F0_0000_0000_0001 : UInt64) = 9 ∧
    popcntU64 ((0xF0F0_0000_0000_0001 : UInt64) &&& ((0xF0F0_0000_0000_0001 : UInt64) - 1)) = 8 := by
  decide

/-! ============================================================================
    Part 6: Kernel Axiom Footprint Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.slp_expr_vec4_lane_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.slp_expr_vec4_lane_exact

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.slp_vec4_lane_noninterference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.slp_vec4_lane_noninterference

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.slp_prog_vec4_lane_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.slp_prog_vec4_lane_exact

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.slp_mem_kernel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.slp_mem_kernel_sound

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.ieee_fadd_not_assoc' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.ieee_fadd_not_assoc

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.ieee_fmul_not_assoc' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.ieee_fmul_not_assoc

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.ieee_fma_ne_two_round' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.ieee_fma_ne_two_round

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.implicit_contraction_unsound_without_approx' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.implicit_contraction_unsound_without_approx

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.strict_disabling_contraction_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.strict_disabling_contraction_sound

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.slp_policy_gate_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.slp_policy_gate_sound

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.tzcnt64_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.tzcnt64_pow2

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.lzcnt64_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.lzcnt64_pow2

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.popcnt64_blsr_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.popcnt64_blsr_succ

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.blsi64_eq_pow2_tzcnt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.blsi64_eq_pow2_tzcnt

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.popcnt64_blsi_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.popcnt64_blsi_eq_one

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.u64_tzcnt_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.u64_tzcnt_pow2

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.u64_lzcnt_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.u64_lzcnt_pow2

/-- info: 'ZedVerify.Avx2Bmi2CodegenSound.u64_popcnt_blsr_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.Avx2Bmi2CodegenSound.u64_popcnt_blsr_succ

end ZedVerify.Avx2Bmi2CodegenSound
