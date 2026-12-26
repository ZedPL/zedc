/-
  Zero-Trust Lean 4.36.0 Formalization:
  Stage1 ABI Secret Register Mask Propagation Across Mixed int/f64 Params (L8)
  and Explicit `@declassify` Boundary Soundness (L10)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Stage1L8L10SecretAbiDeclassifySound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/check_ext.zed (`compute_secret_arg_masks`, `collect_fn_params_ext`)
    - zed/selfhost/stage1_driver/static_taint_pure_ext2.zed (`expr_is_declassify`, `join_taint`)
    - zed/lib/crypto/ct_bytes.zed (`@declassify declassify`)
    - zed/backend/x64_full/ir.zed (`SYSV_GPR_ARG`, `ra_sysv_gpr_arg`)
    - zed/selfhost/stage1_driver/tests/audit_claude_l8_l10_secret_abi_declassify_rtg_tests.zed

  Pure constructive Lean 4 core only (zero Mathlib, zero trust escapes).
  Verified with `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.
-/

namespace ZedVerify.Stage1L8L10SecretAbiDeclassifySound

/-! ============================================================================
    Part 1: Two-Point Security Lattice & Bitmask Primitives
    ============================================================================ -/

/-- Two-point information-flow security lattice (`pub ⊑ sec`, corresponding to
    `#public ⊑ #secret` in Zed Stage1). -/
inductive SecLevel where
  | pub
  | sec
  deriving DecidableEq, Repr

namespace SecLevel

/-- Least upper bound (join) on the two-point security lattice. -/
def join : SecLevel → SecLevel → SecLevel
  | .pub, .pub => .pub
  | _, _ => .sec

/-- Partial order (`a ⊑ b`) as a computable `Bool`. -/
def le : SecLevel → SecLevel → Bool
  | .pub, _ => true
  | .sec, .sec => true
  | .sec, .pub => false

theorem join_comm (a b : SecLevel) : join a b = join b a := by
  cases a <;> cases b <;> rfl

theorem join_assoc (a b c : SecLevel) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem join_idem (a : SecLevel) : join a a = a := by
  cases a <;> rfl

theorem join_pub_left (a : SecLevel) : join .pub a = a := by
  cases a <;> rfl

theorem join_pub_right (a : SecLevel) : join a .pub = a := by
  cases a <;> rfl

theorem join_eq_pub_iff {a b : SecLevel} : join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [join]

theorem le_refl (a : SecLevel) : le a a = true := by
  cases a <;> rfl

theorem le_trans {a b c : SecLevel} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [le]

theorem le_antisymm {a b : SecLevel} (hab : le a b = true) (hba : le b a = true) :
    a = b := by
  cases a <;> cases b <;> simp_all [le]

theorem join_lub {a b c : SecLevel} (ha : le a c = true) (hb : le b c = true) :
    le (join a b) c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [join, le]

end SecLevel

/-- Sets bit `r` in a `Nat` bitmask (`mask ||| (1 <<< r)`), matching Stage1 `bitOr(mask, shl(1, r))`. -/
def setBit (mask r : Nat) : Nat :=
  mask ||| (1 <<< r)

/-- Clears bit `r` in a `Nat` bitmask when scrubbing a register (`mask &&& (mask ^^^ (1 <<< r))`). -/
def clearBit (mask r : Nat) : Nat :=
  mask &&& (mask ^^^ (1 <<< r))

/-- Tests whether bit `r` is set in `mask`. -/
def hasBit (mask r : Nat) : Bool :=
  mask.testBit r

/-- Converts a bitmask bit into a `SecLevel`. -/
def bitSec (mask r : Nat) : SecLevel :=
  if hasBit mask r then .sec else .pub

theorem hasBit_zero (r : Nat) : hasBit 0 r = false := by
  simp [hasBit]

theorem testBit_one_shiftLeft (r k : Nat) : (1 <<< r).testBit k = decide (r = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem hasBit_setBit (mask r k : Nat) :
    hasBit (setBit mask r) k = (hasBit mask k || decide (r = k)) := by
  simp only [hasBit, setBit, Nat.testBit_or, testBit_one_shiftLeft]

theorem hasBit_setBit_same (mask r : Nat) : hasBit (setBit mask r) r = true := by
  simp [hasBit_setBit]

theorem hasBit_setBit_ne (mask r k : Nat) (hne : r ≠ k) :
    hasBit (setBit mask r) k = hasBit mask k := by
  simp [hasBit_setBit, hne]

theorem hasBit_setBit_mono (mask r k : Nat) (h : hasBit mask k = true) :
    hasBit (setBit mask r) k = true := by
  simp [hasBit_setBit, h]

theorem hasBit_setBit_iff (mask r k : Nat) :
    hasBit (setBit mask r) k = true ↔ hasBit mask k = true ∨ r = k := by
  rw [hasBit_setBit, Bool.or_eq_true, decide_eq_true_eq]

theorem hasBit_clearBit_same (mask r : Nat) : hasBit (clearBit mask r) r = false := by
  simp only [hasBit, clearBit, Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft,
    decide_true]
  cases mask.testBit r <;> rfl

theorem hasBit_clearBit_ne (mask r k : Nat) (hne : r ≠ k) :
    hasBit (clearBit mask r) k = hasBit mask k := by
  simp only [hasBit, clearBit, Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft,
    decide_eq_false hne]
  cases mask.testBit k <;> rfl

theorem bitSec_eq_pub_iff (mask r : Nat) : bitSec mask r = .pub ↔ hasBit mask r = false := by
  unfold bitSec
  cases h : hasBit mask r <;> simp

theorem bitSec_eq_sec_iff (mask r : Nat) : bitSec mask r = .sec ↔ hasBit mask r = true := by
  unfold bitSec
  cases h : hasBit mask r <;> simp

/-! ============================================================================
    Part 2: L8 SysV AMD64 Separate GPR vs XMM Parameter Secret Mask Propagation
    ============================================================================ -/

/-- Parameter ABI classification in Stage1 (`check_ext.compute_secret_arg_masks`):
    - `gpScalar`: 64-bit integer, bool, pointer, or struct reference (1 GPR arg register)
    - `f64Scalar`: IEEE-754 `f64` scalar (1 XMM arg register, 0 GPR registers)
    - `taggedPair`: tagged union `T | #none` or `T | #err` (2 GPR arg registers: tag + payload) -/
inductive ParamAbiKind where
  | gpScalar
  | f64Scalar
  | taggedPair
  deriving DecidableEq, Repr

/-- Typed parameter specification with ABI class and `#secret`/`#public` security label. -/
structure ParamSpec where
  kind : ParamAbiKind
  lvl : SecLevel
  deriving DecidableEq, Repr

/-- Physical SysV AMD64 GPR argument register table matching `zed/backend/x64_full/ir.zed`:
    `0 ↦ rdi (7)`, `1 ↦ rsi (6)`, `2 ↦ rdx (2)`, `3 ↦ rcx (1)`, `4 ↦ r8 (8)`, `5 ↦ r9 (9)`,
    `idx ≥ 6 ↦ none` (passed on stack). -/
def sysvGprArg : Nat → Option Nat
  | 0 => some 7
  | 1 => some 6
  | 2 => some 2
  | 3 => some 1
  | 4 => some 8
  | 5 => some 9
  | _ => none

/-- Physical SysV AMD64 XMM argument register table: `0..7 ↦ xmm0..xmm7`, `idx ≥ 8 ↦ none`. -/
def sysvXmmArg (idx : Nat) : Option Nat :=
  if idx < 8 then some idx else none

theorem sysvGprArg_lt_16 {i r : Nat} (h : sysvGprArg i = some r) : r < 16 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [sysvGprArg] at h; omega
  | n + 6 => simp [sysvGprArg] at h

theorem sysvGprArg_injective {i j r : Nat}
    (hi : sysvGprArg i = some r) (hj : sysvGprArg j = some r) : i = j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 =>
    simp [sysvGprArg] at hi hj; omega
  | n + 6, _ => simp [sysvGprArg] at hi
  | _, m + 6 => simp [sysvGprArg] at hj

theorem sysvXmmArg_lt_8 {i r : Nat} (h : sysvXmmArg i = some r) : r < 8 := by
  unfold sysvXmmArg at h
  split at h
  · injection h with hr; omega
  · cases h

theorem sysvXmmArg_injective {i j r : Nat}
    (hi : sysvXmmArg i = some r) (hj : sysvXmmArg j = some r) : i = j := by
  unfold sysvXmmArg at hi hj
  split at hi <;> split at hj
  · injection hi with h1; injection hj with h2; omega
  · cases hj
  · cases hi
  · cases hi

/-- Number of GPR argument slots consumed by one parameter kind. -/
def gpSlotsOf : ParamAbiKind → Nat
  | .gpScalar => 1
  | .f64Scalar => 0
  | .taggedPair => 2

/-- Number of XMM argument slots consumed by one parameter kind. -/
def xmmSlotsOf : ParamAbiKind → Nat
  | .f64Scalar => 1
  | .gpScalar => 0
  | .taggedPair => 0

/-- Total GPR slots consumed by a parameter list. -/
def totalGpSlots : List ParamSpec → Nat
  | [] => 0
  | p :: ps => gpSlotsOf p.kind + totalGpSlots ps

/-- Total XMM slots consumed by a parameter list. -/
def totalXmmSlots : List ParamSpec → Nat
  | [] => 0
  | p :: ps => xmmSlotsOf p.kind + totalXmmSlots ps

/-- Stateful accumulator for `compute_secret_arg_masks` in `check_ext.zed`. -/
structure AbiMaskState where
  gIdx : Nat
  xIdx : Nat
  gprMask : Nat
  xmmMask : Nat
  deriving DecidableEq, Repr

/-- Empty initial ABI accumulator (`gIdx = 0, xIdx = 0, gprMask = 0, xmmMask = 0`). -/
def AbiMaskState.empty : AbiMaskState := ⟨0, 0, 0, 0⟩

/-- Single-parameter transition mirroring `check_ext.compute_secret_arg_masks` (L8). -/
def stepAbiMask (st : AbiMaskState) (p : ParamSpec) : AbiMaskState :=
  match p.kind with
  | .f64Scalar =>
    let xm' :=
      match p.lvl, sysvXmmArg st.xIdx with
      | .sec, some xr => setBit st.xmmMask xr
      | _, _ => st.xmmMask
    { st with xIdx := st.xIdx + 1, xmmMask := xm' }
  | .taggedPair =>
    let gm1 :=
      match p.lvl, sysvGprArg st.gIdx with
      | .sec, some g0 => setBit st.gprMask g0
      | _, _ => st.gprMask
    let gm2 :=
      match p.lvl, sysvGprArg (st.gIdx + 1) with
      | .sec, some g1 => setBit gm1 g1
      | _, _ => gm1
    { st with gIdx := st.gIdx + 2, gprMask := gm2 }
  | .gpScalar =>
    let gm' :=
      match p.lvl, sysvGprArg st.gIdx with
      | .sec, some gr => setBit st.gprMask gr
      | _, _ => st.gprMask
    { st with gIdx := st.gIdx + 1, gprMask := gm' }

/-- Fold `stepAbiMask` across a parameter list from a starting state. -/
def runAbiMasks (st : AbiMaskState) (params : List ParamSpec) : AbiMaskState :=
  params.foldl stepAbiMask st

theorem runAbiMasks_nil (st : AbiMaskState) : runAbiMasks st [] = st := rfl

theorem runAbiMasks_cons (st : AbiMaskState) (p : ParamSpec) (ps : List ParamSpec) :
    runAbiMasks st (p :: ps) = runAbiMasks (stepAbiMask st p) ps := rfl

/-- Top-level L8 secret register mask computation (`init_sec_gpr`, `init_sec_xmm`). -/
def computeAbiMasks (params : List ParamSpec) : AbiMaskState :=
  runAbiMasks AbiMaskState.empty params

/-- Theorem 1 (L8 Register-Class Independence — f64 never shifts GPR index or mask). -/
theorem stepAbiMask_f64_preserves_gpr (st : AbiMaskState) (s : SecLevel) :
    (stepAbiMask st ⟨.f64Scalar, s⟩).gIdx = st.gIdx ∧
    (stepAbiMask st ⟨.f64Scalar, s⟩).gprMask = st.gprMask := by
  simp [stepAbiMask]

/-- Theorem 2 (L8 Register-Class Independence — GPR scalar/tagged never shifts XMM index or mask). -/
theorem stepAbiMask_gp_preserves_xmm (st : AbiMaskState) (k : ParamAbiKind) (s : SecLevel)
    (hk : k ≠ .f64Scalar) :
    (stepAbiMask st ⟨k, s⟩).xIdx = st.xIdx ∧
    (stepAbiMask st ⟨k, s⟩).xmmMask = st.xmmMask := by
  cases k with
  | f64Scalar => exact False.elim (hk rfl)
  | gpScalar => simp [stepAbiMask]
  | taggedPair => simp [stepAbiMask]

/-- Theorem 3 (Exact Slot Accounting): `runAbiMasks` advances `gIdx` by `totalGpSlots`
    and `xIdx` by `totalXmmSlots`. -/
theorem runAbiMasks_indices (st : AbiMaskState) (params : List ParamSpec) :
    (runAbiMasks st params).gIdx = st.gIdx + totalGpSlots params ∧
    (runAbiMasks st params).xIdx = st.xIdx + totalXmmSlots params := by
  induction params generalizing st with
  | nil => simp [runAbiMasks_nil, totalGpSlots, totalXmmSlots]
  | cons p ps ih =>
    rw [runAbiMasks_cons]
    have hstep := ih (stepAbiMask st p)
    simp only [totalGpSlots, totalXmmSlots]
    cases hk : p.kind with
    | gpScalar =>
      simp only [stepAbiMask, gpSlotsOf, xmmSlotsOf, hk, Nat.zero_add] at hstep ⊢
      exact ⟨by rw [hstep.1, Nat.add_assoc], hstep.2⟩
    | f64Scalar =>
      simp only [stepAbiMask, gpSlotsOf, xmmSlotsOf, hk, Nat.zero_add] at hstep ⊢
      exact ⟨hstep.1, by rw [hstep.2, Nat.add_assoc]⟩
    | taggedPair =>
      simp only [stepAbiMask, gpSlotsOf, xmmSlotsOf, hk, Nat.zero_add] at hstep ⊢
      exact ⟨by rw [hstep.1, Nat.add_assoc], hstep.2⟩

theorem computeAbiMasks_indices_exact (params : List ParamSpec) :
    (computeAbiMasks params).gIdx = totalGpSlots params ∧
    (computeAbiMasks params).xIdx = totalXmmSlots params := by
  have h := runAbiMasks_indices AbiMaskState.empty params
  simpa [computeAbiMasks, AbiMaskState.empty] using h

/-- Theorem 4 (Monotonicity of GPR and XMM Secret Bitmasks across Parameter Folding). -/
theorem stepAbiMask_mono_gpr (st : AbiMaskState) (p : ParamSpec) (r : Nat)
    (h : hasBit st.gprMask r = true) :
    hasBit (stepAbiMask st p).gprMask r = true := by
  cases hk : p.kind with
  | f64Scalar => simpa [stepAbiMask, hk] using h
  | gpScalar =>
    simp only [stepAbiMask, hk]
    cases p.lvl with
    | pub => exact h
    | sec =>
      cases sysvGprArg st.gIdx with
      | none => exact h
      | some gr => exact hasBit_setBit_mono st.gprMask gr r h
  | taggedPair =>
    simp only [stepAbiMask, hk]
    cases p.lvl with
    | pub => exact h
    | sec =>
      cases hg0 : sysvGprArg st.gIdx with
      | none =>
        cases hg1 : sysvGprArg (st.gIdx + 1) with
        | none => exact h
        | some g1 => exact hasBit_setBit_mono st.gprMask g1 r h
      | some g0 =>
        cases hg1 : sysvGprArg (st.gIdx + 1) with
        | none => exact hasBit_setBit_mono st.gprMask g0 r h
        | some g1 => exact hasBit_setBit_mono (setBit st.gprMask g0) g1 r (hasBit_setBit_mono st.gprMask g0 r h)

theorem stepAbiMask_mono_xmm (st : AbiMaskState) (p : ParamSpec) (r : Nat)
    (h : hasBit st.xmmMask r = true) :
    hasBit (stepAbiMask st p).xmmMask r = true := by
  cases hk : p.kind with
  | gpScalar => simpa [stepAbiMask, hk] using h
  | taggedPair => simpa [stepAbiMask, hk] using h
  | f64Scalar =>
    simp only [stepAbiMask, hk]
    cases p.lvl with
    | pub => exact h
    | sec =>
      cases sysvXmmArg st.xIdx with
      | none => exact h
      | some xr => exact hasBit_setBit_mono st.xmmMask xr r h

theorem runAbiMasks_mono_gpr (st : AbiMaskState) (params : List ParamSpec) (r : Nat)
    (h : hasBit st.gprMask r = true) :
    hasBit (runAbiMasks st params).gprMask r = true := by
  induction params generalizing st with
  | nil => exact h
  | cons p ps ih => exact ih (stepAbiMask st p) (stepAbiMask_mono_gpr st p r h)

theorem runAbiMasks_mono_xmm (st : AbiMaskState) (params : List ParamSpec) (r : Nat)
    (h : hasBit st.xmmMask r = true) :
    hasBit (runAbiMasks st params).xmmMask r = true := by
  induction params generalizing st with
  | nil => exact h
  | cons p ps ih => exact ih (stepAbiMask st p) (stepAbiMask_mono_xmm st p r h)

/-- Relational specification: parameter list `params` (starting at GPR slot `g0`)
    assigns physical GPR `r` to a `#secret` parameter. -/
def HasSecretGprAt (g0 : Nat) : List ParamSpec → Nat → Prop
  | [], _ => False
  | p :: ps, r =>
    (match p.kind with
      | .gpScalar => p.lvl = .sec ∧ sysvGprArg g0 = some r
      | .taggedPair =>
        p.lvl = .sec ∧ (sysvGprArg g0 = some r ∨ sysvGprArg (g0 + 1) = some r)
      | .f64Scalar => False) ∨
    HasSecretGprAt (g0 + gpSlotsOf p.kind) ps r

/-- Relational specification: parameter list `params` (starting at XMM slot `x0`)
    assigns physical XMM `r` to a `#secret` `f64` parameter. -/
def HasSecretXmmAt (x0 : Nat) : List ParamSpec → Nat → Prop
  | [], _ => False
  | p :: ps, r =>
    (p.kind = .f64Scalar ∧ p.lvl = .sec ∧ sysvXmmArg x0 = some r) ∨
    HasSecretXmmAt (x0 + xmmSlotsOf p.kind) ps r

/-- Theorem 5 (L8 GPR Mask Soundness & Completeness):
    Bit `r` is set in `(runAbiMasks st params).gprMask` iff it was already set in `st.gprMask`
    or some `#secret` non-`f64` parameter in `params` is assigned to physical GPR `r`. -/
theorem runAbiMasks_gpr_iff (st : AbiMaskState) (params : List ParamSpec) (r : Nat) :
    hasBit (runAbiMasks st params).gprMask r = true ↔
    hasBit st.gprMask r = true ∨ HasSecretGprAt st.gIdx params r := by
  induction params generalizing st with
  | nil => simp [runAbiMasks_nil, HasSecretGprAt]
  | cons p ps ih =>
    rw [runAbiMasks_cons, ih (stepAbiMask st p)]
    simp only [HasSecretGprAt]
    cases hk : p.kind with
    | f64Scalar =>
      simp [stepAbiMask, gpSlotsOf, hk]
    | gpScalar =>
      simp only [stepAbiMask, gpSlotsOf, hk]
      cases hsec : p.lvl with
      | pub => simp
      | sec =>
        cases harg : sysvGprArg st.gIdx with
        | none => simp
        | some gr =>
          simp only [hasBit_setBit_iff]
          constructor
          · rintro ((h0 | hEq) | hrest)
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨trivial, by rw [hEq]⟩)
            · exact Or.inr (Or.inr hrest)
          · rintro (h0 | (⟨_, hEq⟩ | hrest))
            · exact Or.inl (Or.inl h0)
            · injection hEq with hgr; exact Or.inl (Or.inr hgr)
            · exact Or.inr hrest
    | taggedPair =>
      simp only [stepAbiMask, gpSlotsOf, hk]
      cases hsec : p.lvl with
      | pub => simp
      | sec =>
        cases harg0 : sysvGprArg st.gIdx with
        | none =>
          cases harg1 : sysvGprArg (st.gIdx + 1) with
          | none => simp
          | some g1 =>
            simp only [hasBit_setBit_iff]
            constructor
            · rintro ((h0 | hEq) | hrest)
              · exact Or.inl h0
              · exact Or.inr (Or.inl ⟨trivial, Or.inr (by rw [hEq])⟩)
              · exact Or.inr (Or.inr hrest)
            · rintro (h0 | (⟨_, hEq0 | hEq1⟩ | hrest))
              · exact Or.inl (Or.inl h0)
              · cases hEq0
              · injection hEq1 with hg1; exact Or.inl (Or.inr hg1)
              · exact Or.inr hrest
        | some g0 =>
          cases harg1 : sysvGprArg (st.gIdx + 1) with
          | none =>
            simp only [hasBit_setBit_iff]
            constructor
            · rintro ((h0 | hEq) | hrest)
              · exact Or.inl h0
              · exact Or.inr (Or.inl ⟨trivial, Or.inl (by rw [hEq])⟩)
              · exact Or.inr (Or.inr hrest)
            · rintro (h0 | (⟨_, hEq0 | hEq1⟩ | hrest))
              · exact Or.inl (Or.inl h0)
              · injection hEq0 with hg0; exact Or.inl (Or.inr hg0)
              · cases hEq1
              · exact Or.inr hrest
          | some g1 =>
            simp only [hasBit_setBit_iff]
            constructor
            · rintro (((h0 | hEq0) | hEq1) | hrest)
              · exact Or.inl h0
              · exact Or.inr (Or.inl ⟨trivial, Or.inl (by rw [hEq0])⟩)
              · exact Or.inr (Or.inl ⟨trivial, Or.inr (by rw [hEq1])⟩)
              · exact Or.inr (Or.inr hrest)
            · rintro (h0 | (⟨_, hEq0 | hEq1⟩ | hrest))
              · exact Or.inl (Or.inl (Or.inl h0))
              · injection hEq0 with hg0; exact Or.inl (Or.inl (Or.inr hg0))
              · injection hEq1 with hg1; exact Or.inl (Or.inr hg1)
              · exact Or.inr hrest

/-- Theorem 6 (L8 XMM Mask Soundness & Completeness):
    Bit `r` is set in `(runAbiMasks st params).xmmMask` iff it was already set in `st.xmmMask`
    or some `#secret` `f64` parameter in `params` is assigned to physical XMM `r`. -/
theorem runAbiMasks_xmm_iff (st : AbiMaskState) (params : List ParamSpec) (r : Nat) :
    hasBit (runAbiMasks st params).xmmMask r = true ↔
    hasBit st.xmmMask r = true ∨ HasSecretXmmAt st.xIdx params r := by
  induction params generalizing st with
  | nil => simp [runAbiMasks_nil, HasSecretXmmAt]
  | cons p ps ih =>
    rw [runAbiMasks_cons, ih (stepAbiMask st p)]
    simp only [HasSecretXmmAt]
    cases hk : p.kind with
    | gpScalar => simp [stepAbiMask, xmmSlotsOf, hk]
    | taggedPair => simp [stepAbiMask, xmmSlotsOf, hk]
    | f64Scalar =>
      simp only [stepAbiMask, xmmSlotsOf, hk]
      cases hsec : p.lvl with
      | pub => simp
      | sec =>
        cases harg : sysvXmmArg st.xIdx with
        | none => simp
        | some xr =>
          simp only [hasBit_setBit_iff]
          constructor
          · rintro ((h0 | hEq) | hrest)
            · exact Or.inl h0
            · exact Or.inr (Or.inl ⟨trivial, trivial, by rw [hEq]⟩)
            · exact Or.inr (Or.inr hrest)
          · rintro (h0 | (⟨_, _, hEq⟩ | hrest))
            · exact Or.inl (Or.inl h0)
            · injection hEq with hxr; exact Or.inl (Or.inr hxr)
            · exact Or.inr hrest

theorem computeAbiMasks_gpr_sound_complete (params : List ParamSpec) (r : Nat) :
    hasBit (computeAbiMasks params).gprMask r = true ↔ HasSecretGprAt 0 params r := by
  have h := runAbiMasks_gpr_iff AbiMaskState.empty params r
  simpa [computeAbiMasks, AbiMaskState.empty, hasBit_zero] using h

theorem computeAbiMasks_xmm_sound_complete (params : List ParamSpec) (r : Nat) :
    hasBit (computeAbiMasks params).xmmMask r = true ↔ HasSecretXmmAt 0 params r := by
  have h := runAbiMasks_xmm_iff AbiMaskState.empty params r
  simpa [computeAbiMasks, AbiMaskState.empty, hasBit_zero] using h

/-- Theorem 7 (Hardware Register Bounds & Stack Spill Isolation):
    No GPR bit `≥ 16` and no XMM bit `≥ 8` is ever tainted by `computeAbiMasks`. -/
theorem hasSecretGprAt_lt_16 {g0 : Nat} {params : List ParamSpec} {r : Nat}
    (h : HasSecretGprAt g0 params r) : r < 16 := by
  induction params generalizing g0 with
  | nil => cases h
  | cons p ps ih =>
    rcases h with hhead | htail
    · cases hk : p.kind with
      | f64Scalar => simp [hk] at hhead
      | gpScalar =>
        simp only [hk] at hhead
        exact sysvGprArg_lt_16 hhead.2
      | taggedPair =>
        simp only [hk] at hhead
        rcases hhead.2 with h0 | h1
        · exact sysvGprArg_lt_16 h0
        · exact sysvGprArg_lt_16 h1
    · exact ih htail

theorem hasSecretXmmAt_lt_8 {x0 : Nat} {params : List ParamSpec} {r : Nat}
    (h : HasSecretXmmAt x0 params r) : r < 8 := by
  induction params generalizing x0 with
  | nil => cases h
  | cons p ps ih =>
    rcases h with ⟨_, _, harg⟩ | htail
    · exact sysvXmmArg_lt_8 harg
    · exact ih htail

theorem computeAbiMasks_gpr_bound (params : List ParamSpec) (r : Nat)
    (h : hasBit (computeAbiMasks params).gprMask r = true) : r < 16 :=
  hasSecretGprAt_lt_16 ((computeAbiMasks_gpr_sound_complete params r).mp h)

theorem computeAbiMasks_xmm_bound (params : List ParamSpec) (r : Nat)
    (h : hasBit (computeAbiMasks params).xmmMask r = true) : r < 8 :=
  hasSecretXmmAt_lt_8 ((computeAbiMasks_xmm_sound_complete params r).mp h)

/-- Theorem 8 (Pure-f64 Parameter List Never Taints Any GPR; Pure-GPR Never Taints Any XMM). -/
theorem computeAbiMasks_all_f64_zero_gpr (params : List ParamSpec)
    (hall : ∀ p ∈ params, p.kind = .f64Scalar) (r : Nat) :
    hasBit (computeAbiMasks params).gprMask r = false := by
  cases hb : hasBit (computeAbiMasks params).gprMask r with
  | false => rfl
  | true =>
    have hspec := (computeAbiMasks_gpr_sound_complete params r).mp hb
    have hcontra : ∀ g0 ps, (∀ p ∈ ps, p.kind = .f64Scalar) → ¬ HasSecretGprAt g0 ps r := by
      intro g0 ps hps hmem
      induction ps generalizing g0 with
      | nil => cases hmem
      | cons p rest ih =>
        have hp : p.kind = .f64Scalar := hps p (List.mem_cons_self)
        rcases hmem with hhead | htail
        · simp [hp] at hhead
        · exact ih (g0 + gpSlotsOf p.kind)
            (fun q hq => hps q (List.mem_cons_of_mem p hq)) htail
    exact False.elim (hcontra 0 params hall hspec)

theorem computeAbiMasks_no_f64_zero_xmm (params : List ParamSpec)
    (hall : ∀ p ∈ params, p.kind ≠ .f64Scalar) (r : Nat) :
    hasBit (computeAbiMasks params).xmmMask r = false := by
  cases hb : hasBit (computeAbiMasks params).xmmMask r with
  | false => rfl
  | true =>
    have hspec := (computeAbiMasks_xmm_sound_complete params r).mp hb
    have hcontra : ∀ x0 ps, (∀ p ∈ ps, p.kind ≠ .f64Scalar) → ¬ HasSecretXmmAt x0 ps r := by
      intro x0 ps hps hmem
      induction ps generalizing x0 with
      | nil => cases hmem
      | cons p rest ih =>
        have hp : p.kind ≠ .f64Scalar := hps p (List.mem_cons_self)
        rcases hmem with ⟨hk, _, _⟩ | htail
        · exact hp hk
        · exact ih (x0 + xmmSlotsOf p.kind)
            (fun q hq => hps q (List.mem_cons_of_mem p hq)) htail
    exact False.elim (hcontra 0 params hall hspec)

/-! ============================================================================
    Part 3: Dual-Bank Machine Semantics & ABI-Seeded Constant-Time Soundness
    ============================================================================ -/

/-- Concrete dual-bank x86-64 machine state (GPRs `0..15`, XMMs `0..7`, boolean comparison flag). -/
structure DualBankVal where
  gpr : Nat → Nat
  xmm : Nat → Nat
  flag : Bool

/-- Abstract dual-bank taint state seeded by `(init_sec_gpr, init_sec_xmm)` in `mop_verify_ct`. -/
structure DualBankTaint where
  gprMask : Nat
  xmmMask : Nat
  flagSec : SecLevel
  deriving DecidableEq, Repr

/-- Seeds the machine verifier's initial taint state directly from L8 `computeAbiMasks`. -/
def initTaintFromAbi (params : List ParamSpec) : DualBankTaint :=
  let st := computeAbiMasks params
  ⟨st.gprMask, st.xmmMask, .pub⟩

/-- Low-equivalence relation: two concrete machine states agree on every public GPR (`< 16`),
    every public XMM (`< 8`), and the comparison flag whenever `flagSec = .pub`. -/
def DualBankLowEquiv (t : DualBankTaint) (v1 v2 : DualBankVal) : Prop :=
  (∀ r, r < 16 → hasBit t.gprMask r = false → v1.gpr r = v2.gpr r) ∧
  (∀ x, x < 8 → hasBit t.xmmMask x = false → v1.xmm x = v2.xmm x) ∧
  (t.flagSec = .pub → v1.flag = v2.flag)

/-- Concrete argument value matching a `ParamAbiKind`. -/
inductive ArgVal where
  | gp (w : Nat)
  | f64 (bits : Nat)
  | tagged (tag payload : Nat)
  deriving DecidableEq, Repr

/-- Checks that an `ArgVal` matches a `ParamSpec`'s ABI kind. -/
def ArgVal.matchesKind : ArgVal → ParamAbiKind → Bool
  | .gp _, .gpScalar => true
  | .f64 _, .f64Scalar => true
  | .tagged _ _, .taggedPair => true
  | _, _ => false

/-- Low-equivalence on caller argument lists: public arguments must be equal. -/
def ArgsLowEquiv : List ParamSpec → List ArgVal → List ArgVal → Prop
  | [], [], [] => True
  | p :: ps, a1 :: as1, a2 :: as2 =>
    a1.matchesKind p.kind = true ∧
    a2.matchesKind p.kind = true ∧
    (p.lvl = .pub → a1 = a2) ∧
    ArgsLowEquiv ps as1 as2
  | _, _, _ => False

/-- Loads a list of caller arguments into concrete `DualBankVal` registers following
    exact SysV AMD64 separate GPR/XMM counters. -/
def loadAbiArgsAux (gIdx xIdx : Nat) (v : DualBankVal) :
    List ArgVal → DualBankVal
  | [] => v
  | .f64 bits :: rest =>
    let v' :=
      match sysvXmmArg xIdx with
      | some xr => { v with xmm := fun x => if x = xr then bits else v.xmm x }
      | none => v
    loadAbiArgsAux gIdx (xIdx + 1) v' rest
  | .gp w :: rest =>
    let v' :=
      match sysvGprArg gIdx with
      | some gr => { v with gpr := fun r => if r = gr then w else v.gpr r }
      | none => v
    loadAbiArgsAux (gIdx + 1) xIdx v' rest
  | .tagged tag pay :: rest =>
    let v1 :=
      match sysvGprArg gIdx with
      | some g0 => { v with gpr := fun r => if r = g0 then tag else v.gpr r }
      | none => v
    let v2 :=
      match sysvGprArg (gIdx + 1) with
      | some g1 => { v1 with gpr := fun r => if r = g1 then pay else v1.gpr r }
      | none => v1
    loadAbiArgsAux (gIdx + 2) xIdx v2 rest

/-- Zeroed initial register file before loading ABI arguments. -/
def DualBankVal.zero : DualBankVal := ⟨fun _ => 0, fun _ => 0, false⟩

/-- Loads caller arguments into a clean machine state. -/
def loadAbiArgs (args : List ArgVal) : DualBankVal :=
  loadAbiArgsAux 0 0 DualBankVal.zero args

/-- Theorem 9 (L8 ABI Loader Preserves Low-Equivalence):
    Loading two public-equivalent caller argument lists via SysV AMD64 ABI into `DualBankVal`
    produces low-equivalent machine states under `initTaintFromAbi params`. -/
theorem loadAbiArgsAux_lowEquiv
    (st : AbiMaskState) (params : List ParamSpec) (as1 as2 : List ArgVal)
    (v1 v2 : DualBankVal)
    (hargs : ArgsLowEquiv params as1 as2)
    (hv : DualBankLowEquiv ⟨st.gprMask, st.xmmMask, .pub⟩ v1 v2) :
    let fin := runAbiMasks st params
    DualBankLowEquiv ⟨fin.gprMask, fin.xmmMask, .pub⟩
      (loadAbiArgsAux st.gIdx st.xIdx v1 as1)
      (loadAbiArgsAux st.gIdx st.xIdx v2 as2) := by
  induction params generalizing st as1 as2 v1 v2 with
  | nil =>
    cases as1 <;> cases as2
    · exact hv
    · cases hargs
    · cases hargs
    · cases hargs
  | cons p ps ih =>
    cases as1 with
    | nil => cases hargs
    | cons a1 rest1 =>
      cases as2 with
      | nil => cases hargs
      | cons a2 rest2 =>
        rcases hargs with ⟨hm1, hm2, hpub, hrest⟩
        simp only [runAbiMasks_cons]
        cases a1 with
        | f64 b1 =>
          cases hk : p.kind with
          | gpScalar => simp [ArgVal.matchesKind, hk] at hm1
          | taggedPair => simp [ArgVal.matchesKind, hk] at hm1
          | f64Scalar =>
            cases a2 with
            | gp _ => simp [ArgVal.matchesKind, hk] at hm2
            | tagged _ _ => simp [ArgVal.matchesKind, hk] at hm2
            | f64 b2 =>
              simp only [loadAbiArgsAux]
              have hidxG : (stepAbiMask st p).gIdx = st.gIdx := by simp [stepAbiMask, hk]
              have hidxX : (stepAbiMask st p).xIdx = st.xIdx + 1 := by simp [stepAbiMask, hk]
              rw [← hidxG, ← hidxX]
              apply ih (stepAbiMask st p) rest1 rest2
              · exact hrest
              · refine ⟨?_, ?_, by intro h; cases sysvXmmArg st.xIdx <;> exact hv.2.2 h⟩
                · intro r hr hbit
                  simp only [stepAbiMask, hk] at hbit
                  have h1 := hv.1 r hr hbit
                  cases sysvXmmArg st.xIdx <;> exact h1
                · intro x hx hbit
                  simp only [stepAbiMask, hk] at hbit
                  cases hxarg : sysvXmmArg st.xIdx with
                  | none =>
                    simp only [hxarg] at hbit ⊢
                    cases hsec : p.lvl <;> simp only [hsec] at hbit <;> exact hv.2.1 x hx hbit
                  | some xr =>
                    simp only [hxarg] at hbit ⊢
                    by_cases hxeq : x = xr
                    · subst hxeq
                      cases hsec : p.lvl with
                      | sec =>
                        simp [hsec, hasBit_setBit_same] at hbit
                      | pub =>
                        have heq := hpub hsec
                        injection heq with hb
                        simp [hb]
                    · simp only [hxeq, ↓reduceIte]
                      cases hsec : p.lvl with
                      | pub =>
                        simp only [hsec] at hbit
                        exact hv.2.1 x hx hbit
                      | sec =>
                        simp only [hsec] at hbit
                        rw [hasBit_setBit_ne _ _ _ (Ne.symm hxeq)] at hbit
                        exact hv.2.1 x hx hbit
        | gp w1 =>
          cases hk : p.kind with
          | f64Scalar => simp [ArgVal.matchesKind, hk] at hm1
          | taggedPair => simp [ArgVal.matchesKind, hk] at hm1
          | gpScalar =>
            cases a2 with
            | f64 _ => simp [ArgVal.matchesKind, hk] at hm2
            | tagged _ _ => simp [ArgVal.matchesKind, hk] at hm2
            | gp w2 =>
              simp only [loadAbiArgsAux]
              have hidxG : (stepAbiMask st p).gIdx = st.gIdx + 1 := by simp [stepAbiMask, hk]
              have hidxX : (stepAbiMask st p).xIdx = st.xIdx := by simp [stepAbiMask, hk]
              rw [← hidxG, ← hidxX]
              apply ih (stepAbiMask st p) rest1 rest2
              · exact hrest
              · refine ⟨?_, ?_, by intro h; cases sysvGprArg st.gIdx <;> exact hv.2.2 h⟩
                · intro r hr hbit
                  simp only [stepAbiMask, hk] at hbit
                  cases hgarg : sysvGprArg st.gIdx with
                  | none =>
                    simp only [hgarg] at hbit ⊢
                    cases hsec : p.lvl <;> simp only [hsec] at hbit <;> exact hv.1 r hr hbit
                  | some gr =>
                    simp only [hgarg] at hbit ⊢
                    by_cases hreq : r = gr
                    · subst hreq
                      cases hsec : p.lvl with
                      | sec => simp [hsec, hasBit_setBit_same] at hbit
                      | pub =>
                        have heq := hpub hsec
                        injection heq with hw
                        simp [hw]
                    · simp only [hreq, ↓reduceIte]
                      cases hsec : p.lvl with
                      | pub =>
                        simp only [hsec] at hbit
                        exact hv.1 r hr hbit
                      | sec =>
                        simp only [hsec] at hbit
                        rw [hasBit_setBit_ne _ _ _ (Ne.symm hreq)] at hbit
                        exact hv.1 r hr hbit
                · intro x hx hbit
                  simp only [stepAbiMask, hk] at hbit
                  have h2 := hv.2.1 x hx hbit
                  cases sysvGprArg st.gIdx <;> exact h2
        | tagged t1 p1 =>
          cases hk : p.kind with
          | f64Scalar => simp [ArgVal.matchesKind, hk] at hm1
          | gpScalar => simp [ArgVal.matchesKind, hk] at hm1
          | taggedPair =>
            cases a2 with
            | f64 _ => simp [ArgVal.matchesKind, hk] at hm2
            | gp _ => simp [ArgVal.matchesKind, hk] at hm2
            | tagged t2 p2 =>
              simp only [loadAbiArgsAux]
              have hidxG : (stepAbiMask st p).gIdx = st.gIdx + 2 := by simp [stepAbiMask, hk]
              have hidxX : (stepAbiMask st p).xIdx = st.xIdx := by simp [stepAbiMask, hk]
              rw [← hidxG, ← hidxX]
              apply ih (stepAbiMask st p) rest1 rest2
              · exact hrest
              · refine ⟨?_, ?_, by intro h; cases sysvGprArg st.gIdx <;> cases sysvGprArg (st.gIdx + 1) <;> exact hv.2.2 h⟩
                · intro r hr hbit
                  simp only [stepAbiMask, hk] at hbit
                  cases hsec : p.lvl with
                  | pub =>
                    have heq := hpub hsec
                    injection heq with ht hp
                    subst ht; subst hp
                    simp only [hsec] at hbit
                    have hprev := hv.1 r hr hbit
                    cases sysvGprArg st.gIdx <;> cases sysvGprArg (st.gIdx + 1) <;>
                      simp [hprev]
                  | sec =>
                    simp only [hsec] at hbit
                    cases hg0 : sysvGprArg st.gIdx <;> cases hg1 : sysvGprArg (st.gIdx + 1)
                    · simp only [hg0, hg1] at hbit ⊢
                      exact hv.1 r hr hbit
                    · rename_i g1
                      simp only [hg0, hg1] at hbit ⊢
                      by_cases h1 : r = g1
                      · subst h1; simp [hasBit_setBit_same] at hbit
                      · simp only [h1, ↓reduceIte]
                        rw [hasBit_setBit_ne _ _ _ (Ne.symm h1)] at hbit
                        exact hv.1 r hr hbit
                    · rename_i g0
                      simp only [hg0, hg1] at hbit ⊢
                      by_cases h0 : r = g0
                      · subst h0; simp [hasBit_setBit_same] at hbit
                      · simp only [h0, ↓reduceIte]
                        rw [hasBit_setBit_ne _ _ _ (Ne.symm h0)] at hbit
                        exact hv.1 r hr hbit
                    · rename_i g0 g1
                      simp only [hg0, hg1] at hbit ⊢
                      by_cases h1 : r = g1
                      · subst h1; simp [hasBit_setBit_same] at hbit
                      · rw [hasBit_setBit_ne _ _ _ (Ne.symm h1)] at hbit
                        by_cases h0 : r = g0
                        · subst h0; simp [hasBit_setBit_same] at hbit
                        · rw [hasBit_setBit_ne _ _ _ (Ne.symm h0)] at hbit
                          simp only [h1, h0, ↓reduceIte]
                          exact hv.1 r hr hbit
                · intro x hx hbit
                  simp only [stepAbiMask, hk] at hbit
                  have h2 := hv.2.1 x hx hbit
                  cases sysvGprArg st.gIdx <;> cases sysvGprArg (st.gIdx + 1) <;> exact h2

theorem initState_lowEquiv_from_abiMasks (params : List ParamSpec) (as1 as2 : List ArgVal)
    (hargs : ArgsLowEquiv params as1 as2) :
    DualBankLowEquiv (initTaintFromAbi params) (loadAbiArgs as1) (loadAbiArgs as2) := by
  have h0 : DualBankLowEquiv ⟨0, 0, .pub⟩ DualBankVal.zero DualBankVal.zero :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
  exact loadAbiArgsAux_lowEquiv AbiMaskState.empty params as1 as2 DualBankVal.zero DualBankVal.zero
    hargs h0

/-- Dual-bank machine instruction set modeled for L8 constant-time verification. -/
inductive MachInst where
  | gprXor (dst src1 src2 : Nat)
  | xmmAdd (dst src1 src2 : Nat)
  | movGprToXmm (xdst gsrc : Nat)
  | movXmmToGpr (gdst xsrc : Nat)
  | cmpGpr (r1 r2 : Nat)
  | cmpGprImm (r imm : Nat)
  | ucomisdXmm (x1 x2 : Nat)
  | jccOnFlags
  | loadIndexed (dst base idx : Nat)
  | zeroGpr (r : Nat)
  | zeroXmm (x : Nat)
  deriving DecidableEq, Repr

/-- Side-channel observable leakage event emitted at each instruction step. -/
inductive ObsEvent where
  | silent
  | branch (taken : Bool)
  | memAddr (addr : Nat)
  deriving DecidableEq, Repr

/-- Concrete operational semantics for one dual-bank machine instruction. -/
def execMachInst (v : DualBankVal) : MachInst → DualBankVal × ObsEvent
  | .gprXor dst s1 s2 =>
    let res := v.gpr s1 ^^^ v.gpr s2
    ({ v with gpr := fun r => if r = dst then res else v.gpr r }, .silent)
  | .xmmAdd dst s1 s2 =>
    let res := v.xmm s1 + v.xmm s2
    ({ v with xmm := fun x => if x = dst then res else v.xmm x }, .silent)
  | .movGprToXmm xdst gsrc =>
    let res := v.gpr gsrc
    ({ v with xmm := fun x => if x = xdst then res else v.xmm x }, .silent)
  | .movXmmToGpr gdst xsrc =>
    let res := v.xmm xsrc
    ({ v with gpr := fun r => if r = gdst then res else v.gpr r }, .silent)
  | .cmpGpr r1 r2 =>
    ({ v with flag := decide (v.gpr r1 < v.gpr r2) }, .silent)
  | .cmpGprImm r imm =>
    ({ v with flag := decide (v.gpr r > imm) }, .silent)
  | .ucomisdXmm x1 x2 =>
    ({ v with flag := decide (v.xmm x1 > v.xmm x2) }, .silent)
  | .jccOnFlags =>
    (v, .branch v.flag)
  | .loadIndexed dst base idx =>
    let addr := v.gpr base + v.gpr idx
    ({ v with gpr := fun r => if r = dst then addr else v.gpr r }, .memAddr addr)
  | .zeroGpr r =>
    ({ v with gpr := fun k => if k = r then 0 else v.gpr k }, .silent)
  | .zeroXmm x =>
    ({ v with xmm := fun k => if k = x then 0 else v.xmm k }, .silent)

/-- Updates bit `r` of `mask` to reflect `lvl`. -/
def updateMaskBit (mask r : Nat) (lvl : SecLevel) : Nat :=
  match lvl with
  | .sec => setBit mask r
  | .pub => clearBit mask r

theorem hasBit_updateMaskBit_same (mask r : Nat) (lvl : SecLevel) :
    hasBit (updateMaskBit mask r lvl) r = decide (lvl = .sec) := by
  cases lvl with
  | sec => simp [updateMaskBit, hasBit_setBit_same]
  | pub => simp [updateMaskBit, hasBit_clearBit_same]

theorem hasBit_updateMaskBit_ne (mask r k : Nat) (lvl : SecLevel) (hne : r ≠ k) :
    hasBit (updateMaskBit mask r lvl) k = hasBit mask k := by
  cases lvl with
  | sec => exact hasBit_setBit_ne mask r k hne
  | pub => exact hasBit_clearBit_ne mask r k hne

/-- Abstract constant-time verifier for one dual-bank instruction (`none` = `#ctViolation`). -/
def verifyMachInst (t : DualBankTaint) : MachInst → Option DualBankTaint
  | .gprXor dst s1 s2 =>
    if dst < 16 ∧ s1 < 16 ∧ s2 < 16 then
      let lvl := SecLevel.join (bitSec t.gprMask s1) (bitSec t.gprMask s2)
      some { t with gprMask := updateMaskBit t.gprMask dst lvl }
    else none
  | .xmmAdd dst s1 s2 =>
    if dst < 8 ∧ s1 < 8 ∧ s2 < 8 then
      let lvl := SecLevel.join (bitSec t.xmmMask s1) (bitSec t.xmmMask s2)
      some { t with xmmMask := updateMaskBit t.xmmMask dst lvl }
    else none
  | .movGprToXmm xdst gsrc =>
    if xdst < 8 ∧ gsrc < 16 then
      some { t with xmmMask := updateMaskBit t.xmmMask xdst (bitSec t.gprMask gsrc) }
    else none
  | .movXmmToGpr gdst xsrc =>
    if gdst < 16 ∧ xsrc < 8 then
      some { t with gprMask := updateMaskBit t.gprMask gdst (bitSec t.xmmMask xsrc) }
    else none
  | .cmpGpr r1 r2 =>
    if r1 < 16 ∧ r2 < 16 then
      some { t with flagSec := SecLevel.join (bitSec t.gprMask r1) (bitSec t.gprMask r2) }
    else none
  | .cmpGprImm r _ =>
    if r < 16 then
      some { t with flagSec := bitSec t.gprMask r }
    else none
  | .ucomisdXmm x1 x2 =>
    if x1 < 8 ∧ x2 < 8 then
      some { t with flagSec := SecLevel.join (bitSec t.xmmMask x1) (bitSec t.xmmMask x2) }
    else none
  | .jccOnFlags =>
    if t.flagSec = .pub then some t else none
  | .loadIndexed dst base idx =>
    if dst < 16 ∧ base < 16 ∧ idx < 16 ∧
       hasBit t.gprMask base = false ∧ hasBit t.gprMask idx = false then
      some { t with gprMask := updateMaskBit t.gprMask dst .pub }
    else none
  | .zeroGpr r =>
    if r < 16 then some { t with gprMask := clearBit t.gprMask r } else none
  | .zeroXmm x =>
    if x < 8 then some { t with xmmMask := clearBit t.xmmMask x } else none

/-- Executes a list of instructions and records the full observable trace. -/
def execMachProg (v : DualBankVal) : List MachInst → DualBankVal × List ObsEvent
  | [] => (v, [])
  | inst :: rest =>
    let (v1, ev) := execMachInst v inst
    let (vf, evs) := execMachProg v1 rest
    (vf, ev :: evs)

/-- Verifies a sequence of machine instructions from initial taint `t`. -/
def verifyMachProg (t : DualBankTaint) : List MachInst → Option DualBankTaint
  | [] => some t
  | inst :: rest =>
    match verifyMachInst t inst with
    | none => none
    | some t' => verifyMachProg t' rest

/-- Theorem 10 (Single-Step Dual-Bank CT Non-Interference):
    Any instruction accepted by `verifyMachInst` preserves `DualBankLowEquiv` and
    emits bit-identical observable leakage events on low-equivalent inputs. -/
theorem verifyMachInst_noninterference {t t' : DualBankTaint} {inst : MachInst}
    {v1 v2 : DualBankVal}
    (hver : verifyMachInst t inst = some t')
    (hlow : DualBankLowEquiv t v1 v2) :
    (execMachInst v1 inst).2 = (execMachInst v2 inst).2 ∧
    DualBankLowEquiv t' (execMachInst v1 inst).1 (execMachInst v2 inst).1 := by
  cases inst with
  | gprXor dst s1 s2 =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨?_, hlow.2.1, hlow.2.2⟩⟩
      intro r hr hbit
      simp only [execMachInst]
      by_cases heq : r = dst
      · subst heq
        rw [hasBit_updateMaskBit_same] at hbit
        have hjoin : SecLevel.join (bitSec t.gprMask s1) (bitSec t.gprMask s2) = .pub := by
          cases hj : SecLevel.join (bitSec t.gprMask s1) (bitSec t.gprMask s2)
          · rfl
          · simp [hj] at hbit
        rcases SecLevel.join_eq_pub_iff.mp hjoin with ⟨hs1, hs2⟩
        have hb1 := (bitSec_eq_pub_iff t.gprMask s1).mp hs1
        have hb2 := (bitSec_eq_pub_iff t.gprMask s2).mp hs2
        simp [hlow.1 s1 hlt.2.1 hb1, hlow.1 s2 hlt.2.2 hb2]
      · rw [hasBit_updateMaskBit_ne _ _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.1 r hr hbit]
    · cases hver
  | xmmAdd dst s1 s2 =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, ?_, hlow.2.2⟩⟩
      intro x hx hbit
      simp only [execMachInst]
      by_cases heq : x = dst
      · subst heq
        rw [hasBit_updateMaskBit_same] at hbit
        have hjoin : SecLevel.join (bitSec t.xmmMask s1) (bitSec t.xmmMask s2) = .pub := by
          cases hj : SecLevel.join (bitSec t.xmmMask s1) (bitSec t.xmmMask s2)
          · rfl
          · simp [hj] at hbit
        rcases SecLevel.join_eq_pub_iff.mp hjoin with ⟨hs1, hs2⟩
        have hb1 := (bitSec_eq_pub_iff t.xmmMask s1).mp hs1
        have hb2 := (bitSec_eq_pub_iff t.xmmMask s2).mp hs2
        simp [hlow.2.1 s1 hlt.2.1 hb1, hlow.2.1 s2 hlt.2.2 hb2]
      · rw [hasBit_updateMaskBit_ne _ _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.2.1 x hx hbit]
    · cases hver
  | movGprToXmm xdst gsrc =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, ?_, hlow.2.2⟩⟩
      intro x hx hbit
      simp only [execMachInst]
      by_cases heq : x = xdst
      · subst heq
        rw [hasBit_updateMaskBit_same] at hbit
        have hpub : bitSec t.gprMask gsrc = .pub := by
          cases hj : bitSec t.gprMask gsrc <;> simp [hj] at hbit ⊢
        have hb := (bitSec_eq_pub_iff t.gprMask gsrc).mp hpub
        simp [hlow.1 gsrc hlt.2 hb]
      · rw [hasBit_updateMaskBit_ne _ _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.2.1 x hx hbit]
    · cases hver
  | movXmmToGpr gdst xsrc =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨?_, hlow.2.1, hlow.2.2⟩⟩
      intro r hr hbit
      simp only [execMachInst]
      by_cases heq : r = gdst
      · subst heq
        rw [hasBit_updateMaskBit_same] at hbit
        have hpub : bitSec t.xmmMask xsrc = .pub := by
          cases hj : bitSec t.xmmMask xsrc <;> simp [hj] at hbit ⊢
        have hb := (bitSec_eq_pub_iff t.xmmMask xsrc).mp hpub
        simp [hlow.2.1 xsrc hlt.2 hb]
      · rw [hasBit_updateMaskBit_ne _ _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.1 r hr hbit]
    · cases hver
  | cmpGpr r1 r2 =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, hlow.2.1, ?_⟩⟩
      intro hpub
      rcases SecLevel.join_eq_pub_iff.mp hpub with ⟨hs1, hs2⟩
      have hb1 := (bitSec_eq_pub_iff t.gprMask r1).mp hs1
      have hb2 := (bitSec_eq_pub_iff t.gprMask r2).mp hs2
      simp [execMachInst, hlow.1 r1 hlt.1 hb1, hlow.1 r2 hlt.2 hb2]
    · cases hver
  | cmpGprImm r imm =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, hlow.2.1, ?_⟩⟩
      intro hpub
      have hb := (bitSec_eq_pub_iff t.gprMask r).mp hpub
      simp [execMachInst, hlow.1 r hlt hb]
    · cases hver
  | ucomisdXmm x1 x2 =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hlt
      injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, hlow.2.1, ?_⟩⟩
      intro hpub
      rcases SecLevel.join_eq_pub_iff.mp hpub with ⟨hs1, hs2⟩
      have hb1 := (bitSec_eq_pub_iff t.xmmMask x1).mp hs1
      have hb2 := (bitSec_eq_pub_iff t.xmmMask x2).mp hs2
      simp [execMachInst, hlow.2.1 x1 hlt.1 hb1, hlow.2.1 x2 hlt.2 hb2]
    · cases hver
  | jccOnFlags =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hpub
      injection hver with ht'; subst ht'
      exact ⟨congrArg ObsEvent.branch (hlow.2.2 hpub), hlow⟩
    · cases hver
  | loadIndexed dst base idx =>
    simp only [verifyMachInst] at hver
    split at hver
    · rename_i hcond
      rcases hcond with ⟨_, hblt, hilt, hbase, hidx⟩
      injection hver with ht'; subst ht'
      have hbeq := hlow.1 base hblt hbase
      have hieq := hlow.1 idx hilt hidx
      refine ⟨by simp [execMachInst, hbeq, hieq], ⟨?_, hlow.2.1, hlow.2.2⟩⟩
      intro r hr hbit
      simp only [execMachInst]
      by_cases heq : r = dst
      · subst heq; simp [hbeq, hieq]
      · rw [hasBit_updateMaskBit_ne _ _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.1 r hr hbit]
    · cases hver
  | zeroGpr r =>
    simp only [verifyMachInst] at hver
    split at hver
    · injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨?_, hlow.2.1, hlow.2.2⟩⟩
      intro k hk hbit
      simp only [execMachInst]
      by_cases heq : k = r
      · subst heq; simp
      · rw [hasBit_clearBit_ne _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.1 k hk hbit]
    · cases hver
  | zeroXmm x =>
    simp only [verifyMachInst] at hver
    split at hver
    · injection hver with ht'; subst ht'
      refine ⟨rfl, ⟨hlow.1, ?_, hlow.2.2⟩⟩
      intro k hk hbit
      simp only [execMachInst]
      by_cases heq : k = x
      · subst heq; simp
      · rw [hasBit_clearBit_ne _ _ _ (Ne.symm heq)] at hbit
        simp [heq, hlow.2.1 k hk hbit]
    · cases hver

/-- Theorem 11 (Multi-Step Trace Non-Interference):
    Every instruction sequence verified by `verifyMachProg` produces identical
    observable traces on low-equivalent dual-bank states. -/
theorem verifyMachProg_noninterference {t t' : DualBankTaint} {prog : List MachInst}
    {v1 v2 : DualBankVal}
    (hver : verifyMachProg t prog = some t')
    (hlow : DualBankLowEquiv t v1 v2) :
    (execMachProg v1 prog).2 = (execMachProg v2 prog).2 ∧
    DualBankLowEquiv t' (execMachProg v1 prog).1 (execMachProg v2 prog).1 := by
  induction prog generalizing t v1 v2 with
  | nil =>
    simp only [verifyMachProg] at hver
    injection hver with ht'; subst ht'
    exact ⟨rfl, hlow⟩
  | cons inst rest ih =>
    simp only [verifyMachProg] at hver
    cases h1 : verifyMachInst t inst with
    | none => simp [h1] at hver
    | some t1 =>
      simp only [h1] at hver
      have hstep := verifyMachInst_noninterference h1 hlow
      have hrest := ih hver hstep.2
      simp only [execMachProg]
      exact ⟨by rw [hstep.1, hrest.1], hrest.2⟩

/-- Theorem 12 (End-to-End L8 ABI-to-Machine Constant-Time Non-Interference):
    For any parameter signature `params` with mixed `int`/`f64`/`tagged` parameters,
    if `verifyMachProg (initTaintFromAbi params) prog = some t'`, then for ANY two
    caller argument lists agreeing on public parameters, the machine emits the exact
    same observable branch & memory-address trace. -/
theorem abi_seeded_ct_noninterference {params : List ParamSpec} {prog : List MachInst}
    {t' : DualBankTaint} {as1 as2 : List ArgVal}
    (hver : verifyMachProg (initTaintFromAbi params) prog = some t')
    (hargs : ArgsLowEquiv params as1 as2) :
    (execMachProg (loadAbiArgs as1) prog).2 = (execMachProg (loadAbiArgs as2) prog).2 :=
  (verifyMachProg_noninterference hver (initState_lowEquiv_from_abiMasks params as1 as2 hargs)).1

/-! ============================================================================
    Part 4: L10 Stage1 Expression AST, Explicit `@declassify` Boundary, & Soundness
    ============================================================================ -/

/-- Stage1 expression AST capturing secret taint propagation, implicit flows,
    explicit declassification forms (`declassify(...)`, `@declassify`, `without secret`),
    authenticated AEAD release gates (`authGate`), `@foreign` FFI boundaries, and
    public function returns. -/
inductive Stage1Expr where
  | litPub (n : Nat)
  | var (id : Nat)
  | binAdd (e1 e2 : Stage1Expr)
  | binXor (e1 e2 : Stage1Expr)
  | ifExpr (cond thn els : Stage1Expr)
  | declassifyCall (e : Stage1Expr)
  | annotDeclassify (e : Stage1Expr)
  | withoutSecret (e : Stage1Expr)
  | authGate (tagOk payload : Stage1Expr)
  | foreignCall (arg : Stage1Expr)
  | publicReturn (e : Stage1Expr)
  deriving DecidableEq, Repr

/-- Mirrors `static_taint_pure_ext2.expr_is_declassify`: returns `true` iff the top-level
    expression is one of Zed's three explicit declassification forms. -/
def exprIsDeclassify : Stage1Expr → Bool
  | .declassifyCall _ => true
  | .annotDeclassify _ => true
  | .withoutSecret _ => true
  | _ => false

/-- Counts syntactic explicit declassification sites anywhere inside an expression. -/
def countDeclassifySites : Stage1Expr → Nat
  | .litPub _ => 0
  | .var _ => 0
  | .binAdd e1 e2 => countDeclassifySites e1 + countDeclassifySites e2
  | .binXor e1 e2 => countDeclassifySites e1 + countDeclassifySites e2
  | .ifExpr c t f => countDeclassifySites c + countDeclassifySites t + countDeclassifySites f
  | .declassifyCall e => 1 + countDeclassifySites e
  | .annotDeclassify e => 1 + countDeclassifySites e
  | .withoutSecret e => 1 + countDeclassifySites e
  | .authGate g p => countDeclassifySites g + countDeclassifySites p
  | .foreignCall a => countDeclassifySites a
  | .publicReturn e => countDeclassifySites e

/-- Predicate asserting an expression contains zero explicit declassification sites. -/
def noDeclassify (e : Stage1Expr) : Bool :=
  countDeclassifySites e == 0

/-- Stage1 static taint checking errors (L10 & S11). -/
inductive TaintErr where
  | secretBranchInCryptosafe
  | secretCrossesForeignWithoutDeclassify
  | secretEscapesPublicReturn
  | unauthenticatedSecretGate
  deriving DecidableEq, Repr

/-- Computable, decidable result type for Stage1 taint checking. -/
inductive TaintRes where
  | ok (lvl : SecLevel)
  | err (e : TaintErr)
  deriving DecidableEq, Repr

/-- Static taint environment mapping variable IDs to `SecLevel`. -/
abbrev TaintEnv := Nat → SecLevel

/-- Concrete runtime value environment mapping variable IDs to `Nat`. -/
abbrev ValEnv := Nat → Nat

/-- Evaluation result for Stage1 expressions (including AEAD `#authFailed`). -/
inductive EvalVal where
  | val (n : Nat)
  | authFailed
  deriving DecidableEq, Repr

/-- Low-equivalence on variable environments: all `#public` variables have equal values. -/
def EnvLowEquiv (ctx : TaintEnv) (env1 env2 : ValEnv) : Prop :=
  ∀ x, ctx x = .pub → env1 x = env2 x

/-- Static Stage1 taint checker (`isCs = true` enforces `@cryptosafe` no-secret-branch).
    Explicit declassify forms (`declassifyCall`, `annotDeclassify`, `withoutSecret`) are
    the ONLY rules permitted to lower `.sec` to `.pub`. -/
def checkExpr (isCs : Bool) (ctx : TaintEnv) : Stage1Expr → TaintRes
  | .litPub _ => .ok .pub
  | .var x => .ok (ctx x)
  | .binAdd e1 e2 =>
    match checkExpr isCs ctx e1, checkExpr isCs ctx e2 with
    | .ok l1, .ok l2 => .ok (SecLevel.join l1 l2)
    | .err e, _ => .err e
    | _, .err e => .err e
  | .binXor e1 e2 =>
    match checkExpr isCs ctx e1, checkExpr isCs ctx e2 with
    | .ok l1, .ok l2 => .ok (SecLevel.join l1 l2)
    | .err e, _ => .err e
    | _, .err e => .err e
  | .ifExpr c t f =>
    match checkExpr isCs ctx c with
    | .err e => .err e
    | .ok lc =>
      if isCs && lc == .sec then
        .err .secretBranchInCryptosafe
      else
        match checkExpr isCs ctx t, checkExpr isCs ctx f with
        | .ok lt, .ok lf => .ok (SecLevel.join lc (SecLevel.join lt lf))
        | .err e, _ => .err e
        | _, .err e => .err e
  | .declassifyCall e =>
    match checkExpr isCs ctx e with
    | .ok _ => .ok .pub
    | .err err => .err err
  | .annotDeclassify e =>
    match checkExpr isCs ctx e with
    | .ok _ => .ok .pub
    | .err err => .err err
  | .withoutSecret e =>
    match checkExpr isCs ctx e with
    | .ok _ => .ok .pub
    | .err err => .err err
  | .authGate tagOk payload =>
    match checkExpr isCs ctx tagOk, checkExpr isCs ctx payload with
    | .ok lt, .ok lp =>
      if lt == .pub && lp == .pub then .ok .pub
      else .err .unauthenticatedSecretGate
    | .err e, _ => .err e
    | _, .err e => .err e
  | .foreignCall arg =>
    match checkExpr isCs ctx arg with
    | .ok .pub => .ok .pub
    | .ok .sec => .err .secretCrossesForeignWithoutDeclassify
    | .err e => .err e
  | .publicReturn e =>
    match checkExpr isCs ctx e with
    | .ok .pub => .ok .pub
    | .ok .sec => .err .secretEscapesPublicReturn
    | .err e => .err e

/-- Operational semantics for Stage1 expressions. Notice `declassifyCall`, `annotDeclassify`,
    and `withoutSecret` are operationally the identity (matching `declassify(pt) = pt` in
    `zed/lib/crypto/ct_bytes.zed`), while `authGate` fails closed to `.authFailed` when
    `tagOk` is zero. -/
def evalExpr (env : ValEnv) : Stage1Expr → EvalVal
  | .litPub n => .val n
  | .var x => .val (env x)
  | .binAdd e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .val a, .val b => .val (a + b)
    | _, _ => .authFailed
  | .binXor e1 e2 =>
    match evalExpr env e1, evalExpr env e2 with
    | .val a, .val b => .val (a ^^^ b)
    | _, _ => .authFailed
  | .ifExpr c t f =>
    match evalExpr env c with
    | .val 0 => evalExpr env f
    | .val _ => evalExpr env t
    | .authFailed => .authFailed
  | .declassifyCall e => evalExpr env e
  | .annotDeclassify e => evalExpr env e
  | .withoutSecret e => evalExpr env e
  | .authGate tagOk payload =>
    match evalExpr env tagOk with
    | .val 0 => .authFailed
    | .val _ => evalExpr env payload
    | .authFailed => .authFailed
  | .foreignCall arg => evalExpr env arg
  | .publicReturn e => evalExpr env e

/-- Theorem 13 (Canonical `declassify` Operational Identity):
    All three Stage1 declassification forms are zero-overhead runtime identities,
    matching `crypto.ct_bytes.declassify(pt) = pt`. -/
theorem declassify_runtime_identity (env : ValEnv) (e : Stage1Expr) :
    evalExpr env (.declassifyCall e) = evalExpr env e ∧
    evalExpr env (.annotDeclassify e) = evalExpr env e ∧
    evalExpr env (.withoutSecret e) = evalExpr env e :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 14 (`exprIsDeclassify` Witness & Public Typing):
    Any expression recognized by `exprIsDeclassify` has `countDeclassifySites e ≥ 1`
    and, whenever well-typed, yields `.ok .pub`. -/
theorem exprIsDeclassify_sound (isCs : Bool) (ctx : TaintEnv) (e : Stage1Expr)
    (hdc : exprIsDeclassify e = true) :
    countDeclassifySites e ≥ 1 ∧
    ∀ lvl, checkExpr isCs ctx e = .ok lvl → lvl = .pub := by
  cases e with
  | declassifyCall sub | annotDeclassify sub | withoutSecret sub =>
    refine ⟨by simp [countDeclassifySites], ?_⟩
    intro lvl hchk
    simp only [checkExpr] at hchk
    cases hsub : checkExpr isCs ctx sub with
    | err e => simp [hsub] at hchk
    | ok l => simp [hsub] at hchk; exact hchk.symm
  | litPub _ | var _ | binAdd _ _ | binXor _ _ | ifExpr _ _ _
  | authGate _ _ | foreignCall _ | publicReturn _ =>
    simp [exprIsDeclassify] at hdc

/-- Theorem 15 (L10 Strict Non-Interference Without Explicit Declassify):
    If an expression `e` contains zero explicit declassify sites (`countDeclassifySites e = 0`)
    and typechecks as `.ok .pub`, then `evalExpr env1 e = evalExpr env2 e` for ALL
    low-equivalent environments `env1, env2`. No secret can ever leak without declassify! -/
theorem checkExpr_noDeclassify_noninterference
    (isCs : Bool) (ctx : TaintEnv) (e : Stage1Expr) (env1 env2 : ValEnv)
    (hnodc : countDeclassifySites e = 0)
    (hchk : checkExpr isCs ctx e = .ok .pub)
    (hlow : EnvLowEquiv ctx env1 env2) :
    evalExpr env1 e = evalExpr env2 e := by
  induction e with
  | litPub n => rfl
  | var x =>
    simp only [checkExpr] at hchk
    injection hchk with hx
    simp [evalExpr, hlow x hx]
  | binAdd e1 e2 ih1 ih2 =>
    simp only [countDeclassifySites, Nat.add_eq_zero_iff] at hnodc
    simp only [checkExpr] at hchk
    cases h1 : checkExpr isCs ctx e1 with
    | err err => simp [h1] at hchk
    | ok l1 =>
      cases h2 : checkExpr isCs ctx e2 with
      | err err => simp [h1, h2] at hchk
      | ok l2 =>
        simp only [h1, h2] at hchk
        injection hchk with hj
        rcases SecLevel.join_eq_pub_iff.mp hj with ⟨hl1, hl2⟩
        subst hl1; subst hl2
        simp [evalExpr, ih1 hnodc.1 h1, ih2 hnodc.2 h2]
  | binXor e1 e2 ih1 ih2 =>
    simp only [countDeclassifySites, Nat.add_eq_zero_iff] at hnodc
    simp only [checkExpr] at hchk
    cases h1 : checkExpr isCs ctx e1 with
    | err err => simp [h1] at hchk
    | ok l1 =>
      cases h2 : checkExpr isCs ctx e2 with
      | err err => simp [h1, h2] at hchk
      | ok l2 =>
        simp only [h1, h2] at hchk
        injection hchk with hj
        rcases SecLevel.join_eq_pub_iff.mp hj with ⟨hl1, hl2⟩
        subst hl1; subst hl2
        simp [evalExpr, ih1 hnodc.1 h1, ih2 hnodc.2 h2]
  | ifExpr c t f ihc iht ihf =>
    simp only [countDeclassifySites, Nat.add_eq_zero_iff] at hnodc
    rcases hnodc with ⟨⟨hnc, hnt⟩, hnf⟩
    simp only [checkExpr] at hchk
    cases hc : checkExpr isCs ctx c with
    | err err => simp [hc] at hchk
    | ok lc =>
      simp only [hc] at hchk
      split at hchk
      · cases hchk
      · cases ht : checkExpr isCs ctx t with
        | err err => simp [ht] at hchk
        | ok lt =>
          cases hf : checkExpr isCs ctx f with
          | err err => simp [ht, hf] at hchk
          | ok lf =>
            simp only [ht, hf] at hchk
            injection hchk with hj
            rcases SecLevel.join_eq_pub_iff.mp hj with ⟨hlc, htf⟩
            rcases SecLevel.join_eq_pub_iff.mp htf with ⟨hlt, hlf⟩
            subst hlc; subst hlt; subst hlf
            simp [evalExpr, ihc hnc hc, iht hnt ht, ihf hnf hf]
  | declassifyCall sub _ =>
    simp [countDeclassifySites] at hnodc
  | annotDeclassify sub _ =>
    simp [countDeclassifySites] at hnodc
  | withoutSecret sub _ =>
    simp [countDeclassifySites] at hnodc
  | authGate g p ihg ihp =>
    simp only [countDeclassifySites, Nat.add_eq_zero_iff] at hnodc
    simp only [checkExpr] at hchk
    cases hg : checkExpr isCs ctx g with
    | err err => simp [hg] at hchk
    | ok lg =>
      cases hp : checkExpr isCs ctx p with
      | err err => simp [hg, hp] at hchk
      | ok lp =>
        simp only [hg, hp] at hchk
        split at hchk
        · rename_i hboth
          simp only [Bool.and_eq_true, beq_iff_eq] at hboth
          rcases hboth with ⟨hlg, hlp⟩
          subst hlg; subst hlp
          simp [evalExpr, ihg hnodc.1 hg, ihp hnodc.2 hp]
        · cases hchk
  | foreignCall arg iha =>
    simp only [countDeclassifySites] at hnodc
    simp only [checkExpr] at hchk
    cases ha : checkExpr isCs ctx arg with
    | err err => simp [ha] at hchk
    | ok la =>
      cases la with
      | sec => simp [ha] at hchk
      | pub => exact iha hnodc ha
  | publicReturn sub ihs =>
    simp only [countDeclassifySites] at hnodc
    simp only [checkExpr] at hchk
    cases hs : checkExpr isCs ctx sub with
    | err err => simp [hs] at hchk
    | ok ls =>
      cases ls with
      | sec => simp [hs] at hchk
      | pub => exact ihs hnodc hs

/-- Theorem 16 (L10 Explicit Declassify Boundary Necessity / Auditability Theorem):
    If a well-typed public expression `e` exhibits ANY observable sensitivity to secret
    inputs (`evalExpr env1 e ≠ evalExpr env2 e` on low-equivalent environments), then
    `countDeclassifySites e > 0` (at least one explicit auditable declassify site exists). -/
theorem secret_flow_requires_explicit_declassify
    (isCs : Bool) (ctx : TaintEnv) (e : Stage1Expr) (env1 env2 : ValEnv)
    (hchk : checkExpr isCs ctx e = .ok .pub)
    (hlow : EnvLowEquiv ctx env1 env2)
    (hdiff : evalExpr env1 e ≠ evalExpr env2 e) :
    countDeclassifySites e > 0 := by
  cases hc : countDeclassifySites e with
  | zero =>
    exact False.elim (hdiff (checkExpr_noDeclassify_noninterference isCs ctx e env1 env2 hc hchk hlow))
  | succ k => exact Nat.succ_pos k

/-- Theorem 17 (FFI `@foreign` Boundary Soundness):
    If `foreignCall arg` passes Stage1 taint checking and `arg` has no declassify sites,
    then the value crossing the FFI boundary is invariant under all secret perturbations. -/
theorem foreign_boundary_sound
    (isCs : Bool) (ctx : TaintEnv) (arg : Stage1Expr) (env1 env2 : ValEnv)
    (hnodc : countDeclassifySites arg = 0)
    (hchk : checkExpr isCs ctx (.foreignCall arg) = .ok .pub)
    (hlow : EnvLowEquiv ctx env1 env2) :
    evalExpr env1 arg = evalExpr env2 arg :=
  checkExpr_noDeclassify_noninterference isCs ctx (.foreignCall arg) env1 env2 hnodc hchk hlow

/-- Theorem 18 (Public Return Boundary Soundness):
    If `publicReturn body` passes Stage1 taint checking and `body` has no declassify sites,
    then the returned value is invariant under all secret perturbations. -/
theorem publicReturn_boundary_sound
    (isCs : Bool) (ctx : TaintEnv) (body : Stage1Expr) (env1 env2 : ValEnv)
    (hnodc : countDeclassifySites body = 0)
    (hchk : checkExpr isCs ctx (.publicReturn body) = .ok .pub)
    (hlow : EnvLowEquiv ctx env1 env2) :
    evalExpr env1 body = evalExpr env2 body :=
  checkExpr_noDeclassify_noninterference isCs ctx (.publicReturn body) env1 env2 hnodc hchk hlow

/-- Theorem 19 (AEAD Authenticated Declassify Fail-Closed Theorem — AES-GCM & ChaCha20-Poly1305):
    When constant-time tag verification fails (`evalExpr env tagOk = .val 0`),
    `authGate tagOk (declassifyCall pt)` ALWAYS returns `.authFailed` regardless of `pt`,
    preventing unauthenticated plaintext release. -/
theorem aead_authGate_fail_closed (env : ValEnv) (tagOk pt : Stage1Expr)
    (htagFail : evalExpr env tagOk = .val 0) :
    evalExpr env (.authGate tagOk (.declassifyCall pt)) = .authFailed := by
  simp [evalExpr, htagFail]

/-- Theorem 20 (AEAD Authenticated Declassify Exact Release):
    When constant-time tag verification succeeds (`evalExpr env tagOk = .val 1`),
    `authGate tagOk (declassifyCall pt)` releases the exact plaintext `evalExpr env pt`. -/
theorem aead_authGate_valid_release (env : ValEnv) (tagOk pt : Stage1Expr)
    (htagOk : evalExpr env tagOk = .val 1) :
    evalExpr env (.authGate tagOk (.declassifyCall pt)) = evalExpr env pt := by
  simp [evalExpr, htagOk]

/-! ============================================================================
    Part 5: Executable Counterexamples & Refutation Theorems via `decide`
    (Mirroring `audit_claude_l8_l10_secret_abi_declassify_rtg_tests.zed`)
    ============================================================================ -/

/-- Buggy pre-L8 single-index mask calculator that mistakenly indexed `sysvGprArg`
    using the unified parameter position `idx` (causing `f64` params to shift GPR bits
    and leaving `xmmMask = 0`). -/
def computeAbiMasksBuggyAux (idx : Nat) (gmask : Nat) : List ParamSpec → Nat
  | [] => gmask
  | p :: ps =>
    let gm' :=
      match p.lvl, sysvGprArg idx with
      | .sec, some gr => setBit gmask gr
      | _, _ => gmask
    computeAbiMasksBuggyAux (idx + 1) gm' ps

def computeAbiMasksBuggy (params : List ParamSpec) : DualBankTaint :=
  ⟨computeAbiMasksBuggyAux 0 0 params, 0, .pub⟩

/-- Exact L8 RTG signature `f(x: f64, k: secret int, p: public int)`. -/
def sigL8_f : List ParamSpec :=
  [⟨.f64Scalar, .pub⟩, ⟨.gpScalar, .sec⟩, ⟨.gpScalar, .pub⟩]

/-- Exact L8 RTG signature `g(a: int, sf: secret f64, b: int)`. -/
def sigL8_g : List ParamSpec :=
  [⟨.gpScalar, .pub⟩, ⟨.f64Scalar, .sec⟩, ⟨.gpScalar, .pub⟩]

/-- Exact L8 RTG signature `h_mix(x0: f64, a0: int, x1: secret f64, k1: secret int, x2: f64, p2: int)`. -/
def sigL8_h_mix : List ParamSpec :=
  [ ⟨.f64Scalar, .pub⟩, ⟨.gpScalar, .pub⟩, ⟨.f64Scalar, .sec⟩,
    ⟨.gpScalar, .sec⟩, ⟨.f64Scalar, .pub⟩, ⟨.gpScalar, .pub⟩ ]

/-- Exact L8 RTG signature `u_tagged(x: f64, u: secret taggedPair, p: int)`. -/
def sigL8_u_tagged : List ParamSpec :=
  [⟨.f64Scalar, .pub⟩, ⟨.taggedPair, .sec⟩, ⟨.gpScalar, .pub⟩]

/-- Exact L8 RTG signature `many_f`: 9 `f64` params where `x7` (`xmm7`) and `x8` (stack) are secret. -/
def sigL8_many_f : List ParamSpec :=
  [ ⟨.f64Scalar, .pub⟩, ⟨.f64Scalar, .pub⟩, ⟨.f64Scalar, .pub⟩, ⟨.f64Scalar, .pub⟩,
    ⟨.f64Scalar, .pub⟩, ⟨.f64Scalar, .pub⟩, ⟨.f64Scalar, .pub⟩,
    ⟨.f64Scalar, .sec⟩, ⟨.f64Scalar, .sec⟩ ]

/-- Exact L8 RTG signature `many_g`: 7 `int` params where `a5` (`r9`) and `a6` (stack) are secret. -/
def sigL8_many_g : List ParamSpec :=
  [ ⟨.gpScalar, .pub⟩, ⟨.gpScalar, .pub⟩, ⟨.gpScalar, .pub⟩, ⟨.gpScalar, .pub⟩,
    ⟨.gpScalar, .pub⟩, ⟨.gpScalar, .sec⟩, ⟨.gpScalar, .sec⟩ ]

/-- Benign loop body on `f(x, k, p)`: branches on public `p` (`rsi = 6`), XORs secret `k` (`rdi = 7`). -/
def progL8_f_benign : List MachInst :=
  [ .zeroGpr 0, .zeroGpr 1, .cmpGpr 1 6, .jccOnFlags, .gprXor 0 0 7, .zeroGpr 7, .zeroGpr 6 ]

/-- Leaky body on `f(x, k, p)`: branches on secret `k` (`rdi = 7 > 3`). -/
def progL8_f_leaky : List MachInst :=
  [ .zeroGpr 0, .cmpGprImm 7 3, .jccOnFlags ]

/-- Benign body on `g(a, sf, b)`: branches on public `b` (`rsi = 6 > 0`). -/
def progL8_g_benign : List MachInst :=
  [ .zeroGpr 0, .cmpGprImm 6 0, .jccOnFlags ]

/-- Leaky body on `g(a, sf, b)`: `ucomisd xmm0, xmm1; jcc` branching on secret `f64` in `xmm0`. -/
def progL8_g_leaky : List MachInst :=
  [ .zeroXmm 1, .ucomisdXmm 0 1, .jccOnFlags ]

/-- Theorem 21 (Executable Refutation of Buggy Single-Index L8 Masking):
    On `f(x: f64, k: secret int, p: public int)`:
    - Correct L8 produces `gprMask = 128` (`rdi`), `xmmMask = 0`, accepts `progL8_f_benign`,
      and rejects `progL8_f_leaky`.
    - Buggy single-index L8 produces `gprMask = 64` (`rsi`), FALSELY ACCEPTS the secret-branch
      leak `progL8_f_leaky`, and FALSELY REJECTS `progL8_f_benign`.
    - Concrete execution of `progL8_f_leaky` diverges in its branch trace on `k = 1` vs `k = 9`. -/
theorem refutation_buggy_l8_f64_before_secret_int :
    (computeAbiMasks sigL8_f).gprMask = 128 ∧
    (computeAbiMasks sigL8_f).xmmMask = 0 ∧
    (verifyMachProg (initTaintFromAbi sigL8_f) progL8_f_benign).isSome = true ∧
    (verifyMachProg (initTaintFromAbi sigL8_f) progL8_f_leaky).isNone = true ∧
    (computeAbiMasksBuggy sigL8_f).gprMask = 64 ∧
    (verifyMachProg (computeAbiMasksBuggy sigL8_f) progL8_f_leaky).isSome = true ∧
    (verifyMachProg (computeAbiMasksBuggy sigL8_f) progL8_f_benign).isNone = true ∧
    (execMachProg (loadAbiArgs [.f64 42, .gp 1, .gp 10]) progL8_f_leaky).2 ≠
    (execMachProg (loadAbiArgs [.f64 42, .gp 9, .gp 10]) progL8_f_leaky).2 := by
  decide

/-- Theorem 22 (Executable Refutation of Missing XMM Secret Taint on `g(a, sf, b)`):
    Correct L8 sets `xmmMask = 1` (`xmm0`) and rejects `ucomisd xmm0, xmm1; jcc`,
    whereas buggy L8 leaves `xmmMask = 0` and falsely accepts the XMM side-channel leak. -/
theorem refutation_buggy_l8_secret_f64_xmm0 :
    (computeAbiMasks sigL8_g).gprMask = 0 ∧
    (computeAbiMasks sigL8_g).xmmMask = 1 ∧
    (verifyMachProg (initTaintFromAbi sigL8_g) progL8_g_benign).isSome = true ∧
    (verifyMachProg (initTaintFromAbi sigL8_g) progL8_g_leaky).isNone = true ∧
    (computeAbiMasksBuggy sigL8_g).xmmMask = 0 ∧
    (verifyMachProg (computeAbiMasksBuggy sigL8_g) progL8_g_leaky).isSome = true ∧
    (execMachProg (loadAbiArgs [.gp 5, .f64 0, .gp 1]) progL8_g_leaky).2 ≠
    (execMachProg (loadAbiArgs [.gp 5, .f64 7, .gp 1]) progL8_g_leaky).2 := by
  decide

/-- Theorem 23 (Exact L8 Regression Suite Parity — `h_mix`, `u_tagged`, `many_f`, `many_g`):
    Matches every bitmask constant in `audit_claude_l8_l10_secret_abi_declassify_rtg_tests.zed`:
    - `h_mix`: `gprMask = 64` (`rsi`), `xmmMask = 2` (`xmm1`)
    - `u_tagged`: `gprMask = 192` (`rdi | rsi`), `xmmMask = 0`
    - `many_f`: `gprMask = 0`, `xmmMask = 128` (`xmm7` only; 9th `f64` spills)
    - `many_g`: `gprMask = 512` (`r9` only; 7th `int` spills), `xmmMask = 0`. -/
theorem l8_rtg_suite_exact_masks :
    (computeAbiMasks sigL8_h_mix).gprMask = 64 ∧
    (computeAbiMasks sigL8_h_mix).xmmMask = 2 ∧
    (computeAbiMasks sigL8_u_tagged).gprMask = 192 ∧
    (computeAbiMasks sigL8_u_tagged).xmmMask = 0 ∧
    (computeAbiMasks sigL8_many_f).gprMask = 0 ∧
    (computeAbiMasks sigL8_many_f).xmmMask = 128 ∧
    (computeAbiMasks sigL8_many_g).gprMask = 512 ∧
    (computeAbiMasks sigL8_many_g).xmmMask = 0 := by
  decide

/-- Variable `0` is `#secret` (`key`/`pt`), variable `1` is `#public` (`tagOk`/`aad`). -/
def ctxSecret0Pub1 : TaintEnv
  | 0 => .sec
  | _ => .pub

/-- Theorem 24 (Executable L10 Refutation — Unannotated Secret Escape Rejected,
    Explicit Declassify Accepted):
    - Direct secret crossing `@foreign` is rejected with `.secretCrossesForeignWithoutDeclassify`.
    - Direct secret returning from public function is rejected with `.secretEscapesPublicReturn`.
    - Implicit-flow `if secret then 1 else 0` returning publicly is rejected.
    - Explicit `declassify(...)`, `@declassify`, and `without secret` all pass as `.ok .pub`. -/
theorem refutation_l10_unannotated_secret_boundaries :
    checkExpr false ctxSecret0Pub1 (.foreignCall (.var 0)) =
      .err .secretCrossesForeignWithoutDeclassify ∧
    checkExpr false ctxSecret0Pub1 (.publicReturn (.var 0)) =
      .err .secretEscapesPublicReturn ∧
    checkExpr false ctxSecret0Pub1 (.publicReturn (.ifExpr (.var 0) (.litPub 1) (.litPub 0))) =
      .err .secretEscapesPublicReturn ∧
    checkExpr true ctxSecret0Pub1 (.ifExpr (.var 0) (.litPub 1) (.litPub 0)) =
      .err .secretBranchInCryptosafe ∧
    checkExpr false ctxSecret0Pub1 (.foreignCall (.declassifyCall (.var 0))) = .ok .pub ∧
    checkExpr false ctxSecret0Pub1 (.publicReturn (.annotDeclassify (.var 0))) = .ok .pub ∧
    checkExpr false ctxSecret0Pub1 (.publicReturn (.withoutSecret (.var 0))) = .ok .pub := by
  decide

/-- Theorem 25 (Executable L10 AEAD Authenticated Declassify Counterexample & Pass):
    - Unwrapped secret inside `authGate` is rejected with `.unauthenticatedSecretGate`.
    - Authenticated `authGate tagOk (declassifyCall pt)` passes static checking as `.ok .pub`.
    - On tampered tag (`tagOk = 0`), two distinct secrets (`0x48` vs `0x99`) both yield `.authFailed`.
    - On valid tag (`tagOk = 1`), the exact plaintext (`0x48` vs `0x99`) is released. -/
theorem l10_aead_authenticated_declassify_witness :
    let envBad1 : ValEnv := fun x => if x = 0 then 0x48 else 0
    let envBad2 : ValEnv := fun x => if x = 0 then 0x99 else 0
    let envOk1  : ValEnv := fun x => if x = 0 then 0x48 else 1
    let envOk2  : ValEnv := fun x => if x = 0 then 0x99 else 1
    let eUnsafe := Stage1Expr.authGate (.var 1) (.var 0)
    let eSafe   := Stage1Expr.authGate (.var 1) (.declassifyCall (.var 0))
    checkExpr true ctxSecret0Pub1 eUnsafe = .err .unauthenticatedSecretGate ∧
    checkExpr true ctxSecret0Pub1 eSafe = .ok .pub ∧
    evalExpr envBad1 eSafe = .authFailed ∧
    evalExpr envBad2 eSafe = .authFailed ∧
    evalExpr envOk1 eSafe = .val 0x48 ∧
    evalExpr envOk2 eSafe = .val 0x99 := by
  decide

end ZedVerify.Stage1L8L10SecretAbiDeclassifySound
