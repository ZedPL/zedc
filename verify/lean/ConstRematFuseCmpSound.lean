/-
  Wave O8 Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wave O4 Pillar 3 — Immediate-Only `IR_CONST_I64` Elision, Spilled `i32` Constant
  Rematerialization (`xor32`/`mov_ri32`) vs `>i32` Spill Retention, and Non-Adjacent
  Same-Block `IR_CMP + IR_BR_IF` Fusion (`extend_fused_cmp_live`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ConstRematFuseCmpSound.lean
  Mirrors:
    zed/backend/x64_full/regalloc.zed
    zed/backend/x64_full/x64_fast_lower.zed

  Complete zero-trust, zero-import formal proofs covering all three Wave O4 Pillar 3
  mechanisms plus three explicit fail-closed negative-control counterexample theorems:

    Part 1 — Immediate-Only `IR_CONST_I64` Elision (`x64_fast_lower.zed`)
      - Positive:
          * `swapCC_involutive`
          * `swapCC_sound`
          * `u1_first_precedence_no_elide_u0`
          * `imm_only_const_elision_use_sound`
          * `imm_only_const_elision_prog_sound`
      - Negative Control 1:
          * `neg_unfoldable_call_arg_const_elision_unsound`

    Part 2 — Spilled `i32` Constant Rematerialization (`xor32`/`mov_ri32`) vs `>i32`
             Spill Retention (`regalloc.zed`, `x64_fast_lower.zed`)
      - Positive:
          * `signExtend32_eq_of_fitsI32`
          * `spilled_i32_remat_sound`
          * `spilled_gt_i32_retention_sound`
      - Negative Control 2:
          * `neg_gt_i32_remat_truncation_unsound`

    Part 3 — Non-Adjacent Same-Block `IR_CMP + IR_BR_IF` Fusion under
             `extend_fused_cmp_live` & No Intervening Call / Checked-Int / FMA
      - Positive:
          * `extendFusedCmpLive_keeps_operands_live`
          * `safe_intervening_preserves_reg`
          * `non_adjacent_fused_cmp_br_if_sound`
      - Negative Control 3:
          * `neg_intervening_call_clobbers_caller_saved_operand`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ConstRematFuseCmpSound.lean
-/

namespace ZedVerify.ConstRematFuseCmpSound

/-! ============================================================================
    Common Primitives: Signed 32-bit Immediate Range & Condition Codes
    ============================================================================ -/

/-- Virtual register identifier (`0..<N`). -/
abbrev VReg := Nat

/-- Physical x86-64 GPR identifier (`0..=15`). -/
abbrev PhysReg := Nat

/-- Stack spill slot identifier. -/
abbrev SpillSlot := Nat

/-- Basic-block label identifier. -/
abbrev BlockId := Nat

/-- Signed 32-bit minimum: `-2^31 = -2147483648`. -/
def I32_MIN : Int := -(2 ^ 31)

/-- Signed 32-bit maximum: `2^31 - 1 = 2147483647`. -/
def I32_MAX : Int := 2 ^ 31 - 1

/-- `2^31 = 2147483648`. -/
def TWO31 : Int := 2 ^ 31

/-- `2^32 = 4294967296`. -/
def TWO32 : Int := 2 ^ 32

/-- Exact `fits_i32` predicate matching `zed/backend/x64_full/bytes_util.zed`. -/
def fitsI32 (v : Int) : Bool :=
  decide (I32_MIN ≤ v ∧ v ≤ I32_MAX)

theorem fitsI32_iff (v : Int) : fitsI32 v = true ↔ I32_MIN ≤ v ∧ v ≤ I32_MAX := by
  simp [fitsI32]

theorem fitsI32_zero : fitsI32 0 = true := by
  decide

/-- Architectural x86-64 sign-extension of a 32-bit immediate to 64 bits (`mov r64, imm32`). -/
def signExtend32 (v : Int) : Int :=
  let u := v % TWO32
  if u < TWO31 then u else u - TWO32

/-- Condition codes supported by `FAST_CC_SWAP` in `zed/backend/x64_full/x64_fast_lower.zed`. -/
inductive CondCode where
  | eq | ne
  | lt | le | gt | ge
  | b  | be | a  | ae
  deriving DecidableEq, Repr

/-- Exact bijective involution `FAST_CC_SWAP` (`C cmp x` ↔ `x swap(cmp) C`). -/
def swapCC : CondCode → CondCode
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .b  => .a
  | .be => .ae
  | .a  => .b
  | .ae => .be

/-- Semantic evaluation of `x cc y` on 64-bit integer values (signed for `lt/le/gt/ge`,
    unsigned-mod-`2^64` modeled via `Int` comparison for `b/be/a/ae`). -/
def evalCC (cc : CondCode) (x y : Int) : Bool :=
  match cc with
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .b  => decide (x % (2 ^ 64) < y % (2 ^ 64))
  | .be => decide (x % (2 ^ 64) ≤ y % (2 ^ 64))
  | .a  => decide (x % (2 ^ 64) > y % (2 ^ 64))
  | .ae => decide (x % (2 ^ 64) ≥ y % (2 ^ 64))

/-- **Theorem 1a (`swapCC_involutive`)**: `FAST_CC_SWAP` is an exact involution. -/
theorem swapCC_involutive (cc : CondCode) : swapCC (swapCC cc) = cc := by
  cases cc <;> rfl

/-- **Theorem 1b (`swapCC_sound`)**: Swapping operands and applying `FAST_CC_SWAP`
    preserves exact comparison semantics for every condition code. -/
theorem swapCC_sound (cc : CondCode) (x y : Int) :
    evalCC (swapCC cc) x y = evalCC cc y x := by
  cases cc <;> simp [swapCC, evalCC]
  · exact eq_comm
  · exact eq_comm

/-! ============================================================================
    Part 1: Immediate-Only `IR_CONST_I64` Elision (`x64_fast_lower.zed`)
    ============================================================================ -/

/-- Shift operation kinds (`IR_SHL`, `IR_SAR`, `IR_SHR`). -/
inductive ShiftKind where
  | shl | sar | shr
  deriving DecidableEq, Repr

/-- Shift count range `0..=63` (`WIDTH[#shift_mask_64]`). -/
def validShiftImm (v : Int) : Bool :=
  decide (0 ≤ v ∧ v ≤ 63)

/-- Low-ZIR use sites relevant to immediate-only `IR_CONST_I64` elision. -/
inductive UseSite where
  | cmp     (u0 u1 : VReg) (cc : CondCode) (isChecked : Bool)
  | add     (u0 u1 : VReg) (isChecked : Bool)
  | sub     (u0 u1 : VReg) (isChecked : Bool)
  | bitAnd  (u0 u1 : VReg) (isChecked : Bool)
  | bitXor  (u0 u1 : VReg) (isChecked : Bool)
  | shift   (k : ShiftKind) (u0 u1 : VReg) (isChecked : Bool)
  | callArg (arg : VReg)
  | retVal  (arg : VReg)
  deriving DecidableEq, Repr

/-- Returns `true` iff `UseSite` references virtual register `v`. -/
def usesVReg (v : VReg) : UseSite → Bool
  | .cmp u0 u1 _ _      => v == u0 || v == u1
  | .add u0 u1 _        => v == u0 || v == u1
  | .sub u0 u1 _        => v == u0 || v == u1
  | .bitAnd u0 u1 _     => v == u0 || v == u1
  | .bitXor u0 u1 _     => v == u0 || v == u1
  | .shift _ u0 u1 _    => v == u0 || v == u1
  | .callArg arg        => v == arg
  | .retVal arg         => v == arg

/-- Constant-environment map: `constEnv v = some c` iff `v` is an `IR_CONST_I64` with immediate `c`. -/
abbrev ConstEnv := VReg → Option Int

/-- Exact `u1`-first immediate-folding operand selector matching `mark_dead_and_folded_insts`,
    `fast_emit_cmp_flags`, and `try_alu_imm_superopt` in `zed/backend/x64_full/`.
    Returns `some (v, c)` when lowering folds operand `v` as inline immediate `c` without
    reading `v`'s register/spill home, or `none` when all operands are read from register/spill. -/
def foldedOperand (constEnv : ConstEnv) (noBmi : Bool) : UseSite → Option (VReg × Int)
  | .cmp u0 u1 _ isChecked =>
    if isChecked then none
    else match constEnv u1 with
      | some v1 =>
        if v1 == 0 then some (u1, 0)
        else if fitsI32 v1 then some (u1, v1)
        else match constEnv u0 with
          | some v0 =>
            if v0 == 0 then some (u0, 0)
            else if fitsI32 v0 then some (u0, v0)
            else none
          | none => none
      | none =>
        match constEnv u0 with
        | some v0 =>
          if v0 == 0 then some (u0, 0)
          else if fitsI32 v0 then some (u0, v0)
          else none
        | none => none
  | .add u0 u1 isChecked =>
    if isChecked then none
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then some (u1, v1) else none
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then some (u0, v0) else none
        | none => none
  | .bitAnd u0 u1 isChecked =>
    if isChecked || !noBmi then none
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then some (u1, v1) else none
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then some (u0, v0) else none
        | none => none
  | .bitXor u0 u1 isChecked =>
    if isChecked || !noBmi then none
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then some (u1, v1) else none
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then some (u0, v0) else none
        | none => none
  | .sub u0 u1 isChecked =>
    if isChecked || (constEnv u0 == some 0) then none
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then some (u1, v1) else none
      | none => none
  | .shift _ _ u1 isChecked =>
    if isChecked || !noBmi then none
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 && validShiftImm v1 then some (u1, v1) else none
      | none => none
  | .callArg _ => none
  | .retVal _  => none

/-- **Theorem 1c (`u1_first_precedence_no_elide_u0`)**:
    In `add`/`and`/`xor`, whenever `u1` is a constant (`constEnv u1 = some c1`) and `u0 ≠ u1`,
    `foldedOperand` NEVER selects `u0` — even if `c1` exceeds `i32` and `u0` fits in `i32`.
    This matches the `u1`-first precedence in `try_alu_imm_superopt` and `mark_dead_and_folded_insts`. -/
theorem u1_first_precedence_no_elide_u0
    (constEnv : ConstEnv) (noBmi : Bool) (u0 u1 : VReg) (c1 : Int) (isChecked : Bool)
    (hNe : u0 ≠ u1) (hc1 : constEnv u1 = some c1) :
    (∀ c0, foldedOperand constEnv noBmi (.add u0 u1 isChecked) ≠ some (u0, c0)) ∧
    (∀ c0, foldedOperand constEnv noBmi (.bitAnd u0 u1 isChecked) ≠ some (u0, c0)) ∧
    (∀ c0, foldedOperand constEnv noBmi (.bitXor u0 u1 isChecked) ≠ some (u0, c0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c0
    simp only [foldedOperand, hc1]
    cases isChecked <;> simp
    cases hfit : fitsI32 c1 <;> simp [hNe.symm]
  · intro c0
    simp only [foldedOperand, hc1]
    cases isChecked <;> cases noBmi <;> simp
    cases hfit : fitsI32 c1 <;> simp [hNe.symm]
  · intro c0
    simp only [foldedOperand, hc1]
    cases isChecked <;> cases noBmi <;> simp
    cases hfit : fitsI32 c1 <;> simp [hNe.symm]

/-- Commutative bitwise/arithmetic operator model (abstracted on `Int` with commutativity for
    `bitAnd`/`bitXor` and exact integer semantics for `add`/`sub`/`cmp`/`shift`). -/
structure AluOps where
  evalAnd   : Int → Int → Int
  evalXor   : Int → Int → Int
  evalShift : ShiftKind → Int → Int → Int
  and_comm  : ∀ a b, evalAnd a b = evalAnd b a
  xor_comm  : ∀ a b, evalXor a b = evalXor b a

/-- Value environment mapping each virtual register to its current runtime 64-bit integer. -/
abbrev VRegEnv := VReg → Int

/-- Functional update `ρ[v ↦ val]`. -/
def setVReg (ρ : VRegEnv) (v : VReg) (val : Int) : VRegEnv :=
  fun x => if x == v then val else ρ x

theorem setVReg_same (ρ : VRegEnv) (v : VReg) (val : Int) :
    setVReg ρ v val v = val := by
  simp [setVReg]

theorem setVReg_other (ρ : VRegEnv) (v x : VReg) (val : Int) (h : x ≠ v) :
    setVReg ρ v val x = ρ x := by
  simp [setVReg, beq_false_of_ne h]

/-- Baseline (non-elided) semantic evaluation of a `UseSite`: reads every operand from `ρ`. -/
def evalUseBaseline (ops : AluOps) (ρ : VRegEnv) : UseSite → Int
  | .cmp u0 u1 cc _    => if evalCC cc (ρ u0) (ρ u1) then 1 else 0
  | .add u0 u1 _       => ρ u0 + ρ u1
  | .sub u0 u1 _       => ρ u0 - ρ u1
  | .bitAnd u0 u1 _    => ops.evalAnd (ρ u0) (ρ u1)
  | .bitXor u0 u1 _    => ops.evalXor (ρ u0) (ρ u1)
  | .shift k u0 u1 _   => ops.evalShift k (ρ u0) (ρ u1)
  | .callArg arg       => ρ arg
  | .retVal arg        => ρ arg

/-- Lowered evaluation of a `UseSite` with immediate folding (`u1`-first precedence):
    when `foldedOperand` returns `some (vf, imm)`, the folded operand uses `imm` inline
    instead of reading `ρ vf`. -/
def evalUseFolded (ops : AluOps) (constEnv : ConstEnv) (noBmi : Bool) (ρ : VRegEnv)
    (u : UseSite) : Int :=
  match u with
  | .cmp u0 u1 cc isChecked =>
    if isChecked then
      if evalCC cc (ρ u0) (ρ u1) then 1 else 0
    else match constEnv u1 with
      | some v1 =>
        if v1 == 0 then
          if evalCC cc (ρ u0) 0 then 1 else 0
        else if fitsI32 v1 then
          if evalCC cc (ρ u0) v1 then 1 else 0
        else match constEnv u0 with
          | some v0 =>
            if v0 == 0 then
              if evalCC (swapCC cc) (ρ u1) 0 then 1 else 0
            else if fitsI32 v0 then
              if evalCC (swapCC cc) (ρ u1) v0 then 1 else 0
            else
              if evalCC cc (ρ u0) (ρ u1) then 1 else 0
          | none => if evalCC cc (ρ u0) (ρ u1) then 1 else 0
      | none =>
        match constEnv u0 with
        | some v0 =>
          if v0 == 0 then
            if evalCC (swapCC cc) (ρ u1) 0 then 1 else 0
          else if fitsI32 v0 then
            if evalCC (swapCC cc) (ρ u1) v0 then 1 else 0
          else
            if evalCC cc (ρ u0) (ρ u1) then 1 else 0
        | none => if evalCC cc (ρ u0) (ρ u1) then 1 else 0
  | .add u0 u1 isChecked =>
    if isChecked then ρ u0 + ρ u1
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then ρ u0 + v1 else ρ u0 + ρ u1
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then ρ u1 + v0 else ρ u0 + ρ u1
        | none => ρ u0 + ρ u1
  | .bitAnd u0 u1 isChecked =>
    if isChecked || !noBmi then ops.evalAnd (ρ u0) (ρ u1)
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then ops.evalAnd (ρ u0) v1 else ops.evalAnd (ρ u0) (ρ u1)
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then ops.evalAnd (ρ u1) v0 else ops.evalAnd (ρ u0) (ρ u1)
        | none => ops.evalAnd (ρ u0) (ρ u1)
  | .bitXor u0 u1 isChecked =>
    if isChecked || !noBmi then ops.evalXor (ρ u0) (ρ u1)
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then ops.evalXor (ρ u0) v1 else ops.evalXor (ρ u0) (ρ u1)
      | none =>
        match constEnv u0 with
        | some v0 => if fitsI32 v0 then ops.evalXor (ρ u1) v0 else ops.evalXor (ρ u0) (ρ u1)
        | none => ops.evalXor (ρ u0) (ρ u1)
  | .sub u0 u1 isChecked =>
    if isChecked then ρ u0 - ρ u1
    else if constEnv u0 == some 0 then 0 - ρ u1
    else match constEnv u1 with
      | some v1 => if fitsI32 v1 then ρ u0 - v1 else ρ u0 - ρ u1
      | none => ρ u0 - ρ u1
  | .shift k u0 u1 isChecked =>
    if isChecked || !noBmi then ops.evalShift k (ρ u0) (ρ u1)
    else match constEnv u1 with
      | some v1 =>
        if fitsI32 v1 && validShiftImm v1 then ops.evalShift k (ρ u0) v1
        else ops.evalShift k (ρ u0) (ρ u1)
      | none => ops.evalShift k (ρ u0) (ρ u1)
  | .callArg arg => ρ arg
  | .retVal arg  => ρ arg

/-- `constEnv` agrees with runtime environment `ρ` on all other constants `w ≠ v`. -/
def ConstEnvAgreesExcept (constEnv : ConstEnv) (ρ : VRegEnv) (v : VReg) : Prop :=
  ∀ w c, w ≠ v → constEnv w = some c → ρ w = c

/-- A constant `v` (`constEnv v = some c`, `fitsI32 c = true`) is **immediate-only** over `uses`
    iff every use site in `uses` that references `v` folds `v` inline (and does not use `v`
    in the non-folded operand slot). -/
def IsImmOnlyConst (constEnv : ConstEnv) (noBmi : Bool) (v : VReg) (c : Int)
    (uses : List UseSite) : Prop :=
  constEnv v = some c ∧
  fitsI32 c = true ∧
  ∀ u ∈ uses, usesVReg v u = true →
    foldedOperand constEnv noBmi u = some (v, c) ∧
    match u with
    | .cmp u0 u1 _ _    => u0 ≠ u1
    | .add u0 u1 _      => u0 ≠ u1
    | .sub u0 u1 _      => u0 ≠ u1
    | .bitAnd u0 u1 _   => u0 ≠ u1
    | .bitXor u0 u1 _   => u0 ≠ u1
    | .shift _ u0 u1 _  => u0 ≠ u1
    | .callArg _        => False
    | .retVal _         => False

/-- Emitted byte count for `IR_CONST_I64 v c`: `0` when elided (`isImmOnly = true`),
    positive otherwise (`3` for `xor32`, `7` for `mov_ri32`, `10` for `movabs`). -/
def constEmitBytes (elide : Bool) (c : Int) : Nat :=
  if elide then 0
  else if c == 0 then 3
  else if fitsI32 c then 7
  else 10

/-- **Theorem 1d (`imm_only_const_elision_use_sound`)**:
    For any single use site `u`, if `v` is an immediate-only `IR_CONST_I64 c` (either `u` does
    not use `v`, or `u` folds `v` as an inline `fitsI32` immediate with distinct operands) and
    `constEnv` agrees with `ρ` on all other constants `w ≠ v`, then evaluating `u` with `v`
    **elided** (leaving arbitrary stale value `ρ v` untouched) produces the **exact same value**
    as baseline evaluation with `v ↦ c` materialized into `ρ`! -/
theorem imm_only_const_elision_use_sound
    (ops : AluOps) (constEnv : ConstEnv) (noBmi : Bool)
    (ρ : VRegEnv) (v : VReg) (c : Int) (u : UseSite)
    (hAgree : ConstEnvAgreesExcept constEnv ρ v)
    (hFold : usesVReg v u = true →
      foldedOperand constEnv noBmi u = some (v, c) ∧
      match u with
      | .cmp u0 u1 _ _    => u0 ≠ u1
      | .add u0 u1 _      => u0 ≠ u1
      | .sub u0 u1 _      => u0 ≠ u1
      | .bitAnd u0 u1 _   => u0 ≠ u1
      | .bitXor u0 u1 _   => u0 ≠ u1
      | .shift _ u0 u1 _  => u0 ≠ u1
      | .callArg _        => False
      | .retVal _         => False) :
    evalUseFolded ops constEnv noBmi ρ u = evalUseBaseline ops (setVReg ρ v c) u := by
  have hVal : ∀ w x, constEnv w = some x → w ≠ v → ρ w = x := fun w x hc hne => hAgree w x hne hc
  cases u with
  | cmp u0 u1 cc isChecked =>
    by_cases hv : usesVReg v (.cmp u0 u1 cc isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf
        simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          simp only [h1] at hf ⊢
          by_cases hz1 : v1 == 0
          · simp only [hz1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
            obtain ⟨rfl, rfl⟩ := hf
            rw [setVReg_other ρ u1 u0 0 hne, setVReg_same]
          · simp only [hz1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
            by_cases hf1 : fitsI32 v1
            · simp only [hf1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
            · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
              cases h0 : constEnv u0 with
              | none => simp [h0] at hf
              | some v0 =>
                simp only [h0] at hf ⊢
                by_cases hz0 : v0 == 0
                · simp only [hz0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
                  obtain ⟨rfl, rfl⟩ := hf
                  rw [setVReg_same, setVReg_other ρ u0 u1 0 hne.symm, swapCC_sound]
                · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                  by_cases hf0 : fitsI32 v0
                  · simp only [hf0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
                    obtain ⟨rfl, rfl⟩ := hf
                    rw [setVReg_same, setVReg_other ρ u0 u1 v0 hne.symm, swapCC_sound]
                  · simp [hf0] at hf
        | none =>
          simp only [h1] at hf ⊢
          cases h0 : constEnv u0 with
          | none => simp [h0] at hf
          | some v0 =>
            simp only [h0] at hf ⊢
            by_cases hz0 : v0 == 0
            · simp only [hz0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_same, setVReg_other ρ u0 u1 0 hne.symm, swapCC_sound]
            · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hf ⊢
              by_cases hf0 : fitsI32 v0
              · simp only [hf0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
                obtain ⟨rfl, rfl⟩ := hf
                rw [setVReg_same, setVReg_other ρ u0 u1 v0 hne.symm, swapCC_sound]
              · simp [hf0] at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
          by_cases hz1 : v1 == 0
          · have hz1' : v1 = 0 := by simpa using hz1
            simp [hv1, hz1']
          · by_cases hf1 : fitsI32 v1
            · simp [hz1, hf1, hv1]
            · cases h0 : constEnv u0 with
              | none => simp [hz1, hf1]
              | some v0 =>
                have hv0 : ρ u0 = v0 := hVal u0 v0 h0 hne0
                by_cases hz0 : v0 == 0
                · have hz0' : v0 = 0 := by simpa using hz0
                  simp [hz1, hf1, hv0, hz0', swapCC_sound]
                · by_cases hf0 : fitsI32 v0
                  · simp [hz1, hf1, hz0, hf0, hv0, swapCC_sound]
                  · simp [hz1, hf1, hz0, hf0]
        | none =>
          cases h0 : constEnv u0 with
          | none => simp
          | some v0 =>
            have hv0 : ρ u0 = v0 := hVal u0 v0 h0 hne0
            by_cases hz0 : v0 == 0
            · have hz0' : v0 = 0 := by simpa using hz0
              simp [hv0, hz0', swapCC_sound]
            · by_cases hf0 : fitsI32 v0
              · simp [hz0, hf0, hv0, swapCC_sound]
              · simp [hz0, hf0]
      · simp
  | add u0 u1 isChecked =>
    by_cases hv : usesVReg v (.add u0 u1 isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf
        simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          simp only [h1] at hf ⊢
          by_cases hf1 : fitsI32 v1
          · simp only [hf1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
            obtain ⟨rfl, rfl⟩ := hf
            rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
          · simp [hf1] at hf
        | none =>
          simp only [h1] at hf ⊢
          cases h0 : constEnv u0 with
          | none => simp [h0] at hf
          | some v0 =>
            simp only [h0] at hf ⊢
            by_cases hf0 : fitsI32 v0
            · simp only [hf0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_same, setVReg_other ρ u0 u1 v0 hne.symm]
              exact Int.add_comm (ρ u1) v0
            · simp [hf0] at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
          by_cases hf1 : fitsI32 v1 <;> simp [hf1, hv1]
        | none =>
          cases h0 : constEnv u0 with
          | none => simp
          | some v0 =>
            have hv0 : ρ u0 = v0 := hVal u0 v0 h0 hne0
            by_cases hf0 : fitsI32 v0
            · simp only [hf0, ↓reduceIte, hv0]; exact Int.add_comm (ρ u1) v0
            · simp [hf0]
      · simp
  | sub u0 u1 isChecked =>
    by_cases hv : usesVReg v (.sub u0 u1 isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked
      · by_cases hz0 : (constEnv u0 == some 0) = true
        · simp [hz0] at hf
        · simp only [Bool.false_eq_true, hz0, Bool.or_self, ↓reduceIte] at hf
          simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, hz0, ↓reduceIte]
          cases h1 : constEnv u1 with
          | none => simp [h1] at hf
          | some v1 =>
            simp only [h1] at hf ⊢
            by_cases hf1 : fitsI32 v1
            · simp only [hf1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
            · simp [hf1] at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hz0 : (constEnv u0 == some 0) = true
        · have hc0 : constEnv u0 = some 0 := by simpa using hz0
          have hv0 : ρ u0 = 0 := hVal u0 0 hc0 hne0
          simp [hz0, hv0]
        · simp only [hz0]
          cases h1 : constEnv u1 with
          | none => simp
          | some v1 =>
            have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
            simp [hv1]
      · simp
  | bitAnd u0 u1 isChecked =>
    by_cases hv : usesVReg v (.bitAnd u0 u1 isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked <;> cases noBmi
      · simp at hf
      · simp only [Bool.false_eq_true, Bool.not_true, Bool.or_self, ↓reduceIte] at hf
        simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, Bool.not_true, Bool.or_self,
          ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          simp only [h1] at hf ⊢
          by_cases hf1 : fitsI32 v1
          · simp only [hf1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
            obtain ⟨rfl, rfl⟩ := hf
            rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
          · simp [hf1] at hf
        | none =>
          simp only [h1] at hf ⊢
          cases h0 : constEnv u0 with
          | none => simp [h0] at hf
          | some v0 =>
            simp only [h0] at hf ⊢
            by_cases hf0 : fitsI32 v0
            · simp only [hf0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_same, setVReg_other ρ u0 u1 v0 hne.symm]
              exact ops.and_comm (ρ u1) v0
            · simp [hf0] at hf
      · simp at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked <;> cases noBmi <;> simp
      cases h1 : constEnv u1 with
      | some v1 =>
        have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
        by_cases hf1 : fitsI32 v1 <;> simp [hf1, hv1]
      | none =>
        cases h0 : constEnv u0 with
        | none => simp
        | some v0 =>
          have hv0 : ρ u0 = v0 := hVal u0 v0 h0 hne0
          by_cases hf0 : fitsI32 v0
          · simp only [hf0, ↓reduceIte, hv0]; exact ops.and_comm (ρ u1) v0
          · simp [hf0]
  | bitXor u0 u1 isChecked =>
    by_cases hv : usesVReg v (.bitXor u0 u1 isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked <;> cases noBmi
      · simp at hf
      · simp only [Bool.false_eq_true, Bool.not_true, Bool.or_self, ↓reduceIte] at hf
        simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, Bool.not_true, Bool.or_self,
          ↓reduceIte]
        cases h1 : constEnv u1 with
        | some v1 =>
          simp only [h1] at hf ⊢
          by_cases hf1 : fitsI32 v1
          · simp only [hf1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
            obtain ⟨rfl, rfl⟩ := hf
            rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
          · simp [hf1] at hf
        | none =>
          simp only [h1] at hf ⊢
          cases h0 : constEnv u0 with
          | none => simp [h0] at hf
          | some v0 =>
            simp only [h0] at hf ⊢
            by_cases hf0 : fitsI32 v0
            · simp only [hf0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
              obtain ⟨rfl, rfl⟩ := hf
              rw [setVReg_same, setVReg_other ρ u0 u1 v0 hne.symm]
              exact ops.xor_comm (ρ u1) v0
            · simp [hf0] at hf
      · simp at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked <;> cases noBmi <;> simp
      cases h1 : constEnv u1 with
      | some v1 =>
        have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
        by_cases hf1 : fitsI32 v1 <;> simp [hf1, hv1]
      | none =>
        cases h0 : constEnv u0 with
        | none => simp
        | some v0 =>
          have hv0 : ρ u0 = v0 := hVal u0 v0 h0 hne0
          by_cases hf0 : fitsI32 v0
          · simp only [hf0, ↓reduceIte, hv0]; exact ops.xor_comm (ρ u1) v0
          · simp [hf0]
  | shift k u0 u1 isChecked =>
    by_cases hv : usesVReg v (.shift k u0 u1 isChecked) = true
    · obtain ⟨hf, hne⟩ := hFold hv
      simp only [foldedOperand] at hf
      cases isChecked <;> cases noBmi
      · simp at hf
      · simp only [Bool.false_eq_true, Bool.not_true, Bool.or_self, ↓reduceIte] at hf
        simp only [evalUseFolded, evalUseBaseline, Bool.false_eq_true, Bool.not_true, Bool.or_self,
          ↓reduceIte]
        cases h1 : constEnv u1 with
        | none => simp [h1] at hf
        | some v1 =>
          simp only [h1] at hf ⊢
          by_cases hok : (fitsI32 v1 && validShiftImm v1) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hf ⊢
            obtain ⟨rfl, rfl⟩ := hf
            rw [setVReg_other ρ u1 u0 v1 hne, setVReg_same]
          · simp [hok] at hf
      · simp at hf
      · simp at hf
    · have hne0 : u0 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      have hne1 : u1 ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp only [evalUseFolded, evalUseBaseline,
        setVReg_other ρ v u0 c hne0, setVReg_other ρ v u1 c hne1]
      cases isChecked <;> cases noBmi <;> simp
      cases h1 : constEnv u1 with
      | none => simp
      | some v1 =>
        have hv1 : ρ u1 = v1 := hVal u1 v1 h1 hne1
        simp [hv1]
  | callArg arg =>
    by_cases hv : usesVReg v (.callArg arg) = true
    · exact absurd (hFold hv).2 False.elim
    · have hne : arg ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp [evalUseFolded, evalUseBaseline, setVReg_other ρ v arg c hne]
  | retVal arg =>
    by_cases hv : usesVReg v (.retVal arg) = true
    · exact absurd (hFold hv).2 False.elim
    · have hne : arg ≠ v := by intro heq; apply hv; simp [usesVReg, heq]
      simp [evalUseFolded, evalUseBaseline, setVReg_other ρ v arg c hne]

/-- **Theorem 1e (`imm_only_const_elision_prog_sound`)**:
    When `v` (`IR_CONST_I64 c`) is immediate-only across an entire list of uses `uses`,
    eliding `v` emits `0` bytes and yields the **exact same list of results** as baseline
    materialization of `v ↦ c`, regardless of the stale value in `ρ v`! -/
theorem imm_only_const_elision_prog_sound
    (ops : AluOps) (constEnv : ConstEnv) (noBmi : Bool)
    (ρ : VRegEnv) (v : VReg) (c : Int) (uses : List UseSite)
    (hAgree : ConstEnvAgreesExcept constEnv ρ v)
    (hImmOnly : IsImmOnlyConst constEnv noBmi v c uses) :
    constEmitBytes true c = 0 ∧
    uses.map (evalUseFolded ops constEnv noBmi ρ) =
    uses.map (evalUseBaseline ops (setVReg ρ v c)) := by
  refine ⟨rfl, ?_⟩
  apply List.map_congr_left
  intro u hu
  exact imm_only_const_elision_use_sound ops constEnv noBmi ρ v c u hAgree (hImmOnly.2.2 u hu)

/-- **Negative Control 1 (`neg_unfoldable_call_arg_const_elision_unsound`)**:
    Eliding an `IR_CONST_I64 42` (`v = 0`) that is used as an unfoldable `IR_CALL` argument
    is UNSOUND:
    - `foldedOperand` returns `none` for `.callArg 0` (cannot fold inline).
    - Baseline materializes `42` into `v = 0` and passes `42` to the callee.
    - Unsound elision leaves stale register contents (`999`) in `v = 0` and passes `999 ≠ 42`! -/
theorem neg_unfoldable_call_arg_const_elision_unsound :
    let constEnv : ConstEnv := fun w => if w == 0 then some 42 else none
    let ρStale : VRegEnv := fun _ => 999
    let ops : AluOps := {
      evalAnd := fun a b => a + b
      evalXor := fun a b => a + b
      evalShift := fun _ a _ => a
      and_comm := Int.add_comm
      xor_comm := Int.add_comm
    }
    foldedOperand constEnv true (.callArg 0) = none ∧
    evalUseBaseline ops (setVReg ρStale 0 42) (.callArg 0) = 42 ∧
    evalUseFolded ops constEnv true ρStale (.callArg 0) = 999 ∧
    evalUseFolded ops constEnv true ρStale (.callArg 0) ≠
      evalUseBaseline ops (setVReg ρStale 0 42) (.callArg 0) := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-! ============================================================================
    Part 2: Spilled `i32` Constant Rematerialization (`xor32`/`mov_ri32`)
            vs `>i32` Spill Retention (`regalloc.zed`, `x64_fast_lower.zed`)
    ============================================================================ -/

/-- **Theorem 2a (`signExtend32_eq_of_fitsI32`)**:
    Architectural 32-bit sign-extension (`mov r64, imm32`) is the exact identity on every
    integer `c` satisfying `fitsI32 c = true` (`-2^31 ≤ c ≤ 2^31 - 1`). -/
theorem signExtend32_eq_of_fitsI32 (c : Int) (h : fitsI32 c = true) :
    signExtend32 c = c := by
  rw [fitsI32_iff] at h
  simp only [I32_MIN, I32_MAX] at h
  unfold signExtend32 TWO31 TWO32
  by_cases hNonneg : 0 ≤ c
  · have hEq : c % (2 ^ 32 : Int) = c := Int.emod_eq_of_lt hNonneg (by omega)
    have hLt : c < (2 ^ 31 : Int) := by omega
    simp only [hEq, hLt, ↓reduceIte]
  · have hAddNonneg : 0 ≤ c + (2 ^ 32 : Int) := by omega
    have hAddLt : c + (2 ^ 32 : Int) < (2 ^ 32 : Int) := by omega
    have hEq : c % (2 ^ 32 : Int) = c + (2 ^ 32 : Int) := by
      have h1 : (c + (2 ^ 32 : Int)) % (2 ^ 32 : Int) = c % (2 ^ 32 : Int) := by
        rw [Int.add_emod_right]
      rw [← h1]
      exact Int.emod_eq_of_lt hAddNonneg hAddLt
    have hGe : ¬ (c + (2 ^ 32 : Int) < (2 ^ 31 : Int)) := by omega
    simp only [hEq, hGe, ↓reduceIte]
    omega

/-- Machine state for spilled-constant rematerialization vs spill-slot retention. -/
structure MachState where
  regs  : PhysReg → Int
  stack : SpillSlot → Int

/-- Functional update on physical register file. -/
def setPhysReg (st : MachState) (r : PhysReg) (v : Int) : MachState :=
  { st with regs := fun x => if x == r then v else st.regs x }

/-- Functional update on stack spill frame. -/
def setSpillSlot (st : MachState) (sl : SpillSlot) (v : Int) : MachState :=
  { st with stack := fun s => if s == sl then v else st.stack s }

/-- Canonical x86-64 instructions emitted for constant materialization / spilling. -/
inductive ConstMachInst where
  | xor32      (dst : PhysReg)
  | movRi32    (dst : PhysReg) (imm : Int)
  | movAbs64   (dst : PhysReg) (imm : Int)
  | storeSpill (slot : SpillSlot) (src : PhysReg)
  | loadSpill  (dst : PhysReg) (slot : SpillSlot)
  deriving DecidableEq, Repr

/-- Exact single-instruction semantics on `MachState`. -/
def execConstInst (st : MachState) : ConstMachInst → MachState
  | .xor32 dst            => setPhysReg st dst 0
  | .movRi32 dst imm      => setPhysReg st dst (signExtend32 imm)
  | .movAbs64 dst imm     => setPhysReg st dst imm
  | .storeSpill slot src  => setSpillSlot st slot (st.regs src)
  | .loadSpill dst slot   => setPhysReg st dst (st.stack slot)

/-- Execute a sequence of `ConstMachInst`s left-to-right. -/
def execConstProg (st : MachState) (prog : List ConstMachInst) : MachState :=
  prog.foldl execConstInst st

/-- Wave O4 Pillar 3 spilled-constant strategy:
    - `fitsI32 c = true`: 0 stack spill slots, 0 def instructions; rematerialize at use via
      `xor32 dst, dst` (for `0`) or `mov_ri32 dst, c` (for non-zero `i32`).
    - `fitsI32 c = false` (`>i32`): retain stack spill slot; emit `movabs scratch, c; store slot`
      at def and `load dst, slot` at use. -/
def spilledConstDef (c : Int) (slot : SpillSlot) (scratch : PhysReg) : List ConstMachInst :=
  if fitsI32 c then []
  else [.movAbs64 scratch c, .storeSpill slot scratch]

def spilledConstUse (c : Int) (slot : SpillSlot) (dst : PhysReg) : List ConstMachInst :=
  if fitsI32 c then
    if c == 0 then [.xor32 dst] else [.movRi32 dst c]
  else
    [.loadSpill dst slot]

def spilledConstSlotsNeeded (c : Int) : Nat :=
  if fitsI32 c then 0 else 1

/-- **Theorem 2b (`spilled_i32_remat_sound`)**:
    For every `i32`-fitting constant `c` (`fitsI32 c = true`):
    1. `spilledConstSlotsNeeded c = 0` and `spilledConstDef c slot scratch = []` (0 spill slots,
       0 def bytes);
    2. Executing `spilledConstUse c slot dst` loads exact `c` into `dst` (via `xor32` for `0`
       or `mov_ri32` for non-zero `c`);
    3. All other registers `r ≠ dst` and the entire stack frame `st.stack` are untouched! -/
theorem spilled_i32_remat_sound
    (st : MachState) (c : Int) (slot : SpillSlot) (scratch dst : PhysReg)
    (hFit : fitsI32 c = true) :
    spilledConstSlotsNeeded c = 0 ∧
    spilledConstDef c slot scratch = [] ∧
    (execConstProg st (spilledConstUse c slot dst)).regs dst = c ∧
    (∀ r, r ≠ dst → (execConstProg st (spilledConstUse c slot dst)).regs r = st.regs r) ∧
    (execConstProg st (spilledConstUse c slot dst)).stack = st.stack := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [spilledConstSlotsNeeded, hFit]
  · simp [spilledConstDef, hFit]
  · simp only [spilledConstUse, hFit, ↓reduceIte]
    by_cases hz : c == 0
    · have hz' : c = 0 := by simpa using hz
      simp [hz', execConstProg, execConstInst, setPhysReg]
    · simp [hz, execConstProg, execConstInst, setPhysReg, signExtend32_eq_of_fitsI32 c hFit]
  · intro r hne
    simp only [spilledConstUse, hFit, ↓reduceIte]
    by_cases hz : c == 0
    · simp [hz, execConstProg, execConstInst, setPhysReg, hne]
    · simp [hz, execConstProg, execConstInst, setPhysReg, hne]
  · simp only [spilledConstUse, hFit, ↓reduceIte]
    by_cases hz : c == 0 <;> simp [hz, execConstProg, execConstInst, setPhysReg]

/-- **Theorem 2c (`spilled_gt_i32_retention_sound`)**:
    For every `>i32` constant `c` (`fitsI32 c = false`):
    1. `spilledConstSlotsNeeded c = 1` (spill slot is retained, NOT elided);
    2. Executing `spilledConstDef c slot scratch` stores exact 64-bit `c` into `slot`;
    3. After any intervening execution `f` that preserves `slot` (`(f st1).stack slot = st1.stack slot`),
       executing `spilledConstUse c slot dst` (`loadSpill dst slot`) recovers exact 64-bit `c` in `dst`! -/
theorem spilled_gt_i32_retention_sound
    (st : MachState) (c : Int) (slot : SpillSlot) (scratch dst : PhysReg)
    (hGt : fitsI32 c = false)
    (f : MachState → MachState)
    (hPresSlot : ∀ s, (f s).stack slot = s.stack slot) :
    spilledConstSlotsNeeded c = 1 ∧
    let st1 := execConstProg st (spilledConstDef c slot scratch)
    let st2 := f st1
    let st3 := execConstProg st2 (spilledConstUse c slot dst)
    st3.regs dst = c ∧
    (∀ r, r ≠ dst → st3.regs r = st2.regs r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [spilledConstSlotsNeeded, hGt]
  · simp only [spilledConstDef, spilledConstUse, hGt, Bool.false_eq_true, ↓reduceIte,
      execConstProg, List.foldl, execConstInst, setPhysReg, setSpillSlot, beq_self_eq_true]
    rw [hPresSlot]
    simp
  · intro r hne
    simp [spilledConstUse, hGt, execConstProg, execConstInst, setPhysReg, hne]

/-- **Negative Control 2 (`neg_gt_i32_remat_truncation_unsound`)**:
    Rematerializing a `>i32` constant with `mov_ri32` silently truncates and sign-extends
    its lower 32 bits!
    Concrete counterexamples:
    - `c1 = 2147483648` (`2^31 = I32_MAX + 1`): `mov_ri32` loads `-2147483648 ≠ 2147483648`.
    - `c2 = 4294967297` (`2^32 + 1`): `mov_ri32` loads `1 ≠ 4294967297`. -/
theorem neg_gt_i32_remat_truncation_unsound :
    let st0 : MachState := { regs := fun _ => 0, stack := fun _ => 0 }
    fitsI32 2147483648 = false ∧
    (execConstProg st0 [.movRi32 0 2147483648]).regs 0 = -2147483648 ∧
    (execConstProg st0 [.movRi32 0 2147483648]).regs 0 ≠ 2147483648 ∧
    fitsI32 4294967297 = false ∧
    (execConstProg st0 [.movRi32 0 4294967297]).regs 0 = 1 ∧
    (execConstProg st0 [.movRi32 0 4294967297]).regs 0 ≠ 4294967297 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ============================================================================
    Part 3: Non-Adjacent Same-Block `IR_CMP + IR_BR_IF` Fusion under
            `extend_fused_cmp_live` & No Intervening Call / Checked-Int / FMA
    ============================================================================ -/

/-- SysV AMD64 caller-saved GPR predicate (`rax=0, rcx=1, rdx=2, rsi=6, rdi=7, r8=8, r9=9,
    r10=10, r11=11`; callee-saved are `rbx=3, rbp=5, r12=12, r13=13, r14=14, r15=15`). -/
def isCallerSavedGpr (r : PhysReg) : Bool :=
  r == 0 || r == 1 || r == 2 || r == 6 || r == 7 || r == 8 || r == 9 || r == 10 || r == 11

/-- Intervening same-block instruction placed strictly between `IR_CMP` at `cv` and
    `IR_BR_IF` at `ti` (`cv < pos < ti`). -/
inductive MidInst where
  | pureAlu    (pos : Nat) (dst u0 u1 : VReg) (f : Int → Int → Int)
  | call       (pos : Nat) (dst : VReg) (clobberVal : PhysReg → Int)
  | checkedInt (pos : Nat) (dst u0 u1 : VReg) (clobberVal : PhysReg → Int)
  | fmaCall    (pos : Nat) (dst u0 u1 u2 : VReg) (clobberVal : PhysReg → Int)

/-- Program position of an intervening instruction. -/
def MidInst.pos : MidInst → Nat
  | .pureAlu p _ _ _ _      => p
  | .call p _ _             => p
  | .checkedInt p _ _ _ _   => p
  | .fmaCall p _ _ _ _ _    => p

/-- Destination virtual register written by an intervening instruction. -/
def MidInst.dst : MidInst → VReg
  | .pureAlu _ d _ _ _      => d
  | .call _ d _             => d
  | .checkedInt _ d _ _ _   => d
  | .fmaCall _ d _ _ _ _    => d

/-- Exact Wave O4 Pillar 3 intervening-instruction safety filter:
    forbids intervening `call`, `checked-int`, and `fma` between `IR_CMP` and `IR_BR_IF`. -/
def MidInst.isSafeIntervening : MidInst → Bool
  | .pureAlu _ _ _ _ _      => true
  | .call _ _ _             => false
  | .checkedInt _ _ _ _ _   => false
  | .fmaCall _ _ _ _ _ _    => false

/-- Liveness extension `extend_fused_cmp_live`: extends `end_pos[u0]` and `end_pos[u1]`
    to at least terminator index `ti` so linear-scan RA keeps both comparison operands
    live across all intervening instructions `(cv, ti)`. -/
def extendFusedCmpLive (endPos : VReg → Nat) (u0 u1 : VReg) (ti : Nat) : VReg → Nat :=
  fun v => if v == u0 || v == u1 then Nat.max (endPos v) ti else endPos v

/-- **Theorem 3a (`extendFusedCmpLive_keeps_operands_live`)**:
    `extendFusedCmpLive` guarantees both `u0` and `u1` remain live through `ti` and
    never shrinks any vreg's live interval. -/
theorem extendFusedCmpLive_keeps_operands_live
    (endPos : VReg → Nat) (u0 u1 : VReg) (ti : Nat) :
    ti ≤ extendFusedCmpLive endPos u0 u1 ti u0 ∧
    ti ≤ extendFusedCmpLive endPos u0 u1 ti u1 ∧
    ∀ v, endPos v ≤ extendFusedCmpLive endPos u0 u1 ti v := by
  refine ⟨?_, ?_, ?_⟩
  · simp [extendFusedCmpLive, Nat.le_max_right]
  · simp [extendFusedCmpLive, Nat.le_max_right]
  · intro v
    simp only [extendFusedCmpLive]
    by_cases h : (v == u0 || v == u1) = true
    · simp [h, Nat.le_max_left]
    · simp [h]

/-- Physical register file state for same-block execution. -/
abbrev RegFile := PhysReg → Int

/-- Update a single physical register. -/
def setReg (rf : RegFile) (r : PhysReg) (val : Int) : RegFile :=
  fun x => if x == r then val else rf x

/-- Clobber all SysV caller-saved GPRs on a call/checked-int/soft-FMA boundary. -/
def clobberCallerSaved (rf : RegFile) (clobberVal : PhysReg → Int) : RegFile :=
  fun r => if isCallerSavedGpr r then clobberVal r else rf r

/-- Execute one intervening instruction under register assignment `alloc : VReg → PhysReg`. -/
def execMidInst (alloc : VReg → PhysReg) (rf : RegFile) : MidInst → RegFile
  | .pureAlu _ dst u0 u1 f =>
    setReg rf (alloc dst) (f (rf (alloc u0)) (rf (alloc u1)))
  | .call _ dst clob =>
    setReg (clobberCallerSaved rf clob) (alloc dst) (clob 0)
  | .checkedInt _ dst _ _ clob =>
    setReg (clobberCallerSaved rf clob) (alloc dst) (clob 0)
  | .fmaCall _ dst _ _ _ clob =>
    setReg (clobberCallerSaved rf clob) (alloc dst) (clob 0)

/-- Execute a list of intervening instructions left-to-right. -/
def execMid (alloc : VReg → PhysReg) (rf : RegFile) (mid : List MidInst) : RegFile :=
  mid.foldl (execMidInst alloc) rf

/-- Register allocation interference-freedom condition:
    if `v` is live through `endPos v` (`defPos v < inst.pos ≤ endPos v`), then `inst`
    is never allocated the same physical register as `v`. -/
def RAInterferenceFree (alloc : VReg → PhysReg) (defPos endPos : VReg → Nat)
    (mid : List MidInst) : Prop :=
  ∀ inst ∈ mid, ∀ v, defPos v < inst.pos → inst.pos ≤ endPos v → alloc inst.dst ≠ alloc v

/-- **Theorem 3b (`safe_intervening_preserves_reg`)**:
    Any sequence of safe intervening instructions (no `call`, `checkedInt`, or `fmaCall`)
    whose destinations are disjoint from physical register `r` leaves `rf r` unchanged! -/
theorem safe_intervening_preserves_reg
    (alloc : VReg → PhysReg) (mid : List MidInst) (r : PhysReg) (rf : RegFile)
    (hSafe : ∀ inst ∈ mid, inst.isSafeIntervening = true)
    (hDisj : ∀ inst ∈ mid, alloc inst.dst ≠ r) :
    (execMid alloc rf mid) r = rf r := by
  induction mid generalizing rf with
  | nil => rfl
  | cons inst rest ih =>
    have hSafeHead : inst.isSafeIntervening = true := hSafe inst (List.Mem.head rest)
    have hDisjHead : alloc inst.dst ≠ r := hDisj inst (List.Mem.head rest)
    have hSafeRest : ∀ x ∈ rest, x.isSafeIntervening = true :=
      fun x hx => hSafe x (List.Mem.tail inst hx)
    have hDisjRest : ∀ x ∈ rest, alloc x.dst ≠ r :=
      fun x hx => hDisj x (List.Mem.tail inst hx)
    change execMid alloc (execMidInst alloc rf inst) rest r = rf r
    rw [ih (execMidInst alloc rf inst) hSafeRest hDisjRest]
    cases inst with
    | pureAlu pos dst u0 u1 f =>
      simp only [MidInst.dst] at hDisjHead
      simp [execMidInst, setReg, hDisjHead.symm]
    | call _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead
    | checkedInt _ _ _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead
    | fmaCall _ _ _ _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead

/-- Lemma: executing `mid` produces identical results on all registers `r ≠ skipReg` when
    no instruction in `mid` reads a vreg mapped to `skipReg` and initial states agree outside `skipReg`. -/
theorem execMid_congr_outside
    (alloc : VReg → PhysReg) (mid : List MidInst) (skipReg : PhysReg) (rf1 rf2 : RegFile)
    (hSafe : ∀ inst ∈ mid, inst.isSafeIntervening = true)
    (hNoRead : ∀ inst ∈ mid, ∀ u0 u1 f pos dst,
      inst = .pureAlu pos dst u0 u1 f → alloc u0 ≠ skipReg ∧ alloc u1 ≠ skipReg)
    (hEq : ∀ r, r ≠ skipReg → rf1 r = rf2 r) :
    ∀ r, r ≠ skipReg → (execMid alloc rf1 mid) r = (execMid alloc rf2 mid) r := by
  induction mid generalizing rf1 rf2 with
  | nil => exact hEq
  | cons inst rest ih =>
    intro r hr
    change execMid alloc (execMidInst alloc rf1 inst) rest r =
      execMid alloc (execMidInst alloc rf2 inst) rest r
    have hSafeHead : inst.isSafeIntervening = true := hSafe inst (List.Mem.head rest)
    have hSafeRest : ∀ x ∈ rest, x.isSafeIntervening = true :=
      fun x hx => hSafe x (List.Mem.tail inst hx)
    have hNoReadRest : ∀ x ∈ rest, ∀ u0 u1 f pos dst,
      x = .pureAlu pos dst u0 u1 f → alloc u0 ≠ skipReg ∧ alloc u1 ≠ skipReg :=
      fun x hx => hNoRead x (List.Mem.tail inst hx)
    apply ih (execMidInst alloc rf1 inst) (execMidInst alloc rf2 inst) hSafeRest hNoReadRest ?_ r hr
    intro r' hr'
    cases inst with
    | pureAlu pos dst u0 u1 f =>
      obtain ⟨h0, h1⟩ := hNoRead (.pureAlu pos dst u0 u1 f) (List.Mem.head rest) u0 u1 f pos dst rfl
      simp only [execMidInst, setReg]
      rw [hEq (alloc u0) h0, hEq (alloc u1) h1]
      by_cases hd : (r' == alloc dst) = true
      · simp [hd]
      · simp [hd, hEq r' hr']
    | call _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead
    | checkedInt _ _ _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead
    | fmaCall _ _ _ _ _ _ => simp [MidInst.isSafeIntervening] at hSafeHead

/-- Unfused same-block execution: materialize `cv = cmp u0 u1 cc`, execute `mid`, then
    branch on `cv` to `tb` (if non-zero) or `fb` (if zero). Returns `(nextBlock, finalRegs)`. -/
def execUnfusedCmpBrIf
    (alloc : VReg → PhysReg) (cv u0 u1 : VReg) (cc : CondCode)
    (mid : List MidInst) (tb fb : BlockId) (rf0 : RegFile) : BlockId × RegFile :=
  let cmpVal : Int := if evalCC cc (rf0 (alloc u0)) (rf0 (alloc u1)) then 1 else 0
  let rf1 := setReg rf0 (alloc cv) cmpVal
  let rf2 := execMid alloc rf1 mid
  let tgt := if rf2 (alloc cv) != 0 then tb else fb
  (tgt, rf2)

/-- Fused same-block execution: elide `cv` at its original position, execute `mid`, then
    evaluate `cmp u0 u1 cc` directly at `ti` and branch to `tb` or `fb`. -/
def execFusedCmpBrIf
    (alloc : VReg → PhysReg) (u0 u1 : VReg) (cc : CondCode)
    (mid : List MidInst) (tb fb : BlockId) (rf0 : RegFile) : BlockId × RegFile :=
  let rf2 := execMid alloc rf0 mid
  let tgt := if evalCC cc (rf2 (alloc u0)) (rf2 (alloc u1)) then tb else fb
  (tgt, rf2)

/-- **Theorem 3c (`non_adjacent_fused_cmp_br_if_sound`)**:
    Non-adjacent same-block `IR_CMP + IR_BR_IF` fusion is SOUND under:
    1. `extend_fused_cmp_live` extends `u0` and `u1` to `≥ ti`, and `cv` is live through `ti`;
    2. `RAInterferenceFree` holds for the extended live ranges;
    3. Every intervening instruction in `mid` lies in `(cv, ti)` and is safe (no `call`,
       no `checkedInt`, no `fmaCall`);
    4. Single-use `cv`: no intervening instruction in `mid` reads `alloc cv`.
    Then fused and unfused execution take the **exact same branch target** (`tb` or `fb`) AND
    produce **identical values on every live register `r ≠ alloc cv`**! -/
theorem non_adjacent_fused_cmp_br_if_sound
    (alloc : VReg → PhysReg) (defPos endPos : VReg → Nat)
    (cv u0 u1 : VReg) (cc : CondCode) (ti : Nat)
    (mid : List MidInst) (tb fb : BlockId) (rf0 : RegFile)
    (hDef0 : defPos u0 < cv) (hDef1 : defPos u1 < cv) (hDefCv : defPos cv = cv)
    (hEndCv : ti ≤ endPos cv)
    (hMidPos : ∀ inst ∈ mid, cv < inst.pos ∧ inst.pos < ti)
    (hSafe : ∀ inst ∈ mid, inst.isSafeIntervening = true)
    (hRA : RAInterferenceFree alloc defPos (extendFusedCmpLive endPos u0 u1 ti) mid)
    (hNoReadCv : ∀ inst ∈ mid, ∀ a b f pos dst,
      inst = .pureAlu pos dst a b f → alloc a ≠ alloc cv ∧ alloc b ≠ alloc cv) :
    let (tgtU, rfU) := execUnfusedCmpBrIf alloc cv u0 u1 cc mid tb fb rf0
    let (tgtF, rfF) := execFusedCmpBrIf alloc u0 u1 cc mid tb fb rf0
    tgtF = tgtU ∧ (∀ r, r ≠ alloc cv → rfF r = rfU r) := by
  have hExt := extendFusedCmpLive_keeps_operands_live endPos u0 u1 ti
  have hDisj0 : ∀ inst ∈ mid, alloc inst.dst ≠ alloc u0 := by
    intro inst hMem
    obtain ⟨hGt, hLt⟩ := hMidPos inst hMem
    exact hRA inst hMem u0 (Nat.lt_trans hDef0 hGt) (Nat.le_trans (Nat.le_of_lt hLt) hExt.1)
  have hDisj1 : ∀ inst ∈ mid, alloc inst.dst ≠ alloc u1 := by
    intro inst hMem
    obtain ⟨hGt, hLt⟩ := hMidPos inst hMem
    exact hRA inst hMem u1 (Nat.lt_trans hDef1 hGt) (Nat.le_trans (Nat.le_of_lt hLt) hExt.2.1)
  have hDisjCv : ∀ inst ∈ mid, alloc inst.dst ≠ alloc cv := by
    intro inst hMem
    obtain ⟨hGt, hLt⟩ := hMidPos inst hMem
    have hCvEnd : ti ≤ extendFusedCmpLive endPos u0 u1 ti cv := Nat.le_trans hEndCv (hExt.2.2 cv)
    exact hRA inst hMem cv (by rw [hDefCv]; exact hGt) (Nat.le_trans (Nat.le_of_lt hLt) hCvEnd)
  have hRf0Pres0 : (execMid alloc rf0 mid) (alloc u0) = rf0 (alloc u0) :=
    safe_intervening_preserves_reg alloc mid (alloc u0) rf0 hSafe hDisj0
  have hRf0Pres1 : (execMid alloc rf0 mid) (alloc u1) = rf0 (alloc u1) :=
    safe_intervening_preserves_reg alloc mid (alloc u1) rf0 hSafe hDisj1
  let cmpVal : Int := if evalCC cc (rf0 (alloc u0)) (rf0 (alloc u1)) then 1 else 0
  let rf1 := setReg rf0 (alloc cv) cmpVal
  have hRf1PresCv : (execMid alloc rf1 mid) (alloc cv) = rf1 (alloc cv) :=
    safe_intervening_preserves_reg alloc mid (alloc cv) rf1 hSafe hDisjCv
  have hRf1Cv : rf1 (alloc cv) = cmpVal := by simp [rf1, setReg]
  have hAgreeOut : ∀ r, r ≠ alloc cv → (execMid alloc rf0 mid) r = (execMid alloc rf1 mid) r := by
    apply execMid_congr_outside alloc mid (alloc cv) rf0 rf1 hSafe hNoReadCv
    intro r hr
    simp [rf1, setReg, hr]
  refine ⟨?_, hAgreeOut⟩
  have hCvVal : (execMid alloc rf1 mid) (alloc cv) = cmpVal := by
    rw [hRf1PresCv, hRf1Cv]
  change (if evalCC cc ((execMid alloc rf0 mid) (alloc u0)) ((execMid alloc rf0 mid) (alloc u1)) = true
      then tb else fb) =
    if ((execMid alloc rf1 mid) (alloc cv) != 0) = true then tb else fb
  rw [hRf0Pres0, hRf0Pres1, hCvVal]
  dsimp only [cmpVal]
  by_cases hcc : evalCC cc (rf0 (alloc u0)) (rf0 (alloc u1)) = true <;> simp [hcc]

/-- **Negative Control 3 (`neg_intervening_call_clobbers_caller_saved_operand`)**:
    Fusing `IR_CMP + IR_BR_IF` across an intervening `IR_CALL` is UNSOUND when an operand
    (`u0`) resides in a caller-saved GPR (`rdi = 7`):
    - Initial state: `u0` in `rdi` (`7`) holds `5`; `u1` in callee-saved `rbx` (`3`) holds `5`;
      `cv` is stored in callee-saved `r12` (`12`).
    - Intervening `.call` clobbers all caller-saved GPRs to `0` (including `rdi`), while
      preserving callee-saved `rbx` (`5`) and `r12`.
    - **Unfused**: evaluates `5 == 5` (`true`) before the call, preserves `r12 = 1` across
      the call, and branches to `tb = 1`.
    - **Unsoundly fused**: sinks `cmp` past the call, reads clobbered `rdi = 0` vs `rbx = 5`,
      and branches to `fb = 2 ≠ 1`! -/
theorem neg_intervening_call_clobbers_caller_saved_operand :
    let alloc : VReg → PhysReg := fun v =>
      if v == 0 then 7        -- u0 in caller-saved rdi
      else if v == 1 then 3   -- u1 in callee-saved rbx
      else if v == 2 then 12  -- cv in callee-saved r12
      else 0                  -- call dst in caller-saved rax
    let rf0 : RegFile := fun r =>
      if r == 7 then 5
      else if r == 3 then 5
      else 0
    let mid : List MidInst := [.call 3 3 (fun _ => 0)]
    (execUnfusedCmpBrIf alloc 2 0 1 .eq mid 1 2 rf0).1 = 1 ∧
    (execFusedCmpBrIf alloc 0 1 .eq mid 1 2 rf0).1 = 2 ∧
    (execFusedCmpBrIf alloc 0 1 .eq mid 1 2 rf0).1 ≠
      (execUnfusedCmpBrIf alloc 2 0 1 .eq mid 1 2 rf0).1 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ============================================================================
    Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.ConstRematFuseCmpSound.swapCC_involutive' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.swapCC_involutive

/--
info: 'ZedVerify.ConstRematFuseCmpSound.swapCC_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.swapCC_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.u1_first_precedence_no_elide_u0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.u1_first_precedence_no_elide_u0

/--
info: 'ZedVerify.ConstRematFuseCmpSound.imm_only_const_elision_use_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.imm_only_const_elision_use_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.imm_only_const_elision_prog_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.imm_only_const_elision_prog_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.neg_unfoldable_call_arg_const_elision_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.neg_unfoldable_call_arg_const_elision_unsound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.signExtend32_eq_of_fitsI32' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.signExtend32_eq_of_fitsI32

/--
info: 'ZedVerify.ConstRematFuseCmpSound.spilled_i32_remat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.spilled_i32_remat_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.spilled_gt_i32_retention_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.spilled_gt_i32_retention_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.neg_gt_i32_remat_truncation_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.neg_gt_i32_remat_truncation_unsound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.extendFusedCmpLive_keeps_operands_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.extendFusedCmpLive_keeps_operands_live

/--
info: 'ZedVerify.ConstRematFuseCmpSound.safe_intervening_preserves_reg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.safe_intervening_preserves_reg

/--
info: 'ZedVerify.ConstRematFuseCmpSound.non_adjacent_fused_cmp_br_if_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.non_adjacent_fused_cmp_br_if_sound

/--
info: 'ZedVerify.ConstRematFuseCmpSound.neg_intervening_call_clobbers_caller_saved_operand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ConstRematFuseCmpSound.neg_intervening_call_clobbers_caller_saved_operand

end ZedVerify.ConstRematFuseCmpSound
