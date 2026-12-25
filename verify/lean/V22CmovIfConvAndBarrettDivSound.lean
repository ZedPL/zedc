/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#349):
  `v22` Branchless `cmov` If-Conversion & Exact Granlund-Montgomery / Barrett Division
  (Dilithium Prime `q = 8380417` & Powers of 2)

  Mirrors:
    - `zed/backend/x64_full/x64_branchless_cmov.zed` (`x64_bcmov_op_is_pure`)
    - `zed/selfhost/stage1_driver/ir_opt_v11_loop_scalarize_licm_ext.zed` (`v11_find_barrett_magic`)
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22CmovIfConvAndBarrettDivSound.lean
-/

namespace ZedVerify.V22CmovIfConvAndBarrettDivSound

/-! ## Part A: Pure-Arithmetic Diamond & Triangle If-Conversion to Branchless `select` (`cmov`) -/

abbrev Env := Nat → Int
abbrev Mem := Nat → Int

/-- Arm instructions covering BOTH pure arithmetic ops AND trapping/memory/effectful ops. -/
inductive ArmOp where
  | constI (dst : Nat) (k : Int)
  | addI (dst a b : Nat)
  | subI (dst a b : Nat)
  | mulI (dst a b : Nat)
  | cmpLt (dst a b : Nat)
  | selI (dst c t e : Nat)
  | loadMem (dst addr : Nat)
  | storeMem (addr val : Nat)
  | sdivTrap (dst a b : Nat)
  | smodTrap (dst a b : Nat)
  | checkedAdd (dst a b : Nat)
  | callExt (dst arg : Nat)
  | trap
  deriving Repr, DecidableEq

/-- Exact purity predicate mirroring `x64_bcmov_op_is_pure`:
    accepts ONLY pure, total, memory-free arithmetic ops; rejects ALL memory/div/trapping ops! -/
def isPureArmOp : ArmOp → Bool
  | .constI _ _ | .addI _ _ _ | .subI _ _ _ | .mulI _ _ _
  | .cmpLt _ _ _ | .selI _ _ _ _ => true
  | .loadMem _ _ | .storeMem _ _ | .sdivTrap _ _ _ | .smodTrap _ _ _
  | .checkedAdd _ _ _ | .callExt _ _ | .trap => false

def isPureArm (ops : List ArmOp) : Bool :=
  ops.all isPureArmOp

def updEnv (env : Env) (r : Nat) (v : Int) : Env :=
  fun k => if k == r then v else env k

/-- Operational semantics for arm ops (`none` = hardware trap such as div-by-zero or OOB). -/
def evalArmOp (env : Env) (mem : Mem) : ArmOp → Option (Env × Mem)
  | .constI d k => some (updEnv env d k, mem)
  | .addI d a b => some (updEnv env d (env a + env b), mem)
  | .subI d a b => some (updEnv env d (env a - env b), mem)
  | .mulI d a b => some (updEnv env d (env a * env b), mem)
  | .cmpLt d a b => some (updEnv env d (if env a < env b then 1 else 0), mem)
  | .selI d c t e => some (updEnv env d (if env c != 0 then env t else env e), mem)
  | .loadMem d a =>
      if env a ≥ 0 then some (updEnv env d (mem (env a).toNat), mem) else none
  | .storeMem a v =>
      if env a ≥ 0 then
        let idx := (env a).toNat
        some (env, fun k => if k == idx then env v else mem k)
      else none
  | .sdivTrap d a b =>
      if env b == 0 then none else some (updEnv env d (env a / env b), mem)
  | .smodTrap d a b =>
      if env b == 0 then none else some (updEnv env d (env a % env b), mem)
  | .checkedAdd d a b =>
      let s := env a + env b
      if -9223372036854775808 ≤ s ∧ s ≤ 9223372036854775807 then some (updEnv env d s, mem)
      else none
  | .callExt _ _ | .trap => none

def evalArm (env : Env) (mem : Mem) : List ArmOp → Option (Env × Mem)
  | [] => some (env, mem)
  | op :: ops =>
      match evalArmOp env mem op with
      | none => none
      | some (env1, mem1) => evalArm env1 mem1 ops

/-- Pure arms are total (never trap) and leave memory untouched. -/
theorem pure_arm_total_mem_inv (ops : List ArmOp) (hp : isPureArm ops = true) :
    ∀ env mem, ∃ env', evalArm env mem ops = some (env', mem) := by
  induction ops with
  | nil => intro env mem; exact ⟨env, rfl⟩
  | cons op ops ih =>
      intro env mem
      simp only [isPureArm, List.all_cons, Bool.and_eq_true] at hp
      cases op with
      | constI d k => exact ih hp.2 (updEnv env d k) mem
      | addI d a b => exact ih hp.2 (updEnv env d (env a + env b)) mem
      | subI d a b => exact ih hp.2 (updEnv env d (env a - env b)) mem
      | mulI d a b => exact ih hp.2 (updEnv env d (env a * env b)) mem
      | cmpLt d a b => exact ih hp.2 (updEnv env d (if env a < env b then 1 else 0)) mem
      | selI d c t e =>
          exact ih hp.2 (updEnv env d (if env c != 0 then env t else env e)) mem
      | loadMem _ _ | storeMem _ _ | sdivTrap _ _ _ | smodTrap _ _ _
      | checkedAdd _ _ _ | callExt _ _ | trap => simp [isPureArmOp] at hp

/-- Branching diamond CFG semantics (`if cond != 0 then thenArm else elseArm`). -/
def evalDiamondBranch (condReg resT resE : Nat) (thenArm elseArm : List ArmOp)
    (env : Env) (mem : Mem) : Option (Int × Mem) :=
  if env condReg != 0 then
    match evalArm env mem thenArm with
    | some (eT, mT) => some (eT resT, mT)
    | none => none
  else
    match evalArm env mem elseArm with
    | some (eE, mE) => some (eE resE, mE)
    | none => none

/-- Branchless `select` (`cmov`) lowering: speculatively evaluates BOTH arms, then selects. -/
def evalDiamondCmov (condReg resT resE : Nat) (thenArm elseArm : List ArmOp)
    (env : Env) (mem : Mem) : Option (Int × Mem) :=
  match evalArm env mem thenArm with
  | none => none
  | some (eT, m1) =>
      match evalArm env m1 elseArm with
      | none => none
      | some (eE, m2) =>
          some (if env condReg != 0 then eT resT else eE resE, m2)

/-- **Diamond If-Conversion (`cmov`) Soundness Theorem**:
    When both `thenArm` and `elseArm` satisfy `isPureArm`, branchless `select` (`cmov`)
    returns the exact same integer value and memory state as the branching diamond! -/
theorem diamond_ifconv_cmov_sound (condReg resT resE : Nat) (thenArm elseArm : List ArmOp)
    (hT : isPureArm thenArm = true) (hE : isPureArm elseArm = true) (env : Env) (mem : Mem) :
    evalDiamondCmov condReg resT resE thenArm elseArm env mem =
    evalDiamondBranch condReg resT resE thenArm elseArm env mem := by
  obtain ⟨eT, heT⟩ := pure_arm_total_mem_inv thenArm hT env mem
  obtain ⟨eE, heE⟩ := pure_arm_total_mem_inv elseArm hE env mem
  unfold evalDiamondCmov evalDiamondBranch
  rw [heT]
  dsimp only
  rw [heE]
  cases hcond : (env condReg != 0) <;> simp

/-- **Triangle If-Conversion (`cmov`) Soundness Corollary**:
    A single-arm triangle (`elseArm = []`, original value `origReg`) lowers soundly to `cmov`. -/
theorem triangle_ifconv_cmov_sound (condReg resT origReg : Nat) (thenArm : List ArmOp)
    (hT : isPureArm thenArm = true) (env : Env) (mem : Mem) :
    evalDiamondCmov condReg resT origReg thenArm [] env mem =
    evalDiamondBranch condReg resT origReg thenArm [] env mem :=
  diamond_ifconv_cmov_sound condReg resT origReg thenArm [] hT rfl env mem

/-- **Mechanized Counterexamples**: Trapping `sdiv` or memory-writing `storeMem` in an untaken
    arm breaks speculative `cmov` — proving why `isPureArmOp` MUST reject memory/div/trap ops! -/
theorem counterexample_impure_ifconv_unsound :
    let env0 : Env := fun r => if r == 0 then 0 else if r == 1 then 10 else if r == 2 then 0 else 42
    let mem0 : Mem := fun _ => 7
    -- 1. Trapping `sdiv` in untaken `then` arm: branch succeeds with 42, speculative cmov traps!
    (match evalDiamondBranch 0 3 4 [.sdivTrap 3 1 2] [] env0 mem0 with
      | some (v, _) => some v | none => none) = some 42 ∧
    (evalDiamondCmov 0 3 4 [.sdivTrap 3 1 2] [] env0 mem0).isNone = true ∧
    isPureArm [.sdivTrap 3 1 2] = false ∧
    -- 2. Untaken `storeMem`: branch preserves mem[10]=7, speculative cmov corrupts mem[10]=42!
    (match evalDiamondBranch 0 3 4 [.storeMem 1 4] [] env0 mem0 with
      | some (_, m) => m 10 | none => -1) = 7 ∧
    (match evalDiamondCmov 0 3 4 [.storeMem 1 4] [] env0 mem0 with
      | some (_, m) => m 10 | none => -1) = 42 ∧
    isPureArm [.storeMem 1 4] = false := by
  decide

/-! ## Part B: Exact Granlund-Montgomery / Barrett Multiply-Shift & Power-of-2 Division -/

/-- **General Granlund-Montgomery / Barrett Exact Division & Remainder Theorem**:
    For ANY positive divisor `d > 0`, multiplier `M`, shift `S`, and upper bound `xmax`:
    if `2 ^ S ≤ M * d` and `(M * d - 2 ^ S) * xmax < 2 ^ S`, then for ALL `0 ≤ x ≤ xmax`:
      `(x * M) >>> S = x / d`   AND   `x - ((x * M) >>> S) * d = x % d`! -/
theorem granlund_montgomery_div_exact (d M S xmax x : Nat)
    (hd : 0 < d) (hge : 2 ^ S ≤ M * d) (herr : (M * d - 2 ^ S) * xmax < 2 ^ S) (hx : x ≤ xmax) :
    (x * M) >>> S = x / d ∧ x - ((x * M) >>> S) * d = x % d := by
  have hpow : 0 < 2 ^ S := Nat.pow_pos (by omega : 0 < 2)
  have hdivmod : x = (x / d) * d + x % d := by
    have := Nat.div_add_mod x d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hrem_lt : x % d < d := Nat.mod_lt x hd
  have hMd : M * d = 2 ^ S + (M * d - 2 ^ S) := by omega
  have hxe : x * (M * d - 2 ^ S) < 2 ^ S := by
    calc x * (M * d - 2 ^ S) = (M * d - 2 ^ S) * x := Nat.mul_comm _ _
      _ ≤ (M * d - 2 ^ S) * xmax := Nat.mul_le_mul_left _ hx
      _ < 2 ^ S := herr
  have hxMd : x * M * d = x * 2 ^ S + x * (M * d - 2 ^ S) := by
    calc x * M * d = x * (M * d) := Nat.mul_assoc _ _ _
      _ = x * (2 ^ S + (M * d - 2 ^ S)) := congrArg (x * ·) hMd
      _ = x * 2 ^ S + x * (M * d - 2 ^ S) := Nat.mul_add _ _ _
  have hlo_d : (x / d) * 2 ^ S * d ≤ x * M * d := by
    calc (x / d) * 2 ^ S * d = ((x / d) * d) * 2 ^ S := by rw [Nat.mul_right_comm]
      _ ≤ ((x / d) * d + x % d) * 2 ^ S := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = x * 2 ^ S := by rw [← hdivmod]
      _ ≤ x * 2 ^ S + x * (M * d - 2 ^ S) := Nat.le_add_right _ _
      _ = x * M * d := hxMd.symm
  have hlo : (x / d) * 2 ^ S ≤ x * M := Nat.le_of_mul_le_mul_right hlo_d hd
  have hhi_d : x * M * d < (x / d + 1) * 2 ^ S * d := by
    have hrem1 : x % d + 1 ≤ d := hrem_lt
    calc x * M * d = ((x / d) * d + x % d) * 2 ^ S + x * (M * d - 2 ^ S) := by rw [hxMd, ← hdivmod]
      _ < ((x / d) * d + x % d) * 2 ^ S + 2 ^ S := Nat.add_lt_add_left hxe _
      _ = ((x / d) * d + (x % d + 1)) * 2 ^ S := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ ((x / d) * d + d) * 2 ^ S := Nat.mul_le_mul_right _ (Nat.add_le_add_left hrem1 _)
      _ = (x / d + 1) * d * 2 ^ S := by simp only [Nat.add_mul, Nat.one_mul]
      _ = (x / d + 1) * 2 ^ S * d := by rw [Nat.mul_right_comm]
  have hhi : x * M < (x / d + 1) * 2 ^ S := Nat.lt_of_mul_lt_mul_right hhi_d
  have hquot : (x * M) / 2 ^ S = x / d := by
    have h1 : x / d ≤ (x * M) / 2 ^ S := (Nat.le_div_iff_mul_le hpow).mpr hlo
    have h2 : (x * M) / 2 ^ S < x / d + 1 := (Nat.div_lt_iff_lt_mul hpow).mpr hhi
    omega
  have hshr : (x * M) >>> S = x / d := by
    rw [Nat.shiftRight_eq_div_pow]; exact hquot
  refine ⟨hshr, ?_⟩
  rw [hshr]; omega

/-- Non-overflow certificate: `M * xmax < 2 ^ 63` guarantees `x * M < 2 ^ 63` (zero signed `i64`
    overflow!) for every `x ≤ xmax`. -/
theorem barrett_no_i64_overflow (M xmax x : Nat) (hov : M * xmax < 2 ^ 63) (hx : x ≤ xmax) :
    x * M < 2 ^ 63 := by
  calc x * M = M * x := Nat.mul_comm x M
    _ ≤ M * xmax := Nat.mul_le_mul_left M hx
    _ < 2 ^ 63 := hov

/-- Executable Barrett parameter checker mirroring `v11_find_barrett_magic`. -/
def barrettValid (d M S xmax : Nat) : Bool :=
  decide (0 < d ∧ 2 ^ S ≤ M * d ∧ (M * d - 2 ^ S) * xmax < 2 ^ S ∧ M * xmax < 2 ^ 63)

theorem barrettValid_sound (d M S xmax x : Nat)
    (hv : barrettValid d M S xmax = true) (hx : x ≤ xmax) :
    (x * M) >>> S = x / d ∧ x - ((x * M) >>> S) * d = x % d ∧ x * M < 2 ^ 63 := by
  simp only [barrettValid, decide_eq_true_eq] at hv
  rcases hv with ⟨hd, hge, herr, hov⟩
  have ⟨hdiv, hmod⟩ := granlund_montgomery_div_exact d M S xmax x hd hge herr hx
  exact ⟨hdiv, hmod, barrett_no_i64_overflow M xmax x hov hx⟩

/-- **Dilithium Prime `q = 8380417` Exact Barrett Soundness (`S = 53, M = 1074791297`)**:
    For ALL `0 ≤ x ≤ 2 ^ 31 - 1 = 2147483647` (all 2.147 billion inputs!),
    `v11_find_barrett_magic(8380417, 2147483647)` yields exact quotient, remainder,
    and zero signed `i64` overflow! -/
theorem dilithium_q8380417_s53_exact (x : Nat) (hx : x ≤ 2147483647) :
    (x * 1074791297) >>> 53 = x / 8380417 ∧
    x - ((x * 1074791297) >>> 53) * 8380417 = x % 8380417 ∧
    x * 1074791297 < 2 ^ 63 :=
  barrettValid_sound 8380417 1074791297 53 2147483647 x
    (by unfold barrettValid; simp only [decide_eq_true_eq]; omega) hx

/-- **Dilithium Prime `q = 8380417` Alternate Shift (`S = 54, M = 2149582594`)**: -/
theorem dilithium_q8380417_s54_exact (x : Nat) (hx : x ≤ 2147483647) :
    (x * 2149582594) >>> 54 = x / 8380417 ∧
    x - ((x * 2149582594) >>> 54) * 8380417 = x % 8380417 ∧
    x * 2149582594 < 2 ^ 63 :=
  barrettValid_sound 8380417 2149582594 54 2147483647 x
    (by unfold barrettValid; simp only [decide_eq_true_eq]; omega) hx

/-- **64-Bit Machine `BitVec 64` Dilithium `q = 8380417` Theorem**:
    Proves zero 64-bit wraparound in `BitVec 64` multiplication and logical right shift! -/
theorem dilithium_q8380417_bitvec64_exact (x : Nat) (hx : x ≤ 2147483647) :
    (((BitVec.ofNat 64 x) * (BitVec.ofNat 64 1074791297)) >>> 53).toNat = x / 8380417 := by
  have ⟨hdiv, _, hov⟩ := dilithium_q8380417_s53_exact x hx
  have h63_64 : 2 ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 63 < 64)
  have hlt64 : x * 1074791297 < 2 ^ 64 := Nat.lt_trans hov h63_64
  have hx64 : x < 2 ^ 64 := by omega
  have hm64 : 1074791297 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt hlt64]
  exact hdiv

/-- **Power-of-2 Shift & Mask Exactness** (`x / 2^k = x >>> k` and `x % 2^k = x &&& (2^k - 1)`): -/
theorem pow2_div_mod_exact (x k : Nat) :
    x >>> k = x / 2 ^ k ∧ x &&& (2 ^ k - 1) = x % 2 ^ k := by
  constructor
  · exact Nat.shiftRight_eq_div_pow x k
  · exact Nat.and_two_pow_sub_one_eq_mod x k

/-- **64-Bit Machine `BitVec 64` Power-of-2 Shift & Mask Exactness**: -/
theorem pow2_bitvec64_exact (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x >>> k).toNat = x.toNat / 2 ^ k ∧
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have hpow : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
    omega
  constructor
  · simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  · simp [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.and_two_pow_sub_one_eq_mod]

end ZedVerify.V22CmovIfConvAndBarrettDivSound

#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.diamond_ifconv_cmov_sound
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.triangle_ifconv_cmov_sound
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.counterexample_impure_ifconv_unsound
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.granlund_montgomery_div_exact
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.dilithium_q8380417_s53_exact
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.dilithium_q8380417_s54_exact
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.dilithium_q8380417_bitvec64_exact
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.pow2_div_mod_exact
#print axioms ZedVerify.V22CmovIfConvAndBarrettDivSound.pow2_bitvec64_exact
