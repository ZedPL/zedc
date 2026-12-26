/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptRv64ZbaSh3AddAndZbbBitmanipSound.lean

  RV64 Zba Scaled-Index Fusion (`sh1add`/`sh2add`/`sh3add`) &
  Zbb Single-Cycle Bitmanip (`clz`/`ctz`/`cpop`/`min`/`max`/`rol`/`ror`) Soundness:

    1. RV64GC machine state: 64-bit registers (`Word64 := BitVec 64`), 32 GPRs with
       hardwired-zero `x0`, liveness-scoped register-file equivalence, and ISA
       feature gates (`feat.zba`, `feat.zbb`) with fail-closed illegal-instruction
       trapping when an extension is disabled.
    2. Zba scaled-index arithmetic (`sh1add`/`sh2add`/`sh3add`) bit-exact identity
       `(idx <<< k) + base = base + idx * 2^k` and 2-instruction peephole fusion
       (`slli t, rs1, k; add rd, rs2, t` or `add rd, t, rs2` -> `sh{k}add rd, rs1, rs2`)
       gated on `feat.zba = true`, `t ≠ x0`, `t ≠ rs2`, live-tmp safety
       (`rd = t ∨ ¬liveOut t`), and interior jump-target preservation.
    3. CFG jump-target preservation and monotone PC-remapping soundness when a
       2-instruction window shrinks to 1 instruction (verifying branch/jump target
       correspondence and absence of interior-entry semantic divergence).
    4. Zbb single-cycle bitmanip equivalence for all 7 required operations:
       - `clz`: software bit-scan loop equivalence, bounds `≤ 64`, exact zero-prefix
         and first-set-bit specification.
       - `ctz`: software bit-scan loop equivalence, bounds `≤ 64`, exact zero-suffix
         and first-set-bit specification.
       - `cpop`: software shift-and-mask loop equivalence, bounds `≤ 64`, complement
         sum `cpop x + cpop (~~~x) = 64`, and disjoint-bit additivity.
       - `min` / `max`: signed 64-bit branch-and-move lowering equivalence (2-insn
         `blt`/`bge` + `mv` patterns) and signed order/algebraic laws.
       - `rol` / `ror`: bit-exact equivalence to RV64I 4-instruction variable rotate
         (`sub neg, x0, r; sll/srl t1, x, r; srl/sll t2, x, neg; or rd, t1, t2`)
         for ALL `x r : BitVec 64` (including `r % 64 = 0`), plus register-file
         fusion soundness and `rol`/`ror` inverse laws.
    5. Concrete decidable positive witnesses and 5 fail-closed negative-control
       counterexample theorems (`x0` temp hazard, live-tmp clobber hazard, interior
       jump-target hazard, disabled Zba/Zbb ISA feature trap, and aliased `t = rs2`
       plus signed/unsigned `min` mismatch).
    6. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptRv64ZbaSh3AddAndZbbBitmanipSound.lean
-/

namespace ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound

/-! ## Section 1: RV64 Machine State, `x0` Hardwired Zero, & ISA Feature Gates -/

/-- 64-bit RV64 general-purpose register word (`XLEN = 64`). -/
abbrev Word64 := BitVec 64

/-- RV64 general-purpose register index (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- Hardwired-zero register `x0`. -/
def x0 : Reg := ⟨0, by decide⟩

/-- Register file mapping each GPR to its 64-bit architectural value. -/
abbrev RegFile := Reg → Word64

/-- Architectural register read: `x0` always reads as `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word64 :=
  if r = x0 then 0#64 else rf r

/-- Architectural register write: writes to `x0` are silently discarded. -/
def writeReg (rf : RegFile) (rd : Reg) (v : Word64) : RegFile :=
  fun r => if r = x0 then 0#64 else if r = rd then v else rf r

/-- Register-file equivalence on all registers marked live by `live`. -/
def RegEqOn (live : Reg → Bool) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, live r = true → readReg rf1 r = readReg rf2 r

/-- Register-file equivalence on all registers outside a single dead temporary `t`. -/
def RegEqExcept (t : Reg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, r ≠ t → readReg rf1 r = readReg rf2 r

/-- Register-file equivalence on all registers outside a dead temporary set `dead`. -/
def RegEqExceptPred (dead : Reg → Bool) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, dead r = false → readReg rf1 r = readReg rf2 r

/-- Target RV64 ISA extension feature flags (`Zba` and `Zbb`). -/
structure IsaFeatures where
  zba : Bool
  zbb : Bool
  deriving DecidableEq, Repr

def IsaFeatures.rv64gcOnly : IsaFeatures := { zba := false, zbb := false }
def IsaFeatures.withZba    : IsaFeatures := { zba := true,  zbb := false }
def IsaFeatures.withZbb    : IsaFeatures := { zba := false, zbb := true }
def IsaFeatures.withZbaZbb : IsaFeatures := { zba := true,  zbb := true }

theorem readReg_x0 (rf : RegFile) : readReg rf x0 = 0#64 := by
  simp [readReg]

theorem writeReg_x0_eq (rf : RegFile) (v : Word64) (r : Reg) :
    readReg (writeReg rf x0 v) r = readReg rf r := by
  simp only [readReg, writeReg]
  split <;> simp_all

theorem readReg_writeReg_self (rf : RegFile) (rd : Reg) (v : Word64) (hrd : rd ≠ x0) :
    readReg (writeReg rf rd v) rd = v := by
  simp [readReg, writeReg, hrd]

theorem readReg_writeReg_ne (rf : RegFile) (rd r : Reg) (v : Word64) (hne : r ≠ rd) :
    readReg (writeReg rf rd v) r = readReg rf r := by
  simp only [readReg, writeReg]
  split
  · rfl
  · simp

theorem readReg_writeReg_eq_of_eq (rf1 rf2 : RegFile) (rd : Reg) (v : Word64) :
    readReg (writeReg rf1 rd v) rd = readReg (writeReg rf2 rd v) rd := by
  by_cases h0 : rd = x0
  · rw [h0, readReg_x0, readReg_x0]
  · rw [readReg_writeReg_self rf1 rd v h0, readReg_writeReg_self rf2 rd v h0]

theorem regEqExcept_to_regEqOn {t : Reg} {live : Reg → Bool} {rf1 rf2 : RegFile}
    (hdead : live t = false) (heq : RegEqExcept t rf1 rf2) :
    RegEqOn live rf1 rf2 := by
  intro r hlive
  have hne : r ≠ t := by
    intro h
    subst h
    simp [hdead] at hlive
  exact heq r hne

/-! ## Section 2: Zba Scaled-Index Arithmetic & `sh1add`/`sh2add`/`sh3add` Fusion -/

/-- Zba shift-and-add scale selector (`sh1add`, `sh2add`, `sh3add`). -/
inductive ZbaScale where
  | sh1
  | sh2
  | sh3
  deriving DecidableEq, Repr

def ZbaScale.shiftAmt : ZbaScale → Nat
  | .sh1 => 1
  | .sh2 => 2
  | .sh3 => 3

def ZbaScale.factor : ZbaScale → Word64
  | .sh1 => 2#64
  | .sh2 => 4#64
  | .sh3 => 8#64

/-- Architectural semantics of RV64 Zba `sh1add`/`sh2add`/`sh3add`:
    `rd = (rs1 <<< k) + rs2` (`k ∈ {1, 2, 3}`). -/
def evalZbaShAdd (sc : ZbaScale) (rs1 rs2 : Word64) : Word64 :=
  (rs1 <<< sc.shiftAmt) + rs2

/-- Theorem 1: Zba `sh1add`/`sh2add`/`sh3add` are bit-identical to 64-bit scaled-index
    addressing `base + idx * {2, 4, 8}`. -/
theorem zba_shadd_eq_scaled_index (sc : ZbaScale) (idx base : Word64) :
    evalZbaShAdd sc idx base = base + idx * sc.factor := by
  cases sc with
  | sh1 =>
    unfold evalZbaShAdd ZbaScale.shiftAmt ZbaScale.factor
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  | sh2 =>
    unfold evalZbaShAdd ZbaScale.shiftAmt ZbaScale.factor
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  | sh3 =>
    unfold evalZbaShAdd ZbaScale.shiftAmt ZbaScale.factor
    rw [BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow]
    rfl

/-! ## Section 3: Zbb Bitmanip Specifications (`clz`, `ctz`, `cpop`, `min`, `max`, `rol`, `ror`) -/

/-- Structural MSB-downward scanner for Zbb `clz`. -/
def clzAux (x : Word64) : Nat → Nat
  | 0 => 0
  | n + 1 => if x.getLsbD n then 0 else 1 + clzAux x n

/-- Zbb `clz` (count leading zeros on 64-bit word, as `Word64`). -/
def zbbClzNat (x : Word64) : Nat := clzAux x 64
def zbbClz (x : Word64) : Word64 := BitVec.ofNat 64 (zbbClzNat x)

/-- Software reference loop for `clz`: scans bits `63` down to `0` accumulating `acc`. -/
def swClzLoop (x : Word64) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => if x.getLsbD n then acc else swClzLoop x (acc + 1) n

def swClz (x : Word64) : Word64 := BitVec.ofNat 64 (swClzLoop x 0 64)

theorem swClzLoop_eq_add_clzAux (x : Word64) (n acc : Nat) :
    swClzLoop x acc n = acc + clzAux x n := by
  induction n generalizing acc with
  | zero => simp [swClzLoop, clzAux]
  | succ n ih =>
    unfold swClzLoop clzAux
    split
    · omega
    · rw [ih (acc + 1)]
      omega

/-- Theorem 2: Single-cycle Zbb `clz` is bit-identical to the software MSB-scan loop. -/
theorem zbbClz_eq_swClz (x : Word64) : zbbClz x = swClz x := by
  unfold zbbClz zbbClzNat swClz
  rw [swClzLoop_eq_add_clzAux x 64 0]
  simp

theorem clzAux_le (x : Word64) (n : Nat) : clzAux x n ≤ n := by
  induction n with
  | zero => simp [clzAux]
  | succ n ih => unfold clzAux; split <;> omega

/-- Theorem 3: Zbb `clz` exact bounds, zero-prefix, and first-set-bit specification. -/
theorem zbbClz_spec (x : Word64) :
    zbbClzNat x ≤ 64 ∧
    (∀ k, k < zbbClzNat x → x.getLsbD (63 - k) = false) ∧
    (zbbClzNat x < 64 → x.getLsbD (63 - zbbClzNat x) = true) := by
  have haux : ∀ n,
      (∀ k, k < clzAux x n → x.getLsbD (n - 1 - k) = false) ∧
      (clzAux x n < n → x.getLsbD (n - 1 - clzAux x n) = true) := by
    intro n
    induction n with
    | zero => simp [clzAux]
    | succ n ih =>
      unfold clzAux
      split
      · rename_i hbit
        refine ⟨by intro k hk; omega, by intro _; simpa using hbit⟩
      · rename_i hbit
        have hfalse : x.getLsbD n = false := by cases h : x.getLsbD n <;> simp_all
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hfalse
          | succ k' =>
            have h1 := ih.1 k' (by omega)
            simpa [show n - (k' + 1) = n - 1 - k' by omega] using h1
        · intro hlt
          have h1 := ih.2 (by omega)
          simpa [show n - (1 + clzAux x n) = n - 1 - clzAux x n by omega] using h1
  exact ⟨clzAux_le x 64, (haux 64).1, (haux 64).2⟩

/-- Structural LSB-upward scanner for Zbb `ctz`. -/
def ctzAux (x : Word64) (i : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 => if x.getLsbD i then 0 else 1 + ctzAux x (i + 1) rem

/-- Zbb `ctz` (count trailing zeros on 64-bit word, as `Word64`). -/
def zbbCtzNat (x : Word64) : Nat := ctzAux x 0 64
def zbbCtz (x : Word64) : Word64 := BitVec.ofNat 64 (zbbCtzNat x)

/-- Software reference loop for `ctz`: scans bits `i` upward for `rem` steps accumulating `acc`. -/
def swCtzLoop (x : Word64) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | rem + 1 => if x.getLsbD i then acc else swCtzLoop x (i + 1) (acc + 1) rem

def swCtz (x : Word64) : Word64 := BitVec.ofNat 64 (swCtzLoop x 0 0 64)

theorem swCtzLoop_eq_add_ctzAux (x : Word64) (rem i acc : Nat) :
    swCtzLoop x i acc rem = acc + ctzAux x i rem := by
  induction rem generalizing i acc with
  | zero => simp [swCtzLoop, ctzAux]
  | succ rem ih =>
    unfold swCtzLoop ctzAux
    split
    · omega
    · rw [ih (i + 1) (acc + 1)]
      omega

/-- Theorem 4: Single-cycle Zbb `ctz` is bit-identical to the software LSB-scan loop. -/
theorem zbbCtz_eq_swCtz (x : Word64) : zbbCtz x = swCtz x := by
  unfold zbbCtz zbbCtzNat swCtz
  rw [swCtzLoop_eq_add_ctzAux x 64 0 0]
  simp

theorem ctzAux_le (x : Word64) (i rem : Nat) : ctzAux x i rem ≤ rem := by
  induction rem generalizing i with
  | zero => simp [ctzAux]
  | succ rem ih =>
    unfold ctzAux
    split
    · omega
    · have := ih (i + 1); omega

/-- Theorem 5: Zbb `ctz` exact bounds, zero-suffix, and first-set-bit specification. -/
theorem zbbCtz_spec (x : Word64) :
    zbbCtzNat x ≤ 64 ∧
    (∀ k, k < zbbCtzNat x → x.getLsbD k = false) ∧
    (zbbCtzNat x < 64 → x.getLsbD (zbbCtzNat x) = true) := by
  have haux : ∀ rem i,
      (∀ k, k < ctzAux x i rem → x.getLsbD (i + k) = false) ∧
      (ctzAux x i rem < rem → x.getLsbD (i + ctzAux x i rem) = true) := by
    intro rem
    induction rem with
    | zero => intro i; simp [ctzAux]
    | succ rem ih =>
      intro i
      unfold ctzAux
      split
      · rename_i hbit
        refine ⟨by intro k hk; omega, by intro _; simpa using hbit⟩
      · rename_i hbit
        have hfalse : x.getLsbD i = false := by cases h : x.getLsbD i <;> simp_all
        refine ⟨?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using hfalse
          | succ k' =>
            have h1 := (ih (i + 1)).1 k' (by omega)
            simpa [show i + (k' + 1) = (i + 1) + k' by omega] using h1
        · intro hlt
          have h1 := (ih (i + 1)).2 (by omega)
          simpa [show i + (1 + ctzAux x (i + 1) rem) = (i + 1) + ctzAux x (i + 1) rem by omega] using h1
  refine ⟨ctzAux_le x 0 64, ?_, ?_⟩
  · simpa [zbbCtzNat] using (haux 64 0).1
  · simpa [zbbCtzNat] using (haux 64 0).2

/-- Structural bit-population counter for Zbb `cpop`. -/
def cpopAux (x : Word64) : Nat → Nat
  | 0 => 0
  | n + 1 => (if x.getLsbD n then 1 else 0) + cpopAux x n

/-- Zbb `cpop` (64-bit population count, as `Word64`). -/
def zbbCpopNat (x : Word64) : Nat := cpopAux x 64
def zbbCpop (x : Word64) : Word64 := BitVec.ofNat 64 (zbbCpopNat x)

/-- Software reference loop for `cpop`: shifts `cur` right 1 bit per iteration and adds LSB. -/
def swCpopLoop (cur : Word64) (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => swCpopLoop (cur >>> 1) (acc + if cur.getLsbD 0 then 1 else 0) n

def swCpop (x : Word64) : Word64 := BitVec.ofNat 64 (swCpopLoop x 0 64)

theorem cpopAux_shiftRight_one (x : Word64) (n : Nat) (hn : n < 64) :
    cpopAux (x >>> 1) n + (if x.getLsbD 0 then 1 else 0) = cpopAux x (n + 1) := by
  induction n with
  | zero =>
    simp [cpopAux]
  | succ k ih =>
    have hk : k < 64 := by omega
    have hbit : (x >>> 1).getLsbD k = x.getLsbD (k + 1) := by
      simp [BitVec.getLsbD_ushiftRight, Nat.add_comm]
    unfold cpopAux
    rw [hbit]
    have hprev := ih hk
    unfold cpopAux at hprev
    omega

theorem swCpopLoop_eq_add_cpopAux (x : Word64) (n acc : Nat) (hn : n ≤ 64) :
    swCpopLoop x acc n = acc + cpopAux x n := by
  induction n generalizing x acc with
  | zero => simp [swCpopLoop, cpopAux]
  | succ k ih =>
    unfold swCpopLoop
    rw [ih (x >>> 1) (acc + if x.getLsbD 0 then 1 else 0) (by omega)]
    have hshift := cpopAux_shiftRight_one x k (by omega)
    omega

/-- Theorem 6: Single-cycle Zbb `cpop` is bit-identical to the software shift-and-mask loop. -/
theorem zbbCpop_eq_swCpop (x : Word64) : zbbCpop x = swCpop x := by
  unfold zbbCpop zbbCpopNat swCpop
  rw [swCpopLoop_eq_add_cpopAux x 64 0 (by omega)]
  simp

theorem cpopAux_le (x : Word64) (n : Nat) : cpopAux x n ≤ n := by
  induction n with
  | zero => simp [cpopAux]
  | succ n ih => unfold cpopAux; split <;> omega

/-- Theorem 7: Zbb `cpop` bounds, complement sum `cpop x + cpop (~~~x) = 64`,
    and disjoint-bit additivity. -/
theorem zbbCpop_laws (x y : Word64) :
    zbbCpopNat x ≤ 64 ∧
    zbbCpopNat x + zbbCpopNat (~~~x) = 64 ∧
    (x &&& y = 0#64 → zbbCpopNat (x ||| y) = zbbCpopNat x + zbbCpopNat y) := by
  refine ⟨cpopAux_le x 64, ?_, ?_⟩
  · have hcomp : ∀ n, n ≤ 64 → cpopAux x n + cpopAux (~~~x) n = n := by
      intro n hn
      induction n with
      | zero => simp [cpopAux]
      | succ k ih =>
        unfold cpopAux
        have hnot : (~~~x).getLsbD k = !(x.getLsbD k) := by
          simp [show k < 64 by omega]
        rw [hnot]
        have hprev := ih (by omega)
        cases x.getLsbD k <;> simp <;> omega
    exact hcomp 64 (by omega)
  · intro hdisj
    have hadd : ∀ n, n ≤ 64 → cpopAux (x ||| y) n = cpopAux x n + cpopAux y n := by
      intro n hn
      induction n with
      | zero => simp [cpopAux]
      | succ k ih =>
        unfold cpopAux
        have hor : (x ||| y).getLsbD k = (x.getLsbD k || y.getLsbD k) := by
          simp [BitVec.getLsbD_or]
        have hand : (x &&& y).getLsbD k = false := by
          rw [hdisj]; simp
        have hxy : (x.getLsbD k && y.getLsbD k) = false := by
          simpa [BitVec.getLsbD_and] using hand
        rw [hor, ih (by omega)]
        cases hx : x.getLsbD k <;> cases hy : y.getLsbD k <;> simp_all <;> omega
    exact hadd 64 (by omega)

/-- Zbb signed 64-bit `min` and `max` (and unsigned `minu`/`maxu` for contrast). -/
def zbbMin  (x y : Word64) : Word64 := if x.slt y then x else y
def zbbMax  (x y : Word64) : Word64 := if x.slt y then y else x
def zbbMinu (x y : Word64) : Word64 := if x.ult y then x else y
def zbbMaxu (x y : Word64) : Word64 := if x.ult y then y else x

/-- Theorem 8: Signed `zbbMin` and `zbbMax` exact two's-complement order specification
    and commutativity/idempotence laws. -/
theorem zbbMin_zbbMax_spec (x y : Word64) :
    ((zbbMin x y).toInt ≤ x.toInt ∧ (zbbMin x y).toInt ≤ y.toInt) ∧
    (x.toInt ≤ (zbbMax x y).toInt ∧ y.toInt ≤ (zbbMax x y).toInt) ∧
    zbbMin x y = zbbMin y x ∧
    zbbMax x y = zbbMax y x ∧
    zbbMin x x = x ∧
    zbbMax x x = x := by
  unfold zbbMin zbbMax
  have hxy : (x.slt y = true) ↔ (x.toInt < y.toInt) := BitVec.slt_iff_toInt_lt
  have hyx : (y.slt x = true) ↔ (y.toInt < x.toInt) := BitVec.slt_iff_toInt_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · split
    · rename_i h; rw [hxy] at h; omega
    · rename_i h
      have hn : ¬ (x.toInt < y.toInt) := fun hlt => h (hxy.mpr hlt)
      omega
  · split
    · rename_i h; rw [hxy] at h; omega
    · rename_i h
      have hn : ¬ (x.toInt < y.toInt) := fun hlt => h (hxy.mpr hlt)
      omega
  · cases h1 : x.slt y <;> cases h2 : y.slt x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1' : ¬ (x.toInt < y.toInt) := fun hc => Bool.false_ne_true (h1 ▸ hxy.mpr hc)
      have h2' : ¬ (y.toInt < x.toInt) := fun hc => Bool.false_ne_true (h2 ▸ hyx.mpr hc)
      exact BitVec.eq_of_toInt_eq (by omega)
    · simp
    · simp
    · have hlt1 : x.toInt < y.toInt := hxy.mp h1
      have hlt2 : y.toInt < x.toInt := hyx.mp h2
      omega
  · cases h1 : x.slt y <;> cases h2 : y.slt x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1' : ¬ (x.toInt < y.toInt) := fun hc => Bool.false_ne_true (h1 ▸ hxy.mpr hc)
      have h2' : ¬ (y.toInt < x.toInt) := fun hc => Bool.false_ne_true (h2 ▸ hyx.mpr hc)
      exact BitVec.eq_of_toInt_eq (by omega)
    · simp
    · simp
    · have hlt1 : x.toInt < y.toInt := hxy.mp h1
      have hlt2 : y.toInt < x.toInt := hyx.mp h2
      omega
  · simp [BitVec.slt_iff_toInt_lt]
  · simp [BitVec.slt_iff_toInt_lt]

/-- Zbb 64-bit bitwise rotate-left (`rol`) and rotate-right (`ror`) by `rs2 mod 64`. -/
def zbbRol (x r : Word64) : Word64 := x.rotateLeft (r.toNat % 64)
def zbbRor (x r : Word64) : Word64 := x.rotateRight (r.toNat % 64)

/-- RV64I 4-instruction variable rotate-left emulation:
    `sub neg, x0, r; sll t1, x, r; srl t2, x, neg; or rd, t1, t2`.
    Note: RV64 `sll`/`srl` mask shift amounts to the low 6 bits (`mod 64`), so `r % 64 = 0`
    computes `(x <<< 0) ||| (x >>> 0) = x ||| x = x` cleanly with no branch. -/
def rv64iRolSeq (x r : Word64) : Word64 :=
  let neg := 0#64 - r
  let t1  := x <<< (r.toNat % 64)
  let t2  := x >>> (neg.toNat % 64)
  t1 ||| t2

/-- RV64I 4-instruction variable rotate-right emulation:
    `sub neg, x0, r; srl t1, x, r; sll t2, x, neg; or rd, t1, t2`. -/
def rv64iRorSeq (x r : Word64) : Word64 :=
  let neg := 0#64 - r
  let t1  := x >>> (r.toNat % 64)
  let t2  := x <<< (neg.toNat % 64)
  t1 ||| t2

private theorem neg_toNat_mod64 (r : Word64) :
    (0#64 - r).toNat % 64 = (64 - r.toNat % 64) % 64 := by
  have h1 : (0#64 - r).toNat = (2 ^ 64 - r.toNat) % 2 ^ 64 := by
    simp
  have hlt : r.toNat < 2 ^ 64 := r.isLt
  rw [h1]
  by_cases h0 : r.toNat = 0
  · simp [h0]
  · have hsub : (2 ^ 64 - r.toNat) % 2 ^ 64 = 2 ^ 64 - r.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    omega

/-- Theorem 9: Single-cycle Zbb `rol` is bit-identical to the RV64I 4-instruction
    `sub / sll / srl / or` sequence for ALL `x r : Word64` (including `r % 64 = 0`). -/
theorem zbbRol_eq_rv64iRolSeq (x r : Word64) :
    zbbRol x r = rv64iRolSeq x r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold zbbRol rv64iRolSeq
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, neg_toNat_mod64]
  have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize r.toNat % 64 = s at hs ⊢
  have hsmod : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [hsmod]
  by_cases hs0 : s = 0
  · subst hs0
    simp [hi]
  · have hneg : (64 - s) % 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
    rw [hneg]
    by_cases hlt : i < s
    · simp [hi, hlt]
    · have hgt : x.getLsbD (64 - s + i) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, hlt, hgt]

/-- Theorem 10: Single-cycle Zbb `ror` is bit-identical to the RV64I 4-instruction
    `sub / srl / sll / or` sequence for ALL `x r : Word64` (including `r % 64 = 0`). -/
theorem zbbRor_eq_rv64iRorSeq (x r : Word64) :
    zbbRor x r = rv64iRorSeq x r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold zbbRor rv64iRorSeq
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_ushiftRight, neg_toNat_mod64]
  have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize r.toNat % 64 = s at hs ⊢
  have hsmod : s % 64 = s := Nat.mod_eq_of_lt hs
  rw [hsmod]
  by_cases hs0 : s = 0
  · subst hs0
    simp [hi]
  · have hneg : (64 - s) % 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
    rw [hneg]
    by_cases hlt : i < 64 - s
    · simp [hi, hlt]
    · have hgt : x.getLsbD (s + i) = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, hlt, hgt]

/-- Theorem 11: Zbb `rol` and `ror` are exact mutual inverses and negate-dual
    (`rol x r = ror x (-r)`). -/
theorem zbbRol_zbbRor_inverses (x r : Word64) :
    zbbRor (zbbRol x r) r = x ∧
    zbbRol (zbbRor x r) r = x ∧
    zbbRol x r = zbbRor x (0#64 - r) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold zbbRor zbbRol
    simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
    have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize r.toNat % 64 = s at hs ⊢
    have hsmod : s % 64 = s := Nat.mod_eq_of_lt hs
    rw [hsmod]
    by_cases h1 : i < 64 - s
    · have h2 : ¬ (s + i < s) := by omega
      have h3 : s + i < 64 := by omega
      have h4 : s + i - s = i := by omega
      simp [h1, h2, h3, h4]
    · have h2 : i - (64 - s) < s := by omega
      have h3 : 64 - s + (i - (64 - s)) = i := by omega
      simp [hi, h1, h2, h3]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold zbbRor zbbRol
    simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
    have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize r.toNat % 64 = s at hs ⊢
    have hsmod : s % 64 = s := Nat.mod_eq_of_lt hs
    rw [hsmod]
    by_cases h1 : i < s
    · have h2 : ¬ (64 - s + i < 64 - s) := by omega
      have h3 : 64 - s + i < 64 := by omega
      have h4 : 64 - s + i - (64 - s) = i := by omega
      simp [h1, h2, h3, h4]
    · have h2 : i - s < 64 - s := by omega
      have h3 : s + (i - s) = i := by omega
      simp [hi, h1, h2, h3]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold zbbRol zbbRor
    simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, neg_toNat_mod64]
    have hs : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize r.toNat % 64 = s at hs ⊢
    have hsmod : s % 64 = s := Nat.mod_eq_of_lt hs
    rw [hsmod]
    by_cases hs0 : s = 0
    · subst hs0; simp [hi]
    · have hneg : (64 - s) % 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
      rw [hneg, hneg]
      have hsub : 64 - (64 - s) = s := by omega
      rw [hsub]

/-! ## Section 4: RV64 Instruction Set, Extension-Gated Execution, & Machine Fusion Soundness -/

/-- RV64GC + Zba + Zbb instruction subset covering scaled-index fusion, branches/jumps,
    and single-cycle Zbb bitmanip operations. -/
inductive RvInstr where
  | nop
  | mv     (rd rs : Reg)
  | slli   (rd rs1 : Reg) (shamt : Nat)
  | add    (rd rs1 rs2 : Reg)
  | sub    (rd rs1 rs2 : Reg)
  | sll    (rd rs1 rs2 : Reg)
  | srl    (rd rs1 rs2 : Reg)
  | or     (rd rs1 rs2 : Reg)
  | blt    (rs1 rs2 : Reg) (target : Nat)
  | bge    (rs1 rs2 : Reg) (target : Nat)
  | jal    (target : Nat)
  -- Zba extension instructions (require `feat.zba = true`)
  | shAdd  (sc : ZbaScale) (rd rs1 rs2 : Reg)
  -- Zbb extension instructions (require `feat.zbb = true`)
  | clz    (rd rs1 : Reg)
  | ctz    (rd rs1 : Reg)
  | cpop   (rd rs1 : Reg)
  | min    (rd rs1 rs2 : Reg)
  | max    (rd rs1 rs2 : Reg)
  | rol    (rd rs1 rs2 : Reg)
  | ror    (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

/-- Decidable ISA legality check: Zba ops require `feat.zba`, Zbb ops require `feat.zbb`. -/
def instrLegal (feat : IsaFeatures) : RvInstr → Bool
  | .shAdd _ _ _ _ => feat.zba
  | .clz _ _       => feat.zbb
  | .ctz _ _       => feat.zbb
  | .cpop _ _      => feat.zbb
  | .min _ _ _     => feat.zbb
  | .max _ _ _     => feat.zbb
  | .rol _ _ _     => feat.zbb
  | .ror _ _ _     => feat.zbb
  | _              => true

/-- Machine state: program counter (`pc`, instruction index) and register file (`rf`). -/
structure MachState where
  pc : Nat
  rf : RegFile

/-- Single-instruction architectural step returning `none` on illegal ISA instruction trap. -/
def stepInstr (feat : IsaFeatures) (st : MachState) (ins : RvInstr) : Option MachState :=
  if !instrLegal feat ins then
    none
  else
    match ins with
    | .nop => some { pc := st.pc + 1, rf := st.rf }
    | .mv rd rs =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (readReg st.rf rs) }
    | .slli rd rs1 k =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (readReg st.rf rs1 <<< (k % 64)) }
    | .add rd rs1 rs2 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (readReg st.rf rs1 + readReg st.rf rs2) }
    | .sub rd rs1 rs2 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (readReg st.rf rs1 - readReg st.rf rs2) }
    | .sll rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (readReg st.rf rs1 <<< ((readReg st.rf rs2).toNat % 64)) }
    | .srl rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (readReg st.rf rs1 >>> ((readReg st.rf rs2).toNat % 64)) }
    | .or rd rs1 rs2 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (readReg st.rf rs1 ||| readReg st.rf rs2) }
    | .blt rs1 rs2 tgt =>
      let nextPc := if (readReg st.rf rs1).slt (readReg st.rf rs2) then tgt else st.pc + 1
      some { pc := nextPc, rf := st.rf }
    | .bge rs1 rs2 tgt =>
      let nextPc := if !(readReg st.rf rs1).slt (readReg st.rf rs2) then tgt else st.pc + 1
      some { pc := nextPc, rf := st.rf }
    | .jal tgt =>
      some { pc := tgt, rf := st.rf }
    | .shAdd sc rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (evalZbaShAdd sc (readReg st.rf rs1) (readReg st.rf rs2)) }
    | .clz rd rs1 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (zbbClz (readReg st.rf rs1)) }
    | .ctz rd rs1 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (zbbCtz (readReg st.rf rs1)) }
    | .cpop rd rs1 =>
      some { pc := st.pc + 1, rf := writeReg st.rf rd (zbbCpop (readReg st.rf rs1)) }
    | .min rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (zbbMin (readReg st.rf rs1) (readReg st.rf rs2)) }
    | .max rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (zbbMax (readReg st.rf rs1) (readReg st.rf rs2)) }
    | .rol rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (zbbRol (readReg st.rf rs1) (readReg st.rf rs2)) }
    | .ror rd rs1 rs2 =>
      some { pc := st.pc + 1,
             rf := writeReg st.rf rd (zbbRor (readReg st.rf rs1) (readReg st.rf rs2)) }

/-- Execute a straight-line list of instructions sequentially, propagating any ISA trap. -/
def execSeq (feat : IsaFeatures) (st : MachState) : List RvInstr → Option MachState
  | [] => some st
  | ins :: rest =>
    match stepInstr feat st ins with
    | none => none
    | some st' => execSeq feat st' rest

/-- Specification of a Zba 2-instruction scaled-index fusion site:
    `slli t, rs1, sc.shiftAmt` followed by `add rd, rs2, t` (or `add rd, t, rs2` when `commuted`). -/
structure ZbaFusionSite where
  sc              : ZbaScale
  t               : Reg
  rd              : Reg
  rs1             : Reg
  rs2             : Reg
  commuted        : Bool -- false: `add rd, rs2, t`; true: `add rd, t, rs2`
  tmpLiveOut      : Bool -- whether `t` is live after the 2-instruction window
  interiorJumpTgt : Bool -- whether any branch/jump targets the second instruction (`pc + 1`)
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility gate for Zba `sh1add`/`sh2add`/`sh3add` fusion:
    1. Zba extension enabled (`feat.zba = true`),
    2. `t ≠ x0` (`x0` cannot hold the shifted intermediate),
    3. `t ≠ rs2` (`add rd, t, t` would double the shifted index instead of adding `rs2`),
    4. Live-tmp safety: `rd = t ∨ ¬tmpLiveOut`,
    5. Jump-target safety: `¬interiorJumpTgt`. -/
def canFuseZbaShAdd (feat : IsaFeatures) (site : ZbaFusionSite) : Bool :=
  feat.zba &&
  (site.t != x0) &&
  (site.t != site.rs2) &&
  (site.rd == site.t || !site.tmpLiveOut) &&
  !site.interiorJumpTgt

/-- Original 2-instruction RV64I sequence for a `ZbaFusionSite`. -/
def zbaOrigSeq (site : ZbaFusionSite) : List RvInstr :=
  let addIns :=
    if site.commuted then RvInstr.add site.rd site.t site.rs2
    else RvInstr.add site.rd site.rs2 site.t
  [RvInstr.slli site.t site.rs1 site.sc.shiftAmt, addIns]

/-- Fused 1-instruction RV64 Zba sequence for a `ZbaFusionSite`. -/
def zbaFusedSeq (site : ZbaFusionSite) : List RvInstr :=
  [RvInstr.shAdd site.sc site.rd site.rs1 site.rs2]

private theorem shiftAmt_mod64 (sc : ZbaScale) : sc.shiftAmt % 64 = sc.shiftAmt := by
  cases sc <;> rfl

/-- Theorem 12 (Main Zba Fusion Soundness):
    Whenever `canFuseZbaShAdd feat site = true`, executing `zbaOrigSeq site` and
    `zbaFusedSeq site` from any register file `rf` both succeed without trapping,
    and their resulting register files agree on EVERY register outside `site.t`,
    agree on `site.rd` unconditionally, and agree on EVERY live register (`RegEqOn liveOut`)
    whenever `liveOut site.t = site.tmpLiveOut`. -/
theorem zba_shadd_fusion_sound (feat : IsaFeatures) (site : ZbaFusionSite)
    (rf : RegFile) (pc : Nat) (liveOut : Reg → Bool)
    (hgate : canFuseZbaShAdd feat site = true)
    (hlive : liveOut site.t = site.tmpLiveOut) :
    ∃ rfOrig rfFused,
      execSeq feat { pc := pc, rf := rf } (zbaOrigSeq site) = some { pc := pc + 2, rf := rfOrig } ∧
      execSeq feat { pc := pc, rf := rf } (zbaFusedSeq site) = some { pc := pc + 1, rf := rfFused } ∧
      RegEqExcept site.t rfOrig rfFused ∧
      readReg rfOrig site.rd = readReg rfFused site.rd ∧
      RegEqOn liveOut rfOrig rfFused := by
  unfold canFuseZbaShAdd at hgate
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             bne_iff_ne, beq_iff_eq] at hgate
  obtain ⟨⟨⟨⟨hzba, ht0⟩, htrs2⟩, htmpSafe⟩, _hnoJmp⟩ := hgate
  let rf1 := writeReg rf site.t (readReg rf site.rs1 <<< site.sc.shiftAmt)
  have hread_rs2 : readReg rf1 site.rs2 = readReg rf site.rs2 :=
    readReg_writeReg_ne rf site.t site.rs2 _ (Ne.symm htrs2)
  have hread_t : readReg rf1 site.t = readReg rf site.rs1 <<< site.sc.shiftAmt :=
    readReg_writeReg_self rf site.t _ ht0
  have hval_false : readReg rf1 site.rs2 + readReg rf1 site.t =
      evalZbaShAdd site.sc (readReg rf site.rs1) (readReg rf site.rs2) := by
    rw [hread_rs2, hread_t]
    unfold evalZbaShAdd
    exact BitVec.add_comm _ _
  have hval_true : readReg rf1 site.t + readReg rf1 site.rs2 =
      evalZbaShAdd site.sc (readReg rf site.rs1) (readReg rf site.rs2) := by
    rw [hread_rs2, hread_t]
    rfl
  let rfFused := writeReg rf site.rd (evalZbaShAdd site.sc (readReg rf site.rs1) (readReg rf site.rs2))
  let rfOrig :=
    if site.commuted then writeReg rf1 site.rd (readReg rf1 site.t + readReg rf1 site.rs2)
    else writeReg rf1 site.rd (readReg rf1 site.rs2 + readReg rf1 site.t)
  have hrfOrig_eq : rfOrig =
      writeReg rf1 site.rd (evalZbaShAdd site.sc (readReg rf site.rs1) (readReg rf site.rs2)) := by
    dsimp only [rfOrig]
    cases site.commuted with
    | false => simp [hval_false]
    | true  => simp [hval_true]
  refine ⟨rfOrig, rfFused, ?_, ?_, ?_, ?_, ?_⟩
  · cases hcomm : site.commuted <;>
      simp [zbaOrigSeq, execSeq, stepInstr, instrLegal, rfOrig, rf1, hcomm, shiftAmt_mod64]
  · simp [zbaFusedSeq, execSeq, stepInstr, instrLegal, hzba, rfFused]
  · intro r hrt
    rw [hrfOrig_eq]
    by_cases hrd : r = site.rd
    · rw [hrd]
      exact readReg_writeReg_eq_of_eq rf1 rf site.rd _
    · rw [readReg_writeReg_ne _ site.rd r _ hrd,
          readReg_writeReg_ne _ site.rd r _ hrd,
          readReg_writeReg_ne _ site.t r _ hrt]
  · rw [hrfOrig_eq]
    exact readReg_writeReg_eq_of_eq rf1 rf site.rd _
  · intro r hrlive
    by_cases hrt : r = site.t
    · rw [hrt] at hrlive ⊢
      rcases htmpSafe with hrdt | hnotlive
      · rw [hrfOrig_eq, ← hrdt]
        exact readReg_writeReg_eq_of_eq rf1 rf site.rd _
      · rw [hlive, hnotlive] at hrlive
        cases hrlive
    · rw [hrfOrig_eq]
      by_cases hrd : r = site.rd
      · rw [hrd]
        exact readReg_writeReg_eq_of_eq rf1 rf site.rd _
      · rw [readReg_writeReg_ne _ site.rd r _ hrd,
            readReg_writeReg_ne _ site.rd r _ hrd,
            readReg_writeReg_ne _ site.t r _ hrt]

/-! ## Section 5: Jump-Target Preservation & Monotone PC-Remapping Soundness -/

/-- Extract the branch/jump target PC of an instruction, if it is a control-flow op. -/
def branchTarget? : RvInstr → Option Nat
  | .blt _ _ tgt => some tgt
  | .bge _ _ tgt => some tgt
  | .jal tgt     => some tgt
  | _            => none

/-- Decidable check: does any instruction in program `prog` jump to PC `tgt`? -/
def isJumpTarget (prog : List RvInstr) (tgt : Nat) : Bool :=
  prog.any (fun ins => branchTarget? ins == some tgt)

/-- Monotone PC remapping when a 2-instruction window `[k, k+1]` is fused into 1
    instruction at index `k`: PCs `≤ k` stay unchanged; PCs `> k` shift down by 1. -/
def remapPc (k pc : Nat) : Nat :=
  if pc ≤ k then pc else pc - 1

/-- Rewrite branch/jump target PCs inside a single instruction using `remapPc k`. -/
def remapInstr (k : Nat) : RvInstr → RvInstr
  | .blt r1 r2 tgt => .blt r1 r2 (remapPc k tgt)
  | .bge r1 r2 tgt => .bge r1 r2 (remapPc k tgt)
  | .jal tgt       => .jal (remapPc k tgt)
  | ins            => ins

/-- Splice a fused single instruction `fusedIns` in place of `[k, k+1]` and remap
    every branch/jump target PC across the entire program. -/
def fuseWindowInProgram (prog : List RvInstr) (k : Nat) (fusedIns : RvInstr) : List RvInstr :=
  let prefixPart := prog.take k
  let suffixPart := prog.drop (k + 2)
  (prefixPart ++ [fusedIns] ++ suffixPart).map (remapInstr k)

/-- Theorem 13: `remapPc k` is strictly order-preserving (hence injective) on all
    valid non-interior PCs (`pc ≠ k + 1`). -/
theorem remapPc_injective_non_interior (k p1 p2 : Nat)
    (hp1 : p1 ≠ k + 1) (hp2 : p2 ≠ k + 1)
    (heq : remapPc k p1 = remapPc k p2) : p1 = p2 := by
  unfold remapPc at heq
  split at heq <;> split at heq <;> omega

/-- Theorem 14: For every non-interior PC outside the fused window (`pc ≠ k` and `pc ≠ k + 1`),
    fetching `prog[pc]?` after remapping equals fetching `(fuseWindowInProgram prog k fusedIns)[remapPc k pc]?`. -/
theorem fuseWindowInProgram_fetch_preserved (prog : List RvInstr) (k pc : Nat)
    (fusedIns : RvInstr) (hk : k + 2 ≤ prog.length)
    (hneq0 : pc ≠ k) (hneq1 : pc ≠ k + 1) :
    (fuseWindowInProgram prog k fusedIns)[remapPc k pc]? =
      (prog[pc]?).map (remapInstr k) := by
  unfold fuseWindowInProgram remapPc
  rw [List.getElem?_map]
  have htakeLen : (prog.take k).length = k := by
    rw [List.length_take]; omega
  by_cases hlt : pc < k
  · have hle : pc ≤ k := by omega
    simp only [hle, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by rw [htakeLen]; exact hlt)]
    rw [List.getElem?_take_of_lt hlt]
  · have hgt : k + 2 ≤ pc := by omega
    have hnle : ¬ (pc ≤ k) := by omega
    simp only [hnle, ↓reduceIte]
    have hpreLen : (prog.take k ++ [fusedIns]).length = k + 1 := by
      simp [htakeLen]
    rw [List.getElem?_append_right (by rw [hpreLen]; omega)]
    rw [hpreLen, List.getElem?_drop]
    have hidx : k + 2 + (pc - 1 - (k + 1)) = pc := by omega
    rw [hidx]

/-- Theorem 15: Executing any remapped branch/jump instruction outside the fused window
    produces the exact `remapPc k`-mapped next PC whenever its target is not the
    interior PC `k + 1` (guaranteed by `isJumpTarget prog (k + 1) = false`). -/
theorem stepInstr_remap_branch_preserved (feat : IsaFeatures) (k pc : Nat)
    (rf : RegFile) (ins : RvInstr)
    (hneq0 : pc ≠ k) (hneq1 : pc ≠ k + 1)
    (_htgt : branchTarget? ins ≠ some (k + 1))
    (hlegal : instrLegal feat ins = true) :
    ∃ nextPc nextRf,
      stepInstr feat { pc := pc, rf := rf } ins = some { pc := nextPc, rf := nextRf } ∧
      stepInstr feat { pc := remapPc k pc, rf := rf } (remapInstr k ins) =
        some { pc := remapPc k nextPc, rf := nextRf } := by
  have hnext : remapPc k pc + 1 = remapPc k (pc + 1) := by
    unfold remapPc
    by_cases hlt : pc < k
    · have h1 : pc ≤ k := by omega
      by_cases h2 : pc + 1 ≤ k
      · simp [h1, h2]
      · omega
    · have h1 : ¬ (pc ≤ k) := by omega
      have h2 : ¬ (pc + 1 ≤ k) := by omega
      simp [h1, h2]; omega
  cases ins with
  | blt r1 r2 tgt =>
    refine ⟨if (readReg rf r1).slt (readReg rf r2) then tgt else pc + 1, rf, ?_, ?_⟩
    · simp [stepInstr, instrLegal]
    · simp only [remapInstr, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [hnext]
  | bge r1 r2 tgt =>
    refine ⟨if !(readReg rf r1).slt (readReg rf r2) then tgt else pc + 1, rf, ?_, ?_⟩
    · simp [stepInstr, instrLegal]
    · simp only [remapInstr, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [hnext]
  | jal tgt =>
    exact ⟨tgt, rf, by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal]⟩
  | nop => exact ⟨pc + 1, rf, by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | mv rd rs => exact ⟨pc + 1, writeReg rf rd (readReg rf rs), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | slli rd rs1 s => exact ⟨pc + 1, writeReg rf rd (readReg rf rs1 <<< (s % 64)), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | add rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (readReg rf r1 + readReg rf r2), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | sub rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (readReg rf r1 - readReg rf r2), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | sll rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (readReg rf r1 <<< ((readReg rf r2).toNat % 64)), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | srl rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (readReg rf r1 >>> ((readReg rf r2).toNat % 64)), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | or rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (readReg rf r1 ||| readReg rf r2), by simp [stepInstr, instrLegal], by simp [remapInstr, stepInstr, instrLegal, hnext]⟩
  | shAdd sc rd r1 r2 =>
    exact ⟨pc + 1, writeReg rf rd (evalZbaShAdd sc (readReg rf r1) (readReg rf r2)),
           by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | clz rd r1 => exact ⟨pc + 1, writeReg rf rd (zbbClz (readReg rf r1)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | ctz rd r1 => exact ⟨pc + 1, writeReg rf rd (zbbCtz (readReg rf r1)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | cpop rd r1 => exact ⟨pc + 1, writeReg rf rd (zbbCpop (readReg rf r1)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | min rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (zbbMin (readReg rf r1) (readReg rf r2)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | max rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (zbbMax (readReg rf r1) (readReg rf r2)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | rol rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (zbbRol (readReg rf r1) (readReg rf r2)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩
  | ror rd r1 r2 => exact ⟨pc + 1, writeReg rf rd (zbbRor (readReg rf r1) (readReg rf r2)), by simp [stepInstr, hlegal], by simp [remapInstr, stepInstr, hlegal, hnext]⟩

/-! ## Section 6: Machine-Level Zbb Lowering Soundness (`min`/`max`, `rol`/`ror`, `clz`/`ctz`/`cpop`) -/

/-- Execute a 2-instruction RV64I branch-and-move `min` pattern at `pc`:
    `pc: blt rd, rs2, (pc + 2); pc+1: mv rd, rs2`. -/
def execRv64iMinPair (rf : RegFile) (rd rs2 : Reg) : RegFile :=
  if (readReg rf rd).slt (readReg rf rs2) then rf
  else writeReg rf rd (readReg rf rs2)

/-- Execute a 2-instruction RV64I branch-and-move `max` pattern at `pc`:
    `pc: bge rd, rs2, (pc + 2); pc+1: mv rd, rs2`. -/
def execRv64iMaxPair (rf : RegFile) (rd rs2 : Reg) : RegFile :=
  if !(readReg rf rd).slt (readReg rf rs2) then rf
  else writeReg rf rd (readReg rf rs2)

/-- Theorem 16: Machine-level Zbb `min` and `max` fusion soundness (2-instruction
    branch-and-move pattern `blt/bge rd, rs2, +8; mv rd, rs2` -> `min/max rd, rd, rs2`),
    gated on `feat.zbb = true`. -/
theorem zbb_min_max_pair_fusion_sound (feat : IsaFeatures) (rf : RegFile)
    (pc : Nat) (rd rs2 : Reg) (hzbb : feat.zbb = true) :
    (stepInstr feat { pc := pc, rf := rf } (.min rd rd rs2) =
      some { pc := pc + 1, rf := writeReg rf rd (zbbMin (readReg rf rd) (readReg rf rs2)) } ∧
     ∀ r : Reg, readReg (writeReg rf rd (zbbMin (readReg rf rd) (readReg rf rs2))) r =
                readReg (execRv64iMinPair rf rd rs2) r) ∧
    (stepInstr feat { pc := pc, rf := rf } (.max rd rd rs2) =
      some { pc := pc + 1, rf := writeReg rf rd (zbbMax (readReg rf rd) (readReg rf rs2)) } ∧
     ∀ r : Reg, readReg (writeReg rf rd (zbbMax (readReg rf rd) (readReg rf rs2))) r =
                readReg (execRv64iMaxPair rf rd rs2) r) := by
  refine ⟨⟨by simp [stepInstr, instrLegal, hzbb], ?_⟩,
          ⟨by simp [stepInstr, instrLegal, hzbb], ?_⟩⟩
  · intro r
    unfold zbbMin execRv64iMinPair
    split
    · by_cases hrd : r = rd
      · subst hrd
        by_cases hr0 : r = x0
        · subst hr0; simp [readReg]
        · simp [readReg_writeReg_self _ r _ hr0]
      · exact readReg_writeReg_ne rf rd r _ hrd
    · rfl
  · intro r
    unfold zbbMax execRv64iMaxPair
    split
    · rename_i hlt
      simp [hlt]
    · rename_i hnlt
      simp only [hnlt, Bool.not_false, ↓reduceIte]
      by_cases hrd : r = rd
      · subst hrd
        by_cases hr0 : r = x0
        · subst hr0; simp [readReg]
        · simp [readReg_writeReg_self _ r _ hr0]
      · exact readReg_writeReg_ne rf rd r _ hrd

/-- Specification of a Zbb 4-instruction variable rotate fusion site (`rol` or `ror`):
    `sub neg, x0, r; sll/srl t1, x, r; srl/sll t2, x, neg; or rd, t1, t2`. -/
structure ZbbRotSite where
  isRol           : Bool
  neg             : Reg
  t1              : Reg
  t2              : Reg
  rd              : Reg
  x               : Reg
  r               : Reg
  interiorJumpTgt : Bool
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility gate for 4-instruction Zbb `rol`/`ror` fusion. -/
def canFuseZbbRot (feat : IsaFeatures) (s : ZbbRotSite) (liveOut : Reg → Bool) : Bool :=
  feat.zbb &&
  !s.interiorJumpTgt &&
  (s.neg != x0) && (s.t1 != x0) && (s.t2 != x0) &&
  (s.neg != s.r) && (s.neg != s.x) &&
  (s.t1 != s.x) && (s.t1 != s.r) && (s.t1 != s.neg) &&
  (s.t2 != s.t1) &&
  (s.rd == s.neg || !liveOut s.neg) &&
  (s.rd == s.t1  || !liveOut s.t1) &&
  (s.rd == s.t2  || !liveOut s.t2)

def zbbRotOrigSeq (s : ZbbRotSite) : List RvInstr :=
  if s.isRol then
    [.sub s.neg x0 s.r, .sll s.t1 s.x s.r, .srl s.t2 s.x s.neg, .or s.rd s.t1 s.t2]
  else
    [.sub s.neg x0 s.r, .srl s.t1 s.x s.r, .sll s.t2 s.x s.neg, .or s.rd s.t1 s.t2]

def zbbRotFusedSeq (s : ZbbRotSite) : List RvInstr :=
  [if s.isRol then .rol s.rd s.x s.r else .ror s.rd s.x s.r]

/-- Theorem 17 (Main Zbb `rol`/`ror` Machine Fusion Soundness):
    Whenever `canFuseZbbRot feat s liveOut = true`, executing the 4-instruction RV64I
    variable rotate sequence and the single-cycle Zbb `rol`/`ror` instruction produce
    register files agreeing on `s.rd` and on EVERY register live in `liveOut`. -/
theorem zbb_rot_quad_fusion_sound (feat : IsaFeatures) (s : ZbbRotSite)
    (rf : RegFile) (pc : Nat) (liveOut : Reg → Bool)
    (hgate : canFuseZbbRot feat s liveOut = true) :
    ∃ rfOrig rfFused,
      execSeq feat { pc := pc, rf := rf } (zbbRotOrigSeq s) = some { pc := pc + 4, rf := rfOrig } ∧
      execSeq feat { pc := pc, rf := rf } (zbbRotFusedSeq s) = some { pc := pc + 1, rf := rfFused } ∧
      readReg rfOrig s.rd = readReg rfFused s.rd ∧
      RegEqOn liveOut rfOrig rfFused := by
  unfold canFuseZbbRot at hgate
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             bne_iff_ne, beq_iff_eq] at hgate
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzbb, _hnoJmp⟩, hneg0⟩, ht10⟩, ht20⟩, hnegr⟩, hnegx⟩, ht1x⟩, ht1r⟩, ht1neg⟩, ht2t1⟩,
           hdeadNeg⟩, hdeadT1⟩, hdeadT2⟩ := hgate
  let xv := readReg rf s.x
  let rv := readReg rf s.r
  let rf1 := writeReg rf s.neg (0#64 - rv)
  have h1x : readReg rf1 s.x = xv := readReg_writeReg_ne rf s.neg s.x _ (Ne.symm hnegx)
  have h1r : readReg rf1 s.r = rv := readReg_writeReg_ne rf s.neg s.r _ (Ne.symm hnegr)
  have h1neg : readReg rf1 s.neg = 0#64 - rv := readReg_writeReg_self rf s.neg _ hneg0
  cases hrol : s.isRol with
  | true =>
    let rf2 := writeReg rf1 s.t1 (xv <<< (rv.toNat % 64))
    have h2x : readReg rf2 s.x = xv := by
      rw [readReg_writeReg_ne rf1 s.t1 s.x _ (Ne.symm ht1x)]; exact h1x
    have h2neg : readReg rf2 s.neg = 0#64 - rv := by
      rw [readReg_writeReg_ne rf1 s.t1 s.neg _ (Ne.symm ht1neg)]; exact h1neg
    let rf3 := writeReg rf2 s.t2 (xv >>> ((0#64 - rv).toNat % 64))
    have h3t1 : readReg rf3 s.t1 = xv <<< (rv.toNat % 64) := by
      rw [readReg_writeReg_ne rf2 s.t2 s.t1 _ (Ne.symm ht2t1)]
      exact readReg_writeReg_self rf1 s.t1 _ ht10
    have h3t2 : readReg rf3 s.t2 = xv >>> ((0#64 - rv).toNat % 64) :=
      readReg_writeReg_self rf2 s.t2 _ ht20
    let rfOrig := writeReg rf3 s.rd (readReg rf3 s.t1 ||| readReg rf3 s.t2)
    let rfFused := writeReg rf s.rd (zbbRol xv rv)
    have hval : readReg rf3 s.t1 ||| readReg rf3 s.t2 = zbbRol xv rv := by
      rw [h3t1, h3t2, zbbRol_eq_rv64iRolSeq xv rv]; rfl
    refine ⟨rfOrig, rfFused, ?_, ?_, ?_, ?_⟩
    · simp only [zbbRotOrigSeq, hrol, ↓reduceIte, execSeq, stepInstr, instrLegal,
                 Bool.not_true, Bool.false_eq_true, readReg_x0]
      change execSeq feat { pc := pc + 1, rf := rf1 }
        [.sll s.t1 s.x s.r, .srl s.t2 s.x s.neg, .or s.rd s.t1 s.t2] = _
      simp only [execSeq, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 h1x, h1r]
      change execSeq feat { pc := pc + 1 + 1, rf := rf2 }
        [.srl s.t2 s.x s.neg, .or s.rd s.t1 s.t2] = _
      simp only [execSeq, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 h2x, h2neg]
      change execSeq feat { pc := pc + 1 + 1 + 1, rf := rf3 } [.or s.rd s.t1 s.t2] = _
      simp [execSeq, stepInstr, instrLegal, rfOrig, Nat.add_assoc]
    · simp [zbbRotFusedSeq, hrol, execSeq, stepInstr, instrLegal, hzbb, xv, rv, rfFused]
    · dsimp only [rfOrig, rfFused]
      rw [hval]
      exact readReg_writeReg_eq_of_eq rf3 rf s.rd _
    · intro reg hlive
      by_cases hrd : reg = s.rd
      · rw [hrd]
        dsimp only [rfOrig, rfFused]
        rw [hval]
        exact readReg_writeReg_eq_of_eq rf3 rf s.rd _
      · have hneNeg : reg ≠ s.neg := by
          intro h; subst h
          rcases hdeadNeg with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        have hneT1 : reg ≠ s.t1 := by
          intro h; subst h
          rcases hdeadT1 with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        have hneT2 : reg ≠ s.t2 := by
          intro h; subst h
          rcases hdeadT2 with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        dsimp only [rfOrig, rfFused]
        rw [readReg_writeReg_ne _ s.rd reg _ hrd,
            readReg_writeReg_ne _ s.rd reg _ hrd,
            readReg_writeReg_ne _ s.t2 reg _ hneT2,
            readReg_writeReg_ne _ s.t1 reg _ hneT1,
            readReg_writeReg_ne _ s.neg reg _ hneNeg]
  | false =>
    let rf2 := writeReg rf1 s.t1 (xv >>> (rv.toNat % 64))
    have h2x : readReg rf2 s.x = xv := by
      rw [readReg_writeReg_ne rf1 s.t1 s.x _ (Ne.symm ht1x)]; exact h1x
    have h2neg : readReg rf2 s.neg = 0#64 - rv := by
      rw [readReg_writeReg_ne rf1 s.t1 s.neg _ (Ne.symm ht1neg)]; exact h1neg
    let rf3 := writeReg rf2 s.t2 (xv <<< ((0#64 - rv).toNat % 64))
    have h3t1 : readReg rf3 s.t1 = xv >>> (rv.toNat % 64) := by
      rw [readReg_writeReg_ne rf2 s.t2 s.t1 _ (Ne.symm ht2t1)]
      exact readReg_writeReg_self rf1 s.t1 _ ht10
    have h3t2 : readReg rf3 s.t2 = xv <<< ((0#64 - rv).toNat % 64) :=
      readReg_writeReg_self rf2 s.t2 _ ht20
    let rfOrig := writeReg rf3 s.rd (readReg rf3 s.t1 ||| readReg rf3 s.t2)
    let rfFused := writeReg rf s.rd (zbbRor xv rv)
    have hval : readReg rf3 s.t1 ||| readReg rf3 s.t2 = zbbRor xv rv := by
      rw [h3t1, h3t2, zbbRor_eq_rv64iRorSeq xv rv]; rfl
    refine ⟨rfOrig, rfFused, ?_, ?_, ?_, ?_⟩
    · simp only [zbbRotOrigSeq, hrol, Bool.false_eq_true, ↓reduceIte, execSeq, stepInstr, instrLegal,
                 Bool.not_true, readReg_x0]
      change execSeq feat { pc := pc + 1, rf := rf1 }
        [.srl s.t1 s.x s.r, .sll s.t2 s.x s.neg, .or s.rd s.t1 s.t2] = _
      simp only [execSeq, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 h1x, h1r]
      change execSeq feat { pc := pc + 1 + 1, rf := rf2 }
        [.sll s.t2 s.x s.neg, .or s.rd s.t1 s.t2] = _
      simp only [execSeq, stepInstr, instrLegal, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                 h2x, h2neg]
      change execSeq feat { pc := pc + 1 + 1 + 1, rf := rf3 } [.or s.rd s.t1 s.t2] = _
      simp [execSeq, stepInstr, instrLegal, rfOrig, Nat.add_assoc]
    · simp [zbbRotFusedSeq, hrol, execSeq, stepInstr, instrLegal, hzbb, xv, rv, rfFused]
    · dsimp only [rfOrig, rfFused]
      rw [hval]
      exact readReg_writeReg_eq_of_eq rf3 rf s.rd _
    · intro reg hlive
      by_cases hrd : reg = s.rd
      · rw [hrd]
        dsimp only [rfOrig, rfFused]
        rw [hval]
        exact readReg_writeReg_eq_of_eq rf3 rf s.rd _
      · have hneNeg : reg ≠ s.neg := by
          intro h; subst h
          rcases hdeadNeg with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        have hneT1 : reg ≠ s.t1 := by
          intro h; subst h
          rcases hdeadT1 with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        have hneT2 : reg ≠ s.t2 := by
          intro h; subst h
          rcases hdeadT2 with h' | h'
          · exact hrd h'.symm
          · rw [h'] at hlive; cases hlive
        dsimp only [rfOrig, rfFused]
        rw [readReg_writeReg_ne _ s.rd reg _ hrd,
            readReg_writeReg_ne _ s.rd reg _ hrd,
            readReg_writeReg_ne _ s.t2 reg _ hneT2,
            readReg_writeReg_ne _ s.t1 reg _ hneT1,
            readReg_writeReg_ne _ s.neg reg _ hneNeg]

/-- Theorem 18: Single-cycle Zbb `clz`/`ctz`/`cpop` machine instructions match their
    software loop specifications in register `rd` and preserve all other registers
    when `feat.zbb = true`. -/
theorem zbb_bitcnt_instr_sound (feat : IsaFeatures) (rf : RegFile)
    (pc : Nat) (rd rs1 : Reg) (hzbb : feat.zbb = true) :
    stepInstr feat { pc := pc, rf := rf } (.clz rd rs1) =
      some { pc := pc + 1, rf := writeReg rf rd (swClz (readReg rf rs1)) } ∧
    stepInstr feat { pc := pc, rf := rf } (.ctz rd rs1) =
      some { pc := pc + 1, rf := writeReg rf rd (swCtz (readReg rf rs1)) } ∧
    stepInstr feat { pc := pc, rf := rf } (.cpop rd rs1) =
      some { pc := pc + 1, rf := writeReg rf rd (swCpop (readReg rf rs1)) } := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stepInstr, instrLegal, hzbb, zbbClz_eq_swClz]
  · simp [stepInstr, instrLegal, hzbb, zbbCtz_eq_swCtz]
  · simp [stepInstr, instrLegal, hzbb, zbbCpop_eq_swCpop]

/-! ## Section 7: Concrete Decidable Witnesses & Negative-Control Counterexamples -/

private def reg1  : Reg := ⟨1,  by decide⟩
private def reg2  : Reg := ⟨2,  by decide⟩
private def reg5  : Reg := ⟨5,  by decide⟩
private def reg6  : Reg := ⟨6,  by decide⟩
private def reg10 : Reg := ⟨10, by decide⟩
private def reg11 : Reg := ⟨11, by decide⟩

/-- Concrete register file: `x1 = 7` (index), `x2 = 0x1000` (base), `x5 = 0xDEAD` (prior tmp),
    `x10 = 0x8000_0000_0000_0001`, `x11 = 3`. -/
private def sampleRf : RegFile := fun r =>
  if r = reg1  then 7#64
  else if r = reg2  then 0x1000#64
  else if r = reg5  then 0xDEAD#64
  else if r = reg10 then 0x8000000000000001#64
  else if r = reg11 then 3#64
  else 0#64

/-- Positive Witness 1: Valid Zba `sh3add` fusion (`slli x5, x1, 3; add x6, x2, x5` ->
    `sh3add x6, x1, x2`) passes the static gate and computes `0x1000 + 7 * 8 = 0x1038`. -/
def posZbaSite : ZbaFusionSite :=
  { sc := .sh3, t := reg5, rd := reg6, rs1 := reg1, rs2 := reg2,
    commuted := false, tmpLiveOut := false, interiorJumpTgt := false }

theorem witness_pos1_zba_sh3add_valid :
    canFuseZbaShAdd IsaFeatures.withZba posZbaSite = true ∧
    evalZbaShAdd .sh3 (readReg sampleRf reg1) (readReg sampleRf reg2) = 0x1038#64 := by
  decide

/-- Positive Witness 2: Concrete Zbb `clz`, `ctz`, `cpop`, `min`, `max`, `rol`, `ror`
    exact outputs on edge-case 64-bit words (including `0`, `all-ones`, negative signed,
    and `r = 0` / `r = 64` rotation). -/
theorem witness_pos2_zbb_edge_cases :
    zbbClz 0#64 = 64#64 ∧
    zbbCtz 0#64 = 64#64 ∧
    zbbCpop 0#64 = 0#64 ∧
    zbbClz 0x8000000000000000#64 = 0#64 ∧
    zbbCtz 0x8000000000000000#64 = 63#64 ∧
    zbbCpop 0xFFFFFFFFFFFFFFFF#64 = 64#64 ∧
    zbbMin 0xFFFFFFFFFFFFFFFF#64 1#64 = 0xFFFFFFFFFFFFFFFF#64 ∧
    zbbMax 0xFFFFFFFFFFFFFFFF#64 1#64 = 1#64 ∧
    zbbRol 0x8000000000000001#64 1#64 = 0x0000000000000003#64 ∧
    zbbRor 0x8000000000000001#64 1#64 = 0xC000000000000000#64 ∧
    zbbRol 0x123456789ABCDEF0#64 64#64 = 0x123456789ABCDEF0#64 := by
  decide

/-- Negative Control 1 (`x0` temp hazard):
    Fusing `slli x0, x1, 3; add x6, x2, x0` into `sh3add x6, x1, x2` is UNSOUND because
    `x0` discards the shift so the original computes `x2 + 0 = 0x1000`, whereas `sh3add`
    computes `0x1000 + 7 * 8 = 0x1038 ≠ 0x1000`. The static gate MUST reject it. -/
def negSiteX0 : ZbaFusionSite :=
  { sc := .sh3, t := x0, rd := reg6, rs1 := reg1, rs2 := reg2,
    commuted := false, tmpLiveOut := false, interiorJumpTgt := false }

theorem control_neg1_x0_temp_rejected_and_diverges :
    canFuseZbaShAdd IsaFeatures.withZba negSiteX0 = false ∧
    (let rf1 := writeReg sampleRf x0 (readReg sampleRf reg1 <<< 3)
     let rfOrig := writeReg rf1 reg6 (readReg rf1 reg2 + readReg rf1 x0)
     let rfFused := writeReg sampleRf reg6 (evalZbaShAdd .sh3 (readReg sampleRf reg1) (readReg sampleRf reg2))
     readReg rfOrig reg6 = 0x1000#64 ∧
     readReg rfFused reg6 = 0x1038#64 ∧
     readReg rfOrig reg6 ≠ readReg rfFused reg6) := by
  decide

/-- Negative Control 2 (Live temporary clobber hazard):
    When `t = x5 ≠ rd = x6` and `x5` is live after the pair (`tmpLiveOut = true`),
    fusing drops the update `x5 := 7 <<< 3 = 56`, leaving `x5 = 0xDEAD ≠ 56`.
    The static gate MUST reject it. -/
def negSiteLiveTmp : ZbaFusionSite :=
  { sc := .sh3, t := reg5, rd := reg6, rs1 := reg1, rs2 := reg2,
    commuted := false, tmpLiveOut := true, interiorJumpTgt := false }

theorem control_neg2_live_tmp_rejected_and_diverges :
    canFuseZbaShAdd IsaFeatures.withZba negSiteLiveTmp = false ∧
    (let rf1 := writeReg sampleRf reg5 (readReg sampleRf reg1 <<< 3)
     let rfOrig := writeReg rf1 reg6 (readReg rf1 reg2 + readReg rf1 reg5)
     let rfFused := writeReg sampleRf reg6 (evalZbaShAdd .sh3 (readReg sampleRf reg1) (readReg sampleRf reg2))
     readReg rfOrig reg5 = 56#64 ∧
     readReg rfFused reg5 = 0xDEAD#64 ∧
     readReg rfOrig reg5 ≠ readReg rfFused reg5) := by
  decide

/-- Negative Control 3 (Interior jump-target hazard):
    If a branch targets `pc + 1` (the `add x6, x2, x5` instruction directly, bypassing
    `slli x5, x1, 3`), the original program computes `x2 + old_x5 = 0x1000 + 0xDEAD = 0xEEAD`,
    whereas entering a fused `sh3add x6, x1, x2` computes `0x1000 + 56 = 0x1038 ≠ 0xEEAD`.
    Both `isJumpTarget` and `canFuseZbaShAdd` detect and reject this hazard. -/
def negProgWithInteriorJump : List RvInstr :=
  [.jal 2, .slli reg5 reg1 3, .add reg6 reg2 reg5]

def negSiteInteriorJump : ZbaFusionSite :=
  { sc := .sh3, t := reg5, rd := reg6, rs1 := reg1, rs2 := reg2,
    commuted := false, tmpLiveOut := false,
    interiorJumpTgt := isJumpTarget negProgWithInteriorJump 2 }

theorem control_neg3_interior_jump_target_rejected_and_diverges :
    isJumpTarget negProgWithInteriorJump 2 = true ∧
    canFuseZbaShAdd IsaFeatures.withZba negSiteInteriorJump = false ∧
    (let rfBypass := writeReg sampleRf reg6 (readReg sampleRf reg2 + readReg sampleRf reg5)
     let rfFused  := writeReg sampleRf reg6 (evalZbaShAdd .sh3 (readReg sampleRf reg1) (readReg sampleRf reg2))
     readReg rfBypass reg6 = 0xEEAD#64 ∧
     readReg rfFused reg6 = 0x1038#64 ∧
     readReg rfBypass reg6 ≠ readReg rfFused reg6) := by
  decide

/-- Negative Control 4 (Disabled Zba/Zbb ISA feature gate):
    On a baseline RV64GC target (`zba = false, zbb = false`), `canFuseZbaShAdd` rejects
    fusion AND executing `sh3add` or `clz` traps (`none`) instead of succeeding. -/
theorem control_neg4_missing_isa_feature_rejected_and_traps :
    canFuseZbaShAdd IsaFeatures.rv64gcOnly posZbaSite = false ∧
    instrLegal IsaFeatures.rv64gcOnly (.shAdd .sh3 reg6 reg1 reg2) = false ∧
    instrLegal IsaFeatures.rv64gcOnly (.clz reg6 reg10) = false ∧
    (stepInstr IsaFeatures.rv64gcOnly { pc := 0, rf := sampleRf } (.shAdd .sh3 reg6 reg1 reg2)).isNone = true ∧
    (stepInstr IsaFeatures.rv64gcOnly { pc := 0, rf := sampleRf } (.clz reg6 reg10)).isNone = true := by
  decide

/-- Negative Control 5 (Aliased `t = rs2` hazard & Signed vs Unsigned `min`/`minu` mismatch):
    (a) `slli x5, x1, 3; add x6, x5, x5` computes `(7 <<< 3) + (7 <<< 3) = 112`, whereas
        `sh3add x6, x1, x5` computes `(7 <<< 3) + 0xDEAD = 0xDEE5 ≠ 112` (rejected by gate).
    (b) Signed `zbbMin (-1) 1 = -1` whereas unsigned `zbbMinu (-1) 1 = 1` (`≠`). -/
def negSiteAliasRs2 : ZbaFusionSite :=
  { sc := .sh3, t := reg5, rd := reg6, rs1 := reg1, rs2 := reg5,
    commuted := false, tmpLiveOut := false, interiorJumpTgt := false }

theorem control_neg5_alias_and_signedness_hazards :
    canFuseZbaShAdd IsaFeatures.withZba negSiteAliasRs2 = false ∧
    (let rf1 := writeReg sampleRf reg5 (readReg sampleRf reg1 <<< 3)
     let rfOrig := writeReg rf1 reg6 (readReg rf1 reg5 + readReg rf1 reg5)
     let rfFused := writeReg sampleRf reg6 (evalZbaShAdd .sh3 (readReg sampleRf reg1) (readReg sampleRf reg5))
     readReg rfOrig reg6 = 112#64 ∧
     readReg rfFused reg6 = 0xDEE5#64 ∧
     readReg rfOrig reg6 ≠ readReg rfFused reg6) ∧
    zbbMin 0xFFFFFFFFFFFFFFFF#64 1#64 ≠ zbbMinu 0xFFFFFFFFFFFFFFFF#64 1#64 := by
  decide

end ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound

/-! ## Section 8: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zba_shadd_eq_scaled_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zba_shadd_eq_scaled_index

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zba_shadd_fusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zba_shadd_fusion_sound

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.fuseWindowInProgram_fetch_preserved' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.fuseWindowInProgram_fetch_preserved

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.stepInstr_remap_branch_preserved' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.stepInstr_remap_branch_preserved

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbClz_eq_swClz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbClz_eq_swClz

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbCtz_eq_swCtz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbCtz_eq_swCtz

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbCpop_eq_swCpop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbCpop_eq_swCpop

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbMin_zbbMax_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbMin_zbbMax_spec

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbRol_eq_rv64iRolSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbRol_eq_rv64iRolSeq

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbRor_eq_rv64iRorSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbbRor_eq_rv64iRorSeq

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbb_rot_quad_fusion_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.zbb_rot_quad_fusion_sound

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.control_neg1_x0_temp_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.control_neg1_x0_temp_rejected_and_diverges

/-- info: 'ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.control_neg3_interior_jump_target_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.OptRv64ZbaSh3AddAndZbbBitmanipSound.control_neg3_interior_jump_target_rejected_and_diverges
