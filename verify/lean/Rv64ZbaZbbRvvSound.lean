/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64 Zba / Zbb / Compare-Branch Fusion & Strict-IEEE RVV `vfredosum.vs` Reduction
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64ZbaZbbRvvSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) formally proving four RV64 backend pillars
  plus explicit fail-closed negative-control counterexamples:

    Part 1 — Zba Address-Generation (`sh1add` / `sh2add` / `sh3add`)
      - Exact 64-bit modular equivalence of `sh1add`/`sh2add`/`sh3add` to flat-array
        byte-offset addressing `base + idx * 2`, `base + idx * 4`, and `base + idx * 8`
      - Exact `toNat` modular arithmetic form `(base.toNat + idx.toNat * 8) % 2^64`
      - Machine-level fusion soundness: `slli t, idx, k; add rd, base, t` -> `sh{1,2,3}add rd, idx, base`

    Part 2 — Zbb Bitmanip (`roriw`, `min`/`max`/`minu`/`maxu`, `andn`/`orn` De Morgan)
      - `roriw(x, k)` exact 32-bit rotate-right equivalence (OR / XOR / ADD shift idioms,
        arbitrary `k : Nat` masked-count form, upper-32-bit independence, mod-32 shift
        periodicity, and rotation composition `roriw(roriw(x, k1), k2) = roriw(x, k1 + k2)`)
      - `min`/`max`/`minu`/`maxu` exact equivalence to signed `Int` / unsigned `Nat`
        min/max, branch-select lowering, and algebraic lattice laws
      - `andn`/`orn` De Morgan identities (`~~~(andn a b) = orn b a`, `~~~(orn a b) = andn b a`,
        `andn a b = ~~~(orn (~~~a) (~~~b))`, `orn a b = ~~~(andn (~~~a) (~~~b))`,
        `~~~(a &&& b) = orn (~~~a) b`, `~~~(a ||| b) = andn (~~~a) b`) and machine-level fusion

    Part 3 — Compare-and-Branch Fusion (`slt`/`sltu` + `bne`/`beq` <-> `blt`/`bltu`/`bge`/`bgeu`)
      - `(slt t, a, b; bne t, x0, L)` <=> `blt a, b, L` (for `t ≠ x0`, both operand orders)
      - `(sltu t, a, b; bne t, x0, L)` <=> `bltu a, b, L` (for `t ≠ x0`, both operand orders)
      - `(slt t, a, b; beq t, x0, L)` <=> `bge a, b, L` and `(sltu t, a, b; beq t, x0, L)` <=> `bgeu a, b, L`
      - Live-register state preservation outside dead temporary `t`

    Part 4 — Strict-IEEE Ordered Vector Reduction (`vfredosum.vs`)
      - Left-to-right sequential fold over ANY non-associative binary op `fadd : α → α → α`
      - Exact bit-identical equivalence under arbitrary `VL` chunking (`List (List α)`)
      - Exact bit-identical equivalence under arbitrary dynamic `vsetvli` strip-mining
        (`vlPolicy : Nat → Nat` with `1 ≤ vlPolicy n ≤ n`)
      - Masked `vfredosum.vs` equivalence to filtered left-to-right scalar fold
      - Concrete IEEE-754 `BitVec 64` carrier instantiation

    Part 5 — Explicit Fail-Closed Negative Controls (`¬ ...`) & Executable Witnesses
      - `sh2add` vs `base + idx * 8` mismatch
      - 64-bit `ror` vs 32-bit `roriw` mismatch when upper 32 bits are nonzero
      - Signed `min` vs unsigned `minu` mismatch
      - `slt x0, a, b; bne x0, x0, L` vs `blt a, b, L` mismatch when `t = x0`
      - Unordered tree reduction (`vfredusum.vs`) divergence on non-associative `fadd`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64ZbaZbbRvvSound.lean
-/

namespace ZedVerify.Rv64ZbaZbbRvvSound

/-! ============================================================================
    Section 0: RV64GC + Zba + Zbb Architectural Machine Model
    ============================================================================ -/

/-- Architectural RV64 integer register (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- 64-bit machine word (`XLEN = 64`). -/
abbrev Word := BitVec 64

/-- 32-bit subword (`W`-extension width). -/
abbrev Word32 := BitVec 32

/-- Branch target label identifier. -/
abbrev Label := Nat

/-- Register file mapping architectural registers to 64-bit words. -/
abbrev RegFile := Reg → Word

/-- Hardwired zero register `x0` and sample registers for witnesses/counterexamples. -/
def x0 : Reg := ⟨0, by decide⟩
def x1 : Reg := ⟨1, by decide⟩
def x2 : Reg := ⟨2, by decide⟩
def x3 : Reg := ⟨3, by decide⟩
def x4 : Reg := ⟨4, by decide⟩

/-- Architectural register read: `x0` always reads as `0#64`. -/
def readReg (rf : RegFile) (r : Reg) : Word :=
  if r = x0 then 0#64 else rf r

/-- Architectural register write: writes to `x0` are silently discarded. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  if r = x0 then rf else fun r' => if r' = r then v else rf r'

theorem readReg_x0 (rf : RegFile) : readReg rf x0 = 0#64 := by
  simp [readReg]

theorem writeReg_x0 (rf : RegFile) (v : Word) : writeReg rf x0 v = rf := by
  simp [writeReg]

theorem readReg_writeReg_self (rf : RegFile) (r : Reg) (v : Word) (h : r ≠ x0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, h]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases hx : r = x0
  · simp [writeReg, hx]
  · by_cases hx' : r' = x0
    · simp [readReg, hx']
    · simp [readReg, writeReg, hx, hx', h]

theorem readReg_writeReg_same (rf : RegFile) (r : Reg) (v : Word) :
    readReg (writeReg rf r v) r = if r = x0 then 0#64 else v := by
  by_cases hx : r = x0
  · subst hx; simp [readReg]
  · simp [readReg, writeReg, hx]

/-- Register-file equivalence on all architectural registers except a dead temporary `t`. -/
def RegEqExcept (t : Reg) (rf1 rf2 : RegFile) : Prop :=
  ∀ r : Reg, r ≠ t → readReg rf1 r = readReg rf2 r

/-- Lower 32-bit truncation. -/
def trunc32 (x : Word) : Word32 := x.truncate 32

/-- 32-bit to 64-bit sign extension (RV64 `*W` instruction canonicalization). -/
def sext32 (w : Word32) : Word := w.signExtend 64

theorem trunc32_sext32 (w : Word32) : trunc32 (sext32 w) = w := by
  unfold trunc32 sext32
  ext i hi
  simp [BitVec.getLsbD_signExtend, hi]
  omega

/-! ### Architectural RV64 + Zba + Zbb Pure Word Operations -/

/-- Zba `sh1add rs1, rs2`: `rs2 + (rs1 << 1)`. -/
def rvSh1add (rs1 rs2 : Word) : Word := (rs1 <<< 1) + rs2

/-- Zba `sh2add rs1, rs2`: `rs2 + (rs1 << 2)`. -/
def rvSh2add (rs1 rs2 : Word) : Word := (rs1 <<< 2) + rs2

/-- Zba `sh3add rs1, rs2`: `rs2 + (rs1 << 3)`. -/
def rvSh3add (rs1 rs2 : Word) : Word := (rs1 <<< 3) + rs2

/-- Zbb `roriw rs1, k`: rotate lower 32 bits right by `k mod 32`, sign-extend to 64 bits. -/
def rvRoriw (x : Word) (k : Nat) : Word :=
  sext32 ((trunc32 x).rotateRight (k % 32))

/-- Zbb `min rs1, rs2`: signed 64-bit minimum. -/
def rvMin (a b : Word) : Word := if a.slt b then a else b

/-- Zbb `max rs1, rs2`: signed 64-bit maximum. -/
def rvMax (a b : Word) : Word := if a.slt b then b else a

/-- Zbb `minu rs1, rs2`: unsigned 64-bit minimum. -/
def rvMinu (a b : Word) : Word := if a.ult b then a else b

/-- Zbb `maxu rs1, rs2`: unsigned 64-bit maximum. -/
def rvMaxu (a b : Word) : Word := if a.ult b then b else a

/-- Zbb `andn rs1, rs2`: `rs1 & ~rs2`. -/
def rvAndn (a b : Word) : Word := a &&& (~~~b)

/-- Zbb `orn rs1, rs2`: `rs1 | ~rs2`. -/
def rvOrn (a b : Word) : Word := a ||| (~~~b)

/-- Zbb `xnor rs1, rs2`: `~(rs1 ^ rs2)`. -/
def rvXnor (a b : Word) : Word := ~~~(a ^^^ b)

/-- RV64I `slt rs1, rs2`: `1` if signed `rs1 < rs2`, else `0`. -/
def rvSlt (a b : Word) : Word := if a.slt b then 1#64 else 0#64

/-- RV64I `sltu rs1, rs2`: `1` if unsigned `rs1 < rs2`, else `0`. -/
def rvSltu (a b : Word) : Word := if a.ult b then 1#64 else 0#64

/-- Subset of RV64GC + Zba + Zbb integer instructions. -/
inductive Instr where
  | add    (rd rs1 rs2 : Reg)
  | slli   (rd rs1 : Reg) (shamt : Nat)
  | sh1add (rd rs1 rs2 : Reg)
  | sh2add (rd rs1 rs2 : Reg)
  | sh3add (rd rs1 rs2 : Reg)
  | and    (rd rs1 rs2 : Reg)
  | or     (rd rs1 rs2 : Reg)
  | xori   (rd rs1 : Reg) (imm : Word)
  | andn   (rd rs1 rs2 : Reg)
  | orn    (rd rs1 rs2 : Reg)
  | roriw  (rd rs1 : Reg) (shamt : Nat)
  | min    (rd rs1 rs2 : Reg)
  | max    (rd rs1 rs2 : Reg)
  | minu   (rd rs1 rs2 : Reg)
  | maxu   (rd rs1 rs2 : Reg)
  | slt    (rd rs1 rs2 : Reg)
  | sltu   (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

/-- Single-instruction architectural execution on `RegFile`. -/
def execInstr (rf : RegFile) : Instr → RegFile
  | .add rd rs1 rs2       => writeReg rf rd (readReg rf rs1 + readReg rf rs2)
  | .slli rd rs1 k        => writeReg rf rd (readReg rf rs1 <<< (k % 64))
  | .sh1add rd rs1 rs2    => writeReg rf rd (rvSh1add (readReg rf rs1) (readReg rf rs2))
  | .sh2add rd rs1 rs2    => writeReg rf rd (rvSh2add (readReg rf rs1) (readReg rf rs2))
  | .sh3add rd rs1 rs2    => writeReg rf rd (rvSh3add (readReg rf rs1) (readReg rf rs2))
  | .and rd rs1 rs2       => writeReg rf rd (readReg rf rs1 &&& readReg rf rs2)
  | .or rd rs1 rs2        => writeReg rf rd (readReg rf rs1 ||| readReg rf rs2)
  | .xori rd rs1 imm      => writeReg rf rd (readReg rf rs1 ^^^ imm)
  | .andn rd rs1 rs2      => writeReg rf rd (rvAndn (readReg rf rs1) (readReg rf rs2))
  | .orn rd rs1 rs2       => writeReg rf rd (rvOrn (readReg rf rs1) (readReg rf rs2))
  | .roriw rd rs1 k       => writeReg rf rd (rvRoriw (readReg rf rs1) k)
  | .min rd rs1 rs2       => writeReg rf rd (rvMin (readReg rf rs1) (readReg rf rs2))
  | .max rd rs1 rs2       => writeReg rf rd (rvMax (readReg rf rs1) (readReg rf rs2))
  | .minu rd rs1 rs2      => writeReg rf rd (rvMinu (readReg rf rs1) (readReg rf rs2))
  | .maxu rd rs1 rs2      => writeReg rf rd (rvMaxu (readReg rf rs1) (readReg rf rs2))
  | .slt rd rs1 rs2       => writeReg rf rd (rvSlt (readReg rf rs1) (readReg rf rs2))
  | .sltu rd rs1 rs2      => writeReg rf rd (rvSltu (readReg rf rs1) (readReg rf rs2))

/-- Sequential execution of a straight-line instruction list. -/
def execProg (rf : RegFile) (prog : List Instr) : RegFile :=
  prog.foldl execInstr rf

/-- RV64I conditional branch instructions. -/
inductive BranchInstr where
  | beq  (rs1 rs2 : Reg) (target : Label)
  | bne  (rs1 rs2 : Reg) (target : Label)
  | blt  (rs1 rs2 : Reg) (target : Label)
  | bge  (rs1 rs2 : Reg) (target : Label)
  | bltu (rs1 rs2 : Reg) (target : Label)
  | bgeu (rs1 rs2 : Reg) (target : Label)
  deriving DecidableEq, Repr

/-- Boolean branch-taken predicate for RV64I conditional branches. -/
def branchTaken (rf : RegFile) : BranchInstr → Bool
  | .beq  rs1 rs2 _ => decide (readReg rf rs1 = readReg rf rs2)
  | .bne  rs1 rs2 _ => decide (readReg rf rs1 ≠ readReg rf rs2)
  | .blt  rs1 rs2 _ => (readReg rf rs1).slt (readReg rf rs2)
  | .bge  rs1 rs2 _ => !((readReg rf rs1).slt (readReg rf rs2))
  | .bltu rs1 rs2 _ => (readReg rf rs1).ult (readReg rf rs2)
  | .bgeu rs1 rs2 _ => !((readReg rf rs1).ult (readReg rf rs2))

/-- Target label selected by a conditional branch. -/
def branchTarget : BranchInstr → Label
  | .beq  _ _ L => L
  | .bne  _ _ L => L
  | .blt  _ _ L => L
  | .bge  _ _ L => L
  | .bltu _ _ L => L
  | .bgeu _ _ L => L

/-- Next-PC label produced by executing a conditional branch with given fallthrough. -/
def execBranch (rf : RegFile) (br : BranchInstr) (fallthrough : Label) : Label :=
  if branchTaken rf br then branchTarget br else fallthrough


/-! ============================================================================
    Part 1: Zba `sh1add` / `sh2add` / `sh3add` Exact 64-Bit Flat-Array Offset
    ============================================================================ -/

/-- Flat-array byte-offset computation for 2-byte (`i16`/`u16`) elements. -/
def flatArrayOffset2 (base idx : Word) : Word := base + idx * 2#64

/-- Flat-array byte-offset computation for 4-byte (`i32`/`u32`/`f32`) elements. -/
def flatArrayOffset4 (base idx : Word) : Word := base + idx * 4#64

/-- Flat-array byte-offset computation for 8-byte (`i64`/`u64`/`f64`/ptr) elements. -/
def flatArrayOffset8 (base idx : Word) : Word := base + idx * 8#64

theorem bv64_shl_eq_mul_pow2 (x : Word) (k : Nat) :
    x <<< k = x * (BitVec.ofNat 64 (2 ^ k)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]

theorem bv64_shl1_eq_mul2 (idx : Word) : idx <<< 1 = idx * 2#64 := by
  simpa using bv64_shl_eq_mul_pow2 idx 1

theorem bv64_shl2_eq_mul4 (idx : Word) : idx <<< 2 = idx * 4#64 := by
  simpa using bv64_shl_eq_mul_pow2 idx 2

theorem bv64_shl3_eq_mul8 (idx : Word) : idx <<< 3 = idx * 8#64 := by
  simpa using bv64_shl_eq_mul_pow2 idx 3

/-- Zba `sh1add idx, base` is bit-identical to `base + idx * 2` in 64-bit arithmetic. -/
theorem zba_sh1add_eq_flat_offset2 (base idx : Word) :
    rvSh1add idx base = flatArrayOffset2 base idx := by
  unfold rvSh1add flatArrayOffset2
  rw [bv64_shl1_eq_mul2, BitVec.add_comm]

/-- Zba `sh2add idx, base` is bit-identical to `base + idx * 4` in 64-bit arithmetic. -/
theorem zba_sh2add_eq_flat_offset4 (base idx : Word) :
    rvSh2add idx base = flatArrayOffset4 base idx := by
  unfold rvSh2add flatArrayOffset4
  rw [bv64_shl2_eq_mul4, BitVec.add_comm]

/-- Zba `sh3add idx, base` is bit-identical to `base + idx * 8` in 64-bit arithmetic. -/
theorem zba_sh3add_eq_flat_offset8 (base idx : Word) :
    rvSh3add idx base = flatArrayOffset8 base idx := by
  unfold rvSh3add flatArrayOffset8
  rw [bv64_shl3_eq_mul8, BitVec.add_comm]

/-- Exact unsigned 64-bit modular arithmetic identity for `sh3add`. -/
theorem zba_sh3add_toNat_eq (base idx : Word) :
    (rvSh3add idx base).toNat = (base.toNat + idx.toNat * 8) % 2 ^ 64 := by
  rw [zba_sh3add_eq_flat_offset8]
  unfold flatArrayOffset8
  simp [BitVec.toNat_add, BitVec.toNat_mul]

/-- Exact 64-bit modular equivalence for `sh1add` + `sh2add` + `sh3add` uniformly by shift `k ∈ {1,2,3}`. -/
theorem zba_sh123add_flat_offset_all (base idx : Word) :
    rvSh1add idx base = base + idx * 2#64 ∧
    rvSh2add idx base = base + idx * 4#64 ∧
    rvSh3add idx base = base + idx * 8#64 :=
  ⟨zba_sh1add_eq_flat_offset2 base idx,
   zba_sh2add_eq_flat_offset4 base idx,
   zba_sh3add_eq_flat_offset8 base idx⟩

/-- Machine-level soundness: `slli t, idx, 3; add rd, base, t` fuses to `sh3add rd, idx, base`
    preserving `rd` and all registers other than a dead temporary `t` (when `t ≠ x0` and `t ≠ base`). -/
theorem zba_sh3add_machine_fusion_sound
    (rf : RegFile) (t rd idx base : Reg)
    (ht0 : t ≠ x0) (htBase : t ≠ base) :
    RegEqExcept t
      (execProg rf [.slli t idx 3, .add rd base t])
      (execInstr rf (.sh3add rd idx base)) := by
  intro r hr
  simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr]
  have hBase : readReg (writeReg rf t (readReg rf idx <<< (3 % 64))) base = readReg rf base :=
    readReg_writeReg_ne rf t base _ (Ne.symm htBase)
  have hT : readReg (writeReg rf t (readReg rf idx <<< (3 % 64))) t = readReg rf idx <<< 3 :=
    readReg_writeReg_self rf t _ ht0
  rw [hBase, hT]
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
    unfold rvSh3add
    rw [BitVec.add_comm]
  · rw [readReg_writeReg_ne _ rd r _ hrd]
    rw [readReg_writeReg_ne rf t r _ hr]
    rw [readReg_writeReg_ne rf rd r _ hrd]

/-- Machine-level soundness for `sh1add` fusion (`slli t, idx, 1; add rd, base, t`). -/
theorem zba_sh1add_machine_fusion_sound
    (rf : RegFile) (t rd idx base : Reg)
    (ht0 : t ≠ x0) (htBase : t ≠ base) :
    RegEqExcept t
      (execProg rf [.slli t idx 1, .add rd base t])
      (execInstr rf (.sh1add rd idx base)) := by
  intro r hr
  simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr]
  have hBase : readReg (writeReg rf t (readReg rf idx <<< (1 % 64))) base = readReg rf base :=
    readReg_writeReg_ne rf t base _ (Ne.symm htBase)
  have hT : readReg (writeReg rf t (readReg rf idx <<< (1 % 64))) t = readReg rf idx <<< 1 :=
    readReg_writeReg_self rf t _ ht0
  rw [hBase, hT]
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
    unfold rvSh1add
    rw [BitVec.add_comm]
  · rw [readReg_writeReg_ne _ rd r _ hrd]
    rw [readReg_writeReg_ne rf t r _ hr]
    rw [readReg_writeReg_ne rf rd r _ hrd]

/-- Machine-level soundness for `sh2add` fusion (`slli t, idx, 2; add rd, base, t`). -/
theorem zba_sh2add_machine_fusion_sound
    (rf : RegFile) (t rd idx base : Reg)
    (ht0 : t ≠ x0) (htBase : t ≠ base) :
    RegEqExcept t
      (execProg rf [.slli t idx 2, .add rd base t])
      (execInstr rf (.sh2add rd idx base)) := by
  intro r hr
  simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr]
  have hBase : readReg (writeReg rf t (readReg rf idx <<< (2 % 64))) base = readReg rf base :=
    readReg_writeReg_ne rf t base _ (Ne.symm htBase)
  have hT : readReg (writeReg rf t (readReg rf idx <<< (2 % 64))) t = readReg rf idx <<< 2 :=
    readReg_writeReg_self rf t _ ht0
  rw [hBase, hT]
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
    unfold rvSh2add
    rw [BitVec.add_comm]
  · rw [readReg_writeReg_ne _ rd r _ hrd]
    rw [readReg_writeReg_ne rf t r _ hr]
    rw [readReg_writeReg_ne rf rd r _ hrd]


/-! ============================================================================
    Part 2: Zbb (`roriw`, `min`/`max`/`minu`/`maxu`, `andn`/`orn` De Morgan)
    ============================================================================ -/

/-! ### Part 2A: `roriw(x, k)` 32-Bit Rotate-Right Equivalence -/

/-- Canonical 32-bit shift-OR rotate-right idiom `(w >>> k) | (w <<< (32 - k))`. -/
def ror32IdiomOr (w : Word32) (k : Nat) : Word32 :=
  (w >>> k) ||| (w <<< (32 - k))

/-- Canonical 32-bit shift-XOR rotate-right idiom `(w >>> k) ^ (w <<< (32 - k))`. -/
def ror32IdiomXor (w : Word32) (k : Nat) : Word32 :=
  (w >>> k) ^^^ (w <<< (32 - k))

/-- Canonical 32-bit shift-ADD rotate-right idiom `(w >>> k) + (w <<< (32 - k))`. -/
def ror32IdiomAdd (w : Word32) (k : Nat) : Word32 :=
  (w >>> k) + (w <<< (32 - k))

/-- UB-free masked-count 32-bit rotate-right idiom valid for ALL `k : Nat`. -/
def ror32IdiomMasked (w : Word32) (k : Nat) : Word32 :=
  (w >>> (k % 32)) ||| (w <<< ((32 - k % 32) % 32))

theorem bv32_getLsbD_ge (w : Word32) (j : Nat) (hj : 32 ≤ j) : w.getLsbD j = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hj))

/-- The two shifted halves of a 32-bit rotate-right have disjoint bit supports for `0 < k < 32`. -/
theorem ror32_halves_disjoint (w : Word32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    (w >>> k) &&& (w <<< (32 - k)) = 0#32 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
             BitVec.getElem_zero]
  by_cases h : i < 32 - k
  · simp [h]
  · have hge32 : 32 ≤ k + i := by omega
    have hlsb : w.getLsbD (k + i) = false := bv32_getLsbD_ge w (k + i) hge32
    simp [hlsb]

/-- Exact bit-level equivalence of `ror32IdiomOr` and `BitVec.rotateRight` for `0 < k < 32`. -/
theorem ror32IdiomOr_eq_rotateRight (w : Word32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    ror32IdiomOr w k = w.rotateRight k := by
  unfold ror32IdiomOr
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
             BitVec.getElem_rotateRight, Nat.mod_eq_of_lt hk32]
  by_cases h : i < 32 - k
  · have hlt : k + i < 32 := by omega
    simp [h, BitVec.getLsbD_eq_getElem hlt]
  · have hge32 : 32 ≤ k + i := by omega
    have hlsb : w.getLsbD (k + i) = false := bv32_getLsbD_ge w (k + i) hge32
    simp [h, hlsb]

/-- Exact bit-level equivalence of `ror32IdiomXor` and `BitVec.rotateRight` for `0 < k < 32`. -/
theorem ror32IdiomXor_eq_rotateRight (w : Word32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    ror32IdiomXor w k = w.rotateRight k := by
  rw [← ror32IdiomOr_eq_rotateRight w k hk0 hk32]
  unfold ror32IdiomXor ror32IdiomOr
  have hdisj := ror32_halves_disjoint w k hk0 hk32
  ext i hi
  have hbit : ((w >>> k) &&& (w <<< (32 - k)))[i] = (0#32)[i] := by rw [hdisj]
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at hbit
  simp only [BitVec.getElem_xor, BitVec.getElem_or]
  cases ha : (w >>> k)[i] <;> cases hb : (w <<< (32 - k))[i] <;> simp_all

/-- Exact bit-level equivalence of `ror32IdiomAdd` and `BitVec.rotateRight` for `0 < k < 32`. -/
theorem ror32IdiomAdd_eq_rotateRight (w : Word32) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    ror32IdiomAdd w k = w.rotateRight k := by
  rw [← ror32IdiomOr_eq_rotateRight w k hk0 hk32]
  unfold ror32IdiomAdd ror32IdiomOr
  have hdisj := ror32_halves_disjoint w k hk0 hk32
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]

/-- Rotating a 32-bit word by 0 is the identity. -/
theorem ror32_zero (w : Word32) : w.rotateRight 0 = w := by
  ext i hi
  simp [BitVec.getElem_rotateRight, hi]

/-- Masked-count 32-bit rotate-right idiom equals `rotateRight (k % 32)` for ALL `k : Nat`. -/
theorem ror32IdiomMasked_eq_rotateRight (w : Word32) (k : Nat) :
    ror32IdiomMasked w k = w.rotateRight (k % 32) := by
  unfold ror32IdiomMasked
  by_cases hz : k % 32 = 0
  · simp [hz, ror32_zero]
  · have hk0 : 0 < k % 32 := Nat.pos_of_ne_zero hz
    have hk32 : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hsub : (32 - k % 32) % 32 = 32 - k % 32 := Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    exact ror32IdiomOr_eq_rotateRight w (k % 32) hk0 hk32

/-- Main `roriw` equivalence theorem (`0 < k < 32`): Zbb `roriw(x, k)` equals
    sign-extended 32-bit shift-OR rotate-right of the lower 32 bits of `x`. -/
theorem zbb_roriw_eq_sext32_ror32IdiomOr (x : Word) (k : Nat) (hk0 : 0 < k) (hk32 : k < 32) :
    rvRoriw x k = sext32 (ror32IdiomOr (trunc32 x) k) := by
  unfold rvRoriw
  rw [Nat.mod_eq_of_lt hk32, ror32IdiomOr_eq_rotateRight (trunc32 x) k hk0 hk32]

/-- Main `roriw` equivalence theorem (all `k : Nat`): Zbb `roriw(x, k)` equals
    sign-extended masked 32-bit rotate-right of `trunc32 x`. -/
theorem zbb_roriw_eq_sext32_ror32IdiomMasked (x : Word) (k : Nat) :
    rvRoriw x k = sext32 (ror32IdiomMasked (trunc32 x) k) := by
  unfold rvRoriw
  rw [ror32IdiomMasked_eq_rotateRight]

/-- `roriw` depends solely on the lower 32 bits of `x` (upper 32 bits are ignored). -/
theorem zbb_roriw_ignores_upper32 (x y : Word) (k : Nat) (h : trunc32 x = trunc32 y) :
    rvRoriw x k = rvRoriw y k := by
  unfold rvRoriw
  rw [h]

/-- `roriw` shift amount is periodic modulo 32. -/
theorem zbb_roriw_mod32 (x : Word) (k : Nat) :
    rvRoriw x (k % 32) = rvRoriw x k := by
  unfold rvRoriw
  simp

/-- `roriw` rotation composition: two consecutive `roriw` instructions fuse to one
    with summed rotation amount `k1 + k2` (preserving 32-bit sign-extension). -/
theorem zbb_roriw_compose (x : Word) (k1 k2 : Nat) :
    rvRoriw (rvRoriw x k1) k2 = rvRoriw x (k1 + k2) := by
  unfold rvRoriw
  rw [trunc32_sext32]
  congr 1
  ext i hi
  simp only [BitVec.getElem_rotateRight, Nat.mod_mod]
  split <;> split <;> split <;> (try (congr 1; omega)) <;> omega

/-- `roriw` by 0 (or any multiple of 32) is pure 32-bit sign-extension (`sext.w`). -/
theorem zbb_roriw_zero (x : Word) :
    rvRoriw x 0 = sext32 (trunc32 x) := by
  unfold rvRoriw
  simp [ror32_zero]


/-! ### Part 2B: Zbb `min` / `max` / `minu` / `maxu` Equivalence & Laws -/

/-- Signed `BitVec.slt` iff `toInt < toInt`. -/
theorem bv64_slt_iff_toInt_lt (a b : Word) : a.slt b = true ↔ a.toInt < b.toInt := by
  simp [BitVec.slt_iff_toInt_lt]

/-- Unsigned `BitVec.ult` iff `toNat < toNat`. -/
theorem bv64_ult_iff_toNat_lt (a b : Word) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult_iff_toNat_lt]

/-- Zbb `min` agrees with mathematical `Int` minimum on signed interpretations. -/
theorem zbb_min_toInt (a b : Word) :
    (rvMin a b).toInt = min a.toInt b.toInt := by
  unfold rvMin
  cases h : a.slt b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a.toInt < b.toInt) := fun hlt => by
      have ht := (bv64_slt_iff_toInt_lt a b).mpr hlt
      rw [h] at ht; contradiction
    omega
  · simp only [↓reduceIte]
    have hlt : a.toInt < b.toInt := (bv64_slt_iff_toInt_lt a b).mp h
    omega

/-- Zbb `max` agrees with mathematical `Int` maximum on signed interpretations. -/
theorem zbb_max_toInt (a b : Word) :
    (rvMax a b).toInt = max a.toInt b.toInt := by
  unfold rvMax
  cases h : a.slt b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a.toInt < b.toInt) := fun hlt => by
      have ht := (bv64_slt_iff_toInt_lt a b).mpr hlt
      rw [h] at ht; contradiction
    omega
  · simp only [↓reduceIte]
    have hlt : a.toInt < b.toInt := (bv64_slt_iff_toInt_lt a b).mp h
    omega

/-- Zbb `minu` agrees with mathematical `Nat` minimum on unsigned interpretations. -/
theorem zbb_minu_toNat (a b : Word) :
    (rvMinu a b).toNat = min a.toNat b.toNat := by
  unfold rvMinu
  cases h : a.ult b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a.toNat < b.toNat) := fun hlt => by
      have ht := (bv64_ult_iff_toNat_lt a b).mpr hlt
      rw [h] at ht; contradiction
    omega
  · simp only [↓reduceIte]
    have hlt : a.toNat < b.toNat := (bv64_ult_iff_toNat_lt a b).mp h
    omega

/-- Zbb `maxu` agrees with mathematical `Nat` maximum on unsigned interpretations. -/
theorem zbb_maxu_toNat (a b : Word) :
    (rvMaxu a b).toNat = max a.toNat b.toNat := by
  unfold rvMaxu
  cases h : a.ult b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ (a.toNat < b.toNat) := fun hlt => by
      have ht := (bv64_ult_iff_toNat_lt a b).mpr hlt
      rw [h] at ht; contradiction
    omega
  · simp only [↓reduceIte]
    have hlt : a.toNat < b.toNat := (bv64_ult_iff_toNat_lt a b).mp h
    omega

/-- Equivalence of `min`/`max` to RV64I `slt`-guarded conditional selection. -/
theorem zbb_min_eq_slt_select (a b : Word) :
    rvMin a b = if rvSlt a b ≠ 0#64 then a else b := by
  unfold rvMin rvSlt
  cases a.slt b <;> simp

theorem zbb_max_eq_slt_select (a b : Word) :
    rvMax a b = if rvSlt a b ≠ 0#64 then b else a := by
  unfold rvMax rvSlt
  cases a.slt b <;> simp

/-- Equivalence of `minu`/`maxu` to RV64I `sltu`-guarded conditional selection. -/
theorem zbb_minu_eq_sltu_select (a b : Word) :
    rvMinu a b = if rvSltu a b ≠ 0#64 then a else b := by
  unfold rvMinu rvSltu
  cases a.ult b <;> simp

theorem zbb_maxu_eq_sltu_select (a b : Word) :
    rvMaxu a b = if rvSltu a b ≠ 0#64 then b else a := by
  unfold rvMaxu rvSltu
  cases a.ult b <;> simp

/-- Commutativity of `min`, `max`, `minu`, `maxu`. -/
theorem zbb_min_comm (a b : Word) : rvMin a b = rvMin b a := by
  apply BitVec.eq_of_toInt_eq
  rw [zbb_min_toInt, zbb_min_toInt]
  omega

theorem zbb_max_comm (a b : Word) : rvMax a b = rvMax b a := by
  apply BitVec.eq_of_toInt_eq
  rw [zbb_max_toInt, zbb_max_toInt]
  omega

theorem zbb_minu_comm (a b : Word) : rvMinu a b = rvMinu b a := by
  apply BitVec.eq_of_toNat_eq
  rw [zbb_minu_toNat, zbb_minu_toNat]
  omega

theorem zbb_maxu_comm (a b : Word) : rvMaxu a b = rvMaxu b a := by
  apply BitVec.eq_of_toNat_eq
  rw [zbb_maxu_toNat, zbb_maxu_toNat]
  omega

/-- Associativity of `min`, `max`, `minu`, `maxu`. -/
theorem zbb_min_assoc (a b c : Word) : rvMin (rvMin a b) c = rvMin a (rvMin b c) := by
  apply BitVec.eq_of_toInt_eq
  simp only [zbb_min_toInt]
  omega

theorem zbb_max_assoc (a b c : Word) : rvMax (rvMax a b) c = rvMax a (rvMax b c) := by
  apply BitVec.eq_of_toInt_eq
  simp only [zbb_max_toInt]
  omega

theorem zbb_minu_assoc (a b c : Word) : rvMinu (rvMinu a b) c = rvMinu a (rvMinu b c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zbb_minu_toNat]
  omega

theorem zbb_maxu_assoc (a b c : Word) : rvMaxu (rvMaxu a b) c = rvMaxu a (rvMaxu b c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [zbb_maxu_toNat]
  omega

/-- Sum conservation: `min(a, b) + max(a, b) = a + b` and `minu(a, b) + maxu(a, b) = a + b`. -/
theorem zbb_min_add_max (a b : Word) : rvMin a b + rvMax a b = a + b := by
  unfold rvMin rvMax
  cases a.slt b
  · simp [BitVec.add_comm]
  · simp

theorem zbb_minu_add_maxu (a b : Word) : rvMinu a b + rvMaxu a b = a + b := by
  unfold rvMinu rvMaxu
  cases a.ult b
  · simp [BitVec.add_comm]
  · simp


/-! ### Part 2C: Zbb `andn` / `orn` De Morgan Identities & Machine Fusion -/

/-- De Morgan duality: `~(andn a b) = orn b a` (`~(a & ~b) = b | ~a`). -/
theorem zbb_not_andn_eq_orn_swap (a b : Word) :
    ~~~(rvAndn a b) = rvOrn b a := by
  unfold rvAndn rvOrn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

/-- De Morgan duality: `~(orn a b) = andn b a` (`~(a | ~b) = b & ~a`). -/
theorem zbb_not_orn_eq_andn_swap (a b : Word) :
    ~~~(rvOrn a b) = rvAndn b a := by
  unfold rvAndn rvOrn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

/-- De Morgan reconstruction of `andn` from `orn`: `andn a b = ~(orn (~a) (~b))`. -/
theorem zbb_andn_eq_not_orn_not (a b : Word) :
    rvAndn a b = ~~~(rvOrn (~~~a) (~~~b)) := by
  unfold rvAndn rvOrn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

/-- De Morgan reconstruction of `orn` from `andn`: `orn a b = ~(andn (~a) (~b))`. -/
theorem zbb_orn_eq_not_andn_not (a b : Word) :
    rvOrn a b = ~~~(rvAndn (~~~a) (~~~b)) := by
  unfold rvAndn rvOrn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

/-- Classical De Morgan via Zbb: `~(a & b) = orn (~a) b` and `~(a | b) = andn (~a) b`. -/
theorem zbb_not_and_eq_orn_not (a b : Word) :
    ~~~(a &&& b) = rvOrn (~~~a) b := by
  unfold rvOrn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

theorem zbb_not_or_eq_andn_not (a b : Word) :
    ~~~(a ||| b) = rvAndn (~~~a) b := by
  unfold rvAndn
  ext i hi
  simp only [BitVec.getElem_not, BitVec.getElem_and, BitVec.getElem_or]
  cases a[i] <;> cases b[i] <;> decide

/-- `xori _, -1` equals bitwise complement `~~~`. -/
theorem bv64_xor_allOnes_eq_not (x : Word) :
    x ^^^ (BitVec.allOnes 64) = ~~~x := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not]
  cases x[i] <;> decide

/-- Machine-level fusion: `xori t, rs2, -1; and rd, rs1, t` -> `andn rd, rs1, rs2`. -/
theorem zbb_andn_machine_fusion_sound
    (rf : RegFile) (t rd rs1 rs2 : Reg)
    (ht0 : t ≠ x0) (htRs1 : t ≠ rs1) :
    RegEqExcept t
      (execProg rf [.xori t rs2 (BitVec.allOnes 64), .and rd rs1 t])
      (execInstr rf (.andn rd rs1 rs2)) := by
  intro r hr
  simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr]
  have h1 : readReg (writeReg rf t (readReg rf rs2 ^^^ BitVec.allOnes 64)) rs1 = readReg rf rs1 :=
    readReg_writeReg_ne rf t rs1 _ (Ne.symm htRs1)
  have hT : readReg (writeReg rf t (readReg rf rs2 ^^^ BitVec.allOnes 64)) t =
            ~~~(readReg rf rs2) := by
    rw [readReg_writeReg_self rf t _ ht0, bv64_xor_allOnes_eq_not]
  rw [h1, hT]
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
    rfl
  · rw [readReg_writeReg_ne _ rd r _ hrd]
    rw [readReg_writeReg_ne rf t r _ hr]
    rw [readReg_writeReg_ne rf rd r _ hrd]

/-- Machine-level fusion: `xori t, rs2, -1; or rd, rs1, t` -> `orn rd, rs1, rs2`. -/
theorem zbb_orn_machine_fusion_sound
    (rf : RegFile) (t rd rs1 rs2 : Reg)
    (ht0 : t ≠ x0) (htRs1 : t ≠ rs1) :
    RegEqExcept t
      (execProg rf [.xori t rs2 (BitVec.allOnes 64), .or rd rs1 t])
      (execInstr rf (.orn rd rs1 rs2)) := by
  intro r hr
  simp only [execProg, List.foldl_cons, List.foldl_nil, execInstr]
  have h1 : readReg (writeReg rf t (readReg rf rs2 ^^^ BitVec.allOnes 64)) rs1 = readReg rf rs1 :=
    readReg_writeReg_ne rf t rs1 _ (Ne.symm htRs1)
  have hT : readReg (writeReg rf t (readReg rf rs2 ^^^ BitVec.allOnes 64)) t =
            ~~~(readReg rf rs2) := by
    rw [readReg_writeReg_self rf t _ ht0, bv64_xor_allOnes_eq_not]
  rw [h1, hT]
  by_cases hrd : r = rd
  · subst hrd
    rw [readReg_writeReg_same, readReg_writeReg_same]
    rfl
  · rw [readReg_writeReg_ne _ rd r _ hrd]
    rw [readReg_writeReg_ne rf t r _ hr]
    rw [readReg_writeReg_ne rf rd r _ hrd]


/-! ============================================================================
    Part 3: Compare-and-Branch Fusion (`slt`/`sltu` + `bne` <-> `blt`/`bltu`)
    ============================================================================ -/

/-- `(slt t, a, b; bne t, x0, L)` takes the exact same branch as `blt a, b, L` for `t ≠ x0`. -/
theorem slt_bne_x0_iff_blt
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.slt t a b)) (.bne t x0 L) fallthrough =
    execBranch rf (.blt a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSlt,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).slt (readReg rf b) = true <;> simp [h]

/-- Symmetric operand order: `(slt t, a, b; bne x0, t, L)` <=> `blt a, b, L`. -/
theorem slt_bne_x0_comm_iff_blt
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.slt t a b)) (.bne x0 t L) fallthrough =
    execBranch rf (.blt a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSlt,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).slt (readReg rf b) = true <;> simp [h]

/-- `(sltu t, a, b; bne t, x0, L)` takes the exact same branch as `bltu a, b, L` for `t ≠ x0`. -/
theorem sltu_bne_x0_iff_bltu
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.sltu t a b)) (.bne t x0 L) fallthrough =
    execBranch rf (.bltu a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSltu,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).ult (readReg rf b) = true <;> simp [h]

/-- Symmetric operand order: `(sltu t, a, b; bne x0, t, L)` <=> `bltu a, b, L`. -/
theorem sltu_bne_x0_comm_iff_bltu
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.sltu t a b)) (.bne x0 t L) fallthrough =
    execBranch rf (.bltu a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSltu,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).ult (readReg rf b) = true <;> simp [h]

/-- Dual `beq` fusion: `(slt t, a, b; beq t, x0, L)` <=> `bge a, b, L` for `t ≠ x0`. -/
theorem slt_beq_x0_iff_bge
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.slt t a b)) (.beq t x0 L) fallthrough =
    execBranch rf (.bge a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSlt,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).slt (readReg rf b) = true <;> simp [h]

/-- Dual `beq` fusion: `(sltu t, a, b; beq t, x0, L)` <=> `bgeu a, b, L` for `t ≠ x0`. -/
theorem sltu_beq_x0_iff_bgeu
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.sltu t a b)) (.beq t x0 L) fallthrough =
    execBranch rf (.bgeu a b L) fallthrough := by
  simp only [execBranch, branchTaken, branchTarget, execInstr, rvSltu,
             readReg_writeReg_self rf t _ ht, readReg_x0]
  by_cases h : (readReg rf a).ult (readReg rf b) = true <;> simp [h]

/-- Full compare-and-branch fusion soundness (branch target + live register file outside dead `t`). -/
theorem slt_bne_blt_full_state_sound
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.slt t a b)) (.bne t x0 L) fallthrough =
      execBranch rf (.blt a b L) fallthrough ∧
    RegEqExcept t (execInstr rf (.slt t a b)) rf := by
  refine ⟨slt_bne_x0_iff_blt rf t a b L fallthrough ht, ?_⟩
  intro r hr
  simp only [execInstr]
  exact readReg_writeReg_ne rf t r _ hr

theorem sltu_bne_bltu_full_state_sound
    (rf : RegFile) (t a b : Reg) (L fallthrough : Label) (ht : t ≠ x0) :
    execBranch (execInstr rf (.sltu t a b)) (.bne t x0 L) fallthrough =
      execBranch rf (.bltu a b L) fallthrough ∧
    RegEqExcept t (execInstr rf (.sltu t a b)) rf := by
  refine ⟨sltu_bne_x0_iff_bltu rf t a b L fallthrough ht, ?_⟩
  intro r hr
  simp only [execInstr]
  exact readReg_writeReg_ne rf t r _ hr


/-! ============================================================================
    Part 4: Strict-IEEE Ordered Vector Reduction (`vfredosum.vs`)
    ============================================================================ -/

/-!
  Per the RISC-V Vector Extension 1.0 Specification (§14.3, `vfredosum.vs vd, vs2, vs1`):
  `vfredosum.vs` sums the scalar initial value `vs1[0]` and active elements `vs2[0..vl-1]`
  strictly in left-to-right element order:
    `((((vs1[0] + vs2[0]) + vs2[1]) + ...) + vs2[vl - 1])`
  Because NO algebraic laws (associativity, commutativity, or identity) are assumed on
  `fadd : α → α → α`, the proofs below hold identically for strict IEEE-754 binary32/binary64
  floating-point addition (including NaN payloads, signed zeros `-0.0`/`+0.0`, subnormals,
  infinities, and all rounding modes).
-/

/-- Scalar sequential left-to-right summation over an arbitrary (non-associative) `fadd`. -/
def scalarSeqSum {α : Type} (fadd : α → α → α) (acc : α) (xs : List α) : α :=
  xs.foldl fadd acc

/-- Single RVV `vfredosum.vs` instruction semantics over a vector register slice of length `vl`. -/
def vfredosumStep {α : Type} (fadd : α → α → α) (acc : α) : List α → α
  | []      => acc
  | x :: xs => vfredosumStep fadd (fadd acc x) xs

/-- Single `vfredosum.vs` step is definitionally equal to left-to-right `foldl`. -/
theorem vfredosumStep_eq_scalarSeqSum {α : Type} (fadd : α → α → α) (acc : α) (chunk : List α) :
    vfredosumStep fadd acc chunk = scalarSeqSum fadd acc chunk := by
  induction chunk generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [vfredosumStep, scalarSeqSum, List.foldl_cons]
    exact ih (fadd acc x)

/-- Sequential append law for `scalarSeqSum` (no associativity required!). -/
theorem scalarSeqSum_append {α : Type} (fadd : α → α → α) (acc : α) (xs ys : List α) :
    scalarSeqSum fadd acc (xs ++ ys) = scalarSeqSum fadd (scalarSeqSum fadd acc xs) ys := by
  unfold scalarSeqSum
  exact List.foldl_append

/-- Multi-chunk RVV `vfredosum.vs` reduction across an arbitrary list of `VL`-sized chunks. -/
def vfredosumChunks {α : Type} (fadd : α → α → α) (acc : α) (chunks : List (List α)) : α :=
  chunks.foldl (vfredosumStep fadd) acc

/-- MAIN CHUNKING THEOREM: `vfredosum.vs` folded over ANY partition into arbitrary-length
    `VL` chunks yields the EXACT bit-identical result as scalar sequential summation,
    for ANY non-associative binary operation `fadd : α → α → α`. -/
theorem vfredosumChunks_eq_scalarSeqSum
    {α : Type} (fadd : α → α → α) (acc : α) (chunks : List (List α)) :
    vfredosumChunks fadd acc chunks = scalarSeqSum fadd acc chunks.flatten := by
  induction chunks generalizing acc with
  | nil =>
    simp [vfredosumChunks, scalarSeqSum]
  | cons chunk rest ih =>
    unfold vfredosumChunks at ih ⊢
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih (vfredosumStep fadd acc chunk)]
    rw [vfredosumStep_eq_scalarSeqSum]
    rw [← scalarSeqSum_append]

/-- Dynamic RVV strip-mining loop (`vsetvli vl, avl; vle; vfredosum.vs`) parameterized by
    an arbitrary valid hardware `vsetvli` policy `vlPolicy` satisfying `1 ≤ vlPolicy avl ≤ avl`. -/
def rvvStripMineSum
    {α : Type} (fadd : α → α → α)
    (vlPolicy : Nat → Nat)
    (hValid : ∀ n, 0 < n → 0 < vlPolicy n ∧ vlPolicy n ≤ n)
    (acc : α) (xs : List α) : α :=
  match xs with
  | [] => acc
  | y :: ys =>
    let xs' := y :: ys
    let vl := vlPolicy xs'.length
    let acc' := vfredosumStep fadd acc (xs'.take vl)
    rvvStripMineSum fadd vlPolicy hValid acc' (xs'.drop vl)
termination_by xs.length
decreasing_by
  have hPos : 0 < (y :: ys).length := Nat.succ_pos ys.length
  have hVlPos : 0 < vlPolicy (y :: ys).length := (hValid (y :: ys).length hPos).1
  simp only [List.length_drop, List.length_cons] at *
  omega

/-- MAIN STRIP-MINING THEOREM: Dynamic RVV `vsetvli` + `vfredosum.vs` strip-mining with
    ANY valid `VL` policy (`VLEN`, `LMUL`, dynamic tail splitting) yields the EXACT
    bit-identical result as scalar sequential summation over any non-associative `fadd`. -/
theorem rvvStripMineSum_eq_scalarSeqSum
    {α : Type} (fadd : α → α → α)
    (vlPolicy : Nat → Nat)
    (hValid : ∀ n, 0 < n → 0 < vlPolicy n ∧ vlPolicy n ≤ n)
    (acc : α) (xs : List α) :
    rvvStripMineSum fadd vlPolicy hValid acc xs = scalarSeqSum fadd acc xs := by
  match xs with
  | [] =>
    unfold rvvStripMineSum
    rfl
  | y :: ys =>
    rw [rvvStripMineSum]
    have ih := rvvStripMineSum_eq_scalarSeqSum fadd vlPolicy hValid
      (vfredosumStep fadd acc ((y :: ys).take (vlPolicy (y :: ys).length)))
      ((y :: ys).drop (vlPolicy (y :: ys).length))
    rw [ih, vfredosumStep_eq_scalarSeqSum, ← scalarSeqSum_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  have hPos : 0 < (y :: ys).length := Nat.succ_pos ys.length
  have hVlPos : 0 < vlPolicy (y :: ys).length := (hValid (y :: ys).length hPos).1
  simp only [List.length_drop, List.length_cons] at *
  omega

/-- Fixed-`VLMAX` (`vl = min avl vlmax`, for any `vlmax > 0`) specialization of RVV strip-mining. -/
def fixedVlPolicy (vlmax : Nat) (avl : Nat) : Nat := min avl vlmax

theorem fixedVlPolicy_valid (vlmax : Nat) (hVl : 0 < vlmax) :
    ∀ n, 0 < n → 0 < fixedVlPolicy vlmax n ∧ fixedVlPolicy vlmax n ≤ n := by
  intro n hn
  unfold fixedVlPolicy
  omega

/-- Concrete `VLMAX` corollary: `vfredosum.vs` with any `vlmax > 0` (e.g., 2, 4, 8, 16 lanes)
    is bit-identical to scalar sequential summation. -/
theorem rvvStripMineSum_fixedVlmax_eq_scalarSeqSum
    {α : Type} (fadd : α → α → α) (vlmax : Nat) (hVl : 0 < vlmax) (acc : α) (xs : List α) :
    rvvStripMineSum fadd (fixedVlPolicy vlmax) (fixedVlPolicy_valid vlmax hVl) acc xs =
    scalarSeqSum fadd acc xs :=
  rvvStripMineSum_eq_scalarSeqSum fadd (fixedVlPolicy vlmax) (fixedVlPolicy_valid vlmax hVl) acc xs

/-- Masked RVV `vfredosum.vs` step (`v0.t`): skips inactive elements in strict left-to-right order. -/
def vfredosumMaskedStep {α : Type} (fadd : α → α → α) (acc : α) : List (Bool × α) → α
  | [] => acc
  | (true, x) :: xs  => vfredosumMaskedStep fadd (fadd acc x) xs
  | (false, _) :: xs => vfredosumMaskedStep fadd acc xs

/-- Scalar masked sequential summation: fold left-to-right over active elements only. -/
def scalarMaskedSeqSum {α : Type} (fadd : α → α → α) (acc : α) (mxs : List (Bool × α)) : α :=
  scalarSeqSum fadd acc (mxs.filterMap fun p => if p.1 then some p.2 else none)

theorem vfredosumMaskedStep_eq_scalarMaskedSeqSum
    {α : Type} (fadd : α → α → α) (acc : α) (mxs : List (Bool × α)) :
    vfredosumMaskedStep fadd acc mxs = scalarMaskedSeqSum fadd acc mxs := by
  induction mxs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    cases p with
    | mk m x =>
      cases m
      · simp only [vfredosumMaskedStep, scalarMaskedSeqSum, List.filterMap_cons]
        exact ih acc
      · simp only [vfredosumMaskedStep, scalarMaskedSeqSum, List.filterMap_cons, scalarSeqSum]
        exact ih (fadd acc x)

/-- Masked `vfredosum.vs` over arbitrary VL chunks equals scalar masked sequential summation. -/
theorem vfredosumMaskedChunks_eq_scalarMaskedSeqSum
    {α : Type} (fadd : α → α → α) (acc : α) (chunks : List (List (Bool × α))) :
    chunks.foldl (vfredosumMaskedStep fadd) acc = scalarMaskedSeqSum fadd acc chunks.flatten := by
  induction chunks generalizing acc with
  | nil =>
    simp [scalarMaskedSeqSum, scalarSeqSum]
  | cons chunk rest ih =>
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih (vfredosumMaskedStep fadd acc chunk)]
    rw [vfredosumMaskedStep_eq_scalarMaskedSeqSum]
    unfold scalarMaskedSeqSum
    rw [List.filterMap_append, scalarSeqSum_append]

/-- Raw IEEE-754 binary64 bit-pattern carrier (`BitVec 64`). -/
abbrev F64Bits := BitVec 64

/-- Strict-IEEE binary64 `vfredosum.vs` instantiation: for ANY exact IEEE-754 binary64
    addition operator `fadd64 : F64Bits → F64Bits → F64Bits` (any rounding mode, NaN payload
    rule, signed zero), RVV strip-mining is bit-for-bit identical to scalar sequential summation. -/
theorem rvv_vfredosum_f64_bit_exact
    (fadd64 : F64Bits → F64Bits → F64Bits)
    (vlPolicy : Nat → Nat)
    (hValid : ∀ n, 0 < n → 0 < vlPolicy n ∧ vlPolicy n ≤ n)
    (acc : F64Bits) (xs : List F64Bits) :
    rvvStripMineSum fadd64 vlPolicy hValid acc xs = scalarSeqSum fadd64 acc xs :=
  rvvStripMineSum_eq_scalarSeqSum fadd64 vlPolicy hValid acc xs


/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative Controls & Executable Witnesses
    ============================================================================ -/

/-- Negative Control 1: `sh2add` is NOT equivalent to `base + idx * 8` (scale mismatch). -/
theorem neg_zba_sh2add_not_flat_offset8 :
    ¬ (∀ base idx : Word, rvSh2add idx base = flatArrayOffset8 base idx) := by
  intro h
  have h1 := h 0#64 1#64
  revert h1
  decide

/-- Negative Control 2: 64-bit rotate-right does NOT equal 32-bit `roriw` when upper 32 bits
    are nonzero (`0x1_0000_0000` rotated right by 1 leaks into bit 31 in 64-bit `ror`). -/
theorem neg_zbb_ror64_not_roriw :
    ¬ (∀ x : Word, rvRoriw x 1 = x.rotateRight 1) := by
  intro h
  have h1 := h (1#64 <<< 32)
  revert h1
  decide

/-- Negative Control 3: Signed `min` does NOT equal unsigned `minu` (`-1` vs `0`). -/
theorem neg_zbb_min_not_minu :
    ¬ (∀ a b : Word, rvMin a b = rvMinu a b) := by
  intro h
  have h1 := h (BitVec.allOnes 64) 0#64
  revert h1
  decide

/-- Negative Control 4: Compare-and-branch fusion FAILS if destination `t = x0` because
    `slt x0, a, b` discards the comparison result and `bne x0, x0, L` never branches. -/
theorem neg_slt_bne_x0_dest_unsound :
    ¬ (∀ rf : RegFile, ∀ a b : Reg, ∀ L fallthrough : Label,
        execBranch (execInstr rf (.slt x0 a b)) (.bne x0 x0 L) fallthrough =
        execBranch rf (.blt a b L) fallthrough) := by
  intro h
  let rf : RegFile := fun r => if r = x1 then 0#64 else if r = x2 then 1#64 else 0#64
  have h1 := h rf x1 x2 10 20
  have h2 : execBranch (execInstr rf (.slt x0 x1 x2)) (.bne x0 x0 10) 20 = 20 := by
    decide
  have h3 : execBranch rf (.blt x1 x2 10) 20 = 10 := by
    decide
  rw [h2, h3] at h1
  exact absurd h1 (by decide)

/-- Minimal finite-precision non-associative addition modeling IEEE-754 cancellation:
    `(-2^53 + 2^53) + 1 = 1` vs `-2^53 + (2^53 + 1) = 0` (where `2^53 + 1` rounds to `2^53`). -/
def nonAssocFadd (x y : Int) : Int :=
  let big : Int := 9007199254740992  -- 2^53
  if x = big ∧ y = 1 then big
  else if x = 1 ∧ y = big then big
  else x + y

/-- Unordered pairwise tree reduction (modeling `vfredusum.vs` reassociation on 3 elements). -/
def vfredusumTree3 {α : Type} (fadd : α → α → α) (acc x0 x1 : α) : α :=
  fadd acc (fadd x0 x1)

/-- Negative Control 5: Unordered tree reduction (`vfredusum.vs`) is NOT bit-identical to
    scalar sequential summation on non-associative IEEE-754 addition, proving why `vfredosum.vs`
    is strictly required for bit-exact IEEE-754 semantics. -/
theorem neg_vfredusum_not_bit_exact :
    ¬ (∀ (fadd : Int → Int → Int) (acc a b : Int),
        vfredusumTree3 fadd acc a b = scalarSeqSum fadd acc [a, b]) := by
  intro h
  have h1 := h nonAssocFadd (-9007199254740992) 9007199254740992 1
  revert h1
  decide

/-! ### Executable Kernel-Checked Witnesses (`decide`) -/

theorem witness_zba_sh3add :
    rvSh3add 7#64 0x1000#64 = 0x1038#64 := by decide

theorem witness_zbb_roriw :
    rvRoriw 0x0000000080000001#64 1 = 0xffffffffc0000000#64 := by decide

theorem witness_zbb_andn_orn_demorgan :
    ~~~(rvAndn 0xF0F0F0F0F0F0F0F0#64 0x00FF00FF00FF00FF#64) =
    rvOrn 0x00FF00FF00FF00FF#64 0xF0F0F0F0F0F0F0F0#64 := by decide

theorem witness_vfredosum_nonassoc_exact :
    vfredosumChunks nonAssocFadd (-9007199254740992) [[9007199254740992], [1]] =
    scalarSeqSum nonAssocFadd (-9007199254740992) [9007199254740992, 1] := by decide

end ZedVerify.Rv64ZbaZbbRvvSound
