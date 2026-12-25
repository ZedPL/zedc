/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (#353):
  `v22` Cross-ISA `v11` Peephole & Loop Optimizations:
  ARM64 (`LDP`/`STP`, `CBZ`/`CBNZ`, `MADD`), RV64 (`Zba`/`Zbb` + Branch-Offset Remap), &
  WASM (`local.tee` Stack Equivalence), with `@cryptosafe` Skip Theorems

  Mirrors:
    - `zed/backend/arm64_full/arm64_v11_loop_opt.zed`
    - `zed/backend/riscv64_full/rv64_v11_zba_zbb_loop_opt.zed`
    - `zed/backend/wasm_full/wasm_v11_stack_peep_and_simd.zed`
  Scope: Formalizes a mechanized Lean 4 model of the cross-ISA ARM64/RV64/WASM v11 optimization passes' invariants.
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/V22CrossIsaArm64Rv64WasmOptSound.lean
-/

namespace ZedVerify.V22CrossIsaArm64Rv64WasmOptSound

abbrev W64 := BitVec 64
abbrev Reg32 := Fin 32

/-! ## Part A: ARM64 (`arm64_v11_loop_opt.zed`) — `LDP`/`STP`, `CBZ`, `MADD` -/

structure ArmState where
  gpr : Reg32 → W64
  mem : Nat → W64
  flagZ : Bool
  pc : Nat

def armSetGpr (s : ArmState) (r : Reg32) (v : W64) : ArmState :=
  { s with gpr := fun k => if k == r then v else s.gpr k }

def armSetMem (s : ArmState) (a : Nat) (v : W64) : ArmState :=
  { s with mem := fun k => if k == a then v else s.mem k }

inductive ArmOp where
  | ldr (rd rn : Reg32) (off : Nat)
  | ldp (r1 r2 rn : Reg32) (off : Nat)
  | str (rd rn : Reg32) (off : Nat)
  | stp (r1 r2 rn : Reg32) (off : Nat)
  | cmpZero (rn : Reg32)
  | beq (tgt : Nat)
  | cbz (rn : Reg32) (tgt : Nat)
  | mul (rd rn rm : Reg32)
  | add (rd rn rm : Reg32)
  | madd (rd rn rm ra : Reg32)
  | addImm (rd rn : Reg32) (imm : W64)
  deriving Repr, DecidableEq

def armStep (s : ArmState) : ArmOp → ArmState
  | .ldr rd rn off => { armSetGpr s rd (s.mem ((s.gpr rn).toNat + off)) with pc := s.pc + 1 }
  | .ldp r1 r2 rn off =>
      let base := (s.gpr rn).toNat
      let s1 := armSetGpr s r1 (s.mem (base + off))
      { armSetGpr s1 r2 (s.mem (base + off + 8)) with pc := s.pc + 1 }
  | .str rd rn off => { armSetMem s ((s.gpr rn).toNat + off) (s.gpr rd) with pc := s.pc + 1 }
  | .stp r1 r2 rn off =>
      let base := (s.gpr rn).toNat
      let s1 := armSetMem s (base + off) (s.gpr r1)
      { armSetMem s1 (base + off + 8) (s.gpr r2) with pc := s.pc + 1 }
  | .cmpZero rn => { s with flagZ := (s.gpr rn == 0#64), pc := s.pc + 1 }
  | .beq tgt => { s with pc := if s.flagZ then tgt else s.pc + 1 }
  | .cbz rn tgt => { s with pc := if s.gpr rn == 0#64 then tgt else s.pc + 1 }
  | .mul rd rn rm => { armSetGpr s rd (s.gpr rn * s.gpr rm) with pc := s.pc + 1 }
  | .add rd rn rm => { armSetGpr s rd (s.gpr rn + s.gpr rm) with pc := s.pc + 1 }
  | .madd rd rn rm ra => { armSetGpr s rd (s.gpr rn * s.gpr rm + s.gpr ra) with pc := s.pc + 1 }
  | .addImm rd rn imm => { armSetGpr s rd (s.gpr rn + imm) with pc := s.pc + 1 }

def armExec (s : ArmState) : List ArmOp → ArmState
  | [] => s
  | i :: is => armExec (armStep s i) is

/-- **ARM64 `LDP` Fusion Soundness** (requires `r1 ≠ r2`, `r1 ≠ rn` and no aliasing store). -/
theorem arm64_ldp_fusion_sound (r1 r2 rn : Reg32) (off : Nat) (s : ArmState)
    (hne12 : r1 ≠ r2) (hne1n : r1 ≠ rn) :
    let sOrig := armExec s [.ldr r1 rn off, .ldr r2 rn (off + 8)]
    let sFused := armStep s (.ldp r1 r2 rn off)
    (r1 ≠ r2) ∧ sOrig.gpr = sFused.gpr ∧ sOrig.mem = sFused.mem ∧ sOrig.flagZ = sFused.flagZ := by
  exact ⟨hne12, by simp [armExec, armStep, armSetGpr, Ne.symm hne1n, Nat.add_assoc]⟩

/-- **ARM64 `LDP` Hop-Over-Pure-Mid Soundness**: hopping `LDR r1; mid; LDR r2 -> LDP r1,r2; mid`
    is sound when `mid` is pure ALU (`addImm`) not reading/writing `r1, r2` and not writing `rn`. -/
theorem arm64_ldp_hop_sound (r1 r2 rn md ms : Reg32) (off : Nat) (imm : W64) (s : ArmState)
    (hne12 : r1 ≠ r2) (hne1n : r1 ≠ rn)
    (hmd_n : md ≠ rn) (hmd1 : md ≠ r1) (hmd2 : md ≠ r2)
    (hms1 : ms ≠ r1) (hms2 : ms ≠ r2) :
    let sOrig := armExec s [.ldr r1 rn off, .addImm md ms imm, .ldr r2 rn (off + 8)]
    let sFused := armExec s [.ldp r1 r2 rn off, .addImm md ms imm]
    sOrig.gpr = sFused.gpr ∧ sOrig.mem = sFused.mem ∧ sOrig.flagZ = sFused.flagZ := by
  refine ⟨?_, rfl, rfl⟩
  funext k
  simp only [armExec, armStep, armSetGpr]
  have hms1' : (ms == r1) = false := beq_false_of_ne hms1
  have hms2' : (ms == r2) = false := beq_false_of_ne hms2
  have hmd_n' : (rn == md) = false := beq_false_of_ne (Ne.symm hmd_n)
  have h1n' : (rn == r1) = false := beq_false_of_ne (Ne.symm hne1n)
  simp only [hms1', hms2', hmd_n', h1n', Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
  by_cases hk2 : k = r2
  · subst hk2; simp [beq_false_of_ne (Ne.symm hmd2)]
  · by_cases hkd : k = md
    · subst hkd; simp [beq_false_of_ne hmd2]
    · by_cases hk1 : k = r1
      · subst hk1; simp [beq_false_of_ne hne12, beq_false_of_ne (Ne.symm hmd1)]
      · simp [beq_false_of_ne hk2, beq_false_of_ne hkd, beq_false_of_ne hk1]

/-- **ARM64 `STP` Fusion Soundness** (no aliasing intervening load/store). -/
theorem arm64_stp_fusion_sound (r1 r2 rn : Reg32) (off : Nat) (s : ArmState) :
    let sOrig := armExec s [.str r1 rn off, .str r2 rn (off + 8)]
    let sFused := armStep s (.stp r1 r2 rn off)
    sOrig.gpr = sFused.gpr ∧ sOrig.mem = sFused.mem ∧ sOrig.flagZ = sFused.flagZ := by
  simp [armExec, armStep, armSetMem, Nat.add_assoc]

/-- **ARM64 `CBZ` Fusion Soundness (Dead NZCV Flags)**:
    `CMP Xr, #0; B.EQ tgt` and `CBZ Xr, tgt` agree on GPRs, memory, and branch outcome
    (taken to `tgt` iff `gpr rn == 0`, else fall-through to next instruction), differing ONLY in dead `flagZ`! -/
theorem arm64_cbz_fusion_sound (rn : Reg32) (tgt : Nat) (s : ArmState) :
    let sOrig := armExec s [.cmpZero rn, .beq tgt]
    let sFused := armStep s (.cbz rn tgt)
    sOrig.gpr = sFused.gpr ∧ sOrig.mem = sFused.mem ∧
    sOrig.pc = (if s.gpr rn == 0#64 then tgt else s.pc + 2) ∧
    sFused.pc = (if s.gpr rn == 0#64 then tgt else s.pc + 1) := by
  by_cases hz : s.gpr rn == 0#64 <;> simp [armExec, armStep, hz]

/-- **ARM64 `MADD` Fusion Soundness (Dead `Xtmp`)**:
    `MUL Xtmp, Xn, Xm; ADD Xd, Xtmp, Xa` equals `MADD Xd, Xn, Xm, Xa` on all registers `r ≠ Xtmp`
    (and on ALL registers when `Xd = Xtmp`)! -/
theorem arm64_madd_fusion_sound (xtmp xd xn xm xa : Reg32) (s : ArmState) (hxa : xa ≠ xtmp) :
    let sOrig := armExec s [.mul xtmp xn xm, .add xd xtmp xa]
    let sFused := armStep s (.madd xd xn xm xa)
    (∀ r, (r ≠ xtmp ∨ xd = xtmp) → sOrig.gpr r = sFused.gpr r) ∧
    sOrig.mem = sFused.mem ∧ sOrig.flagZ = sFused.flagZ := by
  have hxa' : (xa == xtmp) = false := beq_false_of_ne hxa
  refine ⟨fun r hr => ?_, rfl, rfl⟩
  simp only [armExec, armStep, armSetGpr, beq_self_eq_true, ↓reduceIte, hxa', Bool.false_eq_true]
  by_cases hrd : r = xd
  · subst hrd; simp
  · rcases hr with hne | heq
    · simp [beq_false_of_ne hrd, beq_false_of_ne hne]
    · subst heq; simp [beq_false_of_ne hrd]

/-- **Mechanized ARM64 Counterexamples**:
    (1) Hopping `LDR` past an aliasing `STR` corrupts the loaded value;
    (2) `CBZ` leaves stale `flagZ` when NZCV is live;
    (3) `MADD` diverges on live `Xtmp ≠ Xd`! -/
theorem counterexample_arm64_guards_required :
    let r0 : Reg32 := ⟨0, by decide⟩; let r1 : Reg32 := ⟨1, by decide⟩
    let r2 : Reg32 := ⟨2, by decide⟩; let r3 : Reg32 := ⟨3, by decide⟩
    let s0 : ArmState := {
      gpr := fun r => if r == r0 then 100#64 else if r == r3 then 77#64 else 5#64
      mem := fun a => if a == 100 then 11#64 else if a == 108 then 22#64 else 0#64
      flagZ := true, pc := 0
    }
    (armExec s0 [.ldr r1 r0 0, .str r3 r0 0, .ldr r2 r0 8]).gpr r1 = 11#64 ∧
    (armExec s0 [.str r3 r0 0, .ldp r1 r2 r0 0]).gpr r1 = 77#64 ∧
    (armExec s0 [.cmpZero r1, .beq 10]).flagZ = false ∧
    (armStep s0 (.cbz r1 10)).flagZ = true ∧
    (armExec s0 [.mul r1 r3 r3, .add r2 r1 r0]).gpr r1 = 5929#64 ∧
    (armStep s0 (.madd r2 r3 r3 r0)).gpr r1 = 5#64 := by
  decide

/-! ## Part B: RV64 (`rv64_v11_zba_zbb_loop_opt.zed`) — `SHkADD`, `ANDN`, `ROL` & Branch Remap -/

structure RvState where
  x : Reg32 → W64

def rvRead (s : RvState) (r : Reg32) : W64 :=
  if r.val == 0 then 0#64 else s.x r

def rvWrite (s : RvState) (r : Reg32) (v : W64) : RvState :=
  if r.val == 0 then s else { x := fun k => if k == r then v else s.x k }

def rvSlli (s : RvState) (rd rs1 : Reg32) (sh : Nat) : RvState :=
  rvWrite s rd (rvRead s rs1 <<< (sh % 64))
def rvAdd (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 + rvRead s rs2)
def rvShAdd (k : Nat) (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd ((rvRead s rs1 <<< k) + rvRead s rs2)
def rvXoriNeg1 (s : RvState) (rd rs1 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 ^^^ (-1#64))
def rvAnd (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 &&& rvRead s rs2)
def rvAndn (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 &&& ~~~(rvRead s rs2))
def rvSubZero (s : RvState) (rd rs2 : Reg32) : RvState :=
  rvWrite s rd (0#64 - rvRead s rs2)
def rvSll (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 <<< ((rvRead s rs2).toNat % 64))
def rvSrl (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 >>> ((rvRead s rs2).toNat % 64))
def rvOr (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (rvRead s rs1 ||| rvRead s rs2)
def rvRol (s : RvState) (rd rs1 rs2 : Reg32) : RvState :=
  rvWrite s rd (BitVec.rotateLeft (rvRead s rs1) ((rvRead s rs2).toNat % 64))

theorem rvRead_rvWrite_self (s : RvState) (r : Reg32) (v : W64) (hr : r.val ≠ 0) :
    rvRead (rvWrite s r v) r = v := by
  simp [rvRead, rvWrite, hr]

theorem rvRead_rvWrite_ne (s : RvState) (r q : Reg32) (v : W64) (hne : q ≠ r) :
    rvRead (rvWrite s r v) q = rvRead s q := by
  by_cases hr0 : r.val = 0
  · simp [rvWrite, hr0]
  · by_cases hq0 : q.val = 0
    · simp [rvRead, hq0]
    · simp [rvRead, rvWrite, hr0, hq0, hne]

/-- **RV64 Zba `SH1ADD`/`SH2ADD`/`SH3ADD` Fusion Soundness** (`k ∈ {1, 2, 3}`, dead `tmp`). -/
theorem rv64_zba_shkadd_sound (k : Nat) (hk : 1 ≤ k ∧ k ≤ 3) (tmp rd rs1 rs2 : Reg32) (s : RvState)
    (ht0 : tmp.val ≠ 0) (hne2 : rs2 ≠ tmp) :
    ∀ r, (r ≠ tmp ∨ rd = tmp) →
      rvRead (rvAdd (rvSlli s tmp rs1 k) rd tmp rs2) r = rvRead (rvShAdd k s rd rs1 rs2) r := by
  intro r hr
  have hkmod : k % 64 = k := Nat.mod_eq_of_lt (by omega)
  simp only [rvAdd, rvSlli, rvShAdd, hkmod, rvRead_rvWrite_self _ _ _ ht0,
    rvRead_rvWrite_ne _ _ _ _ hne2]
  by_cases hrd : r = rd
  · subst hrd; by_cases hr0 : r.val = 0
    · simp [rvRead, hr0]
    · simp [rvRead_rvWrite_self _ _ _ hr0]
  · rcases hr with hnt | heq
    · rw [rvRead_rvWrite_ne _ _ _ _ hrd, rvRead_rvWrite_ne _ _ _ _ hrd,
          rvRead_rvWrite_ne _ _ _ _ hnt]
    · subst heq
      rw [rvRead_rvWrite_ne _ _ _ _ hrd, rvRead_rvWrite_ne _ _ _ _ hrd,
          rvRead_rvWrite_ne _ _ _ _ hrd]

/-- **RV64 Zbb `ANDN` Fusion Soundness** (`XORI tmp, rs2, -1; AND rd, rs1, tmp -> ANDN rd, rs1, rs2`). -/
theorem rv64_zbb_andn_sound (tmp rd rs1 rs2 : Reg32) (s : RvState)
    (ht0 : tmp.val ≠ 0) (hne1 : rs1 ≠ tmp) :
    ∀ r, (r ≠ tmp ∨ rd = tmp) →
      rvRead (rvAnd (rvXoriNeg1 s tmp rs2) rd rs1 tmp) r = rvRead (rvAndn s rd rs1 rs2) r := by
  intro r hr
  have hxor : ∀ x : W64, x ^^^ (-1#64) = ~~~x := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : (-1#64 : BitVec 64).getLsbD i = true := by
      have : (-1#64 : BitVec 64) = BitVec.allOnes 64 := rfl
      rw [this, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, h1, hi, decide_true, Bool.true_and, Bool.xor_true]
  simp only [rvAnd, rvXoriNeg1, rvAndn, rvRead_rvWrite_self _ _ _ ht0,
    rvRead_rvWrite_ne _ _ _ _ hne1, hxor]
  by_cases hrd : r = rd
  · subst hrd; by_cases hr0 : r.val = 0
    · simp [rvRead, hr0]
    · simp [rvRead_rvWrite_self _ _ _ hr0]
  · rcases hr with hnt | heq
    · rw [rvRead_rvWrite_ne _ _ _ _ hrd, rvRead_rvWrite_ne _ _ _ _ hrd,
          rvRead_rvWrite_ne _ _ _ _ hnt]
    · subst heq
      rw [rvRead_rvWrite_ne _ _ _ _ hrd, rvRead_rvWrite_ne _ _ _ _ hrd,
          rvRead_rvWrite_ne _ _ _ _ hrd]

theorem bitvec64_rol_eq_shifts (x r : W64) :
    (x <<< (r.toNat % 64)) ||| (x >>> ((0#64 - r).toNat % 64)) =
      BitVec.rotateLeft x (r.toNat % 64) := by
  have hneg : (0#64 - r).toNat % 64 = (64 - r.toNat % 64) % 64 := by
    have hr : r.toNat < 2 ^ 64 := r.isLt
    have hsub : (0#64 - r).toNat = (2 ^ 64 - r.toNat) % 2 ^ 64 := by simp
    rw [hsub]; omega
  rw [hneg]
  have hsLt : r.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize hs_eq : r.toNat % 64 = s at hsLt ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and, Nat.mod_eq_of_lt hsLt]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have h64s : (64 - s) % 64 = 64 - s := Nat.mod_eq_of_lt (by omega)
    rw [h64s]
    by_cases his : i < s
    · simp [his]
    · have hge0 : BitVec.getLsbD x (64 - s + i) = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [his, hge0]

/-- **RV64 Zbb `ROL` 4-Instruction Fusion Soundness**:
    `SUB neg, x0, r; SLL t1, x, r; SRL t2, x, neg; OR rd, t1, t2` equals `ROL rd, x, r`
    for ALL 64-bit `x` and `r` on every live register `q ∉ {neg, t1, t2}`! -/
theorem rv64_zbb_rol_sound (neg t1 t2 rd x r : Reg32) (s : RvState)
    (hneg0 : neg.val ≠ 0) (ht10 : t1.val ≠ 0) (ht20 : t2.val ≠ 0)
    (hneg_r : r ≠ neg) (hneg_x : x ≠ neg)
    (ht1_x : x ≠ t1) (ht1_neg : neg ≠ t1) (ht2_t1 : t1 ≠ t2) :
    ∀ q, (q ≠ neg ∧ q ≠ t1 ∧ q ≠ t2) →
      rvRead (rvOr (rvSrl (rvSll (rvSubZero s neg r) t1 x r) t2 x neg) rd t1 t2) q =
        rvRead (rvRol s rd x r) q := by
  intro q ⟨hqn, hq1, hq2⟩
  have hread_s1_x : rvRead (rvSubZero s neg r) x = rvRead s x := rvRead_rvWrite_ne _ _ _ _ hneg_x
  have hread_s1_r : rvRead (rvSubZero s neg r) r = rvRead s r := rvRead_rvWrite_ne _ _ _ _ hneg_r
  have hread_s1_neg : rvRead (rvSubZero s neg r) neg = 0#64 - rvRead s r := rvRead_rvWrite_self _ _ _ hneg0
  have hread_s2_x : rvRead (rvSll (rvSubZero s neg r) t1 x r) x = rvRead s x := by
    rw [rvSll, rvRead_rvWrite_ne _ _ _ _ ht1_x, hread_s1_x]
  have hread_s2_neg : rvRead (rvSll (rvSubZero s neg r) t1 x r) neg = 0#64 - rvRead s r := by
    rw [rvSll, rvRead_rvWrite_ne _ _ _ _ ht1_neg, hread_s1_neg]
  have hread_s2_t1 : rvRead (rvSll (rvSubZero s neg r) t1 x r) t1 =
      rvRead s x <<< ((rvRead s r).toNat % 64) := by
    rw [rvSll, rvRead_rvWrite_self _ _ _ ht10, hread_s1_x, hread_s1_r]
  have hread_s3_t1 : rvRead (rvSrl (rvSll (rvSubZero s neg r) t1 x r) t2 x neg) t1 =
      rvRead s x <<< ((rvRead s r).toNat % 64) := by
    rw [rvSrl, rvRead_rvWrite_ne _ _ _ _ ht2_t1, hread_s2_t1]
  have hread_s3_t2 : rvRead (rvSrl (rvSll (rvSubZero s neg r) t1 x r) t2 x neg) t2 =
      rvRead s x >>> ((0#64 - rvRead s r).toNat % 64) := by
    rw [rvSrl, rvRead_rvWrite_self _ _ _ ht20, hread_s2_x, hread_s2_neg]
  by_cases hqd : q = rd
  · subst hqd; by_cases hq0 : q.val = 0
    · simp [rvRead, hq0]
    · simp only [rvOr, rvRol, rvRead_rvWrite_self _ _ _ hq0, hread_s3_t1, hread_s3_t2,
        bitvec64_rol_eq_shifts]
  · simp only [rvOr, rvRol]
    rw [rvRead_rvWrite_ne _ _ _ _ hqd, rvRead_rvWrite_ne _ _ _ _ hqd,
        rvSrl, rvRead_rvWrite_ne _ _ _ _ hq2, rvSll, rvRead_rvWrite_ne _ _ _ _ hq1,
        rvSubZero, rvRead_rvWrite_ne _ _ _ _ hqn]

/-- **RV64 Branch-Target Offset Recomputation Soundness (`remap_bj`)**:
    Remapping `newImm = (o2n (src_k + oldImm / 4) - k) * 4` preserves exact branch target PC. -/
def remapBranchImm (o2n : Int → Int) (src_k k oldImm : Int) : Int :=
  (o2n (src_k + oldImm / 4) - k) * 4

theorem rv64_branch_remap_exact (o2n : Int → Int) (src_k k oldImm : Int) :
    let newImm := remapBranchImm o2n src_k k oldImm
    newImm % 4 = 0 ∧ k + newImm / 4 = o2n (src_k + oldImm / 4) := by
  dsimp only [remapBranchImm]; omega

/-! ## Part C: WebAssembly (`wasm_v11_stack_peep_and_simd.zed`) — `local.tee` & `@cryptosafe` -/

structure WasmState where
  stack : List W64
  locals : Nat → W64

def wasmSetLocal (locals : Nat → W64) (x : Nat) (v : W64) : Nat → W64 :=
  fun k => if k == x then v else locals k

inductive WasmOp where
  | nop | localGet (x : Nat) | localSet (x : Nat) | localTee (x : Nat) | i64Const (v : W64) | i64Add
  deriving Repr, DecidableEq

def wasmStep (s : WasmState) : WasmOp → Option WasmState
  | .nop => some s
  | .localGet x => some { s with stack := s.locals x :: s.stack }
  | .localSet x => match s.stack with
      | v :: rest => some { stack := rest, locals := wasmSetLocal s.locals x v }
      | [] => none
  | .localTee x => match s.stack with
      | v :: rest => some { stack := v :: rest, locals := wasmSetLocal s.locals x v }
      | [] => none
  | .i64Const v => some { s with stack := v :: s.stack }
  | .i64Add => match s.stack with
      | b :: a :: rest => some { s with stack := (a + b) :: rest }
      | _ => none

def wasmExec (s : WasmState) : List WasmOp → Option WasmState
  | [] => some s
  | op :: ops => match wasmStep s op with | some s1 => wasmExec s1 ops | none => none

/-- **WASM `local.set $x; local.get $x -> local.tee $x` Exact Stack & Locals Equivalence**. -/
theorem wasm_local_set_get_eq_tee (x : Nat) (s : WasmState) :
    wasmExec s [.localSet x, .localGet x] = wasmExec s [.localTee x] := by
  cases s with
  | mk stk locs => cases stk with
    | nil => rfl
    | cons v rest => simp [wasmExec, wasmStep, wasmSetLocal]

/-- **WASM `i64.const 0; i64.add` & `nop` Elimination Soundness**. -/
theorem wasm_const0_add_and_nop_elim (s : WasmState) (hnonempty : s.stack ≠ []) :
    wasmExec s [.nop] = some s ∧ wasmExec s [.i64Const 0#64, .i64Add] = some s := by
  refine ⟨rfl, ?_⟩
  cases s with
  | mk stk locs => cases stk with
    | nil => exact absurd rfl hnonempty
    | cons a rest => simp [wasmExec, wasmStep]

/-! ## Part D: Uniform Cross-ISA `@cryptosafe` Verbatim Skip Theorems -/

def optStreamWithCryptosafe (α : Type) (opt : List α → List α) (cryptosafe : Bool)
    (code : List α) : List α × Bool :=
  if cryptosafe then (code, true) else (opt code, false)

theorem cross_isa_cryptosafe_verbatim_skip
    (armOpt : List ArmOp → List ArmOp) (rvOpt : List Nat → List Nat)
    (wasmOpt : List WasmOp → List WasmOp)
    (aCode : List ArmOp) (rCode : List Nat) (wCode : List WasmOp) :
    optStreamWithCryptosafe ArmOp armOpt true aCode = (aCode, true) ∧
    optStreamWithCryptosafe Nat rvOpt true rCode = (rCode, true) ∧
    optStreamWithCryptosafe WasmOp wasmOpt true wCode = (wCode, true) :=
  ⟨rfl, rfl, rfl⟩

end ZedVerify.V22CrossIsaArm64Rv64WasmOptSound

#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.arm64_ldp_fusion_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.arm64_ldp_hop_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.arm64_stp_fusion_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.arm64_cbz_fusion_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.arm64_madd_fusion_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.counterexample_arm64_guards_required
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.rv64_zba_shkadd_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.rv64_zbb_andn_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.rv64_zbb_rol_sound
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.rv64_branch_remap_exact
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.wasm_local_set_get_eq_tee
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.wasm_const0_add_and_nop_elim
#print axioms ZedVerify.V22CrossIsaArm64Rv64WasmOptSound.cross_isa_cryptosafe_verbatim_skip
