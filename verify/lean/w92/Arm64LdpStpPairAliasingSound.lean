/-
  Wave 92 Formal Proof (`w92_lean_05_arm64_ldp_stp_alias`):
  Soundness of ARM64 Consecutive `LDR`/`STR` -> `LDP`/`STP` Pairing Preserving
  Memory Ordering and Non-Aliasing Invariants.

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w92/Arm64LdpStpPairAliasingSound.lean
  Mirrors:
    - `zed/backend/arm64_full/arm64_opt_ldp_stp_pair.zed`
      (`run_pair_sweep`, `try_hop_cand`, `check_adj_or_wb`, `opt_words_with_map`)
    - `zed/backend/arm64_full/arm64_opt_ldp_stp_pair_helpers.zed`
      (`check_adj_pair_insts`, `check_sp_writeback_pair`, `can_hop_intervening`,
       `stream_has_dit`, `PairRejectReason`, `PairOptConfig`)

  Standalone zero-trust Lean 4 mechanization (`Init` only; zero Mathlib/Std imports,
  zero `sorry`, zero `admit`, zero `axiom`, zero `unsafe`, zero `implemented_by`,
  zero `partial`, zero `native_decide`).

  Verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/w92/Arm64LdpStpPairAliasingSound.lean

  Contents:
    Part 1 — AArch64 Registers, Byte-Addressable Memory, & Non-Aliasing Algebra
    Part 2 — Memory Ordering Attributes, Event Traces, Coherence & Barrier Preservation
    Part 3 — AArch64 Instruction Set & Operational Semantics
    Part 4 — Pairing Eligibility, SP Writeback, 1-Slot ALU Hopping & Linear Sweep Pass
    Part 5 — Main Soundness, Memory-Ordering & Non-Aliasing Preservation Theorems
    Part 6 — Concrete Executable Witnesses (`decide` / `rfl`)
    Part 7 — Negative-Control Counterexample Theorems (Necessity of Every Guard)
-/

namespace ZedVerify.W92.Arm64LdpStpPairAliasingSound

/-! ============================================================================
    Part 1: AArch64 Registers, Byte-Addressable Memory, & Non-Aliasing Algebra
    ============================================================================ -/

/-- 64-bit architectural word (GPR or 64-bit FP/SIMD `D` register value). -/
abbrev Word64 := BitVec 64

/-- Architectural byte value. -/
abbrev Byte := BitVec 8

/-- 5-bit AArch64 register index (`0..31`).
    In data positions, index `31` is `XZR` (reads 0, ignores writes).
    In base-register positions, index `31` is `SP`.
    In FP positions (`D0..D31`), index `31` is a regular register `D31`. -/
abbrev Reg := Fin 32

def REG_X0  : Reg := ⟨0,  by decide⟩
def REG_X1  : Reg := ⟨1,  by decide⟩
def REG_X2  : Reg := ⟨2,  by decide⟩
def REG_X3  : Reg := ⟨3,  by decide⟩
def REG_X4  : Reg := ⟨4,  by decide⟩
def REG_X5  : Reg := ⟨5,  by decide⟩
def REG_X19 : Reg := ⟨19, by decide⟩
def REG_X20 : Reg := ⟨20, by decide⟩
def REG_FP  : Reg := ⟨29, by decide⟩
def REG_LR  : Reg := ⟨30, by decide⟩
def REG_SP  : Reg := ⟨31, by decide⟩
def REG_XZR : Reg := ⟨31, by decide⟩

/-- Byte-addressable memory map indexed by unbounded integer byte addresses. -/
abbrev Mem := Int → Byte

/-- Extract byte `k` (little-endian, `0 ≤ k < 8`) from a 64-bit word. -/
def wordByte (w : Word64) (k : Nat) : Byte :=
  BitVec.extractLsb' (k * 8) 8 w

/-- Reassemble a 64-bit word from 8 little-endian bytes. -/
def packBytes (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word64 :=
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

/-- Roundtrip: extracting the 8 little-endian bytes of `w` and repacking recovers `w`. -/
theorem packBytes_wordByte (w : Word64) :
    packBytes
      (wordByte w 0) (wordByte w 1) (wordByte w 2) (wordByte w 3)
      (wordByte w 4) (wordByte w 5) (wordByte w 6) (wordByte w 7) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  unfold packBytes wordByte
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have ha : i - 8 < 8 := by omega
      have hb : 8 + (i - 8) = i := by omega
      simp [h0, ha, hb]
    · by_cases h2 : i < 24
      · have ha : ¬ (i - 8 < 8) := by omega
        have hb : i - 8 - 8 < 8 := by omega
        have hc : 16 + (i - 8 - 8) = i := by omega
        simp [h0, ha, hb, hc]
      · by_cases h3 : i < 32
        · have ha : ¬ (i - 8 < 8) := by omega
          have hb : ¬ (i - 8 - 8 < 8) := by omega
          have hc : i - 8 - 8 - 8 < 8 := by omega
          have hd : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [h0, ha, hb, hc, hd]
        · by_cases h4 : i < 40
          · have ha : ¬ (i - 8 < 8) := by omega
            have hb : ¬ (i - 8 - 8 < 8) := by omega
            have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hd : i - 8 - 8 - 8 - 8 < 8 := by omega
            have he : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [h0, ha, hb, hc, hd, he]
          · by_cases h5 : i < 48
            · have ha : ¬ (i - 8 < 8) := by omega
              have hb : ¬ (i - 8 - 8 < 8) := by omega
              have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
              have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
              have he : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              have hf : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [h0, ha, hb, hc, hd, he, hf]
            · by_cases h6 : i < 56
              · have ha : ¬ (i - 8 < 8) := by omega
                have hb : ¬ (i - 8 - 8 < 8) := by omega
                have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have he : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hf : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hg : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h0, ha, hb, hc, hd, he, hf, hg]
              · by_cases h7 : i < 64
                · have ha : ¬ (i - 8 < 8) := by omega
                  have hb : ¬ (i - 8 - 8 < 8) := by omega
                  have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
                  have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                  have he : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                  have hf : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                  have hg : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                  have hh : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                  simp [h0, ha, hb, hc, hd, he, hf, hg, hh]
                · have ha : ¬ (i - 8 < 8) := by omega
                  have hb : ¬ (i - 8 - 8 < 8) := by omega
                  have hc : ¬ (i - 8 - 8 - 8 < 8) := by omega
                  have hd : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                  have he : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                  have hf : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                  have hg : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                  have hge : w.getLsbD i = false := BitVec.getLsbD_of_ge w i (by omega)
                  simp [h0, ha, hb, hc, hd, he, hf, hg, hge]

/-- Load 8 consecutive little-endian bytes starting at address `a`. -/
def load64 (m : Mem) (a : Int) : Word64 :=
  packBytes
    (m a) (m (a + 1)) (m (a + 2)) (m (a + 3))
    (m (a + 4)) (m (a + 5)) (m (a + 6)) (m (a + 7))

/-- Store 8 consecutive little-endian bytes starting at address `a`. -/
def store64 (m : Mem) (a : Int) (v : Word64) : Mem :=
  fun x =>
    if a ≤ x ∧ x < a + 8 then
      wordByte v (Int.toNat (x - a))
    else
      m x

/-- Byte-level membership predicate: address `x` lies in half-open interval `[a, a + sz)`. -/
def inRange (x a : Int) (sz : Nat) : Prop :=
  a ≤ x ∧ x < a + (sz : Int)

instance (x a : Int) (sz : Nat) : Decidable (inRange x a sz) := by
  unfold inRange
  infer_instance

/-- Two half-open byte intervals `[a1, a1 + sz1)` and `[a2, a2 + sz2)` are non-aliasing (disjoint). -/
def disjointRanges (a1 : Int) (sz1 : Nat) (a2 : Int) (sz2 : Nat) : Prop :=
  a1 + (sz1 : Int) ≤ a2 ∨ a2 + (sz2 : Int) ≤ a1

instance (a1 : Int) (sz1 : Nat) (a2 : Int) (sz2 : Nat) :
    Decidable (disjointRanges a1 sz1 a2 sz2) := by
  unfold disjointRanges
  infer_instance

theorem disjointRanges_symm {a1 a2 : Int} {sz1 sz2 : Nat}
    (h : disjointRanges a1 sz1 a2 sz2) : disjointRanges a2 sz2 a1 sz1 := by
  unfold disjointRanges at *
  omega

theorem disjointRanges_not_both_in {a1 a2 x : Int} {sz1 sz2 : Nat}
    (h : disjointRanges a1 sz1 a2 sz2) (h1 : inRange x a1 sz1) (h2 : inRange x a2 sz2) : False := by
  unfold disjointRanges inRange at *
  omega

/-- Adjacent 8-byte slots `[a, a+8)` and `[a+8, a+16)` are strictly non-aliasing. -/
theorem adjacent_slots_disjoint (a : Int) : disjointRanges a 8 (a + 8) 8 := by
  left
  omega

/-- Reversed adjacent 8-byte slots `[a+8, a+16)` and `[a, a+8)` are strictly non-aliasing. -/
theorem adjacent_slots_disjoint_rev (a : Int) : disjointRanges (a + 8) 8 a 8 :=
  disjointRanges_symm (adjacent_slots_disjoint a)

/-- Read-after-write at the exact same address recovers the stored 64-bit word. -/
theorem load64_store64_same (m : Mem) (a : Int) (v : Word64) :
    load64 (store64 m a v) a = v := by
  unfold load64 store64
  have h0 : a ≤ a ∧ a < a + 8 := by omega
  have h1 : a ≤ a + 1 ∧ a + 1 < a + 8 := by omega
  have h2 : a ≤ a + 2 ∧ a + 2 < a + 8 := by omega
  have h3 : a ≤ a + 3 ∧ a + 3 < a + 8 := by omega
  have h4 : a ≤ a + 4 ∧ a + 4 < a + 8 := by omega
  have h5 : a ≤ a + 5 ∧ a + 5 < a + 8 := by omega
  have h6 : a ≤ a + 6 ∧ a + 6 < a + 8 := by omega
  have h7 : a ≤ a + 7 ∧ a + 7 < a + 8 := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, and_self, ↓reduceIte]
  have e0 : Int.toNat (a - a) = 0 := by omega
  have e1 : Int.toNat (a + 1 - a) = 1 := by omega
  have e2 : Int.toNat (a + 2 - a) = 2 := by omega
  have e3 : Int.toNat (a + 3 - a) = 3 := by omega
  have e4 : Int.toNat (a + 4 - a) = 4 := by omega
  have e5 : Int.toNat (a + 5 - a) = 5 := by omega
  have e6 : Int.toNat (a + 6 - a) = 6 := by omega
  have e7 : Int.toNat (a + 7 - a) = 7 := by omega
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  exact packBytes_wordByte v

/-- Read-after-write to a non-aliasing 8-byte slot leaves the read unaffected. -/
theorem load64_store64_disjoint (m : Mem) (a1 a2 : Int) (v : Word64)
    (hdisj : disjointRanges a1 8 a2 8) :
    load64 (store64 m a1 v) a2 = load64 m a2 := by
  unfold load64 store64 disjointRanges at *
  have n0 : ¬ (a1 ≤ a2 ∧ a2 < a1 + 8) := by omega
  have n1 : ¬ (a1 ≤ a2 + 1 ∧ a2 + 1 < a1 + 8) := by omega
  have n2 : ¬ (a1 ≤ a2 + 2 ∧ a2 + 2 < a1 + 8) := by omega
  have n3 : ¬ (a1 ≤ a2 + 3 ∧ a2 + 3 < a1 + 8) := by omega
  have n4 : ¬ (a1 ≤ a2 + 4 ∧ a2 + 4 < a1 + 8) := by omega
  have n5 : ¬ (a1 ≤ a2 + 5 ∧ a2 + 5 < a1 + 8) := by omega
  have n6 : ¬ (a1 ≤ a2 + 6 ∧ a2 + 6 < a1 + 8) := by omega
  have n7 : ¬ (a1 ≤ a2 + 7 ∧ a2 + 7 < a1 + 8) := by omega
  simp only [n0, n1, n2, n3, n4, n5, n6, n7, ↓reduceIte]

/-- Two 64-bit stores to non-aliasing 8-byte slots commute on memory. -/
theorem store64_comm_disjoint (m : Mem) (a1 a2 : Int) (v1 v2 : Word64)
    (hdisj : disjointRanges a1 8 a2 8) :
    store64 (store64 m a1 v1) a2 v2 = store64 (store64 m a2 v2) a1 v1 := by
  funext x
  unfold store64 disjointRanges at *
  by_cases h1 : a1 ≤ x ∧ x < a1 + 8
  · have h2 : ¬ (a2 ≤ x ∧ x < a2 + 8) := by omega
    simp [h1, h2]
  · by_cases h2 : a2 ≤ x ∧ x < a2 + 8
    · simp [h1, h2]
    · simp [h1, h2]

/-- Two 64-bit stores to adjacent slots `a` and `a + 8` commute on memory. -/
theorem store64_adjacent_comm (m : Mem) (a : Int) (v1 v2 : Word64) :
    store64 (store64 m (a + 8) v2) a v1 = store64 (store64 m a v1) (a + 8) v2 :=
  store64_comm_disjoint m (a + 8) a v2 v1 (adjacent_slots_disjoint_rev a)

/-- Architectural machine state: 31 GPRs (index 31 ignored), 32 FP `D` registers,
    stack pointer `sp`, and byte-addressable memory `mem`. -/
structure MachineState where
  gpr : Reg → Word64
  fpr : Reg → Word64
  sp  : Int
  mem : Mem

/-- Read GPR (`XZR` always reads 0). -/
def readGpr (s : MachineState) (r : Reg) : Word64 :=
  if r = REG_XZR then 0 else s.gpr r

/-- Write GPR (`XZR` writes are discarded). -/
def writeGpr (s : MachineState) (r : Reg) (v : Word64) : MachineState :=
  if r = REG_XZR then s
  else { s with gpr := fun x => if x = r then v else s.gpr x }

/-- Read 64-bit FP/SIMD register `D0..D31`. -/
def readFpr (s : MachineState) (r : Reg) : Word64 :=
  s.fpr r

/-- Write 64-bit FP/SIMD register `D0..D31`. -/
def writeFpr (s : MachineState) (r : Reg) (v : Word64) : MachineState :=
  { s with fpr := fun x => if x = r then v else s.fpr x }

/-- Read base address register (`SP` when `rn = 31`, otherwise zero-extended `Xn`). -/
def readBase (s : MachineState) (rn : Reg) : Int :=
  if rn = REG_SP then s.sp else Int.ofNat (s.gpr rn).toNat

/-- 16-byte stack pointer alignment invariant (AAPCS64). -/
def spAligned (sp : Int) : Prop := sp % 16 = 0

theorem spAligned_sub_16 {sp imm : Int} (hsp : spAligned sp) (himm : imm % 16 = 0) :
    spAligned (sp - imm) := by
  unfold spAligned at *
  omega

theorem spAligned_add_16 {sp imm : Int} (hsp : spAligned sp) (himm : imm % 16 = 0) :
    spAligned (sp + imm) := by
  unfold spAligned at *
  omega

theorem readGpr_writeGpr_ne (s : MachineState) (r1 r2 : Reg) (v : Word64) (hne : r1 ≠ r2) :
    readGpr (writeGpr s r1 v) r2 = readGpr s r2 := by
  unfold readGpr writeGpr
  by_cases h1 : r1 = REG_XZR
  · simp [h1]
  · by_cases h2 : r2 = REG_XZR
    · simp [h2]
    · have hne' : r2 ≠ r1 := Ne.symm hne
      simp [h1, h2, hne']

theorem readBase_writeGpr_ne (s : MachineState) (r rn : Reg) (v : Word64) (hne : r ≠ rn) :
    readBase (writeGpr s r v) rn = readBase s rn := by
  unfold readBase writeGpr
  by_cases h1 : r = REG_XZR
  · simp [h1]
  · by_cases h2 : rn = REG_SP
    · simp [h1, h2]
    · have hne' : rn ≠ r := Ne.symm hne
      simp [h1, h2, hne']

theorem readBase_writeFpr (s : MachineState) (d rn : Reg) (v : Word64) :
    readBase (writeFpr s d v) rn = readBase s rn := by
  unfold readBase writeFpr
  rfl

theorem writeGpr_comm (s : MachineState) (r1 r2 : Reg) (v1 v2 : Word64) (hne : r1 ≠ r2) :
    writeGpr (writeGpr s r1 v1) r2 v2 = writeGpr (writeGpr s r2 v2) r1 v1 := by
  unfold writeGpr
  by_cases h1 : r1 = REG_XZR
  · simp [h1]
  · by_cases h2 : r2 = REG_XZR
    · simp [h2]
    · simp only [h1, h2, ↓reduceIte]
      cases s
      simp only [MachineState.mk.injEq, and_true]
      funext x
      by_cases hx1 : x = r1
      · subst hx1; simp [hne]
      · by_cases hx2 : x = r2
        · subst hx2; simp [Ne.symm hne]
        · simp [hx1, hx2]

theorem writeFpr_comm (s : MachineState) (d1 d2 : Reg) (v1 v2 : Word64) (hne : d1 ≠ d2) :
    writeFpr (writeFpr s d1 v1) d2 v2 = writeFpr (writeFpr s d2 v2) d1 v1 := by
  unfold writeFpr
  cases s
  simp only [MachineState.mk.injEq, and_true, true_and]
  funext x
  by_cases hx1 : x = d1
  · subst hx1; simp [hne]
  · by_cases hx2 : x = d2
    · subst hx2; simp [Ne.symm hne]
    · simp [hx1, hx2]

/-! ============================================================================
    Part 2: Memory Ordering Attributes, Event Traces, Coherence & Barriers
    ============================================================================ -/

/-- ARMv8-A memory ordering classification for load/store instructions. -/
inductive MemOrder where
  | normal    -- Normal non-atomic access (eligible for LDP/STP pairing)
  | acquire   -- Load-acquire (`LDAR`): blocks reordering of subsequent accesses before it
  | release   -- Store-release (`STLR`): blocks reordering of prior accesses after it
  | volatile  -- Device / volatile memory access: strictly ordered
  deriving DecidableEq, Repr

/-- ARMv8-A architectural synchronization and constant-time barrier kinds. -/
inductive BarrierKind where
  | dmb       -- Data Memory Barrier (`DMB ISH` / `DMB SY`)
  | dsb       -- Data Synchronization Barrier (`DSB`)
  | isb       -- Instruction Synchronization Barrier (`ISB`)
  | dit       -- Data Independent Timing (`MSR DIT`, `@cryptosafe` marker)
  deriving DecidableEq, Repr

/-- Observable memory-subsystem event emitted during instruction execution. -/
inductive MemEvent where
  | read    (addr : Int) (size : Nat) (val : Word64) (ord : MemOrder)
  | write   (addr : Int) (size : Nat) (val : Word64) (ord : MemOrder)
  | barrier (kind : BarrierKind)
  deriving DecidableEq, Repr

/-- Two memory events are non-aliasing and reorderable under ARMv8-A normal memory
    ordering iff both are `normal` accesses to strictly disjoint byte intervals. -/
def memEventDisjoint (e1 e2 : MemEvent) : Prop :=
  match e1, e2 with
  | .read a1 sz1 _ .normal,  .read a2 sz2 _ .normal  => disjointRanges a1 sz1 a2 sz2
  | .read a1 sz1 _ .normal,  .write a2 sz2 _ .normal => disjointRanges a1 sz1 a2 sz2
  | .write a1 sz1 _ .normal, .read a2 sz2 _ .normal  => disjointRanges a1 sz1 a2 sz2
  | .write a1 sz1 _ .normal, .write a2 sz2 _ .normal => disjointRanges a1 sz1 a2 sz2
  | _, _ => False

/-- ARMv8-A memory-ordering equivalence on observable memory event traces:
    the reflexive, symmetric, transitive, congruence closure of swapping two adjacent
    `normal` events whose byte ranges are strictly disjoint (non-aliasing). -/
inductive MemOrderEquiv : List MemEvent → List MemEvent → Prop where
  | refl (t : List MemEvent) : MemOrderEquiv t t
  | swap (e1 e2 : MemEvent) (rest : List MemEvent) :
      memEventDisjoint e1 e2 →
      MemOrderEquiv (e1 :: e2 :: rest) (e2 :: e1 :: rest)
  | cons (e : MemEvent) {t1 t2 : List MemEvent} :
      MemOrderEquiv t1 t2 →
      MemOrderEquiv (e :: t1) (e :: t2)
  | trans {t1 t2 t3 : List MemEvent} :
      MemOrderEquiv t1 t2 →
      MemOrderEquiv t2 t3 →
      MemOrderEquiv t1 t3

theorem memOrderEquiv_append_right {t1 t2 : List MemEvent} (h : MemOrderEquiv t1 t2)
    (suf : List MemEvent) : MemOrderEquiv (t1 ++ suf) (t2 ++ suf) := by
  induction h with
  | refl t => exact .refl (t ++ suf)
  | swap e1 e2 rest hdisj => exact .swap e1 e2 (rest ++ suf) hdisj
  | cons e _ ih => exact .cons e ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem memOrderEquiv_append_left (pre : List MemEvent) {t1 t2 : List MemEvent}
    (h : MemOrderEquiv t1 t2) : MemOrderEquiv (pre ++ t1) (pre ++ t2) := by
  induction pre with
  | nil => exact h
  | cons e rest ih => exact .cons e ih

theorem memOrderEquiv_append {a1 a2 b1 b2 : List MemEvent}
    (ha : MemOrderEquiv a1 a2) (hb : MemOrderEquiv b1 b2) :
    MemOrderEquiv (a1 ++ b1) (a2 ++ b2) :=
  .trans (memOrderEquiv_append_right ha b1) (memOrderEquiv_append_left a2 hb)

/-- Predicate: does event `e` touch byte address `x`, or act as a memory barrier? -/
def touchesByteOrBarrier (x : Int) (e : MemEvent) : Bool :=
  match e with
  | .read a sz _ _  => decide (inRange x a sz)
  | .write a sz _ _ => decide (inRange x a sz)
  | .barrier _      => true

/-- Per-byte coherence projection: extracts all events touching byte `x` plus all barriers. -/
def projectByte (x : Int) (t : List MemEvent) : List MemEvent :=
  t.filter (touchesByteOrBarrier x)

/-- Predicate: is `e` an ordered event (barrier, acquire, release, or volatile)? -/
def isOrderedEvent (e : MemEvent) : Bool :=
  match e with
  | .read _ _ _ .normal  => false
  | .write _ _ _ .normal => false
  | _                    => true

/-- Extracts the exact sequence of all barriers and acquire/release/volatile events. -/
def projectOrdered (t : List MemEvent) : List MemEvent :=
  t.filter isOrderedEvent

/-- Two `memEventDisjoint` events cannot both touch the same byte `x`. -/
theorem memEventDisjoint_not_both_touch {e1 e2 : MemEvent} (h : memEventDisjoint e1 e2) (x : Int) :
    ¬ (touchesByteOrBarrier x e1 = true ∧ touchesByteOrBarrier x e2 = true) := by
  intro ⟨h1, h2⟩
  cases e1 with
  | barrier _ => exact h
  | read a1 sz1 v1 o1 =>
    cases o1 <;> try exact h
    cases e2 with
    | barrier _ => exact h
    | read a2 sz2 v2 o2 =>
      cases o2 <;> try exact h
      simp only [touchesByteOrBarrier, decide_eq_true_eq] at h1 h2
      exact disjointRanges_not_both_in h h1 h2
    | write a2 sz2 v2 o2 =>
      cases o2 <;> try exact h
      simp only [touchesByteOrBarrier, decide_eq_true_eq] at h1 h2
      exact disjointRanges_not_both_in h h1 h2
  | write a1 sz1 v1 o1 =>
    cases o1 <;> try exact h
    cases e2 with
    | barrier _ => exact h
    | read a2 sz2 v2 o2 =>
      cases o2 <;> try exact h
      simp only [touchesByteOrBarrier, decide_eq_true_eq] at h1 h2
      exact disjointRanges_not_both_in h h1 h2
    | write a2 sz2 v2 o2 =>
      cases o2 <;> try exact h
      simp only [touchesByteOrBarrier, decide_eq_true_eq] at h1 h2
      exact disjointRanges_not_both_in h h1 h2

/-- Fundamental Coherence Theorem (Po-loc Preservation):
    `MemOrderEquiv` preserves the exact sequence of reads, writes, and barriers
    touching EVERY byte address `x` (preserving RAW, WAR, WAW, and barrier ordering). -/
theorem memOrderEquiv_preserves_byte_coherence {t1 t2 : List MemEvent}
    (h : MemOrderEquiv t1 t2) (x : Int) :
    projectByte x t1 = projectByte x t2 := by
  induction h with
  | refl _ => rfl
  | swap e1 e2 rest hdisj =>
    have hnot := memEventDisjoint_not_both_touch hdisj x
    unfold projectByte
    cases hb1 : touchesByteOrBarrier x e1 <;> cases hb2 : touchesByteOrBarrier x e2
    · simp [List.filter, hb1, hb2]
    · simp [List.filter, hb1, hb2]
    · simp [List.filter, hb1, hb2]
    · exfalso; exact hnot ⟨hb1, hb2⟩
  | cons e _ ih =>
    unfold projectByte at *
    cases hb : touchesByteOrBarrier x e <;> simp [List.filter, hb, ih]
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-- Fundamental Barrier & Acquire/Release/Volatile Ordering Theorem:
    `MemOrderEquiv` preserves the exact sequence of all barriers and ordered accesses. -/
theorem memOrderEquiv_preserves_ordered_events {t1 t2 : List MemEvent}
    (h : MemOrderEquiv t1 t2) :
    projectOrdered t1 = projectOrdered t2 := by
  induction h with
  | refl _ => rfl
  | swap e1 e2 rest hdisj =>
    have ho1 : isOrderedEvent e1 = false := by
      cases e1 with
      | barrier _ => exact False.elim hdisj
      | read _ _ _ o => cases o <;> first | rfl | exact False.elim hdisj
      | write _ _ _ o => cases o <;> first | rfl | exact False.elim hdisj
    have ho2 : isOrderedEvent e2 = false := by
      cases e1 with
      | barrier _ => exact False.elim hdisj
      | read _ _ _ o1 =>
        cases o1 <;> try exact False.elim hdisj
        cases e2 with
        | barrier _ => exact False.elim hdisj
        | read _ _ _ o2 => cases o2 <;> first | rfl | exact False.elim hdisj
        | write _ _ _ o2 => cases o2 <;> first | rfl | exact False.elim hdisj
      | write _ _ _ o1 =>
        cases o1 <;> try exact False.elim hdisj
        cases e2 with
        | barrier _ => exact False.elim hdisj
        | read _ _ _ o2 => cases o2 <;> first | rfl | exact False.elim hdisj
        | write _ _ _ o2 => cases o2 <;> first | rfl | exact False.elim hdisj
    unfold projectOrdered
    simp [List.filter, ho1, ho2]
  | cons e _ ih =>
    unfold projectOrdered at *
    cases ho : isOrderedEvent e <;> simp [List.filter, ho, ih]
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-! ============================================================================
    Part 3: AArch64 Instruction Set & Operational Semantics
    ============================================================================ -/

/-- Modeled subset of AArch64 instructions covering 64-bit GPR/FP loads & stores,
    fused `LDP`/`STP` pairs, `SP` pre/post-indexed writeback pairs, pure non-flag-setting
    ALU/move ops eligible for 1-slot window hopping, and memory/DIT barriers. -/
inductive Inst where
  | ldr     (rt rn : Reg) (imm : Int) (ord : MemOrder)
  | str     (rt rn : Reg) (imm : Int) (ord : MemOrder)
  | ldrD    (dt rn : Reg) (imm : Int) (ord : MemOrder)
  | strD    (dt rn : Reg) (imm : Int) (ord : MemOrder)
  | ldp     (rt1 rt2 rn : Reg) (imm : Int)
  | stp     (rt1 rt2 rn : Reg) (imm : Int)
  | ldpD    (dt1 dt2 rn : Reg) (imm : Int)
  | stpD    (dt1 dt2 rn : Reg) (imm : Int)
  | stpPre  (rt1 rt2 : Reg) (imm : Int)
  | ldpPost (rt1 rt2 : Reg) (imm : Int)
  | addImm  (rd rn : Reg) (imm : Int)
  | subImm  (rd rn : Reg) (imm : Int)
  | addReg  (rd rn rm : Reg)
  | subReg  (rd rn rm : Reg)
  | andReg  (rd rn rm : Reg)
  | orrReg  (rd rn rm : Reg)
  | eorReg  (rd rn rm : Reg)
  | mulReg  (rd rn rm : Reg)
  | negReg  (rd rm : Reg)
  | movImm  (rd : Reg) (imm : Word64)
  | barrier (kind : BarrierKind)
  deriving DecidableEq, Repr

/-- Single-instruction architectural state transition. -/
def stepState (i : Inst) (s : MachineState) : MachineState :=
  match i with
  | .ldr rt rn imm _ =>
      let addr := readBase s rn + imm
      writeGpr s rt (load64 s.mem addr)
  | .str rt rn imm _ =>
      let addr := readBase s rn + imm
      { s with mem := store64 s.mem addr (readGpr s rt) }
  | .ldrD dt rn imm _ =>
      let addr := readBase s rn + imm
      writeFpr s dt (load64 s.mem addr)
  | .strD dt rn imm _ =>
      let addr := readBase s rn + imm
      { s with mem := store64 s.mem addr (readFpr s dt) }
  | .ldp rt1 rt2 rn imm =>
      let addr := readBase s rn + imm
      let v1 := load64 s.mem addr
      let v2 := load64 s.mem (addr + 8)
      writeGpr (writeGpr s rt1 v1) rt2 v2
  | .stp rt1 rt2 rn imm =>
      let addr := readBase s rn + imm
      let m1 := store64 s.mem addr (readGpr s rt1)
      let m2 := store64 m1 (addr + 8) (readGpr s rt2)
      { s with mem := m2 }
  | .ldpD dt1 dt2 rn imm =>
      let addr := readBase s rn + imm
      let v1 := load64 s.mem addr
      let v2 := load64 s.mem (addr + 8)
      writeFpr (writeFpr s dt1 v1) dt2 v2
  | .stpD dt1 dt2 rn imm =>
      let addr := readBase s rn + imm
      let m1 := store64 s.mem addr (readFpr s dt1)
      let m2 := store64 m1 (addr + 8) (readFpr s dt2)
      { s with mem := m2 }
  | .stpPre rt1 rt2 imm =>
      let newSp := s.sp + imm
      let m1 := store64 s.mem newSp (readGpr s rt1)
      let m2 := store64 m1 (newSp + 8) (readGpr s rt2)
      { s with sp := newSp, mem := m2 }
  | .ldpPost rt1 rt2 imm =>
      let addr := s.sp
      let v1 := load64 s.mem addr
      let v2 := load64 s.mem (addr + 8)
      let s1 := writeGpr (writeGpr s rt1 v1) rt2 v2
      { s1 with sp := addr + imm }
  | .addImm rd rn imm =>
      if rd = REG_SP ∧ rn = REG_SP then
        { s with sp := s.sp + imm }
      else
        writeGpr s rd (readGpr s rn + BitVec.ofInt 64 imm)
  | .subImm rd rn imm =>
      if rd = REG_SP ∧ rn = REG_SP then
        { s with sp := s.sp - imm }
      else
        writeGpr s rd (readGpr s rn - BitVec.ofInt 64 imm)
  | .addReg rd rn rm =>
      writeGpr s rd (readGpr s rn + readGpr s rm)
  | .subReg rd rn rm =>
      writeGpr s rd (readGpr s rn - readGpr s rm)
  | .andReg rd rn rm =>
      writeGpr s rd (readGpr s rn &&& readGpr s rm)
  | .orrReg rd rn rm =>
      writeGpr s rd (readGpr s rn ||| readGpr s rm)
  | .eorReg rd rn rm =>
      writeGpr s rd (readGpr s rn ^^^ readGpr s rm)
  | .mulReg rd rn rm =>
      writeGpr s rd (readGpr s rn * readGpr s rm)
  | .negReg rd rm =>
      writeGpr s rd (0 - readGpr s rm)
  | .movImm rd imm =>
      writeGpr s rd imm
  | .barrier _ => s

/-- Observable memory-subsystem events emitted by a single instruction.
    Per ARMv8-A (DDI 0487), `LDP`/`STP` emits two 64-bit single-copy atomic normal accesses. -/
def stepEvents (i : Inst) (s : MachineState) : List MemEvent :=
  match i with
  | .ldr _ rn imm ord =>
      let addr := readBase s rn + imm
      [.read addr 8 (load64 s.mem addr) ord]
  | .str rt rn imm ord =>
      let addr := readBase s rn + imm
      [.write addr 8 (readGpr s rt) ord]
  | .ldrD _ rn imm ord =>
      let addr := readBase s rn + imm
      [.read addr 8 (load64 s.mem addr) ord]
  | .strD dt rn imm ord =>
      let addr := readBase s rn + imm
      [.write addr 8 (readFpr s dt) ord]
  | .ldp _ _ rn imm =>
      let addr := readBase s rn + imm
      [.read addr 8 (load64 s.mem addr) .normal,
       .read (addr + 8) 8 (load64 s.mem (addr + 8)) .normal]
  | .stp rt1 rt2 rn imm =>
      let addr := readBase s rn + imm
      [.write addr 8 (readGpr s rt1) .normal,
       .write (addr + 8) 8 (readGpr s rt2) .normal]
  | .ldpD _ _ rn imm =>
      let addr := readBase s rn + imm
      [.read addr 8 (load64 s.mem addr) .normal,
       .read (addr + 8) 8 (load64 s.mem (addr + 8)) .normal]
  | .stpD dt1 dt2 rn imm =>
      let addr := readBase s rn + imm
      [.write addr 8 (readFpr s dt1) .normal,
       .write (addr + 8) 8 (readFpr s dt2) .normal]
  | .stpPre rt1 rt2 imm =>
      let newSp := s.sp + imm
      [.write newSp 8 (readGpr s rt1) .normal,
       .write (newSp + 8) 8 (readGpr s rt2) .normal]
  | .ldpPost _ _ _ =>
      let addr := s.sp
      [.read addr 8 (load64 s.mem addr) .normal,
       .read (addr + 8) 8 (load64 s.mem (addr + 8)) .normal]
  | .barrier kind => [.barrier kind]
  | _ => []

/-- Multi-instruction program execution returning `(finalState, eventTrace)`. -/
def execProg : List Inst → MachineState → MachineState × List MemEvent
  | [], s => (s, [])
  | i :: rest, s =>
      let s1 := stepState i s
      let e1 := stepEvents i s
      let (s2, e2) := execProg rest s1
      (s2, e1 ++ e2)

theorem execProg_nil (s : MachineState) : execProg [] s = (s, []) := rfl

theorem execProg_cons (i : Inst) (rest : List Inst) (s : MachineState) :
    execProg (i :: rest) s =
      ((execProg rest (stepState i s)).1, stepEvents i s ++ (execProg rest (stepState i s)).2) := by
  simp [execProg]

theorem execProg_append (p1 p2 : List Inst) (s : MachineState) :
    execProg (p1 ++ p2) s =
      ((execProg p2 (execProg p1 s).1).1,
       (execProg p1 s).2 ++ (execProg p2 (execProg p1 s).1).2) := by
  induction p1 generalizing s with
  | nil => simp [execProg]
  | cons i rest ih =>
    simp only [List.cons_append, execProg_cons, ih, List.append_assoc]

/-! ============================================================================
    Part 4: Pairing Eligibility, SP Writeback, 1-Slot ALU Hopping & Sweep Pass
    ============================================================================ -/

/-- Exact ARMv8-A 7-bit signed scaled immediate range for 64-bit `LDP`/`STP`:
    `[-512, 504]` in steps of `8` bytes (`LDP_STP_LIM[#min] = -512`, `#max = 504`). -/
def validPairImm64 (imm : Int) : Bool :=
  decide (imm % 8 = 0 ∧ -512 ≤ imm ∧ imm ≤ 504)

/-- Maximum 16-byte aligned frame size for `STP_PRE` / `LDP_POST` writeback fusion. -/
def validSpFrameImm (imm : Int) : Bool :=
  decide (0 < imm ∧ imm ≤ 504 ∧ imm % 16 = 0)

/-- Mirrors `PairRejectReason` in `arm64_opt_ldp_stp_pair_helpers.zed`. -/
inductive PairRejectReason where
  | notPairable
  | nonNormalOrder
  | differentKind
  | differentBase
  | nonContiguous
  | unaligned
  | outOfRange
  | baseClobber
  | duplicateLoadTarget
  | writebackHazard
  deriving DecidableEq, Repr

/-- Result of checking whether two instructions can be fused into `LDP`/`STP`. -/
inductive PairCheckResult where
  | ok (fused : Inst)
  | reject (reason : PairRejectReason)
  deriving DecidableEq, Repr

/-- Helper to validate base immediate alignment & range for 64-bit pair instructions. -/
def checkPairImm (bimm : Int) : Option PairRejectReason :=
  if bimm % 8 ≠ 0 then some .unaligned
  else if bimm < -512 ∨ bimm > 504 then some .outOfRange
  else none

/-- Mirrors `check_adj_pair_insts` in `arm64_opt_ldp_stp_pair_helpers.zed`, extended
    with explicit `MemOrder` guards so acquire/release/volatile accesses are never fused. -/
def checkAdjPair (i0 i1 : Inst) (fuseFp : Bool) : PairCheckResult :=
  match i0, i1 with
  | .ldr rt0 rn0 imm0 o0, .ldr rt1 rn1 imm1 o1 =>
      if o0 ≠ .normal ∨ o1 ≠ .normal then .reject .nonNormalOrder
      else if rn0 ≠ rn1 then .reject .differentBase
      else if imm1 = imm0 + 8 then
        match checkPairImm imm0 with
        | some r => .reject r
        | none =>
            if rt0 = rn0 ∨ rt1 = rn0 then .reject .baseClobber
            else if rt0 = rt1 then .reject .duplicateLoadTarget
            else .ok (.ldp rt0 rt1 rn0 imm0)
      else if imm0 = imm1 + 8 then
        match checkPairImm imm1 with
        | some r => .reject r
        | none =>
            if rt0 = rn0 ∨ rt1 = rn0 then .reject .baseClobber
            else if rt0 = rt1 then .reject .duplicateLoadTarget
            else .ok (.ldp rt1 rt0 rn0 imm1)
      else .reject .nonContiguous
  | .str rt0 rn0 imm0 o0, .str rt1 rn1 imm1 o1 =>
      if o0 ≠ .normal ∨ o1 ≠ .normal then .reject .nonNormalOrder
      else if rn0 ≠ rn1 then .reject .differentBase
      else if imm1 = imm0 + 8 then
        match checkPairImm imm0 with
        | some r => .reject r
        | none => .ok (.stp rt0 rt1 rn0 imm0)
      else if imm0 = imm1 + 8 then
        match checkPairImm imm1 with
        | some r => .reject r
        | none => .ok (.stp rt1 rt0 rn0 imm1)
      else .reject .nonContiguous
  | .ldrD dt0 rn0 imm0 o0, .ldrD dt1 rn1 imm1 o1 =>
      if !fuseFp then .reject .notPairable
      else if o0 ≠ .normal ∨ o1 ≠ .normal then .reject .nonNormalOrder
      else if rn0 ≠ rn1 then .reject .differentBase
      else if imm1 = imm0 + 8 then
        match checkPairImm imm0 with
        | some r => .reject r
        | none =>
            if dt0 = dt1 then .reject .duplicateLoadTarget
            else .ok (.ldpD dt0 dt1 rn0 imm0)
      else if imm0 = imm1 + 8 then
        match checkPairImm imm1 with
        | some r => .reject r
        | none =>
            if dt0 = dt1 then .reject .duplicateLoadTarget
            else .ok (.ldpD dt1 dt0 rn0 imm1)
      else .reject .nonContiguous
  | .strD dt0 rn0 imm0 o0, .strD dt1 rn1 imm1 o1 =>
      if !fuseFp then .reject .notPairable
      else if o0 ≠ .normal ∨ o1 ≠ .normal then .reject .nonNormalOrder
      else if rn0 ≠ rn1 then .reject .differentBase
      else if imm1 = imm0 + 8 then
        match checkPairImm imm0 with
        | some r => .reject r
        | none => .ok (.stpD dt0 dt1 rn0 imm0)
      else if imm0 = imm1 + 8 then
        match checkPairImm imm1 with
        | some r => .reject r
        | none => .ok (.stpD dt1 dt0 rn0 imm1)
      else .reject .nonContiguous
  | .ldr _ _ _ _, .str _ _ _ _ | .str _ _ _ _, .ldr _ _ _ _
  | .ldr _ _ _ _, .ldrD _ _ _ _ | .ldrD _ _ _ _, .ldr _ _ _ _
  | .ldr _ _ _ _, .strD _ _ _ _ | .strD _ _ _ _, .ldr _ _ _ _
  | .str _ _ _ _, .ldrD _ _ _ _ | .ldrD _ _ _ _, .str _ _ _ _
  | .str _ _ _ _, .strD _ _ _ _ | .strD _ _ _ _, .str _ _ _ _
  | .ldrD _ _ _ _, .strD _ _ _ _ | .strD _ _ _ _, .ldrD _ _ _ _ =>
      .reject .differentKind
  | _, _ => .reject .notPairable

/-- Mirrors `check_sp_writeback_pair` in `arm64_opt_ldp_stp_pair_helpers.zed`. -/
def checkSpWritebackPair (i0 i1 : Inst) : PairCheckResult :=
  match i0, i1 with
  | .subImm rd0 rn0 imm0, .stp rt1 rt2 rn1 imm1 =>
      if rd0 = REG_SP ∧ rn0 = REG_SP ∧ rn1 = REG_SP ∧ imm1 = 0 then
        if validSpFrameImm imm0 then
          .ok (.stpPre rt1 rt2 (-imm0))
        else .reject .writebackHazard
      else .reject .notPairable
  | .ldp rt1 rt2 rn0 imm0, .addImm rd1 rn1 imm1 =>
      if rn0 = REG_SP ∧ imm0 = 0 ∧ rd1 = REG_SP ∧ rn1 = REG_SP then
        if validSpFrameImm imm1 ∧ rt1 ≠ rt2 then
          .ok (.ldpPost rt1 rt2 imm1)
        else .reject .writebackHazard
      else .reject .notPairable
  | _, _ => .reject .notPairable

/-- Returns `true` iff `i` is a fused load pair (`LDP` or `LDP D`). -/
def isLoadPair : Inst → Bool
  | .ldp _ _ _ _  => true
  | .ldpD _ _ _ _ => true
  | _             => false

/-- Mirrors `can_hop_intervening` in `arm64_opt_ldp_stp_pair_helpers.zed`:
    `mid` must be a pure non-flag-setting GPR ALU/move instruction that does not modify `SP`,
    does not clobber the pair's base register or data registers, and does not read the pair's
    data registers (preventing both RAW and WAR hazards across the hop). -/
def canHopIntervening (mid i0 i2 : Inst) : Bool :=
  match i0, i2 with
  | .ldr rt0 rn0 _ .normal, .ldr rt2 _ _ .normal
  | .str rt0 rn0 _ .normal, .str rt2 _ _ .normal =>
      match mid with
      | .addImm rd rn _ | .subImm rd rn _ =>
          decide (rd ≠ REG_SP ∧ rd ≠ rt0 ∧ rd ≠ rt2 ∧ rd ≠ rn0 ∧ rn ≠ rt0 ∧ rn ≠ rt2)
      | .addReg rd rn rm | .subReg rd rn rm | .andReg rd rn rm
      | .orrReg rd rn rm | .eorReg rd rn rm | .mulReg rd rn rm =>
          decide (rd ≠ REG_SP ∧ rd ≠ rt0 ∧ rd ≠ rt2 ∧ rd ≠ rn0 ∧
                  rn ≠ rt0 ∧ rn ≠ rt2 ∧ rm ≠ rt0 ∧ rm ≠ rt2)
      | .negReg rd rm =>
          decide (rd ≠ REG_SP ∧ rd ≠ rt0 ∧ rd ≠ rt2 ∧ rd ≠ rn0 ∧ rm ≠ rt0 ∧ rm ≠ rt2)
      | .movImm rd _ =>
          decide (rd ≠ REG_SP ∧ rd ≠ rt0 ∧ rd ≠ rt2 ∧ rd ≠ rn0)
      | _ => false
  | _, _ => false

/-- Mirrors `stream_has_dit` in `arm64_opt_ldp_stp_pair_helpers.zed`. -/
def streamHasDit : List Inst → Bool
  | [] => false
  | .barrier .dit :: _ => true
  | _ :: rest => streamHasDit rest

/-- Mirrors `check_adj_or_wb` in `arm64_opt_ldp_stp_pair.zed`. -/
def checkAdjOrWb (i0 i1 : Inst) (fuseFp fuseSpWb : Bool) : PairCheckResult :=
  match checkAdjPair i0 i1 fuseFp with
  | .ok fused => .ok fused
  | .reject r =>
      if fuseSpWb then
        match checkSpWritebackPair i0 i1 with
        | .ok wb => .ok wb
        | .reject .writebackHazard => .reject .writebackHazard
        | .reject _ => .reject r
      else .reject r

/-- Structurally recursive single linear peephole sweep over an instruction stream
    (adjacent fusion + 1-slot ALU hop). Pure structural recursion ensures kernel
    computability under `decide` and `rfl`. -/
def optSweep (fuseFp fuseSpWb allowHop : Bool) : List Inst → List Inst
  | [] => []
  | [i0] => [i0]
  | i0 :: i1 :: rest =>
      match checkAdjOrWb i0 i1 fuseFp fuseSpWb with
      | .ok fused => fused :: optSweep fuseFp fuseSpWb allowHop rest
      | .reject _ =>
          match rest with
          | i2 :: rest2 =>
              if allowHop && canHopIntervening i1 i0 i2 then
                match checkAdjPair i0 i2 fuseFp with
                | .ok fused =>
                    if isLoadPair fused then
                      fused :: i1 :: optSweep fuseFp fuseSpWb allowHop rest2
                    else
                      i1 :: fused :: optSweep fuseFp fuseSpWb allowHop rest2
                | .reject _ => i0 :: optSweep fuseFp fuseSpWb allowHop (i1 :: i2 :: rest2)
              else
                i0 :: optSweep fuseFp fuseSpWb allowHop (i1 :: i2 :: rest2)
          | [] => i0 :: [i1]

/-- Full optimizer driver mirroring `opt_words_with_map`:
    preserves `@cryptosafe` functions and any stream containing `MSR DIT` verbatim;
    otherwise runs `optSweep` followed by an optional SP-writeback compaction pass. -/
def optStream (prog : List Inst) (cryptosafe fuseFp fuseSpWb allowHop : Bool) : List Inst :=
  if cryptosafe || streamHasDit prog then
    prog
  else
    let p1 := optSweep fuseFp fuseSpWb allowHop prog
    if fuseSpWb then
      optSweep false true false p1
    else
      p1

/-! ============================================================================
    Part 5: Main Soundness, Memory-Ordering & Non-Aliasing Preservation Theorems
    ============================================================================ -/

/-- Forward GPR `LDR; LDR` -> `LDP` soundness (exact state + exact memory trace). -/
theorem ldr_pair_fwd_sound (rt0 rt1 rn : Reg) (imm : Int) (s : MachineState)
    (hbc0 : rt0 ≠ rn) :
    execProg [.ldp rt0 rt1 rn imm] s =
      execProg [.ldr rt0 rn imm .normal, .ldr rt1 rn (imm + 8) .normal] s := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase (writeGpr s rt0 (load64 s.mem (readBase s rn + imm))) rn = readBase s rn :=
    readBase_writeGpr_ne s rt0 rn _ hbc0
  have hmem : (writeGpr s rt0 (load64 s.mem (readBase s rn + imm))).mem = s.mem := by
    unfold writeGpr; by_cases h : rt0 = REG_XZR <;> simp [h]
  rw [hbase, hmem]
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [haddr]
  rfl

/-- Reversed GPR `LDR [rn, #imm+8]; LDR [rn, #imm]` -> `LDP` soundness:
    exact state equivalence + `MemOrderEquiv` (swapping two disjoint 8-byte normal reads). -/
theorem ldr_pair_rev_sound (rt0 rt1 rn : Reg) (imm : Int) (s : MachineState)
    (hbc0 : rt0 ≠ rn) (hne : rt0 ≠ rt1) :
    (execProg [.ldp rt1 rt0 rn imm] s).1 =
      (execProg [.ldr rt0 rn (imm + 8) .normal, .ldr rt1 rn imm .normal] s).1 ∧
    MemOrderEquiv
      (execProg [.ldp rt1 rt0 rn imm] s).2
      (execProg [.ldr rt0 rn (imm + 8) .normal, .ldr rt1 rn imm .normal] s).2 := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase (writeGpr s rt0 (load64 s.mem (readBase s rn + (imm + 8)))) rn =
      readBase s rn :=
    readBase_writeGpr_ne s rt0 rn _ hbc0
  have hmem : (writeGpr s rt0 (load64 s.mem (readBase s rn + (imm + 8)))).mem = s.mem := by
    unfold writeGpr; by_cases h : rt0 = REG_XZR <;> simp [h]
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hmem, haddr]
  constructor
  · exact writeGpr_comm s rt1 rt0 _ _ (Ne.symm hne)
  · simp only [List.cons_append, List.nil_append]
    exact .swap _ _ [] (adjacent_slots_disjoint (readBase s rn + imm))

/-- Forward GPR `STR; STR` -> `STP` soundness (exact state + exact memory trace). -/
theorem str_pair_fwd_sound (rt0 rt1 rn : Reg) (imm : Int) (s : MachineState) :
    execProg [.stp rt0 rt1 rn imm] s =
      execProg [.str rt0 rn imm .normal, .str rt1 rn (imm + 8) .normal] s := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase { s with mem := store64 s.mem (readBase s rn + imm) (readGpr s rt0) } rn =
      readBase s rn := by
    unfold readBase; rfl
  have hgpr : readGpr { s with mem := store64 s.mem (readBase s rn + imm) (readGpr s rt0) } rt1 =
      readGpr s rt1 := by
    unfold readGpr; rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hgpr, haddr]
  rfl

/-- Reversed GPR `STR [rn, #imm+8]; STR [rn, #imm]` -> `STP` soundness:
    exact state equivalence (via `store64_adjacent_comm`) + `MemOrderEquiv`. -/
theorem str_pair_rev_sound (rt0 rt1 rn : Reg) (imm : Int) (s : MachineState) :
    (execProg [.stp rt1 rt0 rn imm] s).1 =
      (execProg [.str rt0 rn (imm + 8) .normal, .str rt1 rn imm .normal] s).1 ∧
    MemOrderEquiv
      (execProg [.stp rt1 rt0 rn imm] s).2
      (execProg [.str rt0 rn (imm + 8) .normal, .str rt1 rn imm .normal] s).2 := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase { s with mem := store64 s.mem (readBase s rn + (imm + 8)) (readGpr s rt0) } rn =
      readBase s rn := by
    unfold readBase; rfl
  have hgpr : readGpr { s with mem := store64 s.mem (readBase s rn + (imm + 8)) (readGpr s rt0) } rt1 =
      readGpr s rt1 := by
    unfold readGpr; rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hgpr, haddr]
  constructor
  · have hcomm := store64_adjacent_comm s.mem (readBase s rn + imm) (readGpr s rt1) (readGpr s rt0)
    rw [hcomm]
  · simp only [List.cons_append, List.nil_append]
    exact .swap _ _ [] (adjacent_slots_disjoint (readBase s rn + imm))

/-- Forward FP `LDR D; LDR D` -> `LDP D` soundness. -/
theorem ldrD_pair_fwd_sound (dt0 dt1 rn : Reg) (imm : Int) (s : MachineState) :
    execProg [.ldpD dt0 dt1 rn imm] s =
      execProg [.ldrD dt0 rn imm .normal, .ldrD dt1 rn (imm + 8) .normal] s := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase (writeFpr s dt0 (load64 s.mem (readBase s rn + imm))) rn = readBase s rn :=
    readBase_writeFpr s dt0 rn _
  have hmem : (writeFpr s dt0 (load64 s.mem (readBase s rn + imm))).mem = s.mem := rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hmem, haddr]
  rfl

/-- Reversed FP `LDR D [rn, #imm+8]; LDR D [rn, #imm]` -> `LDP D` soundness. -/
theorem ldrD_pair_rev_sound (dt0 dt1 rn : Reg) (imm : Int) (s : MachineState)
    (hne : dt0 ≠ dt1) :
    (execProg [.ldpD dt1 dt0 rn imm] s).1 =
      (execProg [.ldrD dt0 rn (imm + 8) .normal, .ldrD dt1 rn imm .normal] s).1 ∧
    MemOrderEquiv
      (execProg [.ldpD dt1 dt0 rn imm] s).2
      (execProg [.ldrD dt0 rn (imm + 8) .normal, .ldrD dt1 rn imm .normal] s).2 := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase (writeFpr s dt0 (load64 s.mem (readBase s rn + (imm + 8)))) rn =
      readBase s rn :=
    readBase_writeFpr s dt0 rn _
  have hmem : (writeFpr s dt0 (load64 s.mem (readBase s rn + (imm + 8)))).mem = s.mem := rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hmem, haddr]
  constructor
  · exact writeFpr_comm s dt1 dt0 _ _ (Ne.symm hne)
  · simp only [List.cons_append, List.nil_append]
    exact .swap _ _ [] (adjacent_slots_disjoint (readBase s rn + imm))

/-- Forward FP `STR D; STR D` -> `STP D` soundness. -/
theorem strD_pair_fwd_sound (dt0 dt1 rn : Reg) (imm : Int) (s : MachineState) :
    execProg [.stpD dt0 dt1 rn imm] s =
      execProg [.strD dt0 rn imm .normal, .strD dt1 rn (imm + 8) .normal] s := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase { s with mem := store64 s.mem (readBase s rn + imm) (readFpr s dt0) } rn =
      readBase s rn := by
    unfold readBase; rfl
  have hfpr : readFpr { s with mem := store64 s.mem (readBase s rn + imm) (readFpr s dt0) } dt1 =
      readFpr s dt1 := by
    unfold readFpr; rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hfpr, haddr]
  rfl

/-- Reversed FP `STR D [rn, #imm+8]; STR D [rn, #imm]` -> `STP D` soundness. -/
theorem strD_pair_rev_sound (dt0 dt1 rn : Reg) (imm : Int) (s : MachineState) :
    (execProg [.stpD dt1 dt0 rn imm] s).1 =
      (execProg [.strD dt0 rn (imm + 8) .normal, .strD dt1 rn imm .normal] s).1 ∧
    MemOrderEquiv
      (execProg [.stpD dt1 dt0 rn imm] s).2
      (execProg [.strD dt0 rn (imm + 8) .normal, .strD dt1 rn imm .normal] s).2 := by
  simp only [execProg_cons, execProg_nil, stepState, stepEvents, List.append_nil]
  have hbase : readBase { s with mem := store64 s.mem (readBase s rn + (imm + 8)) (readFpr s dt0) } rn =
      readBase s rn := by
    unfold readBase; rfl
  have hfpr : readFpr { s with mem := store64 s.mem (readBase s rn + (imm + 8)) (readFpr s dt0) } dt1 =
      readFpr s dt1 := by
    unfold readFpr; rfl
  have haddr : readBase s rn + (imm + 8) = readBase s rn + imm + 8 := by omega
  rw [hbase, hfpr, haddr]
  constructor
  · have hcomm := store64_adjacent_comm s.mem (readBase s rn + imm) (readFpr s dt1) (readFpr s dt0)
    rw [hcomm]
  · simp only [List.cons_append, List.nil_append]
    exact .swap _ _ [] (adjacent_slots_disjoint (readBase s rn + imm))

/-- Master Adjacent-Pair Soundness Theorem:
    Whenever `checkAdjPair i0 i1 fuseFp = .ok fused`, replacing `[i0, i1]` with `[fused]`
    preserves exact final architectural state AND `MemOrderEquiv` on all machine states. -/
theorem checkAdjPair_sound {i0 i1 fused : Inst} {fuseFp : Bool}
    (h : checkAdjPair i0 i1 fuseFp = .ok fused) (s : MachineState) :
    (execProg [fused] s).1 = (execProg [i0, i1] s).1 ∧
    MemOrderEquiv (execProg [fused] s).2 (execProg [i0, i1] s).2 := by
  cases i0 <;> cases i1 <;> simp only [checkAdjPair] at h <;> try cases h
  case ldr.ldr rt0 rn0 imm0 o0 rt1 rn1 imm1 o1 =>
    split at h; · cases h
    split at h; · cases h
    rename_i ho hrn
    have ho0 : o0 = .normal := by
      by_cases h0 : o0 = .normal; exact h0; exfalso; exact ho (Or.inl h0)
    have ho1 : o1 = .normal := by
      by_cases h1 : o1 = .normal; exact h1; exfalso; exact ho (Or.inr h1)
    have hrnEq : rn0 = rn1 := by
      by_cases he : rn0 = rn1; exact he; exfalso; exact hrn he
    subst ho0; subst ho1; subst hrnEq
    split at h
    · rename_i hfwd
      cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
      · split at h; · cases h
        split at h; · cases h
        rename_i hbc _
        injection h with hf; subst hf; subst hfwd
        have heq := ldr_pair_fwd_sound rt0 rt1 rn0 imm0 s (fun hc => hbc (Or.inl hc))
        rw [heq]; exact ⟨rfl, .refl _⟩
      · cases h
    · split at h
      · rename_i _ hrev
        cases hci : checkPairImm imm1 <;> (rw [hci] at h; dsimp only at h)
        · split at h; · cases h
          split at h; · cases h
          rename_i hbc hdup
          injection h with hf; subst hf; subst hrev
          exact ldr_pair_rev_sound rt0 rt1 rn0 imm1 s (fun hc => hbc (Or.inl hc)) hdup
        · cases h
      · cases h
  case str.str rt0 rn0 imm0 o0 rt1 rn1 imm1 o1 =>
    split at h; · cases h
    split at h; · cases h
    rename_i ho hrn
    have ho0 : o0 = .normal := by
      by_cases h0 : o0 = .normal; exact h0; exfalso; exact ho (Or.inl h0)
    have ho1 : o1 = .normal := by
      by_cases h1 : o1 = .normal; exact h1; exfalso; exact ho (Or.inr h1)
    have hrnEq : rn0 = rn1 := by
      by_cases he : rn0 = rn1; exact he; exfalso; exact hrn he
    subst ho0; subst ho1; subst hrnEq
    split at h
    · rename_i hfwd
      cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
      · injection h with hf; subst hf; subst hfwd
        have heq := str_pair_fwd_sound rt0 rt1 rn0 imm0 s
        rw [heq]; exact ⟨rfl, .refl _⟩
      · cases h
    · split at h
      · rename_i _ hrev
        cases hci : checkPairImm imm1 <;> (rw [hci] at h; dsimp only at h)
        · injection h with hf; subst hf; subst hrev
          exact str_pair_rev_sound rt0 rt1 rn0 imm1 s
        · cases h
      · cases h
  case ldrD.ldrD dt0 rn0 imm0 o0 dt1 rn1 imm1 o1 =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i _ ho hrn
    have ho0 : o0 = .normal := by
      by_cases h0 : o0 = .normal; exact h0; exfalso; exact ho (Or.inl h0)
    have ho1 : o1 = .normal := by
      by_cases h1 : o1 = .normal; exact h1; exfalso; exact ho (Or.inr h1)
    have hrnEq : rn0 = rn1 := by
      by_cases he : rn0 = rn1; exact he; exfalso; exact hrn he
    subst ho0; subst ho1; subst hrnEq
    split at h
    · rename_i hfwd
      cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
      · split at h; · cases h
        injection h with hf; subst hf; subst hfwd
        have heq := ldrD_pair_fwd_sound dt0 dt1 rn0 imm0 s
        rw [heq]; exact ⟨rfl, .refl _⟩
      · cases h
    · split at h
      · rename_i _ hrev
        cases hci : checkPairImm imm1 <;> (rw [hci] at h; dsimp only at h)
        · split at h; · cases h
          rename_i hdup
          injection h with hf; subst hf; subst hrev
          exact ldrD_pair_rev_sound dt0 dt1 rn0 imm1 s hdup
        · cases h
      · cases h
  case strD.strD dt0 rn0 imm0 o0 dt1 rn1 imm1 o1 =>
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    rename_i _ ho hrn
    have ho0 : o0 = .normal := by
      by_cases h0 : o0 = .normal; exact h0; exfalso; exact ho (Or.inl h0)
    have ho1 : o1 = .normal := by
      by_cases h1 : o1 = .normal; exact h1; exfalso; exact ho (Or.inr h1)
    have hrnEq : rn0 = rn1 := by
      by_cases he : rn0 = rn1; exact he; exfalso; exact hrn he
    subst ho0; subst ho1; subst hrnEq
    split at h
    · rename_i hfwd
      cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
      · injection h with hf; subst hf; subst hfwd
        have heq := strD_pair_fwd_sound dt0 dt1 rn0 imm0 s
        rw [heq]; exact ⟨rfl, .refl _⟩
      · cases h
    · split at h
      · rename_i _ hrev
        cases hci : checkPairImm imm1 <;> (rw [hci] at h; dsimp only at h)
        · injection h with hf; subst hf; subst hrev
          exact strD_pair_rev_sound dt0 dt1 rn0 imm1 s
        · cases h
      · cases h

/-- SP Writeback Fusion Soundness (`SUB sp, sp, #imm; STP [sp, #0]` -> `STP_PRE` and
    `LDP [sp, #0]; ADD sp, sp, #imm` -> `LDP_POST`) + 16-byte SP alignment preservation. -/
theorem checkSpWritebackPair_sound {i0 i1 fused : Inst}
    (h : checkSpWritebackPair i0 i1 = .ok fused) (s : MachineState) :
    execProg [fused] s = execProg [i0, i1] s ∧
    (spAligned s.sp → spAligned (stepState fused s).sp) := by
  cases i0 <;> cases i1 <;> simp only [checkSpWritebackPair] at h <;> try cases h
  case subImm.stp rd0 rn0 imm0 rt1 rt2 rn1 imm1 =>
    split at h
    · rename_i hc
      split at h
      · rename_i hval
        injection h with hf; subst hf
        rcases hc with ⟨hrd, hrn0, hrn1, himm1⟩
        subst hrd; subst hrn0; subst hrn1; subst himm1
        constructor
        · simp only [execProg_cons, execProg_nil, stepState, stepEvents,
            List.append_nil, List.nil_append, and_self, ↓reduceIte]
          have hbase : readBase { s with sp := s.sp - imm0 } REG_SP = s.sp - imm0 := by
            unfold readBase; simp
          have hg1 : readGpr { s with sp := s.sp - imm0 } rt1 = readGpr s rt1 := rfl
          have hg2 : readGpr { s with sp := s.sp - imm0 } rt2 = readGpr s rt2 := rfl
          have hsp : s.sp + -imm0 = s.sp - imm0 := by omega
          rw [hbase, hg1, hg2, hsp]
          simp only [Int.add_zero]
        · intro hsp
          simp only [stepState]
          unfold validSpFrameImm at hval
          simp only [decide_eq_true_eq] at hval
          have hsp' : s.sp + -imm0 = s.sp - imm0 := by omega
          rw [hsp']
          exact spAligned_sub_16 hsp hval.2.2
      · cases h
    · cases h
  case ldp.addImm rt1 rt2 rn0 imm0 rd1 rn1 imm1 =>
    split at h
    · rename_i hc
      split at h
      · rename_i hval
        injection h with hf; subst hf
        rcases hc with ⟨hrn0, himm0, hrd1, hrn1⟩
        subst hrn0; subst himm0; subst hrd1; subst hrn1
        constructor
        · simp only [execProg_cons, execProg_nil, stepState, stepEvents,
            List.append_nil, and_self, ↓reduceIte]
          have hbase : readBase s REG_SP = s.sp := by unfold readBase; simp
          have hspEq : (writeGpr (writeGpr s rt1 (load64 s.mem s.sp)) rt2
              (load64 s.mem (s.sp + 8))).sp = s.sp := by
            unfold writeGpr
            by_cases h1 : rt1 = REG_XZR <;> by_cases h2 : rt2 = REG_XZR <;>
              simp [h1, h2]
          rw [hbase]
          simp only [Int.add_zero, hspEq]
        · intro hsp
          simp only [stepState]
          unfold validSpFrameImm at hval
          simp only [decide_eq_true_eq] at hval
          exact spAligned_add_16 hsp hval.1.2.2
      · cases h
    · cases h

/-- Combined `checkAdjOrWb` soundness theorem. -/
theorem checkAdjOrWb_sound {i0 i1 fused : Inst} {fuseFp fuseSpWb : Bool}
    (h : checkAdjOrWb i0 i1 fuseFp fuseSpWb = .ok fused) (s : MachineState) :
    (execProg [fused] s).1 = (execProg [i0, i1] s).1 ∧
    MemOrderEquiv (execProg [fused] s).2 (execProg [i0, i1] s).2 := by
  unfold checkAdjOrWb at h
  cases h1 : checkAdjPair i0 i1 fuseFp with
  | ok f =>
    rw [h1] at h
    injection h with hf; subst hf
    exact checkAdjPair_sound h1 s
  | reject r =>
    rw [h1] at h
    cases fuseSpWb
    · simp at h
    · simp only [↓reduceIte] at h
      cases h2 : checkSpWritebackPair i0 i1 with
      | ok wb =>
        rw [h2] at h
        injection h with hf; subst hf
        have hwb := (checkSpWritebackPair_sound h2 s).1
        rw [hwb]; exact ⟨rfl, .refl _⟩
      | reject r2 =>
        rw [h2] at h
        cases r2 <;> simp at h

/-! ### Helper Lemmas for 1-Slot ALU Window Hopping -/

/-- Pure ALU `mid` commutes with a GPR load `LDR rt, [rn, #imm]` when `mid` neither reads
    nor writes `rt`, and does not clobber `rn` or `SP`. -/
theorem pureAlu_comm_ldr (mid : Inst) (rt rn : Reg) (imm : Int) (s : MachineState)
    (hcomm : stepState mid (writeGpr s rt (load64 s.mem (readBase s rn + imm))) =
             writeGpr (stepState mid s) rt (load64 s.mem (readBase s rn + imm)))
    (hev : ∀ st, stepEvents mid st = [])
    (hmem : (stepState mid s).mem = s.mem)
    (hbase : readBase (stepState mid s) rn = readBase s rn) :
    execProg [.ldr rt rn imm .normal, mid] s = execProg [mid, .ldr rt rn imm .normal] s := by
  simp only [execProg_cons, execProg_nil, List.append_nil]
  have hev1 : stepEvents mid (stepState (.ldr rt rn imm .normal) s) = [] := hev _
  have hev2 : stepEvents mid s = [] := hev _
  rw [hev1, hev2]
  simp only [List.append_nil, List.nil_append]
  have hs1 : stepState (.ldr rt rn imm .normal) s =
      writeGpr s rt (load64 s.mem (readBase s rn + imm)) := rfl
  have hs2 : stepState (.ldr rt rn imm .normal) (stepState mid s) =
      writeGpr (stepState mid s) rt (load64 (stepState mid s).mem (readBase (stepState mid s) rn + imm)) := rfl
  have he1 : stepEvents (.ldr rt rn imm .normal) s =
      [.read (readBase s rn + imm) 8 (load64 s.mem (readBase s rn + imm)) .normal] := rfl
  have he2 : stepEvents (.ldr rt rn imm .normal) (stepState mid s) =
      [.read (readBase (stepState mid s) rn + imm) 8
        (load64 (stepState mid s).mem (readBase (stepState mid s) rn + imm)) .normal] := rfl
  rw [hs1, hs2, he1, he2, hmem, hbase, hcomm]

/-- Pure ALU `mid` commutes with a GPR store `STR rt, [rn, #imm]` when `mid` does not
    modify `rt`, `rn`, or `SP`. -/
theorem pureAlu_comm_str (mid : Inst) (rt rn : Reg) (imm : Int) (s : MachineState)
    (hcomm : stepState mid { s with mem := store64 s.mem (readBase s rn + imm) (readGpr s rt) } =
             { stepState mid s with mem := store64 (stepState mid s).mem (readBase s rn + imm) (readGpr s rt) })
    (hev : ∀ st, stepEvents mid st = [])
    (hgpr : readGpr (stepState mid s) rt = readGpr s rt)
    (hbase : readBase (stepState mid s) rn = readBase s rn) :
    execProg [.str rt rn imm .normal, mid] s = execProg [mid, .str rt rn imm .normal] s := by
  simp only [execProg_cons, execProg_nil, List.append_nil]
  have hev1 : stepEvents mid (stepState (.str rt rn imm .normal) s) = [] := hev _
  have hev2 : stepEvents mid s = [] := hev _
  rw [hev1, hev2]
  simp only [List.append_nil, List.nil_append]
  have hs1 : stepState (.str rt rn imm .normal) s =
      { s with mem := store64 s.mem (readBase s rn + imm) (readGpr s rt) } := rfl
  have hs2 : stepState (.str rt rn imm .normal) (stepState mid s) =
      { stepState mid s with
        mem := store64 (stepState mid s).mem (readBase (stepState mid s) rn + imm)
                 (readGpr (stepState mid s) rt) } := rfl
  have he1 : stepEvents (.str rt rn imm .normal) s =
      [.write (readBase s rn + imm) 8 (readGpr s rt) .normal] := rfl
  have he2 : stepEvents (.str rt rn imm .normal) (stepState mid s) =
      [.write (readBase (stepState mid s) rn + imm) 8 (readGpr (stepState mid s) rt) .normal] := rfl
  rw [hs1, hs2, he1, he2, hgpr, hbase, hcomm]

/-- Commutation condition for hopping a pure ALU instruction across a GPR load of `rt`. -/
def hopLdrCond (mid : Inst) (rt rn0 : Reg) : Prop :=
  match mid with
  | .addImm rd rn _ | .subImm rd rn _ =>
      rd ≠ REG_SP ∧ rd ≠ rt ∧ rd ≠ rn0 ∧ rn ≠ rt
  | .addReg rd rn rm | .subReg rd rn rm | .andReg rd rn rm
  | .orrReg rd rn rm | .eorReg rd rn rm | .mulReg rd rn rm =>
      rd ≠ REG_SP ∧ rd ≠ rt ∧ rd ≠ rn0 ∧ rn ≠ rt ∧ rm ≠ rt
  | .negReg rd rm =>
      rd ≠ REG_SP ∧ rd ≠ rt ∧ rd ≠ rn0 ∧ rm ≠ rt
  | .movImm rd _ =>
      rd ≠ REG_SP ∧ rd ≠ rt ∧ rd ≠ rn0
  | _ => False

/-- Commutation condition for hopping a pure ALU instruction across a GPR store of `rt`. -/
def hopStrCond (mid : Inst) (rt rn0 : Reg) : Prop :=
  match mid with
  | .addImm rd _ _ | .subImm rd _ _ | .addReg rd _ _ | .subReg rd _ _
  | .andReg rd _ _ | .orrReg rd _ _ | .eorReg rd _ _ | .mulReg rd _ _
  | .negReg rd _ | .movImm rd _ => rd ≠ REG_SP ∧ rd ≠ rt ∧ rd ≠ rn0
  | _ => False

/-- Helper: `writeGpr` commutes with pure ALU operations whose inputs and destination
    are disjoint from `rt` and `SP`. -/
theorem stepState_mid_comm_writeGpr (mid : Inst) (rt rn0 : Reg) (v : Word64) (s : MachineState)
    (h : hopLdrCond mid rt rn0) :
    stepState mid (writeGpr s rt v) = writeGpr (stepState mid s) rt v ∧
    (∀ st, stepEvents mid st = []) ∧
    (stepState mid s).mem = s.mem ∧
    readBase (stepState mid s) rn0 = readBase s rn0 := by
  cases mid <;> dsimp only [hopLdrCond] at h <;> try exact False.elim h
  case addImm rd rn imm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr⟩
    have hnotsp : ¬ (rd = REG_SP ∧ rn = REG_SP) := fun hc => hsp hc.1
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState, hnotsp, ↓reduceIte]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState, hnotsp, ↓reduceIte]
      unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState, hnotsp, ↓reduceIte]
      exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case subImm rd rn imm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr⟩
    have hnotsp : ¬ (rd = REG_SP ∧ rn = REG_SP) := fun hc => hsp hc.1
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState, hnotsp, ↓reduceIte]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState, hnotsp, ↓reduceIte]
      unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState, hnotsp, ↓reduceIte]
      exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case addReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case subReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case andReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case orrReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case eorReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case mulReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr1, hsr2⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rn v (Ne.symm hsr1), readGpr_writeGpr_ne s rt rm v (Ne.symm hsr2)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case negReg rd rm =>
    rcases h with ⟨hsp, hrt, hrn0, hsr⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      rw [readGpr_writeGpr_ne s rt rm v (Ne.symm hsr)]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
  case movImm rd imm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_⟩
    · simp only [stepState]
      exact writeGpr_comm s rt rd v _ (Ne.symm hrt)
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0

/-- Helper: pure ALU `mid` commutes with a memory update `{ s with mem := m' }` when `rd ≠ SP`. -/
theorem stepState_mid_comm_mem (mid : Inst) (rt rn0 : Reg) (m' : Mem) (s : MachineState)
    (h : hopStrCond mid rt rn0) :
    stepState mid { s with mem := m' } = { stepState mid s with mem := m' } ∧
    (∀ st, stepEvents mid st = []) ∧
    readGpr (stepState mid s) rt = readGpr s rt ∧
    readBase (stepState mid s) rn0 = readBase s rn0 ∧
    (stepState mid s).mem = s.mem := by
  cases mid <;> dsimp only [hopStrCond] at h <;> try exact False.elim h
  case addImm rd rn imm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    have hnotsp : ¬ (rd = REG_SP ∧ rn = REG_SP) := fun hc => hsp hc.1
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState, hnotsp, ↓reduceIte]
      have hrg : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      rw [hrg]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState, hnotsp, ↓reduceIte]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState, hnotsp, ↓reduceIte]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState, hnotsp, ↓reduceIte]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case subImm rd rn imm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    have hnotsp : ¬ (rd = REG_SP ∧ rn = REG_SP) := fun hc => hsp hc.1
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState, hnotsp, ↓reduceIte]
      have hrg : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      rw [hrg]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState, hnotsp, ↓reduceIte]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState, hnotsp, ↓reduceIte]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState, hnotsp, ↓reduceIte]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case addReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case subReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case andReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case orrReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case eorReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case mulReg rd rn rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rn = readGpr s rn := rfl
      have h2 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1, h2]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case negReg rd rm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      have h1 : readGpr { s with mem := m' } rm = readGpr s rm := rfl
      rw [h1]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
  case movImm rd imm =>
    rcases h with ⟨hsp, hrt, hrn0⟩
    refine ⟨?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [stepState]
      unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]
    · simp only [stepState]; exact readGpr_writeGpr_ne s rd rt _ hrt
    · simp only [stepState]; exact readBase_writeGpr_ne s rd rn0 _ hrn0
    · simp only [stepState]; unfold writeGpr; by_cases hx : rd = REG_XZR <;> simp [hx]

/-- Extract the load-commutation condition from `canHopIntervening` for a GPR load pair. -/
theorem canHop_extract_ldr (mid : Inst) (rt0 rn0 rt2 rn2 : Reg) (imm0 imm2 : Int)
    (hhop : canHopIntervening mid (.ldr rt0 rn0 imm0 .normal) (.ldr rt2 rn2 imm2 .normal) = true) :
    hopLdrCond mid rt2 rn0 := by
  cases mid <;> (unfold canHopIntervening at hhop; dsimp only at hhop; try simp only [decide_eq_true_eq] at hhop) <;> try (exfalso; exact Bool.false_ne_true hhop)
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2.1, hhop.2.2.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2.1, hhop.2.2.2.2.2⟩
  · exact ⟨hhop.1, hhop.2.2.1, hhop.2.2.2⟩

/-- Extract the store-commutation condition from `canHopIntervening` for a GPR store pair. -/
theorem canHop_extract_str (mid : Inst) (rt0 rn0 rt2 rn2 : Reg) (imm0 imm2 : Int)
    (hhop : canHopIntervening mid (.str rt0 rn0 imm0 .normal) (.str rt2 rn2 imm2 .normal) = true) :
    hopStrCond mid rt0 rn0 := by
  cases mid <;> (unfold canHopIntervening at hhop; dsimp only at hhop; try simp only [decide_eq_true_eq] at hhop) <;> try (exfalso; exact Bool.false_ne_true hhop)
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2.1⟩
  · exact ⟨hhop.1, hhop.2.1, hhop.2.2.2⟩

/-- Extract `rn0 = rn2` and `isLoadPair fused` from `checkAdjPair` on GPR loads. -/
theorem checkAdjPair_ldr_info {rt0 rn0 rt2 rn2 : Reg} {imm0 imm2 : Int} {fuseFp : Bool} {fused : Inst}
    (h : checkAdjPair (.ldr rt0 rn0 imm0 .normal) (.ldr rt2 rn2 imm2 .normal) fuseFp = .ok fused) :
    rn0 = rn2 ∧ isLoadPair fused = true := by
  simp only [checkAdjPair] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hrn
  have hrnEq : rn0 = rn2 := by by_cases he : rn0 = rn2; exact he; exfalso; exact hrn he
  split at h
  · cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
    · split at h; · cases h
      split at h; · cases h
      injection h with hf; subst hf; exact ⟨hrnEq, rfl⟩
    · cases h
  · split at h
    · cases hci : checkPairImm imm2 <;> (rw [hci] at h; dsimp only at h)
      · split at h; · cases h
        split at h; · cases h
        injection h with hf; subst hf; exact ⟨hrnEq, rfl⟩
      · cases h
    · cases h

/-- Extract `rn0 = rn2` and `isLoadPair fused = false` from `checkAdjPair` on GPR stores. -/
theorem checkAdjPair_str_info {rt0 rn0 rt2 rn2 : Reg} {imm0 imm2 : Int} {fuseFp : Bool} {fused : Inst}
    (h : checkAdjPair (.str rt0 rn0 imm0 .normal) (.str rt2 rn2 imm2 .normal) fuseFp = .ok fused) :
    rn0 = rn2 ∧ isLoadPair fused = false := by
  simp only [checkAdjPair] at h
  split at h; · cases h
  split at h; · cases h
  rename_i _ hrn
  have hrnEq : rn0 = rn2 := by by_cases he : rn0 = rn2; exact he; exfalso; exact hrn he
  split at h
  · cases hci : checkPairImm imm0 <;> (rw [hci] at h; dsimp only at h)
    · injection h with hf; subst hf; exact ⟨hrnEq, rfl⟩
    · cases h
  · split at h
    · cases hci : checkPairImm imm2 <;> (rw [hci] at h; dsimp only at h)
      · injection h with hf; subst hf; exact ⟨hrnEq, rfl⟩
      · cases h
    · cases h

/-- 1-Slot ALU Window-Hopping Soundness Theorem:
    Whenever `canHopIntervening mid i0 i2 = true` and `checkAdjPair i0 i2 fuseFp = .ok fused`,
    hoisting loads (`[fused, mid]`) or sinking stores (`[mid, fused]`) preserves exact
    architectural state AND `MemOrderEquiv`. -/
theorem hop_pair_sound {mid i0 i2 fused : Inst} {fuseFp : Bool}
    (hhop : canHopIntervening mid i0 i2 = true)
    (hpair : checkAdjPair i0 i2 fuseFp = .ok fused)
    (s : MachineState) :
    let opt := if isLoadPair fused then [fused, mid] else [mid, fused]
    (execProg opt s).1 = (execProg [i0, mid, i2] s).1 ∧
    MemOrderEquiv (execProg opt s).2 (execProg [i0, mid, i2] s).2 := by
  cases i0 <;> cases i2 <;> simp only [canHopIntervening] at hhop <;> try cases hhop
  case ldr.ldr rt0 rn0 imm0 o0 rt2 rn2 imm2 o2 =>
    cases o0 <;> try cases hhop
    cases o2 <;> try cases hhop
    have ⟨hrnEq, hld⟩ := checkAdjPair_ldr_info hpair
    subst hrnEq
    have hcond := canHop_extract_ldr mid rt0 rn0 rt2 rn0 imm0 imm2 hhop
    have hm := stepState_mid_comm_writeGpr mid rt2 rn0
      (load64 (stepState (.ldr rt0 rn0 imm0 .normal) s).mem
        (readBase (stepState (.ldr rt0 rn0 imm0 .normal) s) rn0 + imm2))
      (stepState (.ldr rt0 rn0 imm0 .normal) s) hcond
    have hcomm : execProg [mid, .ldr rt2 rn0 imm2 .normal] (stepState (.ldr rt0 rn0 imm0 .normal) s) =
        execProg [.ldr rt2 rn0 imm2 .normal, mid] (stepState (.ldr rt0 rn0 imm0 .normal) s) :=
      (pureAlu_comm_ldr mid rt2 rn0 imm2 _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2).symm
    have hstep1 : execProg [.ldr rt0 rn0 imm0 .normal, mid, .ldr rt2 rn0 imm2 .normal] s =
        execProg [.ldr rt0 rn0 imm0 .normal, .ldr rt2 rn0 imm2 .normal, mid] s := by
      have h1 : [.ldr rt0 rn0 imm0 .normal, mid, .ldr rt2 rn0 imm2 .normal] =
          [.ldr rt0 rn0 imm0 .normal] ++ [mid, .ldr rt2 rn0 imm2 .normal] := rfl
      have h2 : [.ldr rt0 rn0 imm0 .normal, .ldr rt2 rn0 imm2 .normal, mid] =
          [.ldr rt0 rn0 imm0 .normal] ++ [.ldr rt2 rn0 imm2 .normal, mid] := rfl
      rw [h1, h2, execProg_append, execProg_append]
      have hs1 : (execProg [.ldr rt0 rn0 imm0 .normal] s).1 =
          stepState (.ldr rt0 rn0 imm0 .normal) s := rfl
      rw [hs1, hcomm]
    dsimp only
    simp only [hld, ↓reduceIte]
    rw [hstep1]
    have hsplit1 : [fused, mid] = [fused] ++ [mid] := rfl
    have hsplit2 : [.ldr rt0 rn0 imm0 .normal, .ldr rt2 rn0 imm2 .normal, mid] =
        [.ldr rt0 rn0 imm0 .normal, .ldr rt2 rn0 imm2 .normal] ++ [mid] := rfl
    rw [hsplit1, hsplit2, execProg_append, execProg_append]
    have hp := checkAdjPair_sound hpair s
    rw [hp.1]
    exact ⟨rfl, memOrderEquiv_append_right hp.2 _⟩
  case str.str rt0 rn0 imm0 o0 rt2 rn2 imm2 o2 =>
    cases o0 <;> try cases hhop
    cases o2 <;> try cases hhop
    have ⟨hrnEq, hnotld⟩ := checkAdjPair_str_info hpair
    subst hrnEq
    have hcond := canHop_extract_str mid rt0 rn0 rt2 rn0 imm0 imm2 hhop
    have hm := stepState_mid_comm_mem mid rt0 rn0
      (store64 s.mem (readBase s rn0 + imm0) (readGpr s rt0)) s hcond
    have hcommState : stepState mid { s with mem := store64 s.mem (readBase s rn0 + imm0) (readGpr s rt0) } =
        { stepState mid s with
          mem := store64 (stepState mid s).mem (readBase s rn0 + imm0) (readGpr s rt0) } := by
      rw [hm.2.2.2.2]; exact hm.1
    have hcomm : execProg [.str rt0 rn0 imm0 .normal, mid] s =
        execProg [mid, .str rt0 rn0 imm0 .normal] s :=
      pureAlu_comm_str mid rt0 rn0 imm0 s hcommState hm.2.1 hm.2.2.1 hm.2.2.2.1
    have hstep1 : execProg [.str rt0 rn0 imm0 .normal, mid, .str rt2 rn0 imm2 .normal] s =
        execProg [mid, .str rt0 rn0 imm0 .normal, .str rt2 rn0 imm2 .normal] s := by
      have h1 : [.str rt0 rn0 imm0 .normal, mid, .str rt2 rn0 imm2 .normal] =
          [.str rt0 rn0 imm0 .normal, mid] ++ [.str rt2 rn0 imm2 .normal] := rfl
      have h2 : [mid, .str rt0 rn0 imm0 .normal, .str rt2 rn0 imm2 .normal] =
          [mid, .str rt0 rn0 imm0 .normal] ++ [.str rt2 rn0 imm2 .normal] := rfl
      rw [h1, h2, execProg_append, execProg_append, hcomm]
    dsimp only
    simp only [hnotld, Bool.false_eq_true, ↓reduceIte]
    rw [hstep1]
    have hsplit1 : [mid, fused] = [mid] ++ [fused] := rfl
    have hsplit2 : [mid, .str rt0 rn0 imm0 .normal, .str rt2 rn0 imm2 .normal] =
        [mid] ++ [.str rt0 rn0 imm0 .normal, .str rt2 rn0 imm2 .normal] := rfl
    rw [hsplit1, hsplit2, execProg_append, execProg_append]
    have hp := checkAdjPair_sound hpair (execProg [mid] s).1
    rw [hp.1]
    exact ⟨rfl, memOrderEquiv_append_left _ hp.2⟩

/-- Inductive Soundness of `optSweep`:
    For ANY instruction stream `prog` and ANY machine state `s`, `optSweep` preserves
    exact final architectural state AND `MemOrderEquiv`. -/
theorem optSweep_sound (fuseFp fuseSpWb allowHop : Bool) (prog : List Inst) (s : MachineState) :
    (execProg (optSweep fuseFp fuseSpWb allowHop prog) s).1 = (execProg prog s).1 ∧
    MemOrderEquiv
      (execProg (optSweep fuseFp fuseSpWb allowHop prog) s).2
      (execProg prog s).2 := by
  induction prog using optSweep.induct fuseFp fuseSpWb allowHop generalizing s with
  | case1 =>
    exact ⟨rfl, .refl []⟩
  | case2 i0 =>
    exact ⟨rfl, .refl _⟩
  | case3 i0 i1 rest fused hchk ih =>
    rw [optSweep.eq_def]; dsimp only; rw [hchk]; dsimp only
    have hsplit1 : fused :: optSweep fuseFp fuseSpWb allowHop rest =
        [fused] ++ optSweep fuseFp fuseSpWb allowHop rest := rfl
    have hsplit2 : i0 :: i1 :: rest = [i0, i1] ++ rest := rfl
    rw [hsplit1, hsplit2, execProg_append, execProg_append]
    have hp := checkAdjOrWb_sound hchk s
    rw [hp.1]
    have hrest := ih (execProg [i0, i1] s).1
    exact ⟨hrest.1, memOrderEquiv_append hp.2 hrest.2⟩
  | case4 i0 i1 r hchk i2 rest2 hhop fused hpair hld ih =>
    simp only [optSweep, hchk, hhop, hpair, hld, ↓reduceIte]
    have hsplit1 : fused :: i1 :: optSweep fuseFp fuseSpWb allowHop rest2 =
        [fused, i1] ++ optSweep fuseFp fuseSpWb allowHop rest2 := rfl
    have hsplit2 : i0 :: i1 :: i2 :: rest2 = [i0, i1, i2] ++ rest2 := rfl
    rw [hsplit1, hsplit2, execProg_append, execProg_append]
    have hhopS := hop_pair_sound (Bool.and_eq_true _ _ |>.mp hhop).2 hpair s
    dsimp only at hhopS
    simp only [hld, ↓reduceIte] at hhopS
    rw [hhopS.1]
    have hrest := ih (execProg [i0, i1, i2] s).1
    exact ⟨hrest.1, memOrderEquiv_append hhopS.2 hrest.2⟩
  | case5 i0 i1 r hchk i2 rest2 hhop fused hpair hnotld ih =>
    have hldFalse : isLoadPair fused = false := by
      cases h : isLoadPair fused
      · rfl
      · exfalso; exact hnotld h
    simp only [optSweep, hchk, hhop, hpair, hldFalse, Bool.false_eq_true, ↓reduceIte]
    have hsplit1 : i1 :: fused :: optSweep fuseFp fuseSpWb allowHop rest2 =
        [i1, fused] ++ optSweep fuseFp fuseSpWb allowHop rest2 := rfl
    have hsplit2 : i0 :: i1 :: i2 :: rest2 = [i0, i1, i2] ++ rest2 := rfl
    rw [hsplit1, hsplit2, execProg_append, execProg_append]
    have hhopS := hop_pair_sound (Bool.and_eq_true _ _ |>.mp hhop).2 hpair s
    dsimp only at hhopS
    simp only [hldFalse, Bool.false_eq_true, ↓reduceIte] at hhopS
    rw [hhopS.1]
    have hrest := ih (execProg [i0, i1, i2] s).1
    exact ⟨hrest.1, memOrderEquiv_append hhopS.2 hrest.2⟩
  | case6 i0 i1 r hchk i2 rest2 hhop r2 hpair ih =>
    simp only [optSweep, hchk, hhop, hpair, ↓reduceIte]
    simp only [execProg_cons]
    have hrest := ih (stepState i0 s)
    exact ⟨hrest.1, memOrderEquiv_append_left _ hrest.2⟩
  | case7 i0 i1 r hchk i2 rest2 hhop ih =>
    have hhopFalse : (allowHop && canHopIntervening i1 i0 i2) = false := by
      cases h : (allowHop && canHopIntervening i1 i0 i2)
      · rfl
      · exfalso; exact hhop h
    simp only [optSweep, hchk, hhopFalse, Bool.false_eq_true, ↓reduceIte]
    simp only [execProg_cons]
    have hrest := ih (stepState i0 s)
    exact ⟨hrest.1, memOrderEquiv_append_left _ hrest.2⟩
  | case8 i0 i1 r hchk =>
    rw [optSweep.eq_def]; dsimp only; rw [hchk]; dsimp only
    exact ⟨rfl, .refl _⟩

/-- Main End-to-End Soundness Theorem for `optStream`:
    For ANY instruction stream `prog`, ANY config `(cryptosafe, fuseFp, fuseSpWb, allowHop)`,
    and ANY initial architectural state `s`:
      1. Final architectural state (all GPRs, FPRs, SP, and every byte of memory) is identical;
      2. Observable memory-event traces are `MemOrderEquiv`;
      3. Per-byte coherence order (RAW/WAR/WAW + barriers) is identical for every byte `x`;
      4. All barriers and acquire/release/volatile events occur in identical order. -/
theorem optStream_sound (prog : List Inst) (cryptosafe fuseFp fuseSpWb allowHop : Bool)
    (s : MachineState) :
    let out := optStream prog cryptosafe fuseFp fuseSpWb allowHop
    (execProg out s).1 = (execProg prog s).1 ∧
    MemOrderEquiv (execProg out s).2 (execProg prog s).2 ∧
    (∀ x, projectByte x (execProg out s).2 = projectByte x (execProg prog s).2) ∧
    projectOrdered (execProg out s).2 = projectOrdered (execProg prog s).2 := by
  dsimp only [optStream]
  by_cases hskip : (cryptosafe || streamHasDit prog) = true
  · simp only [hskip, ↓reduceIte]
    exact ⟨trivial, .refl _, fun _ => trivial, trivial⟩
  · have hskipF : (cryptosafe || streamHasDit prog) = false := by
      cases h : (cryptosafe || streamHasDit prog)
      · rfl
      · exfalso; exact hskip h
    simp only [hskipF, Bool.false_eq_true, ↓reduceIte]
    have h1 := optSweep_sound fuseFp fuseSpWb allowHop prog s
    cases fuseSpWb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨h1.1, h1.2,
        fun x => memOrderEquiv_preserves_byte_coherence h1.2 x,
        memOrderEquiv_preserves_ordered_events h1.2⟩
    · simp only [↓reduceIte]
      have h2 := optSweep_sound false true false (optSweep fuseFp true allowHop prog) s
      have hst : (execProg (optSweep false true false (optSweep fuseFp true allowHop prog)) s).1 =
          (execProg prog s).1 := Eq.trans h2.1 h1.1
      have htr : MemOrderEquiv
          (execProg (optSweep false true false (optSweep fuseFp true allowHop prog)) s).2
          (execProg prog s).2 := .trans h2.2 h1.2
      exact ⟨hst, htr,
        fun x => memOrderEquiv_preserves_byte_coherence htr x,
        memOrderEquiv_preserves_ordered_events htr⟩

/-- `@cryptosafe` functions are preserved byte-for-byte verbatim. -/
theorem optStream_cryptosafe_verbatim (prog : List Inst) (fuseFp fuseSpWb allowHop : Bool) :
    optStream prog true fuseFp fuseSpWb allowHop = prog := by
  simp [optStream]

/-- Any stream containing `MSR DIT` is preserved verbatim. -/
theorem optStream_dit_verbatim (prog : List Inst) (cryptosafe fuseFp fuseSpWb allowHop : Bool)
    (hdit : streamHasDit prog = true) :
    optStream prog cryptosafe fuseFp fuseSpWb allowHop = prog := by
  simp [optStream, hdit]

/-! ============================================================================
    Part 6: Concrete Executable Witnesses (`decide` / `rfl`)
    ============================================================================ -/

/-- Witness 1: Forward GPR `LDR; LDR` -> `LDP`. -/
theorem witness_ldr_fwd :
    checkAdjPair
      (.ldr REG_X2 REG_X1 16 .normal)
      (.ldr REG_X3 REG_X1 24 .normal) true =
    .ok (.ldp REG_X2 REG_X3 REG_X1 16) := by
  decide

/-- Witness 2: Reversed GPR `LDR [x1, #24]; LDR [x1, #16]` -> `LDP x3, x2, [x1, #16]`. -/
theorem witness_ldr_rev :
    checkAdjPair
      (.ldr REG_X2 REG_X1 24 .normal)
      (.ldr REG_X3 REG_X1 16 .normal) true =
    .ok (.ldp REG_X3 REG_X2 REG_X1 16) := by
  decide

/-- Witness 3: Reversed GPR `STR [sp, #8]; STR [sp, #0]` -> `STP x20, x19, [sp, #0]`. -/
theorem witness_str_rev_callee :
    checkAdjPair
      (.str REG_X19 REG_SP 8 .normal)
      (.str REG_X20 REG_SP 0 .normal) true =
    .ok (.stp REG_X20 REG_X19 REG_SP 0) := by
  decide

/-- Witness 4: Forward FP `LDR D; LDR D` -> `LDP D`. -/
theorem witness_ldrD_fwd :
    checkAdjPair
      (.ldrD REG_X0 REG_X1 (-16) .normal)
      (.ldrD REG_X1 REG_X1 (-8) .normal) true =
    .ok (.ldpD REG_X0 REG_X1 REG_X1 (-16)) := by
  decide

/-- Witness 5: 1-slot ALU hop for loads (`LDR; ADD; LDR` -> `LDP; ADD`). -/
theorem witness_opt_hop_load :
    optStream
      [.ldr REG_X2 REG_X1 0 .normal,
       .addImm REG_X4 REG_X5 7,
       .ldr REG_X3 REG_X1 8 .normal] false true true true =
    [.ldp REG_X2 REG_X3 REG_X1 0,
     .addImm REG_X4 REG_X5 7] := by
  rfl

/-- Witness 6: 1-slot ALU hop for stores (`STR; ADD; STR` -> `ADD; STP`). -/
theorem witness_opt_hop_store :
    optStream
      [.str REG_X2 REG_X1 8 .normal,
       .addImm REG_X4 REG_X5 7,
       .str REG_X3 REG_X1 0 .normal] false true true true =
    [.addImm REG_X4 REG_X5 7,
     .stp REG_X3 REG_X2 REG_X1 0] := by
  rfl

/-- Witness 7: Two-pass prologue fusion (`SUB sp, sp, #32; STR x29, [sp, #0]; STR x30, [sp, #8]`
    -> `STP_PRE x29, x30, [sp, #-32]!`). -/
theorem witness_prologue_two_pass :
    optStream
      [.subImm REG_SP REG_SP 32,
       .str REG_FP REG_SP 0 .normal,
       .str REG_LR REG_SP 8 .normal] false true true true =
    [.stpPre REG_FP REG_LR (-32)] := by
  rfl

/-- Witness 8: Two-pass epilogue fusion (`LDR x29, [sp, #0]; LDR x30, [sp, #8]; ADD sp, sp, #32`
    -> `LDP_POST x29, x30, [sp], #32`). -/
theorem witness_epilogue_two_pass :
    optStream
      [.ldr REG_FP REG_SP 0 .normal,
       .ldr REG_LR REG_SP 8 .normal,
       .addImm REG_SP REG_SP 32] false true true true =
    [.ldpPost REG_FP REG_LR 32] := by
  rfl

/-- Witness 9: Concrete byte-level execution witness confirming `STP` + `LDP` roundtrip. -/
def sampleInitState : MachineState :=
  { gpr := fun r =>
      if r = REG_X1 then 1024#64
      else if r = REG_X2 then 0x0102030405060708#64
      else if r = REG_X3 then 0x1112131415161718#64
      else 0#64
    fpr := fun _ => 0#64
    sp  := 4096
    mem := fun _ => 0#8 }

theorem witness_concrete_stp_ldp_roundtrip :
    let prog := [.stp REG_X2 REG_X3 REG_X1 0, .ldp REG_X4 REG_X5 REG_X1 0]
    let sf := (execProg prog sampleInitState).1
    readGpr sf REG_X4 = 0x0102030405060708#64 ∧
    readGpr sf REG_X5 = 0x1112131415161718#64 := by
  decide

/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems (Necessity of Every Guard)
    ============================================================================ -/

/-- Counterexample 1 (Base Clobber on Forward `LDR`):
    `LDR x1, [x1, #0]; LDR x2, [x1, #8]` is NOT equivalent to `LDP x1, x2, [x1, #0]`,
    because the first `LDR` overwrites `x1` before the second `LDR` computes `[x1, #8]`.
    Hence `checkAdjPair` MUST reject with `.baseClobber`. -/
theorem neg_base_clobber_fwd_unsound :
    checkAdjPair (.ldr REG_X1 REG_X1 0 .normal) (.ldr REG_X2 REG_X1 8 .normal) true =
      .reject .baseClobber ∧
    ∃ s : MachineState,
      readGpr (execProg [.ldp REG_X1 REG_X2 REG_X1 0] s).1 REG_X2 ≠
      readGpr (execProg [.ldr REG_X1 REG_X1 0 .normal, .ldr REG_X2 REG_X1 8 .normal] s).1 REG_X2 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := store64 (store64 (store64 (fun _ => 0#8) 100 200#64) 108 0xAAAA#64) 208 0xBBBB#64 }, ?_⟩
    decide

/-- Counterexample 2 (Base Clobber on Reversed `LDR`):
    `LDR x1, [x1, #8]; LDR x2, [x1, #0]` is rejected with `.baseClobber` and differs
    semantically from `LDP x2, x1, [x1, #0]`. -/
theorem neg_base_clobber_rev_unsound :
    checkAdjPair (.ldr REG_X1 REG_X1 8 .normal) (.ldr REG_X2 REG_X1 0 .normal) true =
      .reject .baseClobber ∧
    ∃ s : MachineState,
      readGpr (execProg [.ldp REG_X2 REG_X1 REG_X1 0] s).1 REG_X2 ≠
      readGpr (execProg [.ldr REG_X1 REG_X1 8 .normal, .ldr REG_X2 REG_X1 0 .normal] s).1 REG_X2 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := store64 (store64 (store64 (fun _ => 0#8) 108 200#64) 100 0xAAAA#64) 200 0xBBBB#64 }, ?_⟩
    decide

/-- Counterexample 3 (Duplicate Load Target):
    `LDR x2, [x1, #0]; LDR x2, [x1, #8]` is rejected (`#duplicateLoadTarget`) because
    ARMv8-A `LDP x2, x2, [x1, #0]` is `CONSTRAINED UNPREDICTABLE`. -/
theorem neg_duplicate_load_target_rejected :
    checkAdjPair (.ldr REG_X2 REG_X1 0 .normal) (.ldr REG_X2 REG_X1 8 .normal) true =
      .reject .duplicateLoadTarget := by
  decide

/-- Counterexample 4 (Overlapping 4-Byte Offset Stores Do NOT Commute):
    Storing to `[a, a+8)` and `[a+4, a+12)` aliases on bytes `[a+4, a+8)`, so reversing
    them produces a different memory state; `checkAdjPair` rejects with `.nonContiguous`. -/
theorem neg_overlapping_stores_noncommuting :
    checkAdjPair (.str REG_X2 REG_X1 0 .normal) (.str REG_X3 REG_X1 4 .normal) true =
      .reject .nonContiguous ∧
    ∃ (m : Mem) (a : Int) (v1 v2 : Word64),
      store64 (store64 m a v1) (a + 4) v2 (a + 4) ≠
      store64 (store64 m (a + 4) v2) a v1 (a + 4) := by
  constructor
  · decide
  · refine ⟨fun _ => 0#8, 100, 0x0000000000000000#64, 0x00000000000000FF#64, ?_⟩
    decide

/-- Counterexample 5 (Intervening Aliasing Store Blocks 1-Slot Hop):
    `LDR x2, [x1, #0]; STR x5, [x1, #8]; LDR x3, [x1, #8]` — hoisting the second load
    across the aliasing store would read stale memory! `canHopIntervening` rejects it. -/
theorem neg_intervening_aliasing_store_blocks_hop :
    canHopIntervening
      (.str REG_X5 REG_X1 8 .normal)
      (.ldr REG_X2 REG_X1 0 .normal)
      (.ldr REG_X3 REG_X1 8 .normal) = false ∧
    ∃ s : MachineState,
      readGpr (execProg [.ldp REG_X2 REG_X3 REG_X1 0, .str REG_X5 REG_X1 8 .normal] s).1 REG_X3 ≠
      readGpr (execProg [.ldr REG_X2 REG_X1 0 .normal, .str REG_X5 REG_X1 8 .normal,
                         .ldr REG_X3 REG_X1 8 .normal] s).1 REG_X3 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else if r = REG_X5 then 0xDEAD#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := store64 (fun _ => 0#8) 108 0x1111#64 }, ?_⟩
    decide

/-- Counterexample 6 (Intervening ALU Clobbering Base Blocks 1-Slot Hop):
    `LDR x2, [x1, #0]; ADD x1, x1, #16; LDR x3, [x1, #8]` — hopping across base update
    reads the wrong address. -/
theorem neg_intervening_alu_base_clobber_blocks_hop :
    canHopIntervening
      (.addImm REG_X1 REG_X1 16)
      (.ldr REG_X2 REG_X1 0 .normal)
      (.ldr REG_X3 REG_X1 8 .normal) = false ∧
    ∃ s : MachineState,
      readGpr (execProg [.ldp REG_X2 REG_X3 REG_X1 0, .addImm REG_X1 REG_X1 16] s).1 REG_X3 ≠
      readGpr (execProg [.ldr REG_X2 REG_X1 0 .normal, .addImm REG_X1 REG_X1 16,
                         .ldr REG_X3 REG_X1 8 .normal] s).1 REG_X3 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := store64 (store64 (fun _ => 0#8) 108 0x1111#64) 124 0x2222#64 }, ?_⟩
    decide

/-- Counterexample 7 (Intervening ALU WAR Hazard on Load Pair):
    `LDR x2, [x1, #0]; ADD x4, x3, #1; LDR x3, [x1, #8]` — hoisting `LDR x3` before
    `ADD x4, x3, #1` causes `x4` to observe the newly loaded `x3` instead of the old `x3`! -/
theorem neg_intervening_alu_war_load_blocks_hop :
    canHopIntervening
      (.addImm REG_X4 REG_X3 1)
      (.ldr REG_X2 REG_X1 0 .normal)
      (.ldr REG_X3 REG_X1 8 .normal) = false ∧
    ∃ s : MachineState,
      readGpr (execProg [.ldp REG_X2 REG_X3 REG_X1 0, .addImm REG_X4 REG_X3 1] s).1 REG_X4 ≠
      readGpr (execProg [.ldr REG_X2 REG_X1 0 .normal, .addImm REG_X4 REG_X3 1,
                         .ldr REG_X3 REG_X1 8 .normal] s).1 REG_X4 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else if r = REG_X3 then 10#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := store64 (fun _ => 0#8) 108 99#64 }, ?_⟩
    decide

/-- Counterexample 8 (Intervening ALU WAR Hazard on Store Pair):
    `STR x2, [x1, #0]; ADD x2, x2, #1; STR x3, [x1, #8]` — sinking `STR x2` after
    `ADD x2, x2, #1` stores `x2 + 1` instead of the original `x2`! -/
theorem neg_intervening_alu_war_store_blocks_hop :
    canHopIntervening
      (.addImm REG_X2 REG_X2 1)
      (.str REG_X2 REG_X1 0 .normal)
      (.str REG_X3 REG_X1 8 .normal) = false ∧
    ∃ s : MachineState,
      load64 (execProg [.addImm REG_X2 REG_X2 1, .stp REG_X2 REG_X3 REG_X1 0] s).1.mem 100 ≠
      load64 (execProg [.str REG_X2 REG_X1 0 .normal, .addImm REG_X2 REG_X2 1,
                        .str REG_X3 REG_X1 8 .normal] s).1.mem 100 := by
  constructor
  · decide
  · refine ⟨{ gpr := fun r => if r = REG_X1 then 100#64 else if r = REG_X2 then 41#64 else 0#64
              fpr := fun _ => 0#64
              sp  := 4096
              mem := fun _ => 0#8 }, ?_⟩
    decide

/-- Counterexample 9 (Memory Barrier `DMB` Blocks Pairing Across It):
    `STR x2, [x1, #0]; DMB; STR x3, [x1, #8]` cannot be fused because crossing `DMB`
    violates `MemOrderEquiv` (`projectByte` / barrier partition). -/
theorem neg_dmb_barrier_blocks_hop :
    canHopIntervening
      (.barrier .dmb)
      (.str REG_X2 REG_X1 0 .normal)
      (.str REG_X3 REG_X1 8 .normal) = false ∧
    optStream
      [.str REG_X2 REG_X1 0 .normal, .barrier .dmb, .str REG_X3 REG_X1 8 .normal]
      false true true true =
      [.str REG_X2 REG_X1 0 .normal, .barrier .dmb, .str REG_X3 REG_X1 8 .normal] := by
  constructor <;> rfl

/-- Counterexample 10 (Acquire/Release/Volatile Accesses Rejected):
    `LDAR` (acquire), `STLR` (release), and `volatile` accesses are never paired. -/
theorem neg_ordered_mem_access_rejected :
    checkAdjPair (.ldr REG_X2 REG_X1 0 .acquire) (.ldr REG_X3 REG_X1 8 .normal) true =
      .reject .nonNormalOrder ∧
    checkAdjPair (.str REG_X2 REG_X1 0 .normal) (.str REG_X3 REG_X1 8 .release) true =
      .reject .nonNormalOrder ∧
    checkAdjPair (.ldr REG_X2 REG_X1 0 .volatile) (.ldr REG_X3 REG_X1 8 .volatile) true =
      .reject .nonNormalOrder := by
  decide

/-- Counterexample 11 (Unaligned & Out-of-Range Pair Immediates Rejected):
    ARMv8-A 64-bit `LDP`/`STP` requires 8-byte aligned offset in `[-512, 504]`. -/
theorem neg_unaligned_and_out_of_range_rejected :
    checkAdjPair (.ldr REG_X2 REG_X1 4 .normal) (.ldr REG_X3 REG_X1 12 .normal) true =
      .reject .unaligned ∧
    checkAdjPair (.ldr REG_X2 REG_X1 512 .normal) (.ldr REG_X3 REG_X1 520 .normal) true =
      .reject .outOfRange ∧
    checkAdjPair (.str REG_X2 REG_X1 (-520) .normal) (.str REG_X3 REG_X1 (-512) .normal) true =
      .reject .outOfRange := by
  decide

/-- Counterexample 12 (`MSR DIT` / `@cryptosafe` Stream Preserved Verbatim):
    Even when pairable `LDR`/`LDR` instructions appear, presence of `MSR DIT` disables fusion. -/
theorem neg_dit_stream_untouched :
    let prog := [.barrier .dit, .ldr REG_X2 REG_X1 0 .normal, .ldr REG_X3 REG_X1 8 .normal]
    optStream prog false true true true = prog := by
  rfl

end ZedVerify.W92.Arm64LdpStpPairAliasingSound
