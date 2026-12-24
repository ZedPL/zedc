/-
  Wave O6 — Formal Zero-Trust Lean 4 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WaveO6OptSound.lean

  Complete zero-trust formal proofs (`Init` only; zero `sorry`, zero custom
  axioms, zero `native_decide`) covering 4 Wave O6 optimization & data-layout
  pillars plus explicit fail-closed negative-control counterexamples:

    Part 1 — 4-Wide Lane-Independent `f64` SLP Bundling (`vaddpd`/`vsubpd`/`vmulpd`)
      - Positive:
          * `slp4_vaddpd_bit_exact`
          * `slp4_vsubpd_bit_exact`
          * `slp4_vmulpd_bit_exact`
          * `slp4_mem_bundle_sound`
          * `slp4_special_ieee_bits_preserved`
      - Negative Control:
          * `neg_slp4_cross_lane_dep_unsound`

    Part 2 — Intra-Block Dead-Store Elimination & Loop-Invariant Unique-Address
             Store Sinking
      - Positive:
          * `intra_block_dse_sound`
          * `loop_invariant_store_sink_sound`
          * `loop_store_sink_guarded_all_trips_sound`
      - Negative Controls:
          * `neg_dse_intervening_load_unsound`
          * `neg_store_sink_aliasing_store_unsound`
          * `neg_store_sink_zero_trip_unguarded_unsound`

    Part 3 — Closure Devirtualization (`call_indirect(sym_addr f) == call f`)
      - Positive:
          * `closure_devirt_sym_addr_sound`
          * `closure_devirt_known_closure_sound`
          * `closure_devirt_block_sound`
      - Negative Control:
          * `neg_devirt_dynamic_callee_unsound`

    Part 4 — Hilbert & Morton 2D Space-Filling Curve Bijectivity
      - Positive:
          * `morton_encode_bound`
          * `morton_decode_encode`
          * `morton_encode_decode`
          * `hilbert_encode_bound`
          * `hilbert_decode_encode`
          * `hilbert_encode_decode`
      - Negative Control:
          * `neg_morton_unbounded_truncates`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WaveO6OptSound.lean
-/

namespace ZedVerify.WaveO6OptSound

/-! ============================================================================
    Part 1: 4-Wide Lane-Independent `f64` SLP Bundling
            (`vaddpd` / `vsubpd` / `vmulpd`) Bit-for-Bit Equivalence
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (preserving `-0.0`, subnormals,
    `+Inf`, `-Inf`, quiet `NaN`, and signaling `NaN` payloads). -/
abbrev F64Bits := BitVec 64

/-- Abstract deterministic IEEE-754 binary64 arithmetic oracle.
    Every theorem in Part 1 is universally quantified over `ops : F64ArithOps`,
    so bit-for-bit equivalence holds for ANY IEEE-754 rounding mode and NaN
    canonicalization policy. -/
structure F64ArithOps where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits

/-- Packed 256-bit AVX2 YMM vector holding 4 `f64` lanes (`l0`..`l3`). -/
structure YmmF64 where
  l0 : F64Bits
  l1 : F64Bits
  l2 : F64Bits
  l3 : F64Bits
  deriving DecidableEq, Repr

/-- AVX2 `vaddpd`: lane-wise `fadd` across 4 `f64` lanes. -/
def vaddpd (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  ⟨ops.fadd a.l0 b.l0, ops.fadd a.l1 b.l1, ops.fadd a.l2 b.l2, ops.fadd a.l3 b.l3⟩

/-- AVX2 `vsubpd`: lane-wise `fsub` across 4 `f64` lanes. -/
def vsubpd (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  ⟨ops.fsub a.l0 b.l0, ops.fsub a.l1 b.l1, ops.fsub a.l2 b.l2, ops.fsub a.l3 b.l3⟩

/-- AVX2 `vmulpd`: lane-wise `fmul` across 4 `f64` lanes. -/
def vmulpd (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  ⟨ops.fmul a.l0 b.l0, ops.fmul a.l1 b.l1, ops.fmul a.l2 b.l2, ops.fmul a.l3 b.l3⟩

/-- Scalar 4-lane `addsd` sequence over independent lane operands. -/
def scalarAdd4 (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  let r0 := ops.fadd a.l0 b.l0
  let r1 := ops.fadd a.l1 b.l1
  let r2 := ops.fadd a.l2 b.l2
  let r3 := ops.fadd a.l3 b.l3
  ⟨r0, r1, r2, r3⟩

/-- Scalar 4-lane `subsd` sequence over independent lane operands. -/
def scalarSub4 (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  let r0 := ops.fsub a.l0 b.l0
  let r1 := ops.fsub a.l1 b.l1
  let r2 := ops.fsub a.l2 b.l2
  let r3 := ops.fsub a.l3 b.l3
  ⟨r0, r1, r2, r3⟩

/-- Scalar 4-lane `mulsd` sequence over independent lane operands. -/
def scalarMul4 (ops : F64ArithOps) (a b : YmmF64) : YmmF64 :=
  let r0 := ops.fmul a.l0 b.l0
  let r1 := ops.fmul a.l1 b.l1
  let r2 := ops.fmul a.l2 b.l2
  let r3 := ops.fmul a.l3 b.l3
  ⟨r0, r1, r2, r3⟩

/-- **Theorem 1a (Positive Soundness — 4-Wide `vaddpd` Bit-Exactness)**:
    For any deterministic IEEE-754 `f64` arithmetic oracle `ops` and any 4-lane
    bit patterns `a, b`, packed `vaddpd` is bit-for-bit identical to 4 scalar
    lane-independent `addsd` operations. -/
theorem slp4_vaddpd_bit_exact (ops : F64ArithOps) (a b : YmmF64) :
    vaddpd ops a b = scalarAdd4 ops a b := by
  rfl

/--
info: 'ZedVerify.WaveO6OptSound.slp4_vaddpd_bit_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.slp4_vaddpd_bit_exact

/-- **Theorem 1b (Positive Soundness — 4-Wide `vsubpd` Bit-Exactness)**:
    Packed `vsubpd` is bit-for-bit identical to 4 scalar lane-independent
    `subsd` operations. -/
theorem slp4_vsubpd_bit_exact (ops : F64ArithOps) (a b : YmmF64) :
    vsubpd ops a b = scalarSub4 ops a b := by
  rfl

/--
info: 'ZedVerify.WaveO6OptSound.slp4_vsubpd_bit_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.slp4_vsubpd_bit_exact

/-- **Theorem 1c (Positive Soundness — 4-Wide `vmulpd` Bit-Exactness)**:
    Packed `vmulpd` is bit-for-bit identical to 4 scalar lane-independent
    `mulsd` operations. -/
theorem slp4_vmulpd_bit_exact (ops : F64ArithOps) (a b : YmmF64) :
    vmulpd ops a b = scalarMul4 ops a b := by
  rfl

/--
info: 'ZedVerify.WaveO6OptSound.slp4_vmulpd_bit_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.slp4_vmulpd_bit_exact

/-- Flat 64-bit word-addressed memory for `f64` elements (address `i` = slot `i`). -/
abbrev F64Mem := Nat → F64Bits

/-- Write a single `f64` word to `F64Mem`. -/
def f64MemWrite (m : F64Mem) (addr : Nat) (v : F64Bits) : F64Mem :=
  fun k => if k == addr then v else m k

/-- Load 4 contiguous `f64` lanes from `[base, base+1, base+2, base+3]`. -/
def vmovupdLoad (m : F64Mem) (base : Nat) : YmmF64 :=
  ⟨m base, m (base + 1), m (base + 2), m (base + 3)⟩

/-- Store 4 contiguous `f64` lanes to `[base, base+1, base+2, base+3]`. -/
def vmovupdStore (m : F64Mem) (base : Nat) (v : YmmF64) : F64Mem :=
  let m0 := f64MemWrite m base v.l0
  let m1 := f64MemWrite m0 (base + 1) v.l1
  let m2 := f64MemWrite m1 (base + 2) v.l2
  f64MemWrite m2 (base + 3) v.l3

/-- Binary `f64` SLP opcode selector (`vaddpd`, `vsubpd`, `vmulpd`). -/
inductive SlpBinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Apply a scalar `SlpBinOp`. -/
def applyScalarOp (ops : F64ArithOps) : SlpBinOp → F64Bits → F64Bits → F64Bits
  | .add => ops.fadd
  | .sub => ops.fsub
  | .mul => ops.fmul

/-- Apply a packed 4-wide `SlpBinOp`. -/
def applyPackedOp (ops : F64ArithOps) : SlpBinOp → YmmF64 → YmmF64 → YmmF64
  | .add => vaddpd ops
  | .sub => vsubpd ops
  | .mul => vmulpd ops

/-- Unbundled 4-lane scalar execution: for `lane = 0, 1, 2, 3`, load `src1[lane]`
    and `src2[lane]`, apply `op`, and store to `dst[lane]` sequentially. -/
def execScalar4Mem (ops : F64ArithOps) (op : SlpBinOp)
    (dst src1 src2 : Nat) (m : F64Mem) : F64Mem :=
  let f := applyScalarOp ops op
  let m0 := f64MemWrite m dst (f (m src1) (m src2))
  let m1 := f64MemWrite m0 (dst + 1) (f (m0 (src1 + 1)) (m0 (src2 + 1)))
  let m2 := f64MemWrite m1 (dst + 2) (f (m1 (src1 + 2)) (m1 (src2 + 2)))
  f64MemWrite m2 (dst + 3) (f (m2 (src1 + 3)) (m2 (src2 + 3)))

/-- Bundled 4-wide SLP execution: `vmovupd` load `src1` and `src2`, packed
    `vaddpd`/`vsubpd`/`vmulpd`, then `vmovupd` store to `dst`. -/
def execPacked4Mem (ops : F64ArithOps) (op : SlpBinOp)
    (dst src1 src2 : Nat) (m : F64Mem) : F64Mem :=
  let va := vmovupdLoad m src1
  let vb := vmovupdLoad m src2
  let vr := applyPackedOp ops op va vb
  vmovupdStore m dst vr

/-- Two 4-element contiguous slices `[a, a+3]` and `[b, b+3]` have no
    forward-carrying cross-lane write-after-read/read-after-write overlap:
    either they are completely disjoint (`a + 4 ≤ b ∨ b + 4 ≤ a`) or identical
    (`a = b`, in-place elementwise update). -/
def laneIndependent (dst src : Nat) : Prop :=
  dst + 4 ≤ src ∨ src + 4 ≤ dst ∨ dst = src

/-- Helper: reading `src + j` after writing `dst + i` with `i < j` is unaffected
    under `laneIndependent dst src`. -/
private theorem read_unaffected_of_laneIndependent
    (dst src i j : Nat) (hInd : laneIndependent dst src)
    (hi : i < 4) (hj : j < 4) (hlt : i < j) :
    src + j ≠ dst + i := by
  rcases hInd with h1 | h2 | h3 <;> omega

/-- **Theorem 1d (Positive Soundness — End-to-End 4-Wide Memory SLP Bundling)**:
    When `dst` is lane-independent of both `src1` and `src2` (either disjoint or
    exact in-place `dst = src`), executing 4 sequential scalar `load; op; store`
    instructions produces the exact same `F64Mem` at EVERY address `k` as
    bundled `vmovupd` + `vaddpd`/`vsubpd`/`vmulpd` + `vmovupd`. -/
theorem slp4_mem_bundle_sound
    (ops : F64ArithOps) (op : SlpBinOp) (dst src1 src2 : Nat) (m : F64Mem)
    (h1 : laneIndependent dst src1) (h2 : laneIndependent dst src2) :
    ∀ k : Nat, execScalar4Mem ops op dst src1 src2 m k =
               execPacked4Mem ops op dst src1 src2 m k := by
  have h1_01 : src1 + 1 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src1 0 1 h1 (by omega) (by omega) (by omega)
  have h1_02 : src1 + 2 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src1 0 2 h1 (by omega) (by omega) (by omega)
  have h1_12 : src1 + 2 ≠ dst + 1 := read_unaffected_of_laneIndependent dst src1 1 2 h1 (by omega) (by omega) (by omega)
  have h1_03 : src1 + 3 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src1 0 3 h1 (by omega) (by omega) (by omega)
  have h1_13 : src1 + 3 ≠ dst + 1 := read_unaffected_of_laneIndependent dst src1 1 3 h1 (by omega) (by omega) (by omega)
  have h1_23 : src1 + 3 ≠ dst + 2 := read_unaffected_of_laneIndependent dst src1 2 3 h1 (by omega) (by omega) (by omega)
  have h2_01 : src2 + 1 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src2 0 1 h2 (by omega) (by omega) (by omega)
  have h2_02 : src2 + 2 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src2 0 2 h2 (by omega) (by omega) (by omega)
  have h2_12 : src2 + 2 ≠ dst + 1 := read_unaffected_of_laneIndependent dst src2 1 2 h2 (by omega) (by omega) (by omega)
  have h2_03 : src2 + 3 ≠ dst + 0 := read_unaffected_of_laneIndependent dst src2 0 3 h2 (by omega) (by omega) (by omega)
  have h2_13 : src2 + 3 ≠ dst + 1 := read_unaffected_of_laneIndependent dst src2 1 3 h2 (by omega) (by omega) (by omega)
  have h2_23 : src2 + 3 ≠ dst + 2 := read_unaffected_of_laneIndependent dst src2 2 3 h2 (by omega) (by omega) (by omega)
  have b1_01 : (src1 + 1 == dst) = false := beq_false_of_ne (by omega)
  have b1_02 : (src1 + 2 == dst) = false := beq_false_of_ne (by omega)
  have b1_12 : (src1 + 2 == dst + 1) = false := beq_false_of_ne h1_12
  have b1_03 : (src1 + 3 == dst) = false := beq_false_of_ne (by omega)
  have b1_13 : (src1 + 3 == dst + 1) = false := beq_false_of_ne h1_13
  have b1_23 : (src1 + 3 == dst + 2) = false := beq_false_of_ne h1_23
  have b2_01 : (src2 + 1 == dst) = false := beq_false_of_ne (by omega)
  have b2_02 : (src2 + 2 == dst) = false := beq_false_of_ne (by omega)
  have b2_12 : (src2 + 2 == dst + 1) = false := beq_false_of_ne h2_12
  have b2_03 : (src2 + 3 == dst) = false := beq_false_of_ne (by omega)
  have b2_13 : (src2 + 3 == dst + 1) = false := beq_false_of_ne h2_13
  have b2_23 : (src2 + 3 == dst + 2) = false := beq_false_of_ne h2_23
  intro k
  cases op <;>
    simp only [execScalar4Mem, execPacked4Mem, vmovupdLoad, vmovupdStore,
               applyScalarOp, applyPackedOp, vaddpd, vsubpd, vmulpd,
               f64MemWrite,
               b1_01, b1_02, b1_12, b1_03, b1_13, b1_23,
               b2_01, b2_02, b2_12, b2_03, b2_13, b2_23,
               Bool.false_eq_true, ↓reduceIte]

/--
info: 'ZedVerify.WaveO6OptSound.slp4_mem_bundle_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.slp4_mem_bundle_sound

/-- **Theorem 1e (Positive Soundness — Special IEEE-754 Bit Patterns in 4-Wide SLP)**:
    Explicitly verifies that 4-wide SLP preserves exact bit patterns for `-0.0`,
    minimum subnormal, `+Inf`, and signaling `NaN` without canonicalizing or
    dropping lane bits. -/
theorem slp4_special_ieee_bits_preserved :
    let idOps : F64ArithOps := ⟨fun a _ => a, fun a _ => a, fun a _ => a⟩
    let special : YmmF64 := ⟨
      0x8000000000000000#64, -- -0.0
      0x0000000000000001#64, -- min positive subnormal
      0x7FF0000000000000#64, -- +Inf
      0x7FF8000000000001#64  -- signaling NaN with payload 1
    ⟩
    let zeros : YmmF64 := ⟨0#64, 0#64, 0#64, 0#64⟩
    vaddpd idOps special zeros = scalarAdd4 idOps special zeros ∧
    (vaddpd idOps special zeros).l0 = 0x8000000000000000#64 ∧
    (vaddpd idOps special zeros).l0 ≠ 0x0000000000000000#64 ∧
    (vaddpd idOps special zeros).l3 = 0x7FF8000000000001#64 := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.slp4_special_ieee_bits_preserved' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.slp4_special_ieee_bits_preserved

/-- **Negative Control 1 (`neg_slp4_cross_lane_dep_unsound`)**:
    When `dst = 1` overlaps `src1 = 0` (`dst[i] = src1[i] + src2[i]` writes
    `mem[1]` before lane 1 reads `src1[1] = mem[1]`), there is a loop-carried
    cross-lane dependency. Bundling into `vaddpd` reads the stale `mem[1]` and
    produces `mem[2] = 2 ≠ 3` compared to sequential scalar execution! -/
theorem neg_slp4_cross_lane_dep_unsound :
    let addOps : F64ArithOps := ⟨(· + ·), (· - ·), (· * ·)⟩
    let initMem : F64Mem := fun _ => 1#64
    let scalarRes := execScalar4Mem addOps .add 1 0 10 initMem 2
    let packedRes := execPacked4Mem addOps .add 1 0 10 initMem 2
    scalarRes = 3#64 ∧ packedRes = 2#64 ∧ scalarRes ≠ packedRes := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_slp4_cross_lane_dep_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_slp4_cross_lane_dep_unsound


/-! ============================================================================
    Part 2: Intra-Block Dead-Store Elimination & Loop-Invariant Unique-Address
            Store Sinking
    ============================================================================ -/

/-- Flat integer memory model (address -> value). -/
abbrev Mem := Nat → Int

/-- Register file mapping virtual register ID -> integer value. -/
abbrev Regs := Nat → Int

/-- Write value `v` to memory address `a`. -/
def memWrite (m : Mem) (a : Nat) (v : Int) : Mem :=
  fun k => if k == a then v else m k

/-- Write value `v` to register `r`. -/
def regWrite (rs : Regs) (r : Nat) (v : Int) : Regs :=
  fun k => if k == r then v else rs k

/-- Machine state `(regs, mem)`. -/
structure MemState where
  regs : Regs
  mem  : Mem

/-- Minimal memory/compute block IR for DSE and store-sinking proofs. -/
inductive MemInstr where
  | load (dstReg : Nat) (addr : Nat)
  | store (addr : Nat) (val : Int)
  | storeReg (addr : Nat) (srcReg : Nat)
  | addImm (dstReg srcReg : Nat) (imm : Int)
  deriving DecidableEq, Repr

/-- Execute a single `MemInstr`. -/
def execMemInstr (st : MemState) : MemInstr → MemState
  | .load dst a => ⟨regWrite st.regs dst (st.mem a), st.mem⟩
  | .store a v => ⟨st.regs, memWrite st.mem a v⟩
  | .storeReg a r => ⟨st.regs, memWrite st.mem a (st.regs r)⟩
  | .addImm dst src c => ⟨regWrite st.regs dst (st.regs src + c), st.mem⟩

/-- Execute a block (list) of `MemInstr` in order. -/
def execMemBlock (st : MemState) : List MemInstr → MemState
  | [] => st
  | i :: rest => execMemBlock (execMemInstr st i) rest

/-- True iff `instr` does NOT read from memory address `a`. -/
def instrNoRead (a : Nat) : MemInstr → Bool
  | .load _ addr => addr != a
  | .store _ _ => true
  | .storeReg _ _ => true
  | .addImm _ _ _ => true

/-- True iff no instruction in `blk` reads from memory address `a`. -/
def blockNoRead (a : Nat) : List MemInstr → Bool
  | [] => true
  | i :: rest => instrNoRead a i && blockNoRead a rest

/-- True iff `instr` neither reads nor writes memory address `a`. -/
def instrDisjointAddr (a : Nat) : MemInstr → Bool
  | .load _ addr => addr != a
  | .store addr _ => addr != a
  | .storeReg addr _ => addr != a
  | .addImm _ _ _ => true

/-- True iff no instruction in `blk` reads or writes memory address `a`. -/
def blockDisjointAddr (a : Nat) : List MemInstr → Bool
  | [] => true
  | i :: rest => instrDisjointAddr a i && blockDisjointAddr a rest

/-- State equivalence everywhere EXCEPT possibly at memory address `a`. -/
def equivExcept (a : Nat) (s1 s2 : MemState) : Prop :=
  (∀ r, s1.regs r = s2.regs r) ∧ (∀ k, k ≠ a → s1.mem k = s2.mem k)

private theorem execMemInstr_preserves_equivExcept
    (a : Nat) (i : MemInstr) (s1 s2 : MemState)
    (hNoRead : instrNoRead a i = true) (hEq : equivExcept a s1 s2) :
    equivExcept a (execMemInstr s1 i) (execMemInstr s2 i) := by
  rcases hEq with ⟨hRegs, hMem⟩
  cases i with
  | load dst addr =>
      simp only [instrNoRead, bne_iff_ne] at hNoRead
      constructor
      · intro r
        simp only [execMemInstr, regWrite]
        split
        · exact hMem addr hNoRead
        · exact hRegs r
      · intro k hk
        exact hMem k hk
  | store addr v =>
      constructor
      · exact hRegs
      · intro k hk
        simp only [execMemInstr, memWrite]
        split
        · rfl
        · exact hMem k hk
  | storeReg addr src =>
      constructor
      · exact hRegs
      · intro k hk
        simp only [execMemInstr, memWrite]
        split
        · exact hRegs src
        · exact hMem k hk
  | addImm dst src c =>
      constructor
      · intro r
        simp only [execMemInstr, regWrite]
        split
        · rw [hRegs src]
        · exact hRegs r
      · intro k hk
        exact hMem k hk

private theorem execMemBlock_preserves_equivExcept
    (a : Nat) (blk : List MemInstr) :
    ∀ s1 s2, blockNoRead a blk = true → equivExcept a s1 s2 →
      equivExcept a (execMemBlock s1 blk) (execMemBlock s2 blk) := by
  induction blk with
  | nil =>
      intro s1 s2 _ hEq
      exact hEq
  | cons i rest ih =>
      intro s1 s2 hNR hEq
      simp only [blockNoRead, Bool.and_eq_true] at hNR
      exact ih _ _ hNR.2 (execMemInstr_preserves_equivExcept a i s1 s2 hNR.1 hEq)

private theorem execMemBlock_append (st : MemState) (b1 b2 : List MemInstr) :
    execMemBlock st (b1 ++ b2) = execMemBlock (execMemBlock st b1) b2 := by
  induction b1 generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (execMemInstr st i)

/-- **Theorem 2a (Positive Soundness — Intra-Block Dead-Store Elimination)**:
    If `store a v1` is followed by `mid` (which never loads from `a`) and then
    overwritten by `store a v2`, eliminating the dead first store `store a v1`
    produces the exact same final register file AND the exact same final memory
    at EVERY address `k`. -/
theorem intra_block_dse_sound
    (a : Nat) (v1 v2 : Int) (mid : List MemInstr) (st : MemState)
    (hNoRead : blockNoRead a mid = true) :
    let orig := execMemBlock st ((.store a v1 :: mid) ++ [.store a v2])
    let opt  := execMemBlock st (mid ++ [.store a v2])
    (∀ r, orig.regs r = opt.regs r) ∧ (∀ k, orig.mem k = opt.mem k) := by
  have hInit : equivExcept a (execMemInstr st (.store a v1)) st := by
    constructor
    · intro r; rfl
    · intro k hk
      simp only [execMemInstr, memWrite, beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
  have hMid := execMemBlock_preserves_equivExcept a mid _ _ hNoRead hInit
  rcases hMid with ⟨hRegs, hMem⟩
  constructor
  · intro r
    simp only [List.cons_append, execMemBlock, execMemBlock_append, execMemInstr]
    exact hRegs r
  · intro k
    simp only [List.cons_append, execMemBlock, execMemBlock_append, execMemInstr, memWrite]
    by_cases hk : k = a
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
      exact hMem k hk

/--
info: 'ZedVerify.WaveO6OptSound.intra_block_dse_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.intra_block_dse_sound

/-- Loop execution with in-loop store: on each of `n` iterations, run `body`
    (which updates register `valReg` and may access other memory addresses) and
    then execute `storeReg a valReg`. -/
def execLoopWithStore (n : Nat) (body : List MemInstr) (a valReg : Nat)
    (st : MemState) : MemState :=
  match n with
  | 0 => st
  | k + 1 =>
      let st1 := execMemBlock st body
      let st2 := execMemInstr st1 (.storeReg a valReg)
      execLoopWithStore k body a valReg st2

/-- Loop execution without the in-loop store (register-only iterations). -/
def execLoopNoStore (n : Nat) (body : List MemInstr) (st : MemState) : MemState :=
  match n with
  | 0 => st
  | k + 1 => execLoopNoStore k body (execMemBlock st body)

/-- Sunk loop: execute all `n` iterations without storing to `a`, then execute
    one final `storeReg a valReg` after the loop exits. -/
def execLoopSunk (n : Nat) (body : List MemInstr) (a valReg : Nat)
    (st : MemState) : MemState :=
  execMemInstr (execLoopNoStore n body st) (.storeReg a valReg)

/-- Guarded sunk loop: only emits the post-loop store when `n > 0`. -/
def execLoopSunkGuarded (n : Nat) (body : List MemInstr) (a valReg : Nat)
    (st : MemState) : MemState :=
  if n == 0 then st else execLoopSunk n body a valReg st

private theorem blockNoRead_of_disjoint (a : Nat) (blk : List MemInstr)
    (h : blockDisjointAddr a blk = true) : blockNoRead a blk = true := by
  induction blk with
  | nil => rfl
  | cons i rest ih =>
      simp only [blockDisjointAddr, Bool.and_eq_true] at h
      simp only [blockNoRead, Bool.and_eq_true]
      refine ⟨?_, ih h.2⟩
      cases i with
      | load _ addr => exact h.1
      | store _ _ => rfl
      | storeReg _ _ => rfl
      | addImm _ _ _ => rfl

private theorem loop_with_store_equivExcept
    (body : List MemInstr) (a valReg : Nat)
    (hDisj : blockDisjointAddr a body = true) :
    ∀ n s1 s2, equivExcept a s1 s2 →
      equivExcept a (execLoopWithStore n body a valReg s1)
                    (execLoopNoStore n body s2) := by
  have hNR := blockNoRead_of_disjoint a body hDisj
  intro n
  induction n with
  | zero =>
      intro s1 s2 hEq
      exact hEq
  | succ k ih =>
      intro s1 s2 hEq
      have hBody := execMemBlock_preserves_equivExcept a body s1 s2 hNR hEq
      have hAfterStore : equivExcept a
          (execMemInstr (execMemBlock s1 body) (.storeReg a valReg))
          (execMemBlock s2 body) := by
        rcases hBody with ⟨hR, hM⟩
        constructor
        · exact hR
        · intro m hm
          simp only [execMemInstr, memWrite, beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
          exact hM m hm
      exact ih _ _ hAfterStore

private theorem loop_with_store_final_addr_val
    (body : List MemInstr) (a valReg : Nat)
    (hDisj : blockDisjointAddr a body = true) :
    ∀ k s1 s2, equivExcept a s1 s2 →
      (execLoopWithStore (k + 1) body a valReg s1).mem a =
      (execLoopNoStore (k + 1) body s2).regs valReg := by
  have hNR := blockNoRead_of_disjoint a body hDisj
  intro k
  induction k with
  | zero =>
      intro s1 s2 hEq
      have hBody := execMemBlock_preserves_equivExcept a body s1 s2 hNR hEq
      simp only [execLoopWithStore, execLoopNoStore, execMemInstr, memWrite,
                 beq_self_eq_true, ↓reduceIte]
      exact hBody.1 valReg
  | succ k ih =>
      intro s1 s2 hEq
      have hBody := execMemBlock_preserves_equivExcept a body s1 s2 hNR hEq
      have hStep : equivExcept a
          (execMemInstr (execMemBlock s1 body) (.storeReg a valReg))
          (execMemBlock s2 body) := by
        rcases hBody with ⟨hR, hM⟩
        constructor
        · exact hR
        · intro m hm
          simp only [execMemInstr, memWrite, beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
          exact hM m hm
      exact ih _ _ hStep

/-- **Theorem 2b (Positive Soundness — Loop-Invariant Unique-Address Store Sinking)**:
    For any positive trip count `n = k + 1` and any loop body disjoint from the
    invariant address `a` (no reads or aliasing stores to `a`), sinking
    `storeReg a valReg` out of the loop preserves BOTH the final register file
    and the final memory at EVERY address `m`. -/
theorem loop_invariant_store_sink_sound
    (k : Nat) (body : List MemInstr) (a valReg : Nat) (st : MemState)
    (hDisj : blockDisjointAddr a body = true) :
    let orig := execLoopWithStore (k + 1) body a valReg st
    let sunk := execLoopSunk (k + 1) body a valReg st
    (∀ r, orig.regs r = sunk.regs r) ∧ (∀ m, orig.mem m = sunk.mem m) := by
  have hSelf : equivExcept a st st := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hEq := loop_with_store_equivExcept body a valReg hDisj (k + 1) st st hSelf
  have hAtA := loop_with_store_final_addr_val body a valReg hDisj k st st hSelf
  constructor
  · intro r
    exact hEq.1 r
  · intro m
    simp only [execLoopSunk, execMemInstr, memWrite]
    by_cases hm : m = a
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte]
      exact hAtA
    · simp only [beq_false_of_ne hm, Bool.false_eq_true, ↓reduceIte]
      exact hEq.2 m hm

/--
info: 'ZedVerify.WaveO6OptSound.loop_invariant_store_sink_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.loop_invariant_store_sink_sound

/-- **Theorem 2c (Positive Soundness — Guarded Store Sinking for ALL Trip Counts `n : Nat`)**:
    Guarding the sunk post-loop store with `n > 0` makes store sinking sound for
    ALL trip counts `n : Nat`, including `n = 0`. -/
theorem loop_store_sink_guarded_all_trips_sound
    (n : Nat) (body : List MemInstr) (a valReg : Nat) (st : MemState)
    (hDisj : blockDisjointAddr a body = true) :
    let orig := execLoopWithStore n body a valReg st
    let sunk := execLoopSunkGuarded n body a valReg st
    (∀ r, orig.regs r = sunk.regs r) ∧ (∀ m, orig.mem m = sunk.mem m) := by
  cases n with
  | zero =>
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k =>
      simpa only [execLoopSunkGuarded, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte] using
        loop_invariant_store_sink_sound k body a valReg st hDisj

/--
info: 'ZedVerify.WaveO6OptSound.loop_store_sink_guarded_all_trips_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.loop_store_sink_guarded_all_trips_sound

/-- **Negative Control 2a (`neg_dse_intervening_load_unsound`)**:
    When an intervening load `load r0 10` exists between `store 10 42` and
    `store 10 99`, eliminating `store 10 42` changes `r0` from `42` to `0`. -/
theorem neg_dse_intervening_load_unsound :
    let initSt : MemState := ⟨fun _ => 0, fun _ => 0⟩
    let mid : List MemInstr := [.load 0 10]
    let orig := execMemBlock initSt ((.store 10 42 :: mid) ++ [.store 10 99])
    let opt  := execMemBlock initSt (mid ++ [.store 10 99])
    blockNoRead 10 mid = false ∧
    orig.regs 0 = 42 ∧
    opt.regs 0 = 0 ∧
    orig.regs 0 ≠ opt.regs 0 := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_dse_intervening_load_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_dse_intervening_load_unsound

/-- **Negative Control 2b (`neg_store_sink_aliasing_store_unsound`)**:
    When an intervening aliasing store (`store 5 77`) writes to the same address
    `a = 5` and a load (`load 1 5`) observes `a = 5` in the loop body, sinking
    `storeReg 5 0` out of the loop breaks register/memory equivalence
    (`orig.regs 1 = 10 ≠ 77 = sunk.regs 1`). -/
theorem neg_store_sink_aliasing_store_unsound :
    let initSt : MemState := ⟨fun _ => 0, fun _ => 0⟩
    let body : List MemInstr := [.load 1 5, .addImm 0 0 10, .store 5 77]
    let orig := execLoopWithStore 2 body 5 0 initSt
    let sunk := execLoopSunk 2 body 5 0 initSt
    blockDisjointAddr 5 body = false ∧
    orig.regs 1 = 10 ∧
    sunk.regs 1 = 77 ∧
    orig.regs 1 ≠ sunk.regs 1 := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_store_sink_aliasing_store_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_store_sink_aliasing_store_unsound

/-- **Negative Control 2c (`neg_store_sink_zero_trip_unguarded_unsound`)**:
    On a zero-trip loop (`n = 0`), an unguarded sunk store overwrites `mem[5]`
    with `regs[0] = 0` instead of preserving `mem[5] = 999`. -/
theorem neg_store_sink_zero_trip_unguarded_unsound :
    let initSt : MemState := ⟨fun _ => 0, fun k => if k == 5 then 999 else 0⟩
    let body : List MemInstr := [.addImm 0 0 1]
    let orig := execLoopWithStore 0 body 5 0 initSt
    let sunk := execLoopSunk 0 body 5 0 initSt
    orig.mem 5 = 999 ∧ sunk.mem 5 = 0 ∧ orig.mem 5 ≠ sunk.mem 5 := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_store_sink_zero_trip_unguarded_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_store_sink_zero_trip_unguarded_unsound


/-! ============================================================================
    Part 3: Closure Devirtualization (`call_indirect(sym_addr f) == call f`)
    ============================================================================ -/

/-- Static function symbol identifier. -/
abbrev SymId := Nat

/-- Captured closure environment (list of boxed/unboxed captured words). -/
abbrev ClosureEnv := List Int

/-- Runtime value passed to and returned from functions. -/
abbrev RtVal := Int

/-- Function implementation: takes captured environment + call argument, returns result. -/
abbrev FnImpl := ClosureEnv → RtVal → RtVal

/-- Program symbol table mapping static `SymId` to optional implementation. -/
abbrev SymTable := SymId → Option FnImpl

/-- Runtime callee representation: either a raw zero-capture function symbol
    address (`sym_addr f`) or a heap/stack closure `(f, env)`. -/
inductive CalleeVal where
  | symAddr (f : SymId)
  | closure (f : SymId) (env : ClosureEnv)
  deriving DecidableEq, Repr

/-- Direct call `call f(env, arg)`: resolves `f` directly in `tbl`. -/
def callDirect (tbl : SymTable) (f : SymId) (env : ClosureEnv) (arg : RtVal) : Option RtVal :=
  match tbl f with
  | some impl => some (impl env arg)
  | none => none

/-- Indirect call `call_indirect(callee, arg)`: dispatches through `CalleeVal`. -/
def callIndirect (tbl : SymTable) (callee : CalleeVal) (arg : RtVal) : Option RtVal :=
  match callee with
  | .symAddr f => callDirect tbl f [] arg
  | .closure f env => callDirect tbl f env arg

/-- **Theorem 3a (Positive Soundness — `call_indirect(sym_addr f) == call f`)**:
    For every symbol table `tbl`, static function symbol `f`, and argument `arg`,
    an indirect call through `sym_addr f` is identically equal to a direct call
    to `f` with empty capture environment. -/
theorem closure_devirt_sym_addr_sound (tbl : SymTable) (f : SymId) (arg : RtVal) :
    callIndirect tbl (.symAddr f) arg = callDirect tbl f [] arg := by
  rfl

/--
info: 'ZedVerify.WaveO6OptSound.closure_devirt_sym_addr_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.closure_devirt_sym_addr_sound

/-- **Theorem 3b (Positive Soundness — Known-Closure Devirtualization)**:
    For every symbol table `tbl`, known code symbol `f`, captured environment
    `env`, and argument `arg`, devirtualizing `call_indirect(closure f env, arg)`
    to `callDirect f env arg` is identically equal. -/
theorem closure_devirt_known_closure_sound
    (tbl : SymTable) (f : SymId) (env : ClosureEnv) (arg : RtVal) :
    callIndirect tbl (.closure f env) arg = callDirect tbl f env arg := by
  rfl

/--
info: 'ZedVerify.WaveO6OptSound.closure_devirt_known_closure_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.closure_devirt_known_closure_sound

/-- Callee expression in SSA IR: either a statically known `sym_addr f`,
    a statically known `closure f env`, or a dynamic register holding a callee. -/
inductive CalleeExpr where
  | constSym (f : SymId)
  | constClosure (f : SymId) (env : ClosureEnv)
  | dynReg (r : Nat)
  deriving DecidableEq, Repr

/-- Call-site IR instruction. -/
inductive CallSite where
  | direct (f : SymId) (env : ClosureEnv) (arg : RtVal)
  | indirect (callee : CalleeExpr) (arg : RtVal)
  deriving DecidableEq, Repr

/-- Devirtualization pass on a single `CallSite`: rewrites statically known
    `constSym` and `constClosure` indirect calls into direct calls; leaves
    dynamic register calls untouched. -/
def devirtCallSite : CallSite → CallSite
  | .direct f env arg => .direct f env arg
  | .indirect (.constSym f) arg => .direct f [] arg
  | .indirect (.constClosure f env) arg => .direct f env arg
  | .indirect (.dynReg r) arg => .indirect (.dynReg r) arg

/-- Devirtualize a block of call sites. -/
def devirtBlock (sites : List CallSite) : List CallSite :=
  sites.map devirtCallSite

/-- Evaluate a single `CallSite` given `tbl` and dynamic callee register file `cregs`. -/
def evalCallSite (tbl : SymTable) (cregs : Nat → CalleeVal) : CallSite → Option RtVal
  | .direct f env arg => callDirect tbl f env arg
  | .indirect (.constSym f) arg => callIndirect tbl (.symAddr f) arg
  | .indirect (.constClosure f env) arg => callIndirect tbl (.closure f env) arg
  | .indirect (.dynReg r) arg => callIndirect tbl (cregs r) arg

/-- Evaluate a block of call sites to the list of their return values. -/
def evalCallBlock (tbl : SymTable) (cregs : Nat → CalleeVal) (sites : List CallSite) :
    List (Option RtVal) :=
  sites.map (evalCallSite tbl cregs)

/-- **Theorem 3c (Positive Soundness — Block-Level Closure Devirtualization Pass)**:
    Running `devirtBlock` over any list of call sites produces the exact same
    sequence of return values as the unoptimized block for every `tbl` and every
    dynamic callee environment `cregs`. -/
theorem closure_devirt_block_sound
    (tbl : SymTable) (cregs : Nat → CalleeVal) (sites : List CallSite) :
    evalCallBlock tbl cregs (devirtBlock sites) = evalCallBlock tbl cregs sites := by
  induction sites with
  | nil => rfl
  | cons s rest ih =>
      simp only [devirtBlock, evalCallBlock, List.map] at ih ⊢
      have hHead : evalCallSite tbl cregs (devirtCallSite s) = evalCallSite tbl cregs s := by
        cases s with
        | direct f env arg => rfl
        | indirect ce arg =>
            cases ce with
            | constSym f => rfl
            | constClosure f env => rfl
            | dynReg r => rfl
      rw [hHead, ih]

/--
info: 'ZedVerify.WaveO6OptSound.closure_devirt_block_sound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.closure_devirt_block_sound

/-- **Negative Control 3 (`neg_devirt_dynamic_callee_unsound`)**:
    Speculatively devirtualizing a dynamic callee register `dynReg 0` to `f = 1`
    without a known-symbol proof or runtime guard fails when `cregs 0 = .symAddr 2`:
    `evalCallSite` returns `some 20` instead of `some 11`. -/
theorem neg_devirt_dynamic_callee_unsound :
    let tbl : SymTable := fun id =>
      if id == 1 then some (fun _ x => x + 1)
      else if id == 2 then some (fun _ x => x * 2)
      else none
    let cregs : Nat → CalleeVal := fun _ => .symAddr 2
    let orig := evalCallSite tbl cregs (.indirect (.dynReg 0) 10)
    let badDevirt := evalCallSite tbl cregs (.direct 1 [] 10)
    orig = some 20 ∧ badDevirt = some 11 ∧ orig ≠ badDevirt := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_devirt_dynamic_callee_unsound' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_devirt_dynamic_callee_unsound


/-! ============================================================================
    Part 4: Hilbert & Morton 2D Space-Filling Curve Bijectivity
            (`decode (encode x y) = (x, y)` for arbitrary bounded bit-width `k`)
    ============================================================================ -/

/-! ### Part 4A: Morton (Z-Order) 2D Curve -/

/-- Spread the low `k` bits of `x` into even bit positions `0, 2, ..., 2*(k-1)`. -/
def spreadBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) + 4 * spreadBits k (x / 2)

/-- Compact even bit positions `0, 2, ..., 2*(k-1)` of `z` back into bits `0..k-1`. -/
def compactBits : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z => (z % 2) + 2 * compactBits k (z / 4)

/-- 2D Morton (Z-order) encoding for `k`-bit coordinates `(x, y)`:
    interleaves bits of `x` at even positions and bits of `y` at odd positions. -/
def mortonEncode (k x y : Nat) : Nat :=
  spreadBits k x + 2 * spreadBits k y

/-- 2D Morton (Z-order) decoding for `k`-bit coordinates from a `2*k`-bit code `d`. -/
def mortonDecode (k d : Nat) : Nat × Nat :=
  (compactBits k d, compactBits k (d / 2))

private theorem spreadBits_bound (k x : Nat) :
    3 * spreadBits k x + 1 ≤ 2 ^ (2 * k) := by
  induction k generalizing x with
  | zero => simp [spreadBits]
  | succ k ih =>
      have hStep := ih (x / 2)
      have hPow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        omega
      simp only [spreadBits]
      omega

/-- **Theorem 4a (Positive Soundness — Morton 2D Output Range Bound)**:
    For any bit-width `k` and any coordinates `x, y`, `mortonEncode k x y < 2 ^ (2 * k)`. -/
theorem morton_encode_bound (k x y : Nat) :
    mortonEncode k x y < 2 ^ (2 * k) := by
  have hx := spreadBits_bound k x
  have hy := spreadBits_bound k y
  unfold mortonEncode
  omega

/--
info: 'ZedVerify.WaveO6OptSound.morton_encode_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.morton_encode_bound

private theorem compactBits_morton_fst (k x y : Nat) :
    compactBits k (spreadBits k x + 2 * spreadBits k y) = x % 2 ^ k := by
  induction k generalizing x y with
  | zero =>
      simp [compactBits, Nat.mod_one]
  | succ k ih =>
      simp only [spreadBits, compactBits]
      have hMod2 : (x % 2 + 4 * spreadBits k (x / 2) + 2 * (y % 2 + 4 * spreadBits k (y / 2))) % 2 =
          x % 2 := by
        omega
      have hDiv4 : (x % 2 + 4 * spreadBits k (x / 2) + 2 * (y % 2 + 4 * spreadBits k (y / 2))) / 4 =
          spreadBits k (x / 2) + 2 * spreadBits k (y / 2) := by
        omega
      rw [hMod2, hDiv4, ih (x / 2) (y / 2)]
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow]
      have hRec : x % 2 + 2 * (x / 2 % 2 ^ k) = x % (2 * 2 ^ k) := by
        have hDiv : x / 2 % 2 ^ k = (x % (2 * 2 ^ k)) / 2 := by
          rw [Nat.mod_mul_right_div_self]
        rw [hDiv]
        have hModEq : x % 2 = (x % (2 * 2 ^ k)) % 2 := by
          rw [Nat.mod_mul_right_mod]
        rw [hModEq]
        omega
      exact hRec

private theorem compactBits_morton_snd (k x y : Nat) :
    compactBits k ((spreadBits k x + 2 * spreadBits k y) / 2) = y % 2 ^ k := by
  induction k generalizing x y with
  | zero =>
      simp [compactBits, Nat.mod_one]
  | succ k ih =>
      simp only [spreadBits, compactBits]
      have hMod2 : ((x % 2 + 4 * spreadBits k (x / 2) + 2 * (y % 2 + 4 * spreadBits k (y / 2))) / 2) % 2 =
          y % 2 := by
        omega
      have hDiv4 : ((x % 2 + 4 * spreadBits k (x / 2) + 2 * (y % 2 + 4 * spreadBits k (y / 2))) / 2) / 4 =
          (spreadBits k (x / 2) + 2 * spreadBits k (y / 2)) / 2 := by
        omega
      rw [hMod2, hDiv4, ih (x / 2) (y / 2)]
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow]
      have hRec : y % 2 + 2 * (y / 2 % 2 ^ k) = y % (2 * 2 ^ k) := by
        have hDiv : y / 2 % 2 ^ k = (y % (2 * 2 ^ k)) / 2 := by
          rw [Nat.mod_mul_right_div_self]
        rw [hDiv]
        have hModEq : y % 2 = (y % (2 * 2 ^ k)) % 2 := by
          rw [Nat.mod_mul_right_mod]
        rw [hModEq]
        omega
      exact hRec

/-- **Theorem 4b (Positive Soundness — Morton 2D Left Inverse `decode(encode(x, y)) = (x, y)`)**:
    For ANY bit-width `k : Nat` and any bounded coordinates `x < 2^k`, `y < 2^k`,
    decoding the Morton code recovers `(x, y)` exactly. -/
theorem morton_decode_encode (k x y : Nat) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    mortonDecode k (mortonEncode k x y) = (x, y) := by
  unfold mortonDecode mortonEncode
  rw [compactBits_morton_fst, compactBits_morton_snd,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/--
info: 'ZedVerify.WaveO6OptSound.morton_decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.morton_decode_encode

/-- **Theorem 4c (Positive Soundness — Morton 2D Right Inverse `encode(decode(d)) = d`)**:
    For ANY bit-width `k : Nat` and any bounded Morton index `d < 2 ^ (2 * k)`,
    re-encoding `mortonDecode k d` recovers `d` exactly — completing the full
    bijection `[0, 2^k) × [0, 2^k) ≅ [0, 2^(2*k))`. -/
theorem morton_encode_decode (k d : Nat) (hd : d < 2 ^ (2 * k)) :
    let p := mortonDecode k d
    mortonEncode k p.1 p.2 = d := by
  induction k generalizing d with
  | zero =>
      simp only [mortonEncode, spreadBits]
      simp only [Nat.mul_zero, Nat.pow_zero] at hd
      omega
  | succ k ih =>
      have hPow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        omega
      have hd4 : d / 4 < 2 ^ (2 * k) := by omega
      have hRec := ih (d / 4) hd4
      simp only [mortonDecode, mortonEncode] at hRec ⊢
      simp only [compactBits, spreadBits]
      have h1 : (d % 2 + 2 * compactBits k (d / 4)) % 2 = d % 2 := by omega
      have h2 : (d % 2 + 2 * compactBits k (d / 4)) / 2 = compactBits k (d / 4) := by omega
      have h3 : (d / 2 % 2 + 2 * compactBits k (d / 2 / 4)) % 2 = d / 2 % 2 := by omega
      have h4 : (d / 2 % 2 + 2 * compactBits k (d / 2 / 4)) / 2 = compactBits k (d / 2 / 4) := by omega
      have hDivComm : d / 2 / 4 = d / 4 / 2 := by omega
      rw [h1, h2, h3, h4, hDivComm]
      omega

/--
info: 'ZedVerify.WaveO6OptSound.morton_encode_decode' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.morton_encode_decode


/-! ### Part 4B: Hilbert 2D Space-Filling Curve -/

/-- Recursive 2D Hilbert curve encoder for order `k` (grid `2^k × 2^k`).
    Each quadrant applies an involutive sub-square orientation transform:
      - `q = 0` (`rx=0, ry=0`): `(lx, ly) ↦ (ly, lx)`
      - `q = 1` (`rx=0, ry=1`): `(lx, ly) ↦ (lx, ly)`
      - `q = 2` (`rx=1, ry=1`): `(lx, ly) ↦ (lx, ly)`
      - `q = 3` (`rx=1, ry=0`): `(lx, ly) ↦ (s - 1 - ly, s - 1 - lx)`. -/
def hilbertEncode : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
      let s := 2 ^ k
      let rx := x / s
      let ry := y / s
      let lx := x % s
      let ly := y % s
      if rx == 0 then
        if ry == 0 then
          hilbertEncode k ly lx
        else
          s * s + hilbertEncode k lx ly
      else
        if ry == 1 then
          2 * (s * s) + hilbertEncode k lx ly
        else
          3 * (s * s) + hilbertEncode k (s - 1 - ly) (s - 1 - lx)

/-- Recursive 2D Hilbert curve decoder for order `k` (grid `2^k × 2^k`). -/
def hilbertDecode : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | k + 1, d =>
      let s := 2 ^ k
      let q := d / (s * s)
      let rem := d % (s * s)
      let p := hilbertDecode k rem
      let lx := p.1
      let ly := p.2
      if q == 0 then
        (ly, lx)
      else if q == 1 then
        (lx, s + ly)
      else if q == 2 then
        (s + lx, s + ly)
      else
        (s + (s - 1 - ly), s - 1 - lx)

private theorem pow_two_mul_self (k : Nat) : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by
  rw [← Nat.pow_add, Nat.two_mul]

private theorem mul_add_div_eq (s q r : Nat) (hs : 0 < s) (hr : r < s) :
    (q * s + r) / s = q := by
  rw [Nat.mul_comm q s, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, Nat.add_zero]

private theorem mul_add_mod_eq (s q r : Nat) (hr : r < s) :
    (q * s + r) % s = r := by
  rw [Nat.mul_comm q s, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem add_div_self_eq (s r : Nat) (hs : 0 < s) (hr : r < s) :
    (s + r) / s = 1 := by
  have h := mul_add_div_eq s 1 r hs hr
  simpa only [Nat.one_mul] using h

private theorem add_mod_self_eq (s r : Nat) (hr : r < s) :
    (s + r) % s = r := by
  have h := mul_add_mod_eq s 1 r hr
  simpa only [Nat.one_mul] using h

/-- **Theorem 4d (Positive Soundness — Hilbert 2D Output Range Bound)**:
    For any order `k : Nat` and any coordinates `x, y`, `hilbertEncode k x y < 2 ^ (2 * k)`. -/
theorem hilbert_encode_bound (k x y : Nat) :
    hilbertEncode k x y < 2 ^ (2 * k) := by
  induction k generalizing x y with
  | zero =>
      simp [hilbertEncode]
  | succ k ih =>
      have hSq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := pow_two_mul_self k
      have hPow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        omega
      simp only [hilbertEncode]
      split
      · split
        · have h := ih (y % 2 ^ k) (x % 2 ^ k); omega
        · have h := ih (x % 2 ^ k) (y % 2 ^ k); omega
      · split
        · have h := ih (x % 2 ^ k) (y % 2 ^ k); omega
        · have h := ih (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k); omega

/--
info: 'ZedVerify.WaveO6OptSound.hilbert_encode_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.hilbert_encode_bound

private theorem hilbert_decode_bound (k d : Nat) :
    (hilbertDecode k d).1 < 2 ^ k ∧ (hilbertDecode k d).2 < 2 ^ k := by
  induction k generalizing d with
  | zero =>
      simp [hilbertDecode]
  | succ k ih =>
      have hSub := ih (d % (2 ^ k * 2 ^ k))
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
      simp only [hilbertDecode]
      split
      · constructor <;> omega
      · split
        · constructor <;> omega
        · split
          · constructor <;> omega
          · constructor <;> omega

/-- **Theorem 4e (Positive Soundness — Hilbert 2D Left Inverse `decode(encode(x, y)) = (x, y)`)**:
    For ANY order `k : Nat` and any bounded coordinates `x < 2^k`, `y < 2^k`,
    decoding the 2D Hilbert index recovers `(x, y)` exactly. -/
theorem hilbert_decode_encode (k x y : Nat) (hx : x < 2 ^ k) (hy : y < 2 ^ k) :
    hilbertDecode k (hilbertEncode k x y) = (x, y) := by
  induction k generalizing x y with
  | zero =>
      simp only [Nat.pow_zero] at hx hy
      simp only [hilbertDecode]
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      rw [hx0, hy0]
  | succ k ih =>
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hSq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := pow_two_mul_self k
      have hSqPos : 0 < 2 ^ k * 2 ^ k := Nat.mul_pos hPos hPos
      have hLxLt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x hPos
      have hLyLt : y % 2 ^ k < 2 ^ k := Nat.mod_lt y hPos
      have hXDecomp : 2 ^ k * (x / 2 ^ k) + x % 2 ^ k = x := Nat.div_add_mod x (2 ^ k)
      have hYDecomp : 2 ^ k * (y / 2 ^ k) + y % 2 ^ k = y := Nat.div_add_mod y (2 ^ k)
      have hRxLt2 : x / 2 ^ k < 2 := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm]
        omega
      have hRyLt2 : y / 2 ^ k < 2 := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm]
        omega
      have hRxCases : x / 2 ^ k = 0 ∨ x / 2 ^ k = 1 := by
        cases h : x / 2 ^ k with
        | zero => exact Or.inl rfl
        | succ n =>
            cases n with
            | zero => exact Or.inr rfl
            | succ m => rw [h] at hRxLt2; omega
      have hRyCases : y / 2 ^ k = 0 ∨ y / 2 ^ k = 1 := by
        cases h : y / 2 ^ k with
        | zero => exact Or.inl rfl
        | succ n =>
            cases n with
            | zero => exact Or.inr rfl
            | succ m => rw [h] at hRyLt2; omega
      simp only [hilbertEncode, hilbertDecode]
      rcases hRxCases with hrx0 | hrx1
      · rcases hRyCases with hry0 | hry1
        · -- Quadrant 0: rx = 0, ry = 0
          have hSubLt : hilbertEncode k (y % 2 ^ k) (x % 2 ^ k) < 2 ^ k * 2 ^ k := by
            rw [hSq]; exact hilbert_encode_bound k _ _
          have hDiv0 : hilbertEncode k (y % 2 ^ k) (x % 2 ^ k) / (2 ^ k * 2 ^ k) = 0 :=
            Nat.div_eq_of_lt hSubLt
          have hMod0 : hilbertEncode k (y % 2 ^ k) (x % 2 ^ k) % (2 ^ k * 2 ^ k) =
              hilbertEncode k (y % 2 ^ k) (x % 2 ^ k) := Nat.mod_eq_of_lt hSubLt
          simp only [hrx0, hry0, beq_self_eq_true, ↓reduceIte, hDiv0, hMod0]
          rw [ih (y % 2 ^ k) (x % 2 ^ k) hLyLt hLxLt]
          rw [hrx0, Nat.mul_zero, Nat.zero_add] at hXDecomp
          rw [hry0, Nat.mul_zero, Nat.zero_add] at hYDecomp
          rw [hXDecomp, hYDecomp]
        · -- Quadrant 1: rx = 0, ry = 1
          have hSubLt : hilbertEncode k (x % 2 ^ k) (y % 2 ^ k) < 2 ^ k * 2 ^ k := by
            rw [hSq]; exact hilbert_encode_bound k _ _
          have hDiv1 : (2 ^ k * 2 ^ k + hilbertEncode k (x % 2 ^ k) (y % 2 ^ k)) / (2 ^ k * 2 ^ k) = 1 :=
            add_div_self_eq (2 ^ k * 2 ^ k) _ hSqPos hSubLt
          have hMod1 : (2 ^ k * 2 ^ k + hilbertEncode k (x % 2 ^ k) (y % 2 ^ k)) % (2 ^ k * 2 ^ k) =
              hilbertEncode k (x % 2 ^ k) (y % 2 ^ k) :=
            add_mod_self_eq (2 ^ k * 2 ^ k) _ hSubLt
          simp only [hrx0, hry1, beq_self_eq_true, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
                     hDiv1, hMod1]
          rw [ih (x % 2 ^ k) (y % 2 ^ k) hLxLt hLyLt]
          rw [hrx0, Nat.mul_zero, Nat.zero_add] at hXDecomp
          rw [hry1, Nat.mul_one] at hYDecomp
          rw [hXDecomp, hYDecomp]
      · rcases hRyCases with hry0 | hry1
        · -- Quadrant 3: rx = 1, ry = 0
          have hSubLt : hilbertEncode k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k) < 2 ^ k * 2 ^ k := by
            rw [hSq]; exact hilbert_encode_bound k _ _
          have hDiv3 : (3 * (2 ^ k * 2 ^ k) + hilbertEncode k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k)) /
              (2 ^ k * 2 ^ k) = 3 :=
            mul_add_div_eq (2 ^ k * 2 ^ k) 3 _ hSqPos hSubLt
          have hMod3 : (3 * (2 ^ k * 2 ^ k) + hilbertEncode k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k)) %
              (2 ^ k * 2 ^ k) = hilbertEncode k (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k) :=
            mul_add_mod_eq (2 ^ k * 2 ^ k) 3 _ hSubLt
          simp only [hrx1, hry0, beq_iff_eq, Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte,
                     hDiv3, hMod3]
          have h3ne0 : ¬ (3 = 0) := by omega
          have h3ne1 : ¬ (3 = 1) := by omega
          have h3ne2 : ¬ (3 = 2) := by omega
          simp only [h3ne0, h3ne1, h3ne2, ↓reduceIte]
          rw [ih (2 ^ k - 1 - y % 2 ^ k) (2 ^ k - 1 - x % 2 ^ k) (by omega) (by omega)]
          rw [hrx1, Nat.mul_one] at hXDecomp
          rw [hry0, Nat.mul_zero, Nat.zero_add] at hYDecomp
          have hxInv : 2 ^ k - 1 - (2 ^ k - 1 - x % 2 ^ k) = x % 2 ^ k := by omega
          have hyInv : 2 ^ k - 1 - (2 ^ k - 1 - y % 2 ^ k) = y % 2 ^ k := by omega
          rw [hxInv, hyInv, hXDecomp, hYDecomp]
        · -- Quadrant 2: rx = 1, ry = 1
          have hSubLt : hilbertEncode k (x % 2 ^ k) (y % 2 ^ k) < 2 ^ k * 2 ^ k := by
            rw [hSq]; exact hilbert_encode_bound k _ _
          have hDiv2 : (2 * (2 ^ k * 2 ^ k) + hilbertEncode k (x % 2 ^ k) (y % 2 ^ k)) / (2 ^ k * 2 ^ k) = 2 :=
            mul_add_div_eq (2 ^ k * 2 ^ k) 2 _ hSqPos hSubLt
          have hMod2 : (2 * (2 ^ k * 2 ^ k) + hilbertEncode k (x % 2 ^ k) (y % 2 ^ k)) % (2 ^ k * 2 ^ k) =
              hilbertEncode k (x % 2 ^ k) (y % 2 ^ k) :=
            mul_add_mod_eq (2 ^ k * 2 ^ k) 2 _ hSubLt
          simp only [hrx1, hry1, beq_self_eq_true, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte,
                     hDiv2, hMod2]
          have h2ne0 : ¬ (2 = 0) := by omega
          have h2ne1 : ¬ (2 = 1) := by omega
          simp only [h2ne0, h2ne1, ↓reduceIte]
          rw [ih (x % 2 ^ k) (y % 2 ^ k) hLxLt hLyLt]
          rw [hrx1, Nat.mul_one] at hXDecomp
          rw [hry1, Nat.mul_one] at hYDecomp
          rw [hXDecomp, hYDecomp]

/--
info: 'ZedVerify.WaveO6OptSound.hilbert_decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.hilbert_decode_encode

/-- **Theorem 4f (Positive Soundness — Hilbert 2D Right Inverse `encode(decode(d)) = d`)**:
    For ANY order `k : Nat` and any bounded Hilbert index `d < 2 ^ (2 * k)`,
    re-encoding `hilbertDecode k d` recovers `d` exactly — completing the full
    bijection `[0, 2^k) × [0, 2^k) ≅ [0, 2^(2*k))`. -/
theorem hilbert_encode_decode (k d : Nat) (hd : d < 2 ^ (2 * k)) :
    let p := hilbertDecode k d
    hilbertEncode k p.1 p.2 = d := by
  induction k generalizing d with
  | zero =>
      simp only [Nat.mul_zero, Nat.pow_zero] at hd
      simp only [hilbertEncode]
      omega
  | succ k ih =>
      have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hSq : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := pow_two_mul_self k
      have hSqPos : 0 < 2 ^ k * 2 ^ k := Nat.mul_pos hPos hPos
      have hPow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
        omega
      have hRemLt : d % (2 ^ k * 2 ^ k) < 2 ^ (2 * k) := by
        rw [← hSq]; exact Nat.mod_lt d hSqPos
      have hQLt : d / (2 ^ k * 2 ^ k) < 4 := by
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm, hSq]
        omega
      have hDDecomp : (2 ^ k * 2 ^ k) * (d / (2 ^ k * 2 ^ k)) + d % (2 ^ k * 2 ^ k) = d :=
        Nat.div_add_mod d (2 ^ k * 2 ^ k)
      have hSub := hilbert_decode_bound k (d % (2 ^ k * 2 ^ k))
      have hRec := ih (d % (2 ^ k * 2 ^ k)) hRemLt
      generalize hpDef : hilbertDecode k (d % (2 ^ k * 2 ^ k)) = p at hSub hRec
      have hp1 : p.1 < 2 ^ k := hSub.1
      have hp2 : p.2 < 2 ^ k := hSub.2
      simp only [hilbertDecode]
      rw [hpDef]
      generalize hQDef : d / (2 ^ k * 2 ^ k) = q at hQLt hDDecomp ⊢
      by_cases hq0 : q = 0
      · -- Quadrant 0
        simp only [hq0, beq_self_eq_true, ↓reduceIte, hilbertEncode]
        have hDiv1 : p.2 / 2 ^ k = 0 := Nat.div_eq_of_lt hp2
        have hDiv2 : p.1 / 2 ^ k = 0 := Nat.div_eq_of_lt hp1
        have hMod1 : p.2 % 2 ^ k = p.2 := Nat.mod_eq_of_lt hp2
        have hMod2 : p.1 % 2 ^ k = p.1 := Nat.mod_eq_of_lt hp1
        simp only [hDiv1, hDiv2, hMod1, hMod2, beq_self_eq_true, ↓reduceIte]
        rw [hRec]
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hDDecomp
        exact hDDecomp
      · by_cases hq1 : q = 1
        · -- Quadrant 1
          simp only [hq1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, hilbertEncode]
          have hDiv1 : p.1 / 2 ^ k = 0 := Nat.div_eq_of_lt hp1
          have hDiv2 : (2 ^ k + p.2) / 2 ^ k = 1 := add_div_self_eq (2 ^ k) p.2 hPos hp2
          have hMod1 : p.1 % 2 ^ k = p.1 := Nat.mod_eq_of_lt hp1
          have hMod2 : (2 ^ k + p.2) % 2 ^ k = p.2 := add_mod_self_eq (2 ^ k) p.2 hp2
          simp only [hDiv1, hDiv2, hMod1, hMod2, Nat.one_ne_zero, ↓reduceIte]
          rw [hRec]
          rw [hq1, Nat.mul_one] at hDDecomp
          exact hDDecomp
        · by_cases hq2 : q = 2
          · -- Quadrant 2
            have h2ne0 : ¬ (2 = 0) := by omega
            have h2ne1 : ¬ (2 = 1) := by omega
            simp only [hq2, beq_iff_eq, h2ne0, h2ne1, ↓reduceIte, hilbertEncode]
            have hDiv1 : (2 ^ k + p.1) / 2 ^ k = 1 := add_div_self_eq (2 ^ k) p.1 hPos hp1
            have hDiv2 : (2 ^ k + p.2) / 2 ^ k = 1 := add_div_self_eq (2 ^ k) p.2 hPos hp2
            have hMod1 : (2 ^ k + p.1) % 2 ^ k = p.1 := add_mod_self_eq (2 ^ k) p.1 hp1
            have hMod2 : (2 ^ k + p.2) % 2 ^ k = p.2 := add_mod_self_eq (2 ^ k) p.2 hp2
            simp only [hDiv1, hDiv2, hMod1, hMod2, Nat.one_ne_zero, ↓reduceIte]
            rw [hRec]
            rw [hq2, Nat.mul_comm] at hDDecomp
            exact hDDecomp
          · -- Quadrant 3
            have hq3 : q = 3 := by omega
            have h3ne0 : ¬ (3 = 0) := by omega
            have h3ne1 : ¬ (3 = 1) := by omega
            have h3ne2 : ¬ (3 = 2) := by omega
            simp only [hq3, beq_iff_eq, h3ne0, h3ne1, h3ne2, ↓reduceIte, hilbertEncode]
            have hDiv1 : (2 ^ k + (2 ^ k - 1 - p.2)) / 2 ^ k = 1 :=
              add_div_self_eq (2 ^ k) (2 ^ k - 1 - p.2) hPos (by omega)
            have hDiv2 : (2 ^ k - 1 - p.1) / 2 ^ k = 0 :=
              Nat.div_eq_of_lt (by omega)
            have hMod1 : (2 ^ k + (2 ^ k - 1 - p.2)) % 2 ^ k = 2 ^ k - 1 - p.2 :=
              add_mod_self_eq (2 ^ k) (2 ^ k - 1 - p.2) (by omega)
            have hMod2 : (2 ^ k - 1 - p.1) % 2 ^ k = 2 ^ k - 1 - p.1 :=
              Nat.mod_eq_of_lt (by omega)
            simp only [hDiv1, hDiv2, hMod1, hMod2, Nat.one_ne_zero,
                       Nat.zero_ne_one, ↓reduceIte]
            have hInv1 : 2 ^ k - 1 - (2 ^ k - 1 - p.1) = p.1 := by omega
            have hInv2 : 2 ^ k - 1 - (2 ^ k - 1 - p.2) = p.2 := by omega
            rw [hInv1, hInv2, hRec]
            rw [hq3, Nat.mul_comm] at hDDecomp
            exact hDDecomp

/--
info: 'ZedVerify.WaveO6OptSound.hilbert_encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.hilbert_encode_decode

/-- **Negative Control 4 (`neg_morton_unbounded_truncates`)**:
    When a coordinate exceeds the `k`-bit bound (`x = 16 ≥ 2^4`), `mortonEncode 4`
    truncates high bits, so `mortonDecode 4 (mortonEncode 4 16 3) = (0, 3) ≠ (16, 3)`
    — proving the bounded bit-width precondition `x < 2^k ∧ y < 2^k` is required. -/
theorem neg_morton_unbounded_truncates :
    mortonDecode 4 (mortonEncode 4 16 3) = (0, 3) ∧
    mortonDecode 4 (mortonEncode 4 16 3) ≠ (16, 3) := by
  decide

/--
info: 'ZedVerify.WaveO6OptSound.neg_morton_unbounded_truncates' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WaveO6OptSound.neg_morton_unbounded_truncates

end ZedVerify.WaveO6OptSound
