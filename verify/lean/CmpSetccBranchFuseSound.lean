/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Compare-SetCC-Branch Fusion & Peephole Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CmpSetccBranchFuseSound.lean
  Mirrors:
    zed/backend/x64_full/x64_peephole.zed
    zed/backend/x64_full/x64_peephole_ext.zed
    zed/backend/x64_full/encode.zed
    zed/backend/x64_full/decode_mem.zed

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering x86-64 compare-setcc-branch fusion,
  zero-idiom lowering, and stack-slot store-to-load forwarding, together with
  explicit fail-closed negative-control counterexample theorems:

    Part 1 — Architectural x86-64 RFLAGS (`ZF, SF, OF, CF`) & `evalCC` Algebra
      - `invertCC_involutive`
      - `evalCC_invertCC`
      - `evalCC_e_cmpFlags`, `evalCC_ne_cmpFlags`
      - `evalCC_b_cmpFlags`, `evalCC_ae_cmpFlags`, `evalCC_be_cmpFlags`, `evalCC_a_cmpFlags`
      - `evalCC_l_cmpFlags`, `evalCC_ge_cmpFlags`, `evalCC_le_cmpFlags`, `evalCC_g_cmpFlags`
      - `evalCC_e_testSelf`, `evalCC_ne_testSelf`, `evalCC_s_testSelf`, `evalCC_ns_testSelf`

    Part 2 — Compare/Test + `set<cc>` + `movzx` + `test` + `jnz`/`jz` Fusion
      - `cmp_setcc_movzx_test_jnz_pc_eq`
      - `cmp_setcc_movzx_test_jz_pc_eq`
      - `test_setcc_movzx_test_jnz_pc_eq`
      - `test_setcc_movzx_test_jz_pc_eq`
      - `cmp_setcc_jnz_fusion_sound`
      - `cmp_setcc_jz_fusion_sound`
      - `test_setcc_jnz_fusion_sound`
      - `test_setcc_jz_fusion_sound`
      - `neg_fuse_live_reg_unsound` (counterexample when `r` IS live after the branch)
      - `neg_fuse_live_flags_unsound` (counterexample when `RFLAGS` IS live after the branch)
      - `neg_setcc_without_movzx_unsound` (counterexample when `movzx` is omitted)

    Part 3 — Zero Idiom `mov r, 0` -> `xor r32, r32` (Iff Flags Dead)
      - `xor32_self_zero`
      - `xor32Flags_self`
      - `mov_zero_to_xor32_regs_mem_pc_eq`
      - `mov_zero_to_xor32_sound_if_flags_dead`
      - `mov_zero_to_xor32_sound_iff_flags_dead`
      - `neg_mov_zero_xor32_live_flags_unsound`

    Part 4 — Store-to-Load Forwarding `mov [rbp-k], r1; mov r2, [rbp-k]` -> `mov r2, r1`
      - `load64_store64_same`
      - `load64_store64_disjoint`
      - `store64_preserves_outside_slot`
      - `store_load_forward_keep_store_sound`
      - `store_load_forward_dead_slot_sound`
      - `store_load_forward_same_reg_nop_sound`
      - `neg_store_load_elim_live_slot_unsound`
      - `neg_store_load_intervening_alias_store_unsound`
      - `neg_store_load_clobbered_rbp_unsound`

    Part 5 — Composed Peephole Pass & Executable Kernel-Checked Witnesses
      - `PeepholeRule`, `ruleSrc`, `ruleDst`, `ruleGuard`, `peepholeRule_sound`
      - Concrete `decide`-checked witnesses across all 14 condition codes and peepholes

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CmpSetccBranchFuseSound.lean
-/

namespace ZedVerify.CmpSetccBranchFuseSound

/-! ============================================================================
    Section 0: x86-64 Architectural Machine Model
    ============================================================================ -/

/-- Architectural x86-64 64-bit general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- 64-bit machine word (`r64`). -/
abbrev Word := BitVec 64

/-- 32-bit machine word (`r32`). -/
abbrev Word32 := BitVec 32

/-- 8-bit byte (`r8` / linear memory byte). -/
abbrev Byte := BitVec 8

/-- Basic-block or instruction target label. -/
abbrev Label := Nat

/-- Register file mapping architectural GPRs to 64-bit words. -/
abbrev RegFile := Reg → Word

/-- Byte-addressed 64-bit linear memory. -/
abbrev Mem := Word → Byte

/-- Concrete architectural x86-64 registers for lemmas and counterexamples. -/
def rax : Reg := ⟨0, by decide⟩
def rcx : Reg := ⟨1, by decide⟩
def rdx : Reg := ⟨2, by decide⟩
def rbx : Reg := ⟨3, by decide⟩
def rsp : Reg := ⟨4, by decide⟩
def rbp : Reg := ⟨5, by decide⟩
def rsi : Reg := ⟨6, by decide⟩
def rdi : Reg := ⟨7, by decide⟩
def r8  : Reg := ⟨8, by decide⟩
def r9  : Reg := ⟨9, by decide⟩

/-- Functional register-file write. -/
def writeReg (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  fun r' => if r' = r then v else rf r'

@[simp] theorem writeReg_same (rf : RegFile) (r : Reg) (v : Word) :
    writeReg rf r v r = v := by
  simp [writeReg]

@[simp] theorem writeReg_ne (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    writeReg rf r v r' = rf r' := by
  simp [writeReg, h]

theorem writeReg_overwrite (rf : RegFile) (r : Reg) (v1 v2 : Word) :
    writeReg (writeReg rf r v1) r v2 = writeReg rf r v2 := by
  funext r'
  by_cases h : r' = r
  · simp [writeReg, h]
  · simp [writeReg, h]

/-- Write low 8 bits of a 64-bit register, preserving the upper 56 bits
    (exact x86-64 `set<cc> r8` / 8-bit partial-register semantics). -/
def writeLow8 (old : Word) (b : Byte) : Word :=
  (old &&& 0xFFFFFFFFFFFFFF00#64) ||| b.zeroExtend 64

/-- Architectural x86-64 `RFLAGS` arithmetic/condition subset (`ZF, SF, OF, CF`). -/
structure RFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Complete x86-64 architectural CPU state. -/
structure CpuState where
  regs  : RegFile
  flags : RFlags
  mem   : Mem
  pc    : Label

/-- Liveness mask describing which architectural state components are observable
    after a code sequence completes. -/
structure LiveSet where
  liveRegs  : Reg → Bool
  liveFlags : Bool
  liveMem   : Word → Bool

/-- Observational equivalence of two x86-64 CPU states modulo dead state:
    PC must match unconditionally, and every live register, live flag set,
    and live memory byte must agree identically. -/
def StateEq (live : LiveSet) (s1 s2 : CpuState) : Prop :=
  s1.pc = s2.pc ∧
  (∀ r, live.liveRegs r = true → s1.regs r = s2.regs r) ∧
  (live.liveFlags = true → s1.flags = s2.flags) ∧
  (∀ a, live.liveMem a = true → s1.mem a = s2.mem a)

theorem StateEq.refl (live : LiveSet) (s : CpuState) : StateEq live s s :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem StateEq.symm {live : LiveSet} {s1 s2 : CpuState} (h : StateEq live s1 s2) :
    StateEq live s2 s1 :=
  ⟨h.1.symm, fun r hr => (h.2.1 r hr).symm, fun hf => (h.2.2.1 hf).symm,
   fun a ha => (h.2.2.2 a ha).symm⟩

theorem StateEq.trans {live : LiveSet} {s1 s2 s3 : CpuState}
    (h12 : StateEq live s1 s2) (h23 : StateEq live s2 s3) :
    StateEq live s1 s3 :=
  ⟨h12.1.trans h23.1,
   fun r hr => (h12.2.1 r hr).trans (h23.2.1 r hr),
   fun hf => (h12.2.2.1 hf).trans (h23.2.2.1 hf),
   fun a ha => (h12.2.2.2 a ha).trans (h23.2.2.2 a ha)⟩

/-- All-live observation mask (exact full architectural state equality). -/
def liveAll : LiveSet :=
  { liveRegs := fun _ => true
  , liveFlags := true
  , liveMem := fun _ => true }

/-- Observation mask with one register `r` dead and `RFLAGS` dead (everything else live). -/
def liveExceptRegAndFlags (r : Reg) : LiveSet :=
  { liveRegs := fun r' => decide (r' ≠ r)
  , liveFlags := false
  , liveMem := fun _ => true }

/-- Observation mask with only `RFLAGS` dead (all registers and memory live). -/
def liveExceptFlags : LiveSet :=
  { liveRegs := fun _ => true
  , liveFlags := false
  , liveMem := fun _ => true }

/-! ============================================================================
    Section 1: Little-Endian 64-Bit Linear Memory (`load64` / `store64`)
    ============================================================================ -/

/-- Functional single-byte memory store. -/
def storeByte (m : Mem) (addr : Word) (b : Byte) : Mem :=
  fun a => if a = addr then b else m a

/-- Little-endian 64-bit store to `[addr, addr + 8)`. -/
def store64 (m : Mem) (addr : Word) (v : Word) : Mem :=
  let m0 := storeByte m  (addr + 0#64) (v.extractLsb' 0  8)
  let m1 := storeByte m0 (addr + 1#64) (v.extractLsb' 8  8)
  let m2 := storeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := storeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  let m4 := storeByte m3 (addr + 4#64) (v.extractLsb' 32 8)
  let m5 := storeByte m4 (addr + 5#64) (v.extractLsb' 40 8)
  let m6 := storeByte m5 (addr + 6#64) (v.extractLsb' 48 8)
  storeByte m6 (addr + 7#64) (v.extractLsb' 56 8)

/-- Little-endian 64-bit load from `[addr, addr + 8)`. -/
def load64 (m : Mem) (addr : Word) : Word :=
  m (addr + 7#64) ++ m (addr + 6#64) ++ m (addr + 5#64) ++ m (addr + 4#64) ++
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m (addr + 0#64)

/-- Byte membership predicate for the 8-byte slot `[base, base + 8)` modulo `2^64`. -/
def inSlot64 (base a : Word) : Bool :=
  (a - base).ult 8#64

/-- Disjointness predicate for two 8-byte slots `[a1, a1+8)` and `[a2, a2+8)`. -/
def DisjointSlots64 (a1 a2 : Word) : Prop :=
  ∀ i j : BitVec 64, i.ult 8#64 = true → j.ult 8#64 = true → a1 + i ≠ a2 + j

private theorem add_offset_ne (addr : Word) (i j : BitVec 64) (h : i ≠ j) :
    addr + i ≠ addr + j := by
  intro heq
  apply h
  have := congrArg (fun x => x - addr) heq
  simpa using this

private theorem add_sub_cancel_left64 (a b : Word) : (a + b) - a = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

private theorem add_sub_cancel64 (a b : Word) : a + (b - a) = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

private theorem reassemble_bytes64 (v : Word) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have hc : i - 8 < 8 := by omega
      have hsum : 8 + (i - 8) = i := by omega
      simp [h8, hc, hsum]
    · by_cases h24 : i < 24
      · have hc1 : ¬ (i - 8 < 8) := by omega
        have hc2 : i - 8 - 8 < 8 := by omega
        have hsum : 16 + (i - 8 - 8) = i := by omega
        simp [h8, hc1, hc2, hsum]
      · by_cases h32 : i < 32
        · have hc1 : ¬ (i - 8 < 8) := by omega
          have hc2 : ¬ (i - 8 - 8 < 8) := by omega
          have hc3 : i - 8 - 8 - 8 < 8 := by omega
          have hsum : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [h8, hc1, hc2, hc3, hsum]
        · by_cases h40 : i < 40
          · have hc1 : ¬ (i - 8 < 8) := by omega
            have hc2 : ¬ (i - 8 - 8 < 8) := by omega
            have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
            have hc4 : i - 8 - 8 - 8 - 8 < 8 := by omega
            have hsum : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [h8, hc1, hc2, hc3, hc4, hsum]
          · by_cases h48 : i < 48
            · have hc1 : ¬ (i - 8 < 8) := by omega
              have hc2 : ¬ (i - 8 - 8 < 8) := by omega
              have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
              have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
              have hc5 : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              have hsum : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [h8, hc1, hc2, hc3, hc4, hc5, hsum]
            · by_cases h56 : i < 56
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hsum : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hsum]
              · have hc1 : ¬ (i - 8 < 8) := by omega
                have hc2 : ¬ (i - 8 - 8 < 8) := by omega
                have hc3 : ¬ (i - 8 - 8 - 8 < 8) := by omega
                have hc4 : ¬ (i - 8 - 8 - 8 - 8 < 8) := by omega
                have hc5 : ¬ (i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc6 : ¬ (i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have hc7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                have hsum : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [h8, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hsum]

/-- Reading back a 64-bit little-endian word immediately after storing it at the
    same address unconditionally yields the exact stored word. -/
theorem load64_store64_same (m : Mem) (addr v : Word) :
    load64 (store64 m addr v) addr = v := by
  have hne01 : addr + 0#64 ≠ addr + 1#64 := add_offset_ne addr 0#64 1#64 (by decide)
  have hne02 : addr + 0#64 ≠ addr + 2#64 := add_offset_ne addr 0#64 2#64 (by decide)
  have hne03 : addr + 0#64 ≠ addr + 3#64 := add_offset_ne addr 0#64 3#64 (by decide)
  have hne04 : addr + 0#64 ≠ addr + 4#64 := add_offset_ne addr 0#64 4#64 (by decide)
  have hne05 : addr + 0#64 ≠ addr + 5#64 := add_offset_ne addr 0#64 5#64 (by decide)
  have hne06 : addr + 0#64 ≠ addr + 6#64 := add_offset_ne addr 0#64 6#64 (by decide)
  have hne07 : addr + 0#64 ≠ addr + 7#64 := add_offset_ne addr 0#64 7#64 (by decide)
  have hne12 : addr + 1#64 ≠ addr + 2#64 := add_offset_ne addr 1#64 2#64 (by decide)
  have hne13 : addr + 1#64 ≠ addr + 3#64 := add_offset_ne addr 1#64 3#64 (by decide)
  have hne14 : addr + 1#64 ≠ addr + 4#64 := add_offset_ne addr 1#64 4#64 (by decide)
  have hne15 : addr + 1#64 ≠ addr + 5#64 := add_offset_ne addr 1#64 5#64 (by decide)
  have hne16 : addr + 1#64 ≠ addr + 6#64 := add_offset_ne addr 1#64 6#64 (by decide)
  have hne17 : addr + 1#64 ≠ addr + 7#64 := add_offset_ne addr 1#64 7#64 (by decide)
  have hne23 : addr + 2#64 ≠ addr + 3#64 := add_offset_ne addr 2#64 3#64 (by decide)
  have hne24 : addr + 2#64 ≠ addr + 4#64 := add_offset_ne addr 2#64 4#64 (by decide)
  have hne25 : addr + 2#64 ≠ addr + 5#64 := add_offset_ne addr 2#64 5#64 (by decide)
  have hne26 : addr + 2#64 ≠ addr + 6#64 := add_offset_ne addr 2#64 6#64 (by decide)
  have hne27 : addr + 2#64 ≠ addr + 7#64 := add_offset_ne addr 2#64 7#64 (by decide)
  have hne34 : addr + 3#64 ≠ addr + 4#64 := add_offset_ne addr 3#64 4#64 (by decide)
  have hne35 : addr + 3#64 ≠ addr + 5#64 := add_offset_ne addr 3#64 5#64 (by decide)
  have hne36 : addr + 3#64 ≠ addr + 6#64 := add_offset_ne addr 3#64 6#64 (by decide)
  have hne37 : addr + 3#64 ≠ addr + 7#64 := add_offset_ne addr 3#64 7#64 (by decide)
  have hne45 : addr + 4#64 ≠ addr + 5#64 := add_offset_ne addr 4#64 5#64 (by decide)
  have hne46 : addr + 4#64 ≠ addr + 6#64 := add_offset_ne addr 4#64 6#64 (by decide)
  have hne47 : addr + 4#64 ≠ addr + 7#64 := add_offset_ne addr 4#64 7#64 (by decide)
  have hne56 : addr + 5#64 ≠ addr + 6#64 := add_offset_ne addr 5#64 6#64 (by decide)
  have hne57 : addr + 5#64 ≠ addr + 7#64 := add_offset_ne addr 5#64 7#64 (by decide)
  have hne67 : addr + 6#64 ≠ addr + 7#64 := add_offset_ne addr 6#64 7#64 (by decide)
  unfold load64 store64 storeByte
  simp only [hne01, hne02, hne03, hne04, hne05, hne06, hne07,
             hne12, hne13, hne14, hne15, hne16, hne17,
             hne23, hne24, hne25, hne26, hne27,
             hne34, hne35, hne36, hne37,
             hne45, hne46, hne47,
             hne56, hne57, hne67, ↓reduceIte]
  exact reassemble_bytes64 v

private theorem ne_of_not_inSlot64 {base a off : Word}
    (hout : inSlot64 base a = false) (hoff : off.ult 8#64 = true) :
    a ≠ base + off := by
  intro heq
  subst heq
  unfold inSlot64 at hout
  rw [add_sub_cancel_left64, hoff] at hout
  contradiction

/-- Storing a 64-bit word at `base` leaves every byte outside `[base, base+8)` untouched. -/
theorem store64_preserves_outside_slot (m : Mem) (base v a : Word)
    (hout : inSlot64 base a = false) :
    store64 m base v a = m a := by
  have h0 : a ≠ base + 0#64 := ne_of_not_inSlot64 hout (by decide)
  have h1 : a ≠ base + 1#64 := ne_of_not_inSlot64 hout (by decide)
  have h2 : a ≠ base + 2#64 := ne_of_not_inSlot64 hout (by decide)
  have h3 : a ≠ base + 3#64 := ne_of_not_inSlot64 hout (by decide)
  have h4 : a ≠ base + 4#64 := ne_of_not_inSlot64 hout (by decide)
  have h5 : a ≠ base + 5#64 := ne_of_not_inSlot64 hout (by decide)
  have h6 : a ≠ base + 6#64 := ne_of_not_inSlot64 hout (by decide)
  have h7 : a ≠ base + 7#64 := ne_of_not_inSlot64 hout (by decide)
  unfold store64 storeByte
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

/-- Storing at `a1` does not affect loading from a disjoint 8-byte slot `a2`. -/
theorem load64_store64_disjoint (m : Mem) (a1 a2 v : Word)
    (hdisj : DisjointSlots64 a1 a2) :
    load64 (store64 m a1 v) a2 = load64 m a2 := by
  have hbyte : ∀ j : Word, j.ult 8#64 = true → store64 m a1 v (a2 + j) = m (a2 + j) := by
    intro j hj
    apply store64_preserves_outside_slot
    cases h : inSlot64 a1 (a2 + j) with
    | false => rfl
    | true =>
      exfalso
      unfold inSlot64 at h
      have hne := hdisj ((a2 + j) - a1) j h hj
      exact hne (add_sub_cancel64 a1 (a2 + j))
  unfold load64
  rw [hbyte 0#64 (by decide), hbyte 1#64 (by decide),
      hbyte 2#64 (by decide), hbyte 3#64 (by decide),
      hbyte 4#64 (by decide), hbyte 5#64 (by decide),
      hbyte 6#64 (by decide), hbyte 7#64 (by decide)]

/-! ============================================================================
    Section 2: Condition Codes (`CondCode`), `evalCC`, and `RFLAGS` Semantics
    ============================================================================ -/

/-- Architectural x86-64 condition codes over `RFLAGS` (`ZF, SF, OF, CF`). -/
inductive CondCode where
  | o   -- Overflow (`OF = 1`)
  | no  -- Not overflow (`OF = 0`)
  | b   -- Below / unsigned `<` (`CF = 1`)
  | ae  -- Above or equal / unsigned `≥` (`CF = 0`)
  | e   -- Equal / zero (`ZF = 1`)
  | ne  -- Not equal / not zero (`ZF = 0`)
  | be  -- Below or equal / unsigned `≤` (`CF = 1 ∨ ZF = 1`)
  | a   -- Above / unsigned `>` (`CF = 0 ∧ ZF = 0`)
  | s   -- Sign / negative (`SF = 1`)
  | ns  -- Not sign / non-negative (`SF = 0`)
  | l   -- Less / signed `<` (`SF ≠ OF`)
  | ge  -- Greater or equal / signed `≥` (`SF = OF`)
  | le  -- Less or equal / signed `≤` (`ZF = 1 ∨ SF ≠ OF`)
  | g   -- Greater / signed `>` (`ZF = 0 ∧ SF = OF`)
  deriving DecidableEq, Repr

/-- Exact x86-64 architectural condition-code evaluator on `RFLAGS`. -/
def evalCC (cc : CondCode) (f : RFlags) : Bool :=
  match cc with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- Exact logical negation of an x86-64 condition code (`!cc`, toggling bit 0 of opcode). -/
def invertCC : CondCode → CondCode
  | .o  => .no
  | .no => .o
  | .b  => .ae
  | .ae => .b
  | .e  => .ne
  | .ne => .e
  | .be => .a
  | .a  => .be
  | .s  => .ns
  | .ns => .s
  | .l  => .ge
  | .ge => .l
  | .le => .g
  | .g  => .le

theorem invertCC_involutive (cc : CondCode) : invertCC (invertCC cc) = cc := by
  cases cc <;> rfl

theorem evalCC_invertCC (cc : CondCode) (f : RFlags) :
    evalCC (invertCC cc) f = !evalCC cc f := by
  cases cc <;> cases f with
  | mk zf sf of cf => cases zf <;> cases sf <;> cases of <;> cases cf <;> rfl

/-- Exact x86-64 `cmp x, y` (`x - y`) flag computation on 64-bit operands. -/
def cmpFlags (x y : Word) : RFlags :=
  let res := x - y
  { zf := res == 0#64
  , sf := res.msb
  , of := (x.msb != y.msb) && (res.msb != x.msb)
  , cf := x.ult y }

/-- Exact x86-64 `test x, y` (`x & y`) flag computation on 64-bit operands. -/
def testFlags (x y : Word) : RFlags :=
  let res := x &&& y
  { zf := res == 0#64
  , sf := res.msb
  , of := false
  , cf := false }

/-- Exact x86-64 `xor r32, r32` (`x ^ y`) flag computation on 32-bit operands. -/
def xor32Flags (x y : Word32) : RFlags :=
  let res := x ^^^ y
  { zf := res == 0#32
  , sf := res.msb
  , of := false
  , cf := false }

private theorem sub_eq_zero_iff (x y : Word) : (x - y = 0#64) ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => z + y) h
    have h2 : (x - y) + y = x := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub]
      have hx := x.isLt
      have hy := y.isLt
      omega
    rw [h2] at h1
    simpa using h1
  · intro h
    subst h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hx := x.isLt
    omega

theorem evalCC_e_cmpFlags (x y : Word) :
    evalCC .e (cmpFlags x y) = (x == y) := by
  unfold evalCC cmpFlags
  cases h : (x == y) with
  | true =>
    have heq : x = y := eq_of_beq h
    have hz : x - y = 0#64 := (sub_eq_zero_iff x y).mpr heq
    simp [hz]
  | false =>
    have hne : x ≠ y := by intro heq; subst heq; simp at h
    have hnz : x - y ≠ 0#64 := fun hz => hne ((sub_eq_zero_iff x y).mp hz)
    simp [hnz]

theorem evalCC_ne_cmpFlags (x y : Word) :
    evalCC .ne (cmpFlags x y) = (x != y) := by
  have h := evalCC_invertCC .e (cmpFlags x y)
  simp only [invertCC, evalCC_e_cmpFlags] at h
  simpa [bne] using h

theorem evalCC_b_cmpFlags (x y : Word) :
    evalCC .b (cmpFlags x y) = x.ult y := by
  rfl

theorem evalCC_ae_cmpFlags (x y : Word) :
    evalCC .ae (cmpFlags x y) = !x.ult y := by
  rfl

theorem evalCC_be_cmpFlags (x y : Word) :
    evalCC .be (cmpFlags x y) = x.ule y := by
  have he := evalCC_e_cmpFlags x y
  simp only [evalCC] at he ⊢
  rw [he]
  unfold cmpFlags
  simp only [BitVec.ult, BitVec.ule]
  by_cases hlt : x.toNat < y.toNat
  · have hle : x.toNat ≤ y.toNat := by omega
    simp [hlt, hle]
  · by_cases heq : x = y
    · subst heq
      simp
    · have hneNat : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hgt : ¬ (x.toNat ≤ y.toNat) := by omega
      have hbeq : (x == y) = false := beq_false_of_ne heq
      simp [hlt, hgt, hbeq]

theorem evalCC_a_cmpFlags (x y : Word) :
    evalCC .a (cmpFlags x y) = y.ult x := by
  have hbe := evalCC_be_cmpFlags x y
  have hinv := evalCC_invertCC .be (cmpFlags x y)
  simp only [invertCC, hbe] at hinv
  rw [hinv]
  simp only [BitVec.ule, BitVec.ult]
  by_cases h : x.toNat ≤ y.toNat
  · have h2 : ¬ (y.toNat < x.toNat) := by omega
    simp [h, h2]
  · have h2 : y.toNat < x.toNat := by omega
    simp [h, h2]

private theorem msb_iff_toInt_neg (w : Word) : w.msb = decide (w.toInt < 0) := by
  rw [BitVec.msb_eq_toInt]

theorem evalCC_l_cmpFlags (x y : Word) :
    evalCC .l (cmpFlags x y) = x.slt y := by
  simp only [evalCC, cmpFlags, BitVec.slt_eq_decide]
  rw [msb_iff_toInt_neg x, msb_iff_toInt_neg y, msb_iff_toInt_neg (x - y)]
  have hx_lo : -(2 ^ 63 : Int) ≤ x.toInt := BitVec.le_toInt x
  have hx_hi : x.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 x
  have hy_lo : -(2 ^ 63 : Int) ≤ y.toInt := BitVec.le_toInt y
  have hy_hi : y.toInt < 2 ^ 63 := @BitVec.toInt_lt 64 y
  have hsub : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hpow : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by decide
  by_cases hlow : x.toInt - y.toInt < -(2 ^ 63 : Int)
  · have hwrap : (x - y).toInt = x.toInt - y.toInt + 2 ^ 64 := by
      rw [hsub, Int.bmod_def, hpow]
      have h1 : (x.toInt - y.toInt + 2 ^ 64) % (2 ^ 64 : Int) = x.toInt - y.toInt + 2 ^ 64 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hmod : (x.toInt - y.toInt) % (2 ^ 64 : Int) = x.toInt - y.toInt + 2 ^ 64 := by
        have := Int.add_emod_right (x.toInt - y.toInt) (2 ^ 64 : Int)
        rw [← this, h1]
      rw [hmod]
      split <;> omega
    have hx_neg : x.toInt < 0 := by omega
    have hy_nn  : ¬ (y.toInt < 0) := by omega
    have hxy    : x.toInt < y.toInt := by omega
    simp [hx_neg, hy_nn, hxy]
  · by_cases hhigh : x.toInt - y.toInt ≥ (2 ^ 63 : Int)
    · have hwrap : (x - y).toInt = x.toInt - y.toInt - 2 ^ 64 := by
        rw [hsub, Int.bmod_def, hpow]
        have hmod : (x.toInt - y.toInt) % (2 ^ 64 : Int) = x.toInt - y.toInt :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        split <;> omega
      have hx_nn  : ¬ (x.toInt < 0) := by omega
      have hy_neg : y.toInt < 0 := by omega
      have hxy    : ¬ (x.toInt < y.toInt) := by omega
      simp [hx_nn, hy_neg, hxy]
    · have hnow : (x - y).toInt = x.toInt - y.toInt := by
        rw [hsub, Int.bmod_def, hpow]
        by_cases hneg : x.toInt - y.toInt < 0
        · have h1 : (x.toInt - y.toInt + 2 ^ 64) % (2 ^ 64 : Int) = x.toInt - y.toInt + 2 ^ 64 :=
            Int.emod_eq_of_lt (by omega) (by omega)
          have hmod : (x.toInt - y.toInt) % (2 ^ 64 : Int) = x.toInt - y.toInt + 2 ^ 64 := by
            have := Int.add_emod_right (x.toInt - y.toInt) (2 ^ 64 : Int)
            rw [← this, h1]
          rw [hmod]
          split <;> omega
        · have hmod : (x.toInt - y.toInt) % (2 ^ 64 : Int) = x.toInt - y.toInt :=
            Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod]
          split <;> omega
      rw [hnow]
      by_cases hlt : x.toInt < y.toInt
      · have hr_neg : x.toInt - y.toInt < 0 := by omega
        by_cases hx_neg : x.toInt < 0 <;> by_cases hy_neg : y.toInt < 0 <;>
          simp [hlt, hr_neg, hx_neg, hy_neg]
        omega
      · have hr_nn : ¬ (x.toInt - y.toInt < 0) := by omega
        by_cases hx_neg : x.toInt < 0 <;> by_cases hy_neg : y.toInt < 0 <;>
          simp [hlt, hr_nn, hx_neg, hy_neg]
        omega

theorem evalCC_ge_cmpFlags (x y : Word) :
    evalCC .ge (cmpFlags x y) = !x.slt y := by
  have h := evalCC_invertCC .l (cmpFlags x y)
  simp only [invertCC, evalCC_l_cmpFlags] at h
  exact h

theorem evalCC_le_cmpFlags (x y : Word) :
    evalCC .le (cmpFlags x y) = x.sle y := by
  have he := evalCC_e_cmpFlags x y
  have hl := evalCC_l_cmpFlags x y
  simp only [evalCC] at he hl ⊢
  rw [he, hl]
  simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide]
  by_cases hlt : x.toInt < y.toInt
  · have hle : x.toInt ≤ y.toInt := by omega
    simp [hlt, hle]
  · by_cases heq : x = y
    · subst heq
      simp
    · have hneInt : x.toInt ≠ y.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
      have hgt : ¬ (x.toInt ≤ y.toInt) := by omega
      have hbeq : (x == y) = false := beq_false_of_ne heq
      simp [hlt, hgt, hbeq]

theorem evalCC_g_cmpFlags (x y : Word) :
    evalCC .g (cmpFlags x y) = y.slt x := by
  have hle := evalCC_le_cmpFlags x y
  have hinv := evalCC_invertCC .le (cmpFlags x y)
  simp only [invertCC, hle] at hinv
  rw [hinv]
  simp only [BitVec.sle_eq_decide, BitVec.slt_eq_decide]
  by_cases h : x.toInt ≤ y.toInt
  · have h2 : ¬ (y.toInt < x.toInt) := by omega
    simp [h, h2]
  · have h2 : y.toInt < x.toInt := by omega
    simp [h, h2]

theorem evalCC_e_testSelf (x : Word) :
    evalCC .e (testFlags x x) = (x == 0#64) := by
  simp [evalCC, testFlags]

theorem evalCC_ne_testSelf (x : Word) :
    evalCC .ne (testFlags x x) = (x != 0#64) := by
  simp [evalCC, testFlags, bne]

theorem evalCC_s_testSelf (x : Word) :
    evalCC .s (testFlags x x) = x.msb := by
  simp [evalCC, testFlags]

theorem evalCC_ns_testSelf (x : Word) :
    evalCC .ns (testFlags x x) = !x.msb := by
  simp [evalCC, testFlags]

/-! ============================================================================
    Section 3: x86-64 Instruction Set & Small-Step Semantics
    ============================================================================ -/

/-- Source operand: architectural register or 64-bit immediate. -/
inductive Operand where
  | reg (r : Reg)
  | imm (v : Word)
  deriving DecidableEq, Repr

/-- Evaluate an operand in the current register file. -/
def evalOp (rf : RegFile) : Operand → Word
  | .reg r => rf r
  | .imm v => v

/-- Core x86-64 instruction subset modeled for compare-setcc-branch fusion,
    zero-idiom lowering, and stack-slot store-to-load forwarding. -/
inductive Inst where
  | cmp        (lhs rhs : Operand)
  | test       (lhs rhs : Operand)
  | setcc      (cc : CondCode) (dst : Reg)
  | movzxR64R8 (dst src : Reg)
  | jcc        (cc : CondCode) (target fallthrough : Label)
  | movImm     (dst : Reg) (v : Word)
  | movReg     (dst src : Reg)
  | xor32      (dst src : Reg)
  | storeRbp   (disp : Word) (src : Reg)
  | loadRbp    (dst : Reg) (disp : Word)
  deriving DecidableEq, Repr

/-- Exact single-instruction architectural transition function. -/
def execInst (ins : Inst) (s : CpuState) : CpuState :=
  match ins with
  | .cmp lhs rhs =>
      { s with flags := cmpFlags (evalOp s.regs lhs) (evalOp s.regs rhs) }
  | .test lhs rhs =>
      { s with flags := testFlags (evalOp s.regs lhs) (evalOp s.regs rhs) }
  | .setcc cc dst =>
      let b : Byte := if evalCC cc s.flags then 1#8 else 0#8
      { s with regs := writeReg s.regs dst (writeLow8 (s.regs dst) b) }
  | .movzxR64R8 dst src =>
      let v : Word := ((s.regs src).truncate 8).zeroExtend 64
      { s with regs := writeReg s.regs dst v }
  | .jcc cc target fallthrough =>
      { s with pc := if evalCC cc s.flags then target else fallthrough }
  | .movImm dst v =>
      { s with regs := writeReg s.regs dst v }
  | .movReg dst src =>
      { s with regs := writeReg s.regs dst (s.regs src) }
  | .xor32 dst src =>
      let a32 : Word32 := (s.regs dst).truncate 32
      let b32 : Word32 := (s.regs src).truncate 32
      let res32 : Word32 := a32 ^^^ b32
      { s with
        regs  := writeReg s.regs dst (res32.zeroExtend 64)
        flags := xor32Flags a32 b32 }
  | .storeRbp disp src =>
      let addr := s.regs rbp - disp
      { s with mem := store64 s.mem addr (s.regs src) }
  | .loadRbp dst disp =>
      let addr := s.regs rbp - disp
      { s with regs := writeReg s.regs dst (load64 s.mem addr) }

/-- Sequential execution of an instruction list. -/
def execSeq (prog : List Inst) (s : CpuState) : CpuState :=
  prog.foldl (fun st ins => execInst ins st) s

@[simp] theorem execSeq_nil (s : CpuState) : execSeq [] s = s := rfl

@[simp] theorem execSeq_cons (ins : Inst) (rest : List Inst) (s : CpuState) :
    execSeq (ins :: rest) s = execSeq rest (execInst ins s) := rfl

theorem execSeq_append (p1 p2 : List Inst) (s : CpuState) :
    execSeq (p1 ++ p2) s = execSeq p2 (execSeq p1 s) := by
  induction p1 generalizing s with
  | nil => rfl
  | cons h t ih => simp [execSeq_cons, ih]

/-! ============================================================================
    Section 4: Compare/Test + `set<cc>` + `movzx` + `test` + `jnz`/`jz` Fusion
    ============================================================================ -/

private theorem truncate8_writeLow8 (old : Word) (b : Byte) :
    (writeLow8 old b).truncate 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold writeLow8
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem movzx_after_setcc (old : Word) (cond : Bool) :
    ((writeLow8 old (if cond then 1#8 else 0#8)).truncate 8).zeroExtend 64 =
      if cond then 1#64 else 0#64 := by
  rw [truncate8_writeLow8]
  cases cond <;> rfl

/-- Core semantic bridge: executing `set<cc> r; movzx r, r8; test r, r` sets
    `ZF = !evalCC cc s.flags`, writes `0` or `1` to `r`, and preserves all other
    registers, memory, and PC. -/
theorem exec_setcc_movzx_test (cc : CondCode) (r : Reg) (s : CpuState) :
    let cond := evalCC cc s.flags
    let v : Word := if cond then 1#64 else 0#64
    execSeq [.setcc cc r, .movzxR64R8 r r, .test (.reg r) (.reg r)] s =
      { s with
        regs  := writeReg s.regs r v
        flags := testFlags v v } := by
  simp only [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_same,
             writeReg_overwrite, movzx_after_setcc]

/-- Branch-condition equivalence for `jnz` (`.ne`) after `set<cc> r; movzx r, r8; test r, r`. -/
theorem evalCC_ne_testFlags_boolWord (cond : Bool) :
    evalCC .ne (testFlags (if cond then 1#64 else 0#64) (if cond then 1#64 else 0#64)) = cond := by
  cases cond <;> decide

/-- Branch-condition equivalence for `jz` (`.e`) after `set<cc> r; movzx r, r8; test r, r`. -/
theorem evalCC_e_testFlags_boolWord (cond : Bool) :
    evalCC .e (testFlags (if cond then 1#64 else 0#64) (if cond then 1#64 else 0#64)) = !cond := by
  cases cond <;> decide

/-- Unfused `cmp X, Y; set<cc> r; movzx r, r8; test r, r; jnz L` sequence. -/
def unfusedCmpJnz (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) : List Inst :=
  [.cmp lhs rhs, .setcc cc r, .movzxR64R8 r r, .test (.reg r) (.reg r), .jcc .ne tgt fall]

/-- Fused `cmp X, Y; j<cc> L` sequence. -/
def fusedCmpJcc (lhs rhs : Operand) (cc : CondCode) (tgt fall : Label) : List Inst :=
  [.cmp lhs rhs, .jcc cc tgt fall]

/-- Unfused `cmp X, Y; set<cc> r; movzx r, r8; test r, r; jz L` sequence. -/
def unfusedCmpJz (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) : List Inst :=
  [.cmp lhs rhs, .setcc cc r, .movzxR64R8 r r, .test (.reg r) (.reg r), .jcc .e tgt fall]

/-- Unfused `test X, Y; set<cc> r; movzx r, r8; test r, r; jnz L` sequence. -/
def unfusedTestJnz (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) : List Inst :=
  [.test lhs rhs, .setcc cc r, .movzxR64R8 r r, .test (.reg r) (.reg r), .jcc .ne tgt fall]

/-- Fused `test X, Y; j<cc> L` sequence. -/
def fusedTestJcc (lhs rhs : Operand) (cc : CondCode) (tgt fall : Label) : List Inst :=
  [.test lhs rhs, .jcc cc tgt fall]

/-- Unfused `test X, Y; set<cc> r; movzx r, r8; test r, r; jz L` sequence. -/
def unfusedTestJz (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) : List Inst :=
  [.test lhs rhs, .setcc cc r, .movzxR64R8 r r, .test (.reg r) (.reg r), .jcc .e tgt fall]

/-- Unconditional branch-target equivalence for `cmp + set<cc> + movzx + test + jnz`. -/
theorem cmp_setcc_movzx_test_jnz_pc_eq
    (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) (s : CpuState) :
    (execSeq (unfusedCmpJnz lhs rhs cc r tgt fall) s).pc =
      (execSeq (fusedCmpJcc lhs rhs cc tgt fall) s).pc := by
  unfold unfusedCmpJnz fusedCmpJcc
  simp only [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_same,
             writeReg_overwrite, movzx_after_setcc, evalCC_ne_testFlags_boolWord]

/-- Unconditional branch-target equivalence for `cmp + set<cc> + movzx + test + jz -> j<!cc>`. -/
theorem cmp_setcc_movzx_test_jz_pc_eq
    (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) (s : CpuState) :
    (execSeq (unfusedCmpJz lhs rhs cc r tgt fall) s).pc =
      (execSeq (fusedCmpJcc lhs rhs (invertCC cc) tgt fall) s).pc := by
  unfold unfusedCmpJz fusedCmpJcc
  simp only [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_same,
             writeReg_overwrite, movzx_after_setcc, evalCC_e_testFlags_boolWord,
             evalCC_invertCC]

/-- Unconditional branch-target equivalence for `test + set<cc> + movzx + test + jnz`. -/
theorem test_setcc_movzx_test_jnz_pc_eq
    (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) (s : CpuState) :
    (execSeq (unfusedTestJnz lhs rhs cc r tgt fall) s).pc =
      (execSeq (fusedTestJcc lhs rhs cc tgt fall) s).pc := by
  unfold unfusedTestJnz fusedTestJcc
  simp only [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_same,
             writeReg_overwrite, movzx_after_setcc, evalCC_ne_testFlags_boolWord]

/-- Unconditional branch-target equivalence for `test + set<cc> + movzx + test + jz -> j<!cc>`. -/
theorem test_setcc_movzx_test_jz_pc_eq
    (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label) (s : CpuState) :
    (execSeq (unfusedTestJz lhs rhs cc r tgt fall) s).pc =
      (execSeq (fusedTestJcc lhs rhs (invertCC cc) tgt fall) s).pc := by
  unfold unfusedTestJz fusedTestJcc
  simp only [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_same,
             writeReg_overwrite, movzx_after_setcc, evalCC_e_testFlags_boolWord,
             evalCC_invertCC]

/-- Full-state observational soundness of fusing
    `cmp X, Y; set<cc> r; movzx r, r8; test r, r; jnz L` -> `cmp X, Y; j<cc> L`
    whenever `r` and `RFLAGS` are dead after the branch. -/
theorem cmp_setcc_jnz_fusion_sound
    (live : LiveSet) (lhs rhs : Operand) (cc : CondCode) (r : Reg)
    (tgt fall : Label) (s : CpuState)
    (hr_dead : live.liveRegs r = false)
    (hf_dead : live.liveFlags = false) :
    StateEq live
      (execSeq (unfusedCmpJnz lhs rhs cc r tgt fall) s)
      (execSeq (fusedCmpJcc lhs rhs cc tgt fall) s) := by
  refine ⟨cmp_setcc_movzx_test_jnz_pc_eq lhs rhs cc r tgt fall s, ?_, ?_, ?_⟩
  · intro r' hr'
    have hne : r' ≠ r := by
      intro heq
      subst heq
      rw [hr_dead] at hr'
      contradiction
    unfold unfusedCmpJnz fusedCmpJcc
    simp [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_ne, hne]
  · intro hf
    rw [hf_dead] at hf
    contradiction
  · intro a _
    unfold unfusedCmpJnz fusedCmpJcc
    simp [execSeq_cons, execSeq_nil, execInst]

/-- Full-state observational soundness of fusing
    `cmp X, Y; set<cc> r; movzx r, r8; test r, r; jz L` -> `cmp X, Y; j<!cc> L`
    whenever `r` and `RFLAGS` are dead after the branch. -/
theorem cmp_setcc_jz_fusion_sound
    (live : LiveSet) (lhs rhs : Operand) (cc : CondCode) (r : Reg)
    (tgt fall : Label) (s : CpuState)
    (hr_dead : live.liveRegs r = false)
    (hf_dead : live.liveFlags = false) :
    StateEq live
      (execSeq (unfusedCmpJz lhs rhs cc r tgt fall) s)
      (execSeq (fusedCmpJcc lhs rhs (invertCC cc) tgt fall) s) := by
  refine ⟨cmp_setcc_movzx_test_jz_pc_eq lhs rhs cc r tgt fall s, ?_, ?_, ?_⟩
  · intro r' hr'
    have hne : r' ≠ r := by
      intro heq
      subst heq
      rw [hr_dead] at hr'
      contradiction
    unfold unfusedCmpJz fusedCmpJcc
    simp [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_ne, hne]
  · intro hf
    rw [hf_dead] at hf
    contradiction
  · intro a _
    unfold unfusedCmpJz fusedCmpJcc
    simp [execSeq_cons, execSeq_nil, execInst]

/-- Full-state observational soundness of fusing
    `test X, Y; set<cc> r; movzx r, r8; test r, r; jnz L` -> `test X, Y; j<cc> L`
    whenever `r` and `RFLAGS` are dead after the branch. -/
theorem test_setcc_jnz_fusion_sound
    (live : LiveSet) (lhs rhs : Operand) (cc : CondCode) (r : Reg)
    (tgt fall : Label) (s : CpuState)
    (hr_dead : live.liveRegs r = false)
    (hf_dead : live.liveFlags = false) :
    StateEq live
      (execSeq (unfusedTestJnz lhs rhs cc r tgt fall) s)
      (execSeq (fusedTestJcc lhs rhs cc tgt fall) s) := by
  refine ⟨test_setcc_movzx_test_jnz_pc_eq lhs rhs cc r tgt fall s, ?_, ?_, ?_⟩
  · intro r' hr'
    have hne : r' ≠ r := by
      intro heq
      subst heq
      rw [hr_dead] at hr'
      contradiction
    unfold unfusedTestJnz fusedTestJcc
    simp [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_ne, hne]
  · intro hf
    rw [hf_dead] at hf
    contradiction
  · intro a _
    unfold unfusedTestJnz fusedTestJcc
    simp [execSeq_cons, execSeq_nil, execInst]

/-- Full-state observational soundness of fusing
    `test X, Y; set<cc> r; movzx r, r8; test r, r; jz L` -> `test X, Y; j<!cc> L`
    whenever `r` and `RFLAGS` are dead after the branch. -/
theorem test_setcc_jz_fusion_sound
    (live : LiveSet) (lhs rhs : Operand) (cc : CondCode) (r : Reg)
    (tgt fall : Label) (s : CpuState)
    (hr_dead : live.liveRegs r = false)
    (hf_dead : live.liveFlags = false) :
    StateEq live
      (execSeq (unfusedTestJz lhs rhs cc r tgt fall) s)
      (execSeq (fusedTestJcc lhs rhs (invertCC cc) tgt fall) s) := by
  refine ⟨test_setcc_movzx_test_jz_pc_eq lhs rhs cc r tgt fall s, ?_, ?_, ?_⟩
  · intro r' hr'
    have hne : r' ≠ r := by
      intro heq
      subst heq
      rw [hr_dead] at hr'
      contradiction
    unfold unfusedTestJz fusedTestJcc
    simp [execSeq_cons, execSeq_nil, execInst, evalOp, writeReg_ne, hne]
  · intro hf
    rw [hf_dead] at hf
    contradiction
  · intro a _
    unfold unfusedTestJz fusedTestJcc
    simp [execSeq_cons, execSeq_nil, execInst]

/-! ### Fail-Closed Negative Controls for Compare-SetCC-Branch Fusion -/

/-- Default initial state builder for concrete counterexamples. -/
def mkTestState (rf : RegFile) (fl : RFlags) (m : Mem) (pc : Label) : CpuState :=
  { regs := rf, flags := fl, mem := m, pc := pc }

def zeroMem : Mem := fun _ => 0#8
def zeroFlags : RFlags := { zf := false, sf := false, of := false, cf := false }

/-- **Negative Control 1 (Live `r` after branch)**:
    When `r` IS live after the branch (`live.liveRegs r = true`), fusing
    `cmp 5, 5; sete rax; movzx rax, al; test rax, rax; jnz L` into `cmp 5, 5; je L`
    is UNSOUND: the unfused sequence leaves `rax = 1`, whereas the fused sequence
    leaves `rax = 42`. -/
theorem neg_fuse_live_reg_unsound :
    ∃ (s : CpuState),
      ¬ StateEq liveExceptFlags
          (execSeq (unfusedCmpJnz (.imm 5#64) (.imm 5#64) .e rax 100 200) s)
          (execSeq (fusedCmpJcc   (.imm 5#64) (.imm 5#64) .e     100 200) s) := by
  let s : CpuState := mkTestState (fun _ => 42#64) zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  intro hEq
  have hrax := hEq.2.1 rax rfl
  have h1 : (execSeq (unfusedCmpJnz (.imm 5#64) (.imm 5#64) .e rax 100 200) s).regs rax = 1#64 := by
    decide
  have h2 : (execSeq (fusedCmpJcc (.imm 5#64) (.imm 5#64) .e 100 200) s).regs rax = 42#64 := by
    decide
  rw [h1, h2] at hrax
  exact (by decide : (1#64 : Word) ≠ 42#64) hrax

/-- **Negative Control 2 (Live `RFLAGS` after branch)**:
    When `RFLAGS` IS live after the branch (`live.liveFlags = true`), fusing
    `cmp 0, 1; setb rax; movzx rax, al; test rax, rax; jnz L` into `cmp 0, 1; jb L`
    is UNSOUND even if `rax` is dead: `test rax, rax` clears `CF := false`, whereas
    `cmp 0, 1` leaves `CF := true`. -/
theorem neg_fuse_live_flags_unsound :
    ∃ (s : CpuState) (live : LiveSet),
      live.liveRegs rax = false ∧
      live.liveFlags = true ∧
      ¬ StateEq live
          (execSeq (unfusedCmpJnz (.imm 0#64) (.imm 1#64) .b rax 100 200) s)
          (execSeq (fusedCmpJcc   (.imm 0#64) (.imm 1#64) .b     100 200) s) := by
  let s : CpuState := mkTestState (fun _ => 0#64) zeroFlags zeroMem 0
  let live : LiveSet :=
    { liveRegs := fun r => decide (r ≠ rax)
    , liveFlags := true
    , liveMem := fun _ => true }
  refine ⟨s, live, rfl, rfl, ?_⟩
  intro hEq
  have hfl := hEq.2.2.1 rfl
  have hcf := congrArg RFlags.cf hfl
  have h1 : (execSeq (unfusedCmpJnz (.imm 0#64) (.imm 1#64) .b rax 100 200) s).flags.cf = false := by
    decide
  have h2 : (execSeq (fusedCmpJcc (.imm 0#64) (.imm 1#64) .b 100 200) s).flags.cf = true := by
    decide
  rw [h1, h2] at hcf
  exact Bool.false_ne_true hcf

/-- **Negative Control 3 (Omitting `movzx` breaks `test r64, r64`)**:
    Because x86-64 `set<cc> r8` only writes the low 8 bits and preserves bits `63..8`,
    omitting `movzx r, r8` causes `cmp 0, 1; sete rax; test rax, rax; jnz L` to
    mis-branch to `L = 100` instead of falling through to `200` when `rax = 0x100`. -/
theorem neg_setcc_without_movzx_unsound :
    ∃ (s : CpuState),
      (execSeq [.cmp (.imm 0#64) (.imm 1#64), .setcc .e rax,
                .test (.reg rax) (.reg rax), .jcc .ne 100 200] s).pc ≠
      (execSeq (fusedCmpJcc (.imm 0#64) (.imm 1#64) .e 100 200) s).pc := by
  let s : CpuState := mkTestState (fun _ => 0x100#64) zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  decide

/-! ============================================================================
    Section 5: Zero-Idiom Peephole `mov r, 0` -> `xor r32, r32` (Iff Flags Dead)
    ============================================================================ -/

/-- Exact 64-bit zero-extension property of x86-64 32-bit self-XOR (`xor r32, r32`). -/
theorem xor32_self_zero (w : Word) :
    ((w.truncate 32 ^^^ w.truncate 32).zeroExtend 64) = 0#64 := by
  simp

/-- `xor r32, r32` always yields `{ zf := true, sf := false, of := false, cf := false }`. -/
theorem xor32Flags_self (w : Word32) :
    xor32Flags w w = { zf := true, sf := false, of := false, cf := false } := by
  simp [xor32Flags]

/-- `mov r, 0` and `xor r32, r32` produce identical register files, memory, and PC
    on every input state (differing only in `RFLAGS`). -/
theorem mov_zero_to_xor32_regs_mem_pc_eq (r : Reg) (s : CpuState) :
    (execInst (.movImm r 0#64) s).regs = (execInst (.xor32 r r) s).regs ∧
    (execInst (.movImm r 0#64) s).mem  = (execInst (.xor32 r r) s).mem  ∧
    (execInst (.movImm r 0#64) s).pc   = (execInst (.xor32 r r) s).pc := by
  simp [execInst]

/-- Forward soundness: if `RFLAGS` is dead, `mov r, 0` -> `xor r32, r32` is exact. -/
theorem mov_zero_to_xor32_sound_if_flags_dead
    (live : LiveSet) (r : Reg) (s : CpuState)
    (hf_dead : live.liveFlags = false) :
    StateEq live (execInst (.movImm r 0#64) s) (execInst (.xor32 r r) s) := by
  obtain ⟨hregs, hmem, hpc⟩ := mov_zero_to_xor32_regs_mem_pc_eq r s
  refine ⟨hpc, ?_, ?_, ?_⟩
  · intro r' _; exact congrFun hregs r'
  · intro hf; rw [hf_dead] at hf; contradiction
  · intro a _; exact congrFun hmem a

/-- **Exact Necessary-and-Sufficient Characterization**:
    Lowering `mov r, 0` to `xor r32, r32` is sound across all states under liveness
    mask `live` **if and only if** `live.liveFlags = false`. -/
theorem mov_zero_to_xor32_sound_iff_flags_dead (live : LiveSet) (r : Reg) :
    (∀ s : CpuState, StateEq live (execInst (.movImm r 0#64) s) (execInst (.xor32 r r) s)) ↔
      live.liveFlags = false := by
  constructor
  · intro hall
    cases hfl : live.liveFlags with
    | false => rfl
    | true =>
      exfalso
      let sBad : CpuState :=
        mkTestState (fun _ => 0#64)
          { zf := false, sf := true, of := true, cf := true }
          zeroMem 0
      have hEq := hall sBad
      have hFlags := hEq.2.2.1 hfl
      have hcf := congrArg RFlags.cf hFlags
      have h1 : (execInst (.movImm r 0#64) sBad).flags.cf = true := rfl
      have h2 : (execInst (.xor32 r r) sBad).flags.cf = false := by
        simp [execInst, xor32Flags]
      rw [h1, h2] at hcf
      exact Bool.false_ne_true hcf.symm
  · intro hf_dead s
    exact mov_zero_to_xor32_sound_if_flags_dead live r s hf_dead

/-- **Negative Control 4 (`mov r, 0` -> `xor r32, r32` with live `CF`)**:
    In `cmp 0, 1; mov rcx, 0; jb 100` (fallthrough `200`), `mov rcx, 0` preserves
    `CF = true` and branches to `100`, whereas `xor ecx, ecx` clobbers `CF := false`
    and mis-branches to `200`. -/
theorem neg_mov_zero_xor32_live_flags_unsound :
    ∃ (s : CpuState),
      (execSeq [.cmp (.imm 0#64) (.imm 1#64), .movImm rcx 0#64, .jcc .b 100 200] s).pc ≠
      (execSeq [.cmp (.imm 0#64) (.imm 1#64), .xor32 rcx rcx,   .jcc .b 100 200] s).pc := by
  let s : CpuState := mkTestState (fun _ => 7#64) zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  decide

/-! ============================================================================
    Section 6: Store-to-Load Forwarding `mov [rbp-k], r1; mov r2, [rbp-k]`
    ============================================================================ -/

/-- **Unconditional Store-Retaining Forwarding**:
    Replacing `mov [rbp-k], r1; mov r2, [rbp-k]` with `mov [rbp-k], r1; mov r2, r1`
    is **unconditionally** exact (full `CpuState` equality, all registers, flags,
    memory, and PC, even when `r1 = r2` or `r2 = rbp`). -/
theorem store_load_forward_keep_store_sound
    (k : Word) (r1 r2 : Reg) (s : CpuState) :
    execSeq [.storeRbp k r1, .loadRbp r2 k] s =
      execSeq [.storeRbp k r1, .movReg r2 r1] s := by
  simp only [execSeq_cons, execSeq_nil, execInst, load64_store64_same]

/-- **Dead-Slot Store-Eliminating Forwarding**:
    Replacing `mov [rbp-k], r1; mov r2, [rbp-k]` with `mov r2, r1` is observationally
    exact (`StateEq live`) whenever all 8 bytes of stack slot `[rbp - k, rbp - k + 8)`
    are dead after the sequence. -/
theorem store_load_forward_dead_slot_sound
    (live : LiveSet) (k : Word) (r1 r2 : Reg) (s : CpuState)
    (hslot_dead : ∀ a : Word, inSlot64 (s.regs rbp - k) a = true → live.liveMem a = false) :
    StateEq live
      (execSeq [.storeRbp k r1, .loadRbp r2 k] s)
      (execInst (.movReg r2 r1) s) := by
  rw [store_load_forward_keep_store_sound]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro r' _; rfl
  · intro _; rfl
  · intro a ha
    have hout : inSlot64 (s.regs rbp - k) a = false := by
      cases h : inSlot64 (s.regs rbp - k) a with
      | false => rfl
      | true =>
        exfalso
        have hd := hslot_dead a h
        rw [hd] at ha
        contradiction
    simp only [execSeq_cons, execSeq_nil, execInst]
    exact store64_preserves_outside_slot s.mem (s.regs rbp - k) (s.regs r1) a hout

/-- **Dead-Slot Same-Register Redundant Reload Elimination**:
    When `r1 = r2` and stack slot `[rbp - k]` is dead, `mov [rbp-k], r1; mov r1, [rbp-k]`
    eliminates completely to a no-op `[]`. -/
theorem store_load_forward_same_reg_nop_sound
    (live : LiveSet) (k : Word) (r1 : Reg) (s : CpuState)
    (hslot_dead : ∀ a : Word, inSlot64 (s.regs rbp - k) a = true → live.liveMem a = false) :
    StateEq live
      (execSeq [.storeRbp k r1, .loadRbp r1 k] s)
      (execSeq [] s) := by
  have h1 := store_load_forward_dead_slot_sound live k r1 r1 s hslot_dead
  have hnop : execInst (.movReg r1 r1) s = s := by
    cases s with
    | mk regs flags mem pc =>
      simp only [execInst, CpuState.mk.injEq, and_true]
      funext r'
      by_cases h : r' = r1
      · subst h; simp [writeReg]
      · simp [writeReg, h]
  rw [hnop] at h1
  exact h1

/-! ### Fail-Closed Negative Controls for Store-to-Load Forwarding -/

/-- **Negative Control 5 (Live stack slot prevents eliding the store)**:
    If `[rbp - k]` IS live after `mov [rbp-k], r1; mov r2, [rbp-k]`, eliding the
    store to `mov r2, r1` is UNSOUND because memory at `[rbp - k]` retains its
    stale value `0` instead of `r1 = 0x55`. -/
theorem neg_store_load_elim_live_slot_unsound :
    ∃ (s : CpuState),
      ¬ StateEq liveAll
          (execSeq [.storeRbp 8#64 rax, .loadRbp rbx 8#64] s)
          (execInst (.movReg rbx rax) s) := by
  let rf : RegFile := fun r =>
    if r = rbp then 0x1000#64 else if r = rax then 0x55#64 else 0#64
  let s : CpuState := mkTestState rf zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  intro hEq
  have hm := hEq.2.2.2 (0x1000#64 - 8#64) rfl
  have h1 : (execSeq [.storeRbp 8#64 rax, .loadRbp rbx 8#64] s).mem (0x1000#64 - 8#64) = 0x55#8 := by
    decide
  have h2 : (execInst (.movReg rbx rax) s).mem (0x1000#64 - 8#64) = 0#8 := by
    decide
  rw [h1, h2] at hm
  exact (by decide : (0x55#8 : Byte) ≠ 0#8) hm

/-- **Negative Control 6 (Intervening aliasing store blocks forwarding)**:
    If an intervening store writes `rdx = 99` to the same stack slot `[rbp - 8]`,
    forwarding `rax = 11` to `rbx` across it is UNSOUND (`rbx` must be `99`, not `11`). -/
theorem neg_store_load_intervening_alias_store_unsound :
    ∃ (s : CpuState),
      (execSeq [.storeRbp 8#64 rax, .storeRbp 8#64 rdx, .loadRbp rbx 8#64] s).regs rbx ≠
      (execSeq [.storeRbp 8#64 rax, .storeRbp 8#64 rdx, .movReg  rbx rax]  s).regs rbx := by
  let rf : RegFile := fun r =>
    if r = rbp then 0x1000#64
    else if r = rax then 11#64
    else if r = rdx then 99#64
    else 0#64
  let s : CpuState := mkTestState rf zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  decide

/-- **Negative Control 7 (Intervening `rbp` modification blocks forwarding)**:
    If `rbp` changes between `mov [rbp-8], rax` and `mov rbx, [rbp-8]`, forwarding
    `rax` into `rbx` is UNSOUND because the load accesses a different stack frame slot. -/
theorem neg_store_load_clobbered_rbp_unsound :
    ∃ (s : CpuState),
      (execSeq [.storeRbp 8#64 rax, .movImm rbp 0x2000#64, .loadRbp rbx 8#64] s).regs rbx ≠
      (execSeq [.storeRbp 8#64 rax, .movImm rbp 0x2000#64, .movReg  rbx rax]  s).regs rbx := by
  let rf : RegFile := fun r =>
    if r = rbp then 0x1000#64 else if r = rax then 77#64 else 0#64
  let s : CpuState := mkTestState rf zeroFlags zeroMem 0
  refine ⟨s, ?_⟩
  decide

/-! ============================================================================
    Section 7: Unified Peephole Rule Dispatcher & End-to-End Soundness
    ============================================================================ -/

/-- Certified x86-64 peephole rewrite rules. -/
inductive PeepholeRule where
  | fuseCmpJnz   (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label)
  | fuseCmpJz    (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label)
  | fuseTestJnz  (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label)
  | fuseTestJz   (lhs rhs : Operand) (cc : CondCode) (r : Reg) (tgt fall : Label)
  | movZeroXor32 (r : Reg)
  | fwdKeepStore (k : Word) (r1 r2 : Reg)
  | fwdDeadSlot  (k : Word) (r1 r2 : Reg)
  deriving DecidableEq, Repr

/-- Original (unoptimized) instruction sequence for each peephole rule. -/
def ruleSrc : PeepholeRule → List Inst
  | .fuseCmpJnz  lhs rhs cc r tgt fall => unfusedCmpJnz  lhs rhs cc r tgt fall
  | .fuseCmpJz   lhs rhs cc r tgt fall => unfusedCmpJz   lhs rhs cc r tgt fall
  | .fuseTestJnz lhs rhs cc r tgt fall => unfusedTestJnz lhs rhs cc r tgt fall
  | .fuseTestJz  lhs rhs cc r tgt fall => unfusedTestJz  lhs rhs cc r tgt fall
  | .movZeroXor32 r                    => [.movImm r 0#64]
  | .fwdKeepStore k r1 r2              => [.storeRbp k r1, .loadRbp r2 k]
  | .fwdDeadSlot  k r1 r2              => [.storeRbp k r1, .loadRbp r2 k]

/-- Rewritten (optimized) instruction sequence for each peephole rule. -/
def ruleDst : PeepholeRule → List Inst
  | .fuseCmpJnz  lhs rhs cc _ tgt fall => fusedCmpJcc  lhs rhs cc tgt fall
  | .fuseCmpJz   lhs rhs cc _ tgt fall => fusedCmpJcc  lhs rhs (invertCC cc) tgt fall
  | .fuseTestJnz lhs rhs cc _ tgt fall => fusedTestJcc lhs rhs cc tgt fall
  | .fuseTestJz  lhs rhs cc _ tgt fall => fusedTestJcc lhs rhs (invertCC cc) tgt fall
  | .movZeroXor32 r                    => [.xor32 r r]
  | .fwdKeepStore k r1 r2              => [.storeRbp k r1, .movReg r2 r1]
  | .fwdDeadSlot  _ r1 r2              => [.movReg r2 r1]

/-- Side-condition guard checked by the compiler before applying a peephole rule. -/
def ruleGuard (live : LiveSet) (s : CpuState) : PeepholeRule → Prop
  | .fuseCmpJnz  _ _ _ r _ _ => live.liveRegs r = false ∧ live.liveFlags = false
  | .fuseCmpJz   _ _ _ r _ _ => live.liveRegs r = false ∧ live.liveFlags = false
  | .fuseTestJnz _ _ _ r _ _ => live.liveRegs r = false ∧ live.liveFlags = false
  | .fuseTestJz  _ _ _ r _ _ => live.liveRegs r = false ∧ live.liveFlags = false
  | .movZeroXor32 _          => live.liveFlags = false
  | .fwdKeepStore _ _ _      => True
  | .fwdDeadSlot  k _ _      =>
      ∀ a : Word, inSlot64 (s.regs rbp - k) a = true → live.liveMem a = false

/-- End-to-end master soundness theorem: every guarded x86-64 peephole rewrite
    preserves exact observational semantics (`StateEq live`). -/
theorem peepholeRule_sound (live : LiveSet) (s : CpuState) (rule : PeepholeRule)
    (hguard : ruleGuard live s rule) :
    StateEq live (execSeq (ruleSrc rule) s) (execSeq (ruleDst rule) s) := by
  cases rule with
  | fuseCmpJnz lhs rhs cc r tgt fall =>
      exact cmp_setcc_jnz_fusion_sound live lhs rhs cc r tgt fall s hguard.1 hguard.2
  | fuseCmpJz lhs rhs cc r tgt fall =>
      exact cmp_setcc_jz_fusion_sound live lhs rhs cc r tgt fall s hguard.1 hguard.2
  | fuseTestJnz lhs rhs cc r tgt fall =>
      exact test_setcc_jnz_fusion_sound live lhs rhs cc r tgt fall s hguard.1 hguard.2
  | fuseTestJz lhs rhs cc r tgt fall =>
      exact test_setcc_jz_fusion_sound live lhs rhs cc r tgt fall s hguard.1 hguard.2
  | movZeroXor32 r =>
      simpa [ruleSrc, ruleDst] using
        mov_zero_to_xor32_sound_if_flags_dead live r s hguard
  | fwdKeepStore k r1 r2 =>
      rw [ruleSrc, ruleDst, store_load_forward_keep_store_sound]
      exact StateEq.refl live _
  | fwdDeadSlot k r1 r2 =>
      simpa [ruleSrc, ruleDst] using
        store_load_forward_dead_slot_sound live k r1 r2 s hguard

/-! ============================================================================
    Section 8: Executable Kernel-Checked Witness Verification (`decide`)
    ============================================================================ -/

/-- All 14 condition codes enumerated for executable exhaustive witnesses. -/
def allCondCodes : List CondCode :=
  [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .l, .ge, .le, .g]

/-- Executable check verifying `cmp + set<cc> + movzx + test + jnz/jz` fusion
    across all 14 condition codes on signed/unsigned boundary inputs. -/
theorem witness_all_cc_cmp_fusion :
    allCondCodes.all (fun cc =>
      let s0 := mkTestState (fun _ => 0xDEADBEEF#64) zeroFlags zeroMem 0
      let xs : List (Word × Word) :=
        [(0#64, 0#64), (0#64, 1#64), (1#64, 0#64),
         (0x7FFFFFFFFFFFFFFF#64, 0x8000000000000000#64),
         (0x8000000000000000#64, 0x7FFFFFFFFFFFFFFF#64),
         (0xFFFFFFFFFFFFFFFF#64, 0#64)]
      xs.all (fun (x, y) =>
        (execSeq (unfusedCmpJnz (.imm x) (.imm y) cc rax 10 20) s0).pc ==
          (execSeq (fusedCmpJcc (.imm x) (.imm y) cc 10 20) s0).pc &&
        (execSeq (unfusedCmpJz (.imm x) (.imm y) cc rax 10 20) s0).pc ==
          (execSeq (fusedCmpJcc (.imm x) (.imm y) (invertCC cc) 10 20) s0).pc)) = true := by
  decide

/-- Executable check verifying `mov r, 0` -> `xor r32, r32` clears all 64 bits
    even when upper 32 bits are set. -/
theorem witness_xor32_clears_upper32 :
    let s0 := mkTestState (fun _ => 0xCAFEBABE12345678#64) zeroFlags zeroMem 0
    (execInst (.xor32 rax rax) s0).regs rax = 0#64 ∧
    (execInst (.xor32 rax rax) s0).flags =
      { zf := true, sf := false, of := false, cf := false } := by
  decide

/-- Executable check verifying 64-bit little-endian store-to-load forwarding
    on a full 64-bit pattern with all 8 distinct bytes. -/
theorem witness_store_load_64bit_pattern :
    let rf : RegFile := fun r =>
      if r = rbp then 0x7FFFFFFFE000#64
      else if r = r8 then 0x0123456789ABCDEF#64
      else 0#64
    let s0 := mkTestState rf zeroFlags zeroMem 0
    (execSeq [.storeRbp 16#64 r8, .loadRbp r9 16#64] s0).regs r9 = 0x0123456789ABCDEF#64 := by
  decide

end ZedVerify.CmpSetccBranchFuseSound
