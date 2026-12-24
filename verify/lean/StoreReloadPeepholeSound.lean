/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Stack-Slot Store-Reload Forwarding Peephole Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StoreReloadPeepholeSound.lean
  Compiler target:
    zed/backend/x64_full/x64_peephole.zed (Rules 5a, 5d, 5e, and 3-inst load-store-load)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering:

    Part 1 — Byte-Addressed Little-Endian 64-Bit x86-64 Memory Model (`UInt64` / `UInt8`)
      - Little-endian 64-bit word encoding/decoding (`getByte`, `assembleWord`, `assembleWord_getByte`)
      - Byte and 8-byte word memory operations (`writeByte`, `store64`, `load64`)
      - Exact read-after-write, write-after-read, and disjoint-range laws:
          * `load64_store64_same` (unconditional across all 64-bit addresses including wraparound)
          * `store64_load64_same` (idempotent reload-then-store)
          * `load64_store64_disjoint` (non-aliasing 8-byte ranges)
      - Modular 64-bit `rbp - off` non-aliasing theorems:
          * `disjointRange64_of_diff_ge8`
          * `disjointRange64_rbp_offsets` (`rbp` cancels in 64-bit ring arithmetic)
          * `disjointRange64_rbp_aligned8` (matches `bitAnd(d1, 7) == 0 && bitAnd(d2, 7) == 0 && d1 != d2`)

    Part 2 — x86-64 Operational Semantics (`Reg`, `Flags`, `MachState`, `Inst`, `stepInst`, `execProg`)
      - All 16 architectural 64-bit GPRs (`rax`..`r15`), `RFLAGS`, and byte-addressed memory
      - Stack-slot loads/stores (`mov [rbp - off], r`, `mov r, [rbp - off]`), register moves,
        ALU ops with flag updates, `lea`, indirect memory ops, `push`/`pop`, `cmp`, and calls
      - Composition law (`execProg_append`) and contextual congruence (`execProg_context_congruence`)

    Part 3 — No-Clobber & Non-Aliasing Side Conditions (`instWritesReg`, `instMayAliasSlot`)
      - Executable side-condition checker `instSafeForSlotForward` / `seqSafeForSlotForward`
      - Preservation of `r1`, `rbp`, and `[rbp - off]` across arbitrary safe intervening sequences
        (`execProg_preserves_slot_and_regs`)

    Part 4 — Store-Reload Forwarding & Elision Soundness Theorems + Verified Multi-Slot Pass
      - `store_reload_adj_forward_sound`: `mov [rbp-off], r1; mov r2, [rbp-off]` = `...; mov r2, r1`
      - `store_reload_adj_elide_sound`: `mov [rbp-off], r1; mov r1, [rbp-off]` = `mov [rbp-off], r1`
      - `store_reload_mid_forward_sound`: generalized forwarding across arbitrary safe `mid`
      - `store_reload_mid_elide_sound`: generalized elision across arbitrary safe `mid`
      - `store_reload_mid_forward_in_context_sound` / `store_reload_mid_elide_in_context_sound`
      - `peepholeStoreReloadPass` & `peepholeStoreReloadPass_sound` (verified multi-slot pass)
      - Companion `x64_peephole.zed` theorems:
          * `rule5d_dead_store_after_load_sound` (`r1 ≠ rbp`)
          * `rule5e_dup_load_forward_sound` & `rule5e_dup_load_elide_sound` (`r1 ≠ rbp`)
          * `load_store_load_disjoint_aligned8_forward_sound` & `..._elide_sound`

    Part 5 — Explicit Fail-Closed Aliasing & Clobber Negative-Control Counterexamples (`¬ ...`)
      - `neg_ctrl_indirect_alias_breaks_forwarding` & `neg_ctrl_indirect_alias_breaks_elision`
      - `neg_ctrl_partial_overlap_slot_alias_breaks_forwarding` (`off1 = 16, off2 = 20`)
      - `neg_ctrl_same_slot_overwrite_breaks_forwarding`
      - `neg_ctrl_src_reg_clobber_breaks_forwarding` & `neg_ctrl_src_reg_clobber_breaks_elision`
      - `neg_ctrl_rbp_clobber_breaks_forwarding`
      - `neg_ctrl_push_stack_alias_breaks_forwarding`
      - `neg_ctrl_call_clobber_breaks_forwarding`
      - `neg_ctrl_rule5d_rbp_load_breaks_dead_store`

    Part 6 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StoreReloadPeepholeSound.lean
-/

namespace ZedVerify.StoreReloadPeepholeSound

/-! ============================================================================
    Part 1: Byte-Addressed Little-Endian 64-Bit x86-64 Memory Model
    ============================================================================ -/

/-- Architectural 64-bit word / address. -/
abbrev Word := UInt64

/-- Architectural 8-bit byte. -/
abbrev Byte := UInt8

/-- Byte-addressed 64-bit flat memory. -/
abbrev Mem := Word → Byte

theorem word_eq_of_toNat_eq {a b : Word} (h : a.toNat = b.toNat) : a = b :=
  UInt64.toNat_inj.mp h

theorem byte_eq_of_toNat_eq {a b : Byte} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat_inj.mp h

theorem word_toNat_ofNat_small {i : Nat} (hi : i < 8) : (UInt64.ofNat i).toNat = i := by
  simp only [UInt64.toNat_ofNat']
  omega

/-- Extract little-endian byte `i` (`0 ≤ i < 8`) from a 64-bit word. -/
def getByte (v : Word) (i : Nat) : Byte :=
  UInt8.ofNat ((v.toNat / (256 ^ i)) % 256)

/-- Assemble 8 little-endian bytes into a 64-bit word. -/
def assembleWord (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word :=
  UInt64.ofNat
    (b0.toNat +
     b1.toNat * 256 +
     b2.toNat * 65536 +
     b3.toNat * 16777216 +
     b4.toNat * 4294967296 +
     b5.toNat * 1099511627776 +
     b6.toNat * 281474976710656 +
     b7.toNat * 72057594037927936)

theorem assembleWord_getByte (v : Word) :
    assembleWord
      (getByte v 0) (getByte v 1) (getByte v 2) (getByte v 3)
      (getByte v 4) (getByte v 5) (getByte v 6) (getByte v 7) = v := by
  apply word_eq_of_toNat_eq
  have hv : v.toNat < 18446744073709551616 := v.toBitVec.isLt
  simp only [assembleWord, getByte, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-- Write a single byte at address `a`. -/
def writeByte (m : Mem) (a : Word) (b : Byte) : Mem :=
  fun x => if x == a then b else m x

theorem writeByte_same (m : Mem) (a : Word) (b : Byte) :
    writeByte m a b a = b := by
  simp [writeByte]

theorem writeByte_other (m : Mem) (a x : Word) (b : Byte) (h : x ≠ a) :
    writeByte m a b x = m x := by
  have hbeq : (x == a) = false := beq_false_of_ne h
  simp [writeByte, hbeq]

/-- Little-endian 64-bit word store to `[a, a + 8)`. -/
def store64 (m : Mem) (a : Word) (v : Word) : Mem :=
  let m0 := writeByte m  (a + UInt64.ofNat 0) (getByte v 0)
  let m1 := writeByte m0 (a + UInt64.ofNat 1) (getByte v 1)
  let m2 := writeByte m1 (a + UInt64.ofNat 2) (getByte v 2)
  let m3 := writeByte m2 (a + UInt64.ofNat 3) (getByte v 3)
  let m4 := writeByte m3 (a + UInt64.ofNat 4) (getByte v 4)
  let m5 := writeByte m4 (a + UInt64.ofNat 5) (getByte v 5)
  let m6 := writeByte m5 (a + UInt64.ofNat 6) (getByte v 6)
  writeByte m6 (a + UInt64.ofNat 7) (getByte v 7)

/-- Little-endian 64-bit word load from `[a, a + 8)`. -/
def load64 (m : Mem) (a : Word) : Word :=
  assembleWord
    (m (a + UInt64.ofNat 0)) (m (a + UInt64.ofNat 1))
    (m (a + UInt64.ofNat 2)) (m (a + UInt64.ofNat 3))
    (m (a + UInt64.ofNat 4)) (m (a + UInt64.ofNat 5))
    (m (a + UInt64.ofNat 6)) (m (a + UInt64.ofNat 7))

/-- Distinct byte offsets `< 8` from the same 64-bit base address never collide,
    even across 64-bit wraparound. -/
theorem addr_add_ne_of_lt (a : Word) {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    a + UInt64.ofNat i ≠ a + UInt64.ofNat j := by
  intro heq
  have hnat := congrArg UInt64.toNat heq
  have ha : a.toNat < 18446744073709551616 := a.toBitVec.isLt
  have hi' := word_toNat_ofNat_small hi
  have hj' := word_toNat_ofNat_small hj
  simp only [UInt64.toNat_add, hi', hj'] at hnat
  omega

/-- Unconditional read-after-write law for 64-bit little-endian stack/heap accesses. -/
theorem load64_store64_same (m : Mem) (a : Word) (v : Word) :
    load64 (store64 m a v) a = v := by
  have hne : ∀ {i j : Nat}, i < 8 → j < 8 → i ≠ j →
      (a + UInt64.ofNat i == a + UInt64.ofNat j) = false := fun hi hj h =>
    beq_false_of_ne (addr_add_ne_of_lt a hi hj h)
  have h01 := hne (by omega : 0 < 8) (by omega : 1 < 8) (by omega)
  have h02 := hne (by omega : 0 < 8) (by omega : 2 < 8) (by omega)
  have h03 := hne (by omega : 0 < 8) (by omega : 3 < 8) (by omega)
  have h04 := hne (by omega : 0 < 8) (by omega : 4 < 8) (by omega)
  have h05 := hne (by omega : 0 < 8) (by omega : 5 < 8) (by omega)
  have h06 := hne (by omega : 0 < 8) (by omega : 6 < 8) (by omega)
  have h07 := hne (by omega : 0 < 8) (by omega : 7 < 8) (by omega)
  have h12 := hne (by omega : 1 < 8) (by omega : 2 < 8) (by omega)
  have h13 := hne (by omega : 1 < 8) (by omega : 3 < 8) (by omega)
  have h14 := hne (by omega : 1 < 8) (by omega : 4 < 8) (by omega)
  have h15 := hne (by omega : 1 < 8) (by omega : 5 < 8) (by omega)
  have h16 := hne (by omega : 1 < 8) (by omega : 6 < 8) (by omega)
  have h17 := hne (by omega : 1 < 8) (by omega : 7 < 8) (by omega)
  have h23 := hne (by omega : 2 < 8) (by omega : 3 < 8) (by omega)
  have h24 := hne (by omega : 2 < 8) (by omega : 4 < 8) (by omega)
  have h25 := hne (by omega : 2 < 8) (by omega : 5 < 8) (by omega)
  have h26 := hne (by omega : 2 < 8) (by omega : 6 < 8) (by omega)
  have h27 := hne (by omega : 2 < 8) (by omega : 7 < 8) (by omega)
  have h34 := hne (by omega : 3 < 8) (by omega : 4 < 8) (by omega)
  have h35 := hne (by omega : 3 < 8) (by omega : 5 < 8) (by omega)
  have h36 := hne (by omega : 3 < 8) (by omega : 6 < 8) (by omega)
  have h37 := hne (by omega : 3 < 8) (by omega : 7 < 8) (by omega)
  have h45 := hne (by omega : 4 < 8) (by omega : 5 < 8) (by omega)
  have h46 := hne (by omega : 4 < 8) (by omega : 6 < 8) (by omega)
  have h47 := hne (by omega : 4 < 8) (by omega : 7 < 8) (by omega)
  have h56 := hne (by omega : 5 < 8) (by omega : 6 < 8) (by omega)
  have h57 := hne (by omega : 5 < 8) (by omega : 7 < 8) (by omega)
  have h67 := hne (by omega : 6 < 8) (by omega : 7 < 8) (by omega)
  simp only [load64, store64, writeByte,
    h01, h02, h03, h04, h05, h06, h07,
    h12, h13, h14, h15, h16, h17,
    h23, h24, h25, h26, h27,
    h34, h35, h36, h37,
    h45, h46, h47,
    h56, h57, h67,
    beq_self_eq_true, ite_true]
  exact assembleWord_getByte v

/-- Byte extraction from an assembled word recovers each constituent byte. -/
theorem getByte_assembleWord_0 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_1 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_2 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_3 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_4 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_5 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_6 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem getByte_assembleWord_7 (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    getByte (assembleWord b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
  apply byte_eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.toBitVec.isLt; have h1 : b1.toNat < 256 := b1.toBitVec.isLt
  have h2 : b2.toNat < 256 := b2.toBitVec.isLt; have h3 : b3.toNat < 256 := b3.toBitVec.isLt
  have h4 : b4.toNat < 256 := b4.toBitVec.isLt; have h5 : b5.toNat < 256 := b5.toBitVec.isLt
  have h6 : b6.toNat < 256 := b6.toBitVec.isLt; have h7 : b7.toNat < 256 := b7.toBitVec.isLt
  simp only [getByte, assembleWord, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-- Storing back the exact 64-bit word just loaded from `a` leaves memory unchanged
    (foundation for Rule 5d dead-store elimination). -/
theorem store64_load64_same (m : Mem) (a : Word) :
    store64 m a (load64 m a) = m := by
  funext x
  simp only [store64, load64, writeByte,
    getByte_assembleWord_0, getByte_assembleWord_1, getByte_assembleWord_2,
    getByte_assembleWord_3, getByte_assembleWord_4, getByte_assembleWord_5,
    getByte_assembleWord_6, getByte_assembleWord_7]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  split
  · rename_i h; rw [beq_iff_eq.mp h]
  · rfl

/-- Two 8-byte ranges `[a, a+8)` and `[b, b+8)` are byte-disjoint in 64-bit modular space. -/
def DisjointRange64 (a b : Word) : Prop :=
  ∀ i j : Nat, i < 8 → j < 8 → a + UInt64.ofNat i ≠ b + UInt64.ofNat j

/-- A 64-bit store to a byte-disjoint address `b` preserves `load64` at `a`. -/
theorem load64_store64_disjoint (m : Mem) (a b : Word) (v : Word)
    (hdisj : DisjointRange64 a b) :
    load64 (store64 m b v) a = load64 m a := by
  have hne : ∀ i j : Nat, i < 8 → j < 8 →
      (a + UInt64.ofNat i == b + UInt64.ofNat j) = false := fun i j hi hj =>
    beq_false_of_ne (hdisj i j hi hj)
  simp only [load64, store64, writeByte]
  have hbyte : ∀ i : Nat, i < 8 →
      (if a + UInt64.ofNat i == b + UInt64.ofNat 7 then getByte v 7 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 6 then getByte v 6 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 5 then getByte v 5 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 4 then getByte v 4 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 3 then getByte v 3 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 2 then getByte v 2 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 1 then getByte v 1 else
       if a + UInt64.ofNat i == b + UInt64.ofNat 0 then getByte v 0 else
       m (a + UInt64.ofNat i)) = m (a + UInt64.ofNat i) := by
    intro i hi
    rw [hne i 7 hi (by omega), hne i 6 hi (by omega), hne i 5 hi (by omega),
        hne i 4 hi (by omega), hne i 3 hi (by omega), hne i 2 hi (by omega),
        hne i 1 hi (by omega), hne i 0 hi (by omega)]
    simp
  rw [hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

/-- Modular 64-bit separation `≥ 8` in both directions implies 8-byte range disjointness. -/
theorem disjointRange64_of_diff_ge8 (a b : Word)
    (h1 : (b - a).toNat ≥ 8) (h2 : (a - b).toNat ≥ 8) :
    DisjointRange64 a b := by
  intro i j hi hj heq
  have hnat := congrArg UInt64.toNat heq
  have ha : a.toNat < 18446744073709551616 := a.toBitVec.isLt
  have hb : b.toNat < 18446744073709551616 := b.toBitVec.isLt
  have hi' := word_toNat_ofNat_small hi
  have hj' := word_toNat_ofNat_small hj
  simp only [UInt64.toNat_add, hi', hj'] at hnat
  simp only [UInt64.toNat_sub] at h1 h2
  omega

/-- Executable non-aliasing check for two `[rbp - off]` 8-byte stack-slot offsets. -/
def offsetsDisjoint (off1 off2 : Word) : Bool :=
  (off1 - off2).toNat >= 8 && (off2 - off1).toNat >= 8

/-- `rbp` cancels out in 64-bit modular arithmetic: `offsetsDisjoint off1 off2 = true`
    guarantees `DisjointRange64 (rbp - off1) (rbp - off2)` for EVERY frame pointer `rbp`. -/
theorem disjointRange64_rbp_offsets (rbp off1 off2 : Word)
    (h : offsetsDisjoint off1 off2 = true) :
    DisjointRange64 (rbp - off1) (rbp - off2) := by
  simp only [offsetsDisjoint, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  apply disjointRange64_of_diff_ge8
  · have hsub : (rbp - off2) - (rbp - off1) = off1 - off2 := by
      apply word_eq_of_toNat_eq
      have hr : rbp.toNat < 18446744073709551616 := rbp.toBitVec.isLt
      have ho1 : off1.toNat < 18446744073709551616 := off1.toBitVec.isLt
      have ho2 : off2.toNat < 18446744073709551616 := off2.toBitVec.isLt
      simp only [UInt64.toNat_sub]
      omega
    rw [hsub]; exact h1
  · have hsub : (rbp - off1) - (rbp - off2) = off2 - off1 := by
      apply word_eq_of_toNat_eq
      have hr : rbp.toNat < 18446744073709551616 := rbp.toBitVec.isLt
      have ho1 : off1.toNat < 18446744073709551616 := off1.toBitVec.isLt
      have ho2 : off2.toNat < 18446744073709551616 := off2.toBitVec.isLt
      simp only [UInt64.toNat_sub]
      omega
    rw [hsub]; exact h2

/-- Distinct 8-byte-aligned stack offsets are always 8-byte range-disjoint
    (matches `bitAnd(cur.disp, 7) == 0 && bitAnd(nxt.disp, 7) == 0 && cur.disp != nxt.disp`
    in `zed/backend/x64_full/x64_peephole.zed`). -/
theorem aligned8_ne_imp_offsetsDisjoint (off1 off2 : Word)
    (ha1 : off1 &&& 7 = 0) (ha2 : off2 &&& 7 = 0) (hne : off1 ≠ off2) :
    offsetsDisjoint off1 off2 = true := by
  have hm1 : off1.toNat % 8 = 0 := by
    have h := congrArg UInt64.toNat ha1
    have h7 : (7 : Word).toNat = 7 := by decide
    have h0 : (0 : Word).toNat = 0 := by decide
    rw [UInt64.toNat_and, h7, h0] at h
    have hmod : off1.toNat &&& (2 ^ 3 - 1) = off1.toNat % 2 ^ 3 :=
      Nat.and_two_pow_sub_one_eq_mod off1.toNat 3
    simp only [Nat.reducePow, Nat.reduceSub] at hmod
    omega
  have hm2 : off2.toNat % 8 = 0 := by
    have h := congrArg UInt64.toNat ha2
    have h7 : (7 : Word).toNat = 7 := by decide
    have h0 : (0 : Word).toNat = 0 := by decide
    rw [UInt64.toNat_and, h7, h0] at h
    have hmod : off2.toNat &&& (2 ^ 3 - 1) = off2.toNat % 2 ^ 3 :=
      Nat.and_two_pow_sub_one_eq_mod off2.toNat 3
    simp only [Nat.reducePow, Nat.reduceSub] at hmod
    omega
  have hneNat : off1.toNat ≠ off2.toNat := fun heq => hne (word_eq_of_toNat_eq heq)
  have ho1 : off1.toNat < 18446744073709551616 := off1.toBitVec.isLt
  have ho2 : off2.toNat < 18446744073709551616 := off2.toBitVec.isLt
  simp only [offsetsDisjoint, Bool.and_eq_true, decide_eq_true_eq, UInt64.toNat_sub]
  omega

/-- Corollary: distinct 8-byte-aligned `[rbp - off1]` and `[rbp - off2]` slots never alias
    for any `rbp : UInt64`. -/
theorem disjointRange64_rbp_aligned8 (rbp off1 off2 : Word)
    (ha1 : off1 &&& 7 = 0) (ha2 : off2 &&& 7 = 0) (hne : off1 ≠ off2) :
    DisjointRange64 (rbp - off1) (rbp - off2) :=
  disjointRange64_rbp_offsets rbp off1 off2 (aligned8_ne_imp_offsetsDisjoint off1 off2 ha1 ha2 hne)

/-! ============================================================================
    Part 2: x86-64 Architectural Operational Semantics
    ============================================================================ -/

/-- All 16 architectural 64-bit x86-64 general-purpose registers.
    Uses `DecidableEq` (not custom `BEq`) so `LawfulBEq Reg` holds automatically. -/
inductive Reg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Architectural x86-64 status flags (`RFLAGS` arithmetic subset). -/
structure Flags where
  zf : Bool
  sf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Full architectural x86-64 CPU state: 16 GPRs, byte-addressed memory, and flags. -/
structure MachState where
  regs  : Reg → Word
  mem   : Mem
  flags : Flags

/-- Functional register file update. -/
def writeReg (regs : Reg → Word) (r : Reg) (v : Word) : Reg → Word :=
  fun x => if x == r then v else regs x

theorem writeReg_same (regs : Reg → Word) (r : Reg) (v : Word) :
    writeReg regs r v r = v := by
  simp [writeReg]

theorem writeReg_other (regs : Reg → Word) (r x : Reg) (v : Word) (h : x ≠ r) :
    writeReg regs r v x = regs x := by
  have hbeq : (x == r) = false := beq_false_of_ne h
  simp [writeReg, hbeq]

/-- Writing back a register's own current value is a no-op on the register file. -/
theorem writeReg_self (regs : Reg → Word) (r : Reg) :
    writeReg regs r (regs r) = regs := by
  funext x
  by_cases h : x = r
  · subst h; simp [writeReg]
  · simp [writeReg, beq_false_of_ne h]

/-- Compute 64-bit addition flags `(ZF, SF, CF, OF)`. -/
def addFlags64 (a b : Word) : Flags :=
  let res := a + b
  let msbA := (a.toNat / 9223372036854775808) % 2 == 1
  let msbB := (b.toNat / 9223372036854775808) % 2 == 1
  let msbR := (res.toNat / 9223372036854775808) % 2 == 1
  { zf := res == 0
    sf := msbR
    cf := a.toNat + b.toNat >= 18446744073709551616
    of := (msbA == msbB) && (msbR != msbA) }

/-- Compute 64-bit subtraction flags `(ZF, SF, CF, OF)`. -/
def subFlags64 (a b : Word) : Flags :=
  let res := a - b
  let msbA := (a.toNat / 9223372036854775808) % 2 == 1
  let msbB := (b.toNat / 9223372036854775808) % 2 == 1
  let msbR := (res.toNat / 9223372036854775808) % 2 == 1
  { zf := res == 0
    sf := msbR
    cf := a.toNat < b.toNat
    of := (msbA != msbB) && (msbR != msbA) }

/-- Compute 64-bit bitwise logic flags (`ZF, SF`, with `CF=0, OF=0`). -/
def logicFlags64 (res : Word) : Flags :=
  { zf := res == 0
    sf := (res.toNat / 9223372036854775808) % 2 == 1
    cf := false
    of := false }

/-- x86-64 straight-line machine instructions modeled for stack-slot store-reload forwarding. -/
inductive Inst where
  /-- `mov qword ptr [rbp - off], src` -/
  | storeSlot (off : Word) (src : Reg)
  /-- `mov dst, qword ptr [rbp - off]` -/
  | loadSlot (dst : Reg) (off : Word)
  /-- `mov dst, src` -/
  | movRR (dst src : Reg)
  /-- `mov dst, imm` -/
  | movRI (dst : Reg) (imm : Word)
  /-- `add dst, src` -/
  | addRR (dst src : Reg)
  /-- `add dst, imm` -/
  | addRI (dst : Reg) (imm : Word)
  /-- `sub dst, src` -/
  | subRR (dst src : Reg)
  /-- `sub dst, imm` -/
  | subRI (dst : Reg) (imm : Word)
  /-- `xor dst, src` -/
  | xorRR (dst src : Reg)
  /-- `lea dst, [rbp - off]` -/
  | leaSlot (dst : Reg) (off : Word)
  /-- `mov qword ptr [base + disp], src` (arbitrary pointer store; may alias stack) -/
  | storeIndirect (base : Reg) (disp : Word) (src : Reg)
  /-- `mov dst, qword ptr [base + disp]` (arbitrary pointer load) -/
  | loadIndirect (dst base : Reg) (disp : Word)
  /-- `push src` (`rsp := rsp - 8; [rsp] := src`) -/
  | pushR (src : Reg)
  /-- `pop dst` (`dst := [rsp]; rsp := rsp + 8`) -/
  | popR (dst : Reg)
  /-- `cmp lhs, rhs` (updates `RFLAGS` only) -/
  | cmpRR (lhs rhs : Reg)
  /-- Models an external call writing `val` to an escaped address `addr` and clobbering `rax`. -/
  | callClobber (addr : Word) (val : Word)
  /-- `nop` -/
  | nop
  deriving DecidableEq, Repr

/-- Small-step operational semantics of a single x86-64 instruction. -/
def stepInst (s : MachState) : Inst → MachState
  | .storeSlot off src =>
      { s with mem := store64 s.mem (s.regs .rbp - off) (s.regs src) }
  | .loadSlot dst off =>
      { s with regs := writeReg s.regs dst (load64 s.mem (s.regs .rbp - off)) }
  | .movRR dst src =>
      { s with regs := writeReg s.regs dst (s.regs src) }
  | .movRI dst imm =>
      { s with regs := writeReg s.regs dst imm }
  | .addRR dst src =>
      let a := s.regs dst
      let b := s.regs src
      { s with regs := writeReg s.regs dst (a + b), flags := addFlags64 a b }
  | .addRI dst imm =>
      let a := s.regs dst
      { s with regs := writeReg s.regs dst (a + imm), flags := addFlags64 a imm }
  | .subRR dst src =>
      let a := s.regs dst
      let b := s.regs src
      { s with regs := writeReg s.regs dst (a - b), flags := subFlags64 a b }
  | .subRI dst imm =>
      let a := s.regs dst
      { s with regs := writeReg s.regs dst (a - imm), flags := subFlags64 a imm }
  | .xorRR dst src =>
      let res := s.regs dst ^^^ s.regs src
      { s with regs := writeReg s.regs dst res, flags := logicFlags64 res }
  | .leaSlot dst off =>
      { s with regs := writeReg s.regs dst (s.regs .rbp - off) }
  | .storeIndirect base disp src =>
      { s with mem := store64 s.mem (s.regs base + disp) (s.regs src) }
  | .loadIndirect dst base disp =>
      { s with regs := writeReg s.regs dst (load64 s.mem (s.regs base + disp)) }
  | .pushR src =>
      let newRsp := s.regs .rsp - 8
      { s with
          regs := writeReg s.regs .rsp newRsp
          mem  := store64 s.mem newRsp (s.regs src) }
  | .popR dst =>
      let oldRsp := s.regs .rsp
      let v := load64 s.mem oldRsp
      let regs1 := writeReg s.regs dst v
      { s with regs := writeReg regs1 .rsp (oldRsp + 8) }
  | .cmpRR lhs rhs =>
      { s with flags := subFlags64 (s.regs lhs) (s.regs rhs) }
  | .callClobber addr val =>
      { s with
          regs := writeReg s.regs .rax val
          mem  := store64 s.mem addr val }
  | .nop => s

/-- Execute a straight-line basic block of x86-64 instructions. -/
def execProg (s : MachState) : List Inst → MachState
  | [] => s
  | i :: is => execProg (stepInst s i) is

theorem execProg_nil (s : MachState) : execProg s [] = s := rfl

theorem execProg_cons (s : MachState) (i : Inst) (is : List Inst) :
    execProg s (i :: is) = execProg (stepInst s i) is := rfl

theorem execProg_append (s : MachState) (p1 p2 : List Inst) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (stepInst s i)

/-- Contextual congruence: any semantically equivalent peephole rewrite is sound
    inside an arbitrary surrounding basic block `pfx ++ _ ++ sfx`. -/
theorem execProg_context_congruence (src dst : List Inst)
    (heq : ∀ s : MachState, execProg s src = execProg s dst) :
    ∀ (pfx sfx : List Inst) (s : MachState),
      execProg s (pfx ++ src ++ sfx) = execProg s (pfx ++ dst ++ sfx) := by
  intro pfx sfx s
  simp only [execProg_append, heq]

/-! ============================================================================
    Part 3: No-Clobber & Non-Aliasing Side-Condition Analysis
    ============================================================================ -/

/-- Executable register-write check: returns `true` iff `i` may modify register `r`. -/
def instWritesReg (i : Inst) (r : Reg) : Bool :=
  match i with
  | .storeSlot _ _        => false
  | .loadSlot dst _       => dst == r
  | .movRR dst _          => dst == r
  | .movRI dst _          => dst == r
  | .addRR dst _          => dst == r
  | .addRI dst _          => dst == r
  | .subRR dst _          => dst == r
  | .subRI dst _          => dst == r
  | .xorRR dst _          => dst == r
  | .leaSlot dst _        => dst == r
  | .storeIndirect _ _ _  => false
  | .loadIndirect dst _ _ => dst == r
  | .pushR _              => r == .rsp
  | .popR dst             => (dst == r) || (r == .rsp)
  | .cmpRR _ _            => false
  | .callClobber _ _      => r == .rax
  | .nop                  => false

/-- Executable fail-closed aliasing check: returns `true` if `i` may write to any byte
    overlapping `[rbp - off, rbp - off + 8)`. -/
def instMayAliasSlot (i : Inst) (off : Word) : Bool :=
  match i with
  | .storeSlot off' _    => !(offsetsDisjoint off off')
  | .storeIndirect _ _ _ => true
  | .pushR _             => true
  | .callClobber _ _     => true
  | _                    => false

/-- Combined safety guard for forwarding `[rbp - off]` from `r1` across instruction `i`:
    `i` must not clobber `r1`, must not clobber `rbp`, and must not alias `[rbp - off]`. -/
def instSafeForSlotForward (i : Inst) (off : Word) (r1 : Reg) : Bool :=
  !(instWritesReg i r1) && !(instWritesReg i .rbp) && !(instMayAliasSlot i off)

/-- Combined safety guard across an entire intervening instruction sequence `mid`. -/
def seqSafeForSlotForward (mid : List Inst) (off : Word) (r1 : Reg) : Bool :=
  mid.all (fun i => instSafeForSlotForward i off r1)

/-- Soundness of `instWritesReg`: if `instWritesReg i r = false`, `r` is preserved. -/
theorem stepInst_preserves_reg_of_not_writes (s : MachState) (i : Inst) (r : Reg)
    (h : instWritesReg i r = false) :
    (stepInst s i).regs r = s.regs r := by
  cases i with
  | storeSlot off src => rfl
  | loadSlot dst off =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | movRR dst src =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | movRI dst imm =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | addRR dst src =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | addRI dst imm =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | subRR dst src =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | subRI dst imm =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | xorRR dst src =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | leaSlot dst off =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | storeIndirect base disp src => rfl
  | loadIndirect dst base disp =>
      simp only [instWritesReg] at h
      have hne : r ≠ dst := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs dst r _ hne
  | pushR src =>
      simp only [instWritesReg] at h
      have hne : r ≠ .rsp := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs .rsp r _ hne
  | popR dst =>
      simp only [instWritesReg, Bool.or_eq_false_iff] at h
      obtain ⟨h1, h2⟩ := h
      have hne1 : r ≠ dst := fun heq => by subst heq; simp at h1
      have hne2 : r ≠ .rsp := fun heq => by subst heq; simp at h2
      simp only [stepInst]
      rw [writeReg_other _ .rsp r _ hne2, writeReg_other _ dst r _ hne1]
  | cmpRR lhs rhs => rfl
  | callClobber addr val =>
      simp only [instWritesReg] at h
      have hne : r ≠ .rax := fun heq => by subst heq; simp at h
      exact writeReg_other s.regs .rax r _ hne
  | nop => rfl

/-- Soundness of `instMayAliasSlot`: if `i` does not clobber `rbp` and does not alias
    `[rbp - off]`, then the 64-bit value at `[rbp - off]` is preserved. -/
theorem stepInst_preserves_slot_of_no_alias (s : MachState) (i : Inst) (off : Word)
    (hrbp : instWritesReg i .rbp = false)
    (hnoalias : instMayAliasSlot i off = false) :
    load64 (stepInst s i).mem ((stepInst s i).regs .rbp - off) =
      load64 s.mem (s.regs .rbp - off) := by
  have hrbpEq : (stepInst s i).regs .rbp = s.regs .rbp :=
    stepInst_preserves_reg_of_not_writes s i .rbp hrbp
  rw [hrbpEq]
  cases i with
  | storeSlot off' src =>
      simp only [instMayAliasSlot, Bool.not_eq_false'] at hnoalias
      simp only [stepInst]
      exact load64_store64_disjoint s.mem (s.regs .rbp - off) (s.regs .rbp - off')
        (s.regs src) (disjointRange64_rbp_offsets (s.regs .rbp) off off' hnoalias)
  | storeIndirect _ _ _ => simp [instMayAliasSlot] at hnoalias
  | pushR _ => simp [instMayAliasSlot] at hnoalias
  | callClobber _ _ => simp [instMayAliasSlot] at hnoalias
  | loadSlot _ _ | movRR _ _ | movRI _ _ | addRR _ _ | addRI _ _
  | subRR _ _ | subRI _ _ | xorRR _ _ | leaSlot _ _ | loadIndirect _ _ _
  | popR _ | cmpRR _ _ | nop =>
      rfl

/-- Multi-step invariant: any safe intervening sequence `mid` preserves `r1`, `rbp`,
    and the 64-bit contents of `[rbp - off]`. -/
theorem execProg_preserves_slot_and_regs (s : MachState) (mid : List Inst)
    (off : Word) (r1 : Reg)
    (hsafe : seqSafeForSlotForward mid off r1 = true) :
    (execProg s mid).regs r1 = s.regs r1 ∧
    (execProg s mid).regs .rbp = s.regs .rbp ∧
    load64 (execProg s mid).mem ((execProg s mid).regs .rbp - off) =
      load64 s.mem (s.regs .rbp - off) := by
  induction mid generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i is ih =>
      simp only [seqSafeForSlotForward, List.all_cons, Bool.and_eq_true] at hsafe
      obtain ⟨hi, his⟩ := hsafe
      simp only [instSafeForSlotForward, Bool.and_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨⟨hr1, hrbp⟩, hnoalias⟩ := hi
      have hstep_r1 : (stepInst s i).regs r1 = s.regs r1 :=
        stepInst_preserves_reg_of_not_writes s i r1 hr1
      have hstep_rbp : (stepInst s i).regs .rbp = s.regs .rbp :=
        stepInst_preserves_reg_of_not_writes s i .rbp hrbp
      have hstep_slot :
          load64 (stepInst s i).mem ((stepInst s i).regs .rbp - off) =
            load64 s.mem (s.regs .rbp - off) :=
        stepInst_preserves_slot_of_no_alias s i off hrbp hnoalias
      obtain ⟨ih_r1, ih_rbp, ih_slot⟩ := ih (stepInst s i) his
      exact ⟨ih_r1.trans hstep_r1, ih_rbp.trans hstep_rbp, ih_slot.trans hstep_slot⟩

/-! ============================================================================
    Part 4: Store-Reload Forwarding & Elision Soundness Theorems + Verified Pass
    ============================================================================ -/

/-- Theorem 4.1 (Adjacent Store-Reload Forwarding, `x64_peephole.zed` Rule 5a):
    `mov [rbp - off], r1; mov r2, [rbp - off]` is semantically identical to
    `mov [rbp - off], r1; mov r2, r1` across all registers, memory bytes, and flags. -/
theorem store_reload_adj_forward_sound (s : MachState) (off : Word) (r1 r2 : Reg) :
    execProg s [.storeSlot off r1, .loadSlot r2 off] =
      execProg s [.storeSlot off r1, .movRR r2 r1] := by
  simp only [execProg, stepInst, load64_store64_same]

/-- Theorem 4.2 (Adjacent Store-Reload Elision when `r1 == r2`, `x64_peephole.zed` Rule 5a):
    `mov [rbp - off], r1; mov r1, [rbp - off]` is semantically identical to
    `mov [rbp - off], r1` (including when `r1 = rbp`). -/
theorem store_reload_adj_elide_sound (s : MachState) (off : Word) (r1 : Reg) :
    execProg s [.storeSlot off r1, .loadSlot r1 off] =
      execProg s [.storeSlot off r1] := by
  simp only [execProg, stepInst, load64_store64_same, writeReg_self]

/-- Theorem 4.3 (Generalized Windowed Store-Reload Forwarding):
    `mov [rbp - off], r1; mid; mov r2, [rbp - off]` is semantically identical to
    `mov [rbp - off], r1; mid; mov r2, r1` whenever `mid` has no clobber of `r1` or `rbp`
    and no store aliasing `[rbp - off]`. -/
theorem store_reload_mid_forward_sound (s : MachState) (off : Word) (r1 r2 : Reg)
    (mid : List Inst)
    (hsafe : seqSafeForSlotForward mid off r1 = true) :
    execProg s ([.storeSlot off r1] ++ mid ++ [.loadSlot r2 off]) =
      execProg s ([.storeSlot off r1] ++ mid ++ [.movRR r2 r1]) := by
  simp only [execProg_append, execProg, stepInst]
  let s1 := stepInst s (.storeSlot off r1)
  have hinv := execProg_preserves_slot_and_regs s1 mid off r1 hsafe
  obtain ⟨hr1, _, hslot⟩ := hinv
  have hs1_slot : load64 s1.mem (s1.regs .rbp - off) = s1.regs r1 := by
    simp only [s1, stepInst, load64_store64_same]
  have hfinal : load64 (execProg s1 mid).mem ((execProg s1 mid).regs .rbp - off) =
      (execProg s1 mid).regs r1 := by
    rw [hslot, hs1_slot, hr1]
  simp only [s1, stepInst] at hfinal
  rw [hfinal]

/-- Theorem 4.4 (Generalized Windowed Store-Reload Elision when `r1 == r2`):
    `mov [rbp - off], r1; mid; mov r1, [rbp - off]` is semantically identical to
    `mov [rbp - off], r1; mid` whenever `mid` has no clobber of `r1` or `rbp`
    and no store aliasing `[rbp - off]`. -/
theorem store_reload_mid_elide_sound (s : MachState) (off : Word) (r1 : Reg)
    (mid : List Inst)
    (hsafe : seqSafeForSlotForward mid off r1 = true) :
    execProg s ([.storeSlot off r1] ++ mid ++ [.loadSlot r1 off]) =
      execProg s ([.storeSlot off r1] ++ mid) := by
  rw [store_reload_mid_forward_sound s off r1 r1 mid hsafe]
  simp only [execProg_append, execProg, stepInst, writeReg_self]

/-- Theorem 4.5 (Contextual Windowed Store-Reload Forwarding):
    Soundness lifts to any surrounding basic block `pfx ++ ... ++ sfx`. -/
theorem store_reload_mid_forward_in_context_sound (off : Word) (r1 r2 : Reg)
    (pfx mid sfx : List Inst) (s : MachState)
    (hsafe : seqSafeForSlotForward mid off r1 = true) :
    execProg s (pfx ++ ([.storeSlot off r1] ++ mid ++ [.loadSlot r2 off]) ++ sfx) =
      execProg s (pfx ++ ([.storeSlot off r1] ++ mid ++ [.movRR r2 r1]) ++ sfx) :=
  execProg_context_congruence _ _ (fun st => store_reload_mid_forward_sound st off r1 r2 mid hsafe)
    pfx sfx s

/-- Theorem 4.6 (Contextual Windowed Store-Reload Elision):
    Soundness lifts to any surrounding basic block `pfx ++ ... ++ sfx`. -/
theorem store_reload_mid_elide_in_context_sound (off : Word) (r1 : Reg)
    (pfx mid sfx : List Inst) (s : MachState)
    (hsafe : seqSafeForSlotForward mid off r1 = true) :
    execProg s (pfx ++ ([.storeSlot off r1] ++ mid ++ [.loadSlot r1 off]) ++ sfx) =
      execProg s (pfx ++ ([.storeSlot off r1] ++ mid) ++ sfx) :=
  execProg_context_congruence _ _ (fun st => store_reload_mid_elide_sound st off r1 mid hsafe)
    pfx sfx s

/-! ### Verified Single-Pass Multi-Slot Forward Store-Reload Peephole Optimizer -/

/-- Multi-slot forwarding cache: list of `(off, r1)` entries where `[rbp - off]`
    currently holds the value of `r1`. -/
abbrev SlotCache := List (Word × Reg)

/-- Semantic invariant of `SlotCache`: every entry `(off, r1)` in `cache` satisfies
    `load64 s.mem (s.regs .rbp - off) = s.regs r1`. -/
def CacheValid (s : MachState) (cache : SlotCache) : Prop :=
  ∀ off r1, (off, r1) ∈ cache → load64 s.mem (s.regs .rbp - off) = s.regs r1

/-- Look up the first register holding `[rbp - off]` in the forwarding cache. -/
def lookupSlot (cache : SlotCache) (off : Word) : Option Reg :=
  match cache with
  | [] => none
  | (o, r) :: rest => if o == off then some r else lookupSlot rest off

theorem lookupSlot_mem {cache : SlotCache} {off : Word} {r1 : Reg}
    (h : lookupSlot cache off = some r1) :
    (off, r1) ∈ cache := by
  induction cache with
  | nil => simp [lookupSlot] at h
  | cons hd tl ih =>
      obtain ⟨o, r⟩ := hd
      simp only [lookupSlot] at h
      by_cases ho : o = off
      · subst ho
        simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
        subst h
        exact List.Mem.head _
      · have hoF : (o == off) = false := beq_false_of_ne ho
        simp only [hoF] at h
        exact List.Mem.tail _ (ih h)

/-- Filter cache entries that remain valid after executing instruction `i`. -/
def filterCache (cache : SlotCache) (i : Inst) : SlotCache :=
  cache.filter (fun p => instSafeForSlotForward i p.1 p.2)

theorem filterCache_valid (s : MachState) (cache : SlotCache) (i : Inst)
    (hinv : CacheValid s cache) :
    CacheValid (stepInst s i) (filterCache cache i) := by
  intro off r1 hmem
  simp only [filterCache, List.mem_filter] at hmem
  obtain ⟨hmemOrig, hsafe⟩ := hmem
  simp only [instSafeForSlotForward, Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  obtain ⟨⟨hr1, hrbp⟩, hnoalias⟩ := hsafe
  rw [stepInst_preserves_slot_of_no_alias s i off hrbp hnoalias,
      stepInst_preserves_reg_of_not_writes s i r1 hr1]
  exact hinv off r1 hmemOrig

/-- Single-pass executable multi-slot store-reload forwarding & elision optimizer. -/
def peepholeStoreReloadLoop (cache : SlotCache) : List Inst → List Inst
  | [] => []
  | i :: is =>
      match i with
      | .storeSlot off r1 =>
          let cache' := (off, r1) :: filterCache cache (.storeSlot off r1)
          .storeSlot off r1 :: peepholeStoreReloadLoop cache' is
      | .loadSlot r2 off =>
          match lookupSlot cache off with
          | some r1 =>
              if r2 == r1 then
                -- Elide redundant reload `mov r1, [rbp - off]`
                peepholeStoreReloadLoop cache is
              else
                -- Forward `mov r2, [rbp - off]` -> `mov r2, r1`
                let cache' := filterCache cache (.movRR r2 r1)
                .movRR r2 r1 :: peepholeStoreReloadLoop cache' is
          | none =>
              let cache' := filterCache cache (.loadSlot r2 off)
              .loadSlot r2 off :: peepholeStoreReloadLoop cache' is
      | other =>
          let cache' := filterCache cache other
          other :: peepholeStoreReloadLoop cache' is

/-- Top-level verified stack-slot store-reload forwarding peephole pass. -/
def peepholeStoreReloadPass (prog : List Inst) : List Inst :=
  peepholeStoreReloadLoop [] prog

/-- Inductive soundness lemma for `peepholeStoreReloadLoop` under `CacheValid`. -/
theorem peepholeStoreReloadLoop_sound (cache : SlotCache)
    (prog : List Inst) (s : MachState)
    (hinv : CacheValid s cache) :
    execProg s (peepholeStoreReloadLoop cache prog) = execProg s prog := by
  induction prog generalizing cache s with
  | nil => rfl
  | cons i is ih =>
      cases i with
      | storeSlot off r1 =>
          simp only [peepholeStoreReloadLoop, execProg_cons]
          apply ih ((off, r1) :: filterCache cache (.storeSlot off r1))
            (stepInst s (.storeSlot off r1))
          intro o' r' hmem
          cases hmem with
          | head =>
              simp only [stepInst, load64_store64_same]
          | tail _ htail =>
              exact filterCache_valid s cache (.storeSlot off r1) hinv o' r' htail
      | loadSlot r2 off =>
          simp only [peepholeStoreReloadLoop]
          cases hlook : lookupSlot cache off with
          | none =>
              simp only [execProg_cons]
              exact ih (filterCache cache (.loadSlot r2 off))
                (stepInst s (.loadSlot r2 off))
                (filterCache_valid s cache (.loadSlot r2 off) hinv)
          | some r1 =>
              have hval : load64 s.mem (s.regs .rbp - off) = s.regs r1 :=
                hinv off r1 (lookupSlot_mem hlook)
              by_cases hr : r2 = r1
              · subst hr
                simp only [beq_self_eq_true, ite_true, execProg_cons]
                have hstep : stepInst s (.loadSlot r2 off) = s := by
                  simp only [stepInst, hval, writeReg_self]
                rw [hstep]
                exact ih cache s hinv
              · have hrFalse : (r2 == r1) = false := beq_false_of_ne hr
                simp only [hrFalse, Bool.false_eq_true, ite_false, execProg_cons]
                have hstep : stepInst s (.movRR r2 r1) = stepInst s (.loadSlot r2 off) := by
                  simp only [stepInst, hval]
                rw [hstep]
                have hinv' : CacheValid (stepInst s (.loadSlot r2 off))
                    (filterCache cache (.movRR r2 r1)) := by
                  rw [← hstep]
                  exact filterCache_valid s cache (.movRR r2 r1) hinv
                exact ih (filterCache cache (.movRR r2 r1))
                  (stepInst s (.loadSlot r2 off)) hinv'
      | movRR _ _ | movRI _ _ | addRR _ _ | addRI _ _ | subRR _ _ | subRI _ _
      | xorRR _ _ | leaSlot _ _ | storeIndirect _ _ _ | loadIndirect _ _ _
      | pushR _ | popR _ | cmpRR _ _ | callClobber _ _ | nop =>
          simp only [peepholeStoreReloadLoop, execProg_cons]
          exact ih (filterCache cache _) (stepInst s _)
            (filterCache_valid s cache _ hinv)

/-- Theorem 4.7 (End-to-End Multi-Slot Peephole Pass Soundness):
    For every basic block `prog` and every initial CPU state `s`, executing the optimized
    program `peepholeStoreReloadPass prog` produces the exact same CPU state `(regs, mem, flags)`. -/
theorem peepholeStoreReloadPass_sound (prog : List Inst) (s : MachState) :
    execProg s (peepholeStoreReloadPass prog) = execProg s prog :=
  peepholeStoreReloadLoop_sound [] prog s (fun _ _ h => nomatch h)

/-! ### Companion Stack-Slot Peephole Rules (`zed/backend/x64_full/x64_peephole.zed`) -/

/-- Theorem 4.8 (Rule 5d — Dead Store Immediately After Load):
    `mov r1, [rbp - off]; mov [rbp - off], r1` = `mov r1, [rbp - off]` when `r1 ≠ rbp`. -/
theorem rule5d_dead_store_after_load_sound (s : MachState) (off : Word) (r1 : Reg)
    (hrbp : r1 ≠ .rbp) :
    execProg s [.loadSlot r1 off, .storeSlot off r1] =
      execProg s [.loadSlot r1 off] := by
  simp only [execProg, stepInst]
  have hrbpNe : Reg.rbp ≠ r1 := Ne.symm hrbp
  rw [writeReg_other s.regs r1 .rbp _ hrbpNe, writeReg_same, store64_load64_same]

/-- Theorem 4.9 (Rule 5e — Duplicate Adjacent Stack-Slot Load Forwarding):
    `mov r1, [rbp - off]; mov r2, [rbp - off]` = `mov r1, [rbp - off]; mov r2, r1`
    when `r1 ≠ rbp`. -/
theorem rule5e_dup_load_forward_sound (s : MachState) (off : Word) (r1 r2 : Reg)
    (hrbp : r1 ≠ .rbp) :
    execProg s [.loadSlot r1 off, .loadSlot r2 off] =
      execProg s [.loadSlot r1 off, .movRR r2 r1] := by
  simp only [execProg, stepInst]
  have hrbpNe : Reg.rbp ≠ r1 := Ne.symm hrbp
  rw [writeReg_other s.regs r1 .rbp _ hrbpNe, writeReg_same]

/-- Theorem 4.10 (Rule 5e — Duplicate Adjacent Stack-Slot Load Elision when `r1 == r2`):
    `mov r1, [rbp - off]; mov r1, [rbp - off]` = `mov r1, [rbp - off]` when `r1 ≠ rbp`. -/
theorem rule5e_dup_load_elide_sound (s : MachState) (off : Word) (r1 : Reg)
    (hrbp : r1 ≠ .rbp) :
    execProg s [.loadSlot r1 off, .loadSlot r1 off] =
      execProg s [.loadSlot r1 off] := by
  rw [rule5e_dup_load_forward_sound s off r1 r1 hrbp]
  simp only [execProg, stepInst, writeReg_self]

/-- Theorem 4.11 (`x64_peephole.zed` 3-Inst Load-Store-Load Across Disjoint Aligned Slot):
    `mov r1, [rbp - off1]; mov [rbp - off2], r3; mov r2, [rbp - off1]`
    = `mov r1, [rbp - off1]; mov [rbp - off2], r3; mov r2, r1`
    when `r1 ≠ rbp` and `off1, off2` are distinct 8-byte-aligned stack offsets. -/
theorem load_store_load_disjoint_aligned8_forward_sound (s : MachState)
    (off1 off2 : Word) (r1 r2 r3 : Reg)
    (hrbp : r1 ≠ .rbp)
    (ha1 : off1 &&& 7 = 0) (ha2 : off2 &&& 7 = 0) (hne : off1 ≠ off2) :
    execProg s [.loadSlot r1 off1, .storeSlot off2 r3, .loadSlot r2 off1] =
      execProg s [.loadSlot r1 off1, .storeSlot off2 r3, .movRR r2 r1] := by
  simp only [execProg, stepInst]
  have hrbpNe : Reg.rbp ≠ r1 := Ne.symm hrbp
  rw [writeReg_other s.regs r1 .rbp _ hrbpNe, writeReg_same]
  rw [load64_store64_disjoint s.mem (s.regs .rbp - off1) (s.regs .rbp - off2) _
    (disjointRange64_rbp_aligned8 (s.regs .rbp) off1 off2 ha1 ha2 hne)]

/-- Theorem 4.12 (`x64_peephole.zed` 3-Inst Load-Store-Load Elision when `r1 == r2`). -/
theorem load_store_load_disjoint_aligned8_elide_sound (s : MachState)
    (off1 off2 : Word) (r1 r3 : Reg)
    (hrbp : r1 ≠ .rbp)
    (ha1 : off1 &&& 7 = 0) (ha2 : off2 &&& 7 = 0) (hne : off1 ≠ off2) :
    execProg s [.loadSlot r1 off1, .storeSlot off2 r3, .loadSlot r1 off1] =
      execProg s [.loadSlot r1 off1, .storeSlot off2 r3] := by
  rw [load_store_load_disjoint_aligned8_forward_sound s off1 off2 r1 r1 r3 hrbp ha1 ha2 hne]
  simp only [execProg, stepInst, writeReg_self]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Aliasing & Clobber Negative-Control Counterexamples
    ============================================================================ -/

/-- Helper zero CPU state for constructive counterexamples. -/
def zeroState : MachState :=
  { regs  := fun _ => 0
    mem   := fun _ => 0
    flags := { zf := false, sf := false, cf := false, of := false } }

/-- Negative Control 1 (Indirect-Pointer Aliasing Breaks Forwarding):
    When `rcx = rbp - 16`, an intervening indirect store `mov [rcx + 0], rdx` aliases
    `[rbp - 16]`; forwarding `mov rbx, [rbp - 16]` -> `mov rbx, rax` produces the wrong value. -/
theorem neg_ctrl_indirect_alias_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word :=
    writeReg (writeReg (writeReg (writeReg zeroState.regs .rbp 0x1000) .rcx 0xFF0) .rax 0x11) .rdx 0x22
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 2 (Indirect-Pointer Aliasing Breaks Elision when `r1 == r2`):
    Eliding `mov rax, [rbp - 16]` after an aliasing `mov [rcx + 0], rdx` is unsound. -/
theorem neg_ctrl_indirect_alias_breaks_elision :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rax 16] =
        execProg s [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx]) := by
  intro hall
  let r0 : Reg → Word :=
    writeReg (writeReg (writeReg (writeReg zeroState.regs .rbp 0x1000) .rcx 0xFF0) .rax 0x11) .rdx 0x22
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rax) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rax 16]).regs .rax ≠
        (execProg s0 [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx]).regs .rax := by
    decide
  exact hne h

/-- Negative Control 3 (Partial-Overlap Stack-Slot Aliasing: `off1 = 16 ≠ 20 = off2`):
    Even when two `[rbp - off]` offsets are syntactically distinct (`16 ≠ 20`), their 8-byte
    ranges `[rbp-16, rbp-8)` and `[rbp-20, rbp-12)` overlap on 4 bytes `[rbp-16, rbp-12)`.
    Forwarding across `mov [rbp - 20], rdx` is unsound! -/
theorem neg_ctrl_partial_overlap_slot_alias_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .storeSlot 20 .rdx, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .storeSlot 20 .rdx, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word :=
    writeReg (writeReg (writeReg zeroState.regs .rbp 0x1000) .rax 0) .rdx 0xFFFFFFFFFFFFFFFF
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .storeSlot 20 .rdx, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .storeSlot 20 .rdx, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 4 (Same-Slot Overwrite Aliasing):
    An intervening store to the exact same stack slot `[rbp - 16]` invalidates forwarding `rax`. -/
theorem neg_ctrl_same_slot_overwrite_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .storeSlot 16 .rdx, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .storeSlot 16 .rdx, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word :=
    writeReg (writeReg (writeReg zeroState.regs .rbp 0x1000) .rax 1) .rdx 2
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .storeSlot 16 .rdx, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .storeSlot 16 .rdx, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 5 (Source Register Clobber Breaks Forwarding):
    Modifying `rax` between `mov [rbp - 16], rax` and `mov rbx, [rbp - 16]` makes
    `mov rbx, rax` observe the clobbered value instead of the stored value. -/
theorem neg_ctrl_src_reg_clobber_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .addRI .rax 1, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word := writeReg (writeReg zeroState.regs .rbp 0x1000) .rax 7
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .addRI .rax 1, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 6 (Source Register Clobber Breaks Elision when `r1 == r2`):
    Modifying `rax` between `mov [rbp - 16], rax` and `mov rax, [rbp - 16]` makes
    eliding the reload leave `rax` clobbered instead of restoring the spilled value. -/
theorem neg_ctrl_src_reg_clobber_breaks_elision :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rax 16] =
        execProg s [.storeSlot 16 .rax, .addRI .rax 1]) := by
  intro hall
  let r0 : Reg → Word := writeReg (writeReg zeroState.regs .rbp 0x1000) .rax 7
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rax) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rax 16]).regs .rax ≠
        (execProg s0 [.storeSlot 16 .rax, .addRI .rax 1]).regs .rax := by
    decide
  exact hne h

/-- Negative Control 7 (Frame Pointer `rbp` Clobber Breaks Forwarding):
    Modifying `rbp` between store and reload shifts `[rbp - 16]` to a different memory address. -/
theorem neg_ctrl_rbp_clobber_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .subRI .rbp 8, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .subRI .rbp 8, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word := writeReg (writeReg zeroState.regs .rbp 0x1000) .rax 0x99
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .subRI .rbp 8, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .subRI .rbp 8, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 8 (`push` Stack Aliasing Breaks Forwarding):
    When `rsp = rbp - 8`, `push rdx` decrements `rsp` to `rbp - 16` and overwrites `[rbp - 16]`. -/
theorem neg_ctrl_push_stack_alias_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rax, .pushR .rdx, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rax, .pushR .rdx, .movRR .rbx .rax]) := by
  intro hall
  let r0 : Reg → Word :=
    writeReg (writeReg (writeReg (writeReg zeroState.regs .rbp 0x1000) .rsp 0xFF8) .rax 0x11) .rdx 0x22
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rax, .pushR .rdx, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rax, .pushR .rdx, .movRR .rbx .rax]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 9 (Call Clobbering Escaped Stack Slot Breaks Forwarding):
    An intervening call that writes to an escaped stack address `rbp - 16` invalidates forwarding. -/
theorem neg_ctrl_call_clobber_breaks_forwarding :
    ¬ (∀ s : MachState,
      execProg s [.storeSlot 16 .rsi, .callClobber 0xFF0 0x42, .loadSlot .rbx 16] =
        execProg s [.storeSlot 16 .rsi, .callClobber 0xFF0 0x42, .movRR .rbx .rsi]) := by
  intro hall
  let r0 : Reg → Word := writeReg (writeReg zeroState.regs .rbp 0x1000) .rsi 0x11
  let s0 : MachState := { zeroState with regs := r0 }
  have h := congrArg (fun st => st.regs .rbx) (hall s0)
  have hne :
      (execProg s0 [.storeSlot 16 .rsi, .callClobber 0xFF0 0x42, .loadSlot .rbx 16]).regs .rbx ≠
        (execProg s0 [.storeSlot 16 .rsi, .callClobber 0xFF0 0x42, .movRR .rbx .rsi]).regs .rbx := by
    decide
  exact hne h

/-- Negative Control 10 (Rule 5d Requires `r1 ≠ rbp`):
    Loading into `rbp` shifts the frame pointer, so `mov [rbp - 16], rbp` writes to a
    different address `[new_rbp - 16]` and is NOT a dead store!
    (Proves necessity of `!is_fp(cur.dst)` in `zed/backend/x64_full/x64_peephole.zed`.) -/
theorem neg_ctrl_rule5d_rbp_load_breaks_dead_store :
    ¬ (∀ s : MachState,
      execProg s [.loadSlot .rbp 16, .storeSlot 16 .rbp] =
        execProg s [.loadSlot .rbp 16]) := by
  intro hall
  let m0 : Mem := store64 zeroState.mem (0x1000 - 16) 0x2000
  let s0 : MachState := { zeroState with regs := writeReg zeroState.regs .rbp 0x1000, mem := m0 }
  have h := congrArg (fun st => load64 st.mem (0x2000 - 16)) (hall s0)
  have hne :
      load64 (execProg s0 [.loadSlot .rbp 16, .storeSlot 16 .rbp]).mem (0x2000 - 16) ≠
        load64 (execProg s0 [.loadSlot .rbp 16]).mem (0x2000 - 16) := by
    decide
  exact hne h

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: Adjacent store-reload forwarding (`r1 != r2`) and elision (`r1 == r2`). -/
theorem witness_peephole_adjacent_forward_and_elide :
    peepholeStoreReloadPass [.storeSlot 16 .rax, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .movRR .rbx .rax] ∧
    peepholeStoreReloadPass [.storeSlot 16 .rax, .loadSlot .rax 16] =
      [.storeSlot 16 .rax] := by
  decide

/-- Witness 2: Multi-slot windowed forwarding across a disjoint 8-byte-aligned stack store
    and unrelated ALU ops forwards both `[rbp - 16]` and `[rbp - 24]` and elides same-reg reload. -/
theorem witness_peephole_windowed_non_aliasing_forward :
    peepholeStoreReloadPass
      [.storeSlot 16 .rax, .addRI .rcx 5, .storeSlot 24 .rdx,
       .loadSlot .rbx 16, .loadSlot .rax 16, .loadSlot .rsi 24] =
      [.storeSlot 16 .rax, .addRI .rcx 5, .storeSlot 24 .rdx,
       .movRR .rbx .rax, .movRR .rsi .rdx] := by
  decide

/-- Witness 3: Pass fails closed (preserves the reload untouched) on partial overlap (`16` vs `20`),
    indirect pointer store, `push`, `r1` clobber, and `rbp` clobber. -/
theorem witness_peephole_fail_closed_blocks_unsafe :
    peepholeStoreReloadPass [.storeSlot 16 .rax, .storeSlot 20 .rdx, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .storeSlot 20 .rdx, .loadSlot .rbx 16] ∧
    peepholeStoreReloadPass [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .storeIndirect .rcx 0 .rdx, .loadSlot .rbx 16] ∧
    peepholeStoreReloadPass [.storeSlot 16 .rax, .pushR .rdx, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .pushR .rdx, .loadSlot .rbx 16] ∧
    peepholeStoreReloadPass [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .addRI .rax 1, .loadSlot .rbx 16] ∧
    peepholeStoreReloadPass [.storeSlot 16 .rax, .subRI .rbp 8, .loadSlot .rbx 16] =
      [.storeSlot 16 .rax, .subRI .rbp 8, .loadSlot .rbx 16] := by
  decide

/--
info: 'ZedVerify.StoreReloadPeepholeSound.load64_store64_same' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.load64_store64_same

/--
info: 'ZedVerify.StoreReloadPeepholeSound.disjointRange64_rbp_aligned8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.disjointRange64_rbp_aligned8

/--
info: 'ZedVerify.StoreReloadPeepholeSound.store_reload_adj_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.store_reload_adj_forward_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.store_reload_adj_elide_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.store_reload_adj_elide_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.store_reload_mid_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.store_reload_mid_forward_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.store_reload_mid_elide_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.store_reload_mid_elide_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.peepholeStoreReloadPass_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.peepholeStoreReloadPass_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.rule5d_dead_store_after_load_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.rule5d_dead_store_after_load_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.load_store_load_disjoint_aligned8_forward_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.load_store_load_disjoint_aligned8_forward_sound

/--
info: 'ZedVerify.StoreReloadPeepholeSound.neg_ctrl_indirect_alias_breaks_forwarding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.neg_ctrl_indirect_alias_breaks_forwarding

/--
info: 'ZedVerify.StoreReloadPeepholeSound.neg_ctrl_partial_overlap_slot_alias_breaks_forwarding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.neg_ctrl_partial_overlap_slot_alias_breaks_forwarding

/--
info: 'ZedVerify.StoreReloadPeepholeSound.neg_ctrl_src_reg_clobber_breaks_forwarding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.neg_ctrl_src_reg_clobber_breaks_forwarding

/--
info: 'ZedVerify.StoreReloadPeepholeSound.neg_ctrl_rbp_clobber_breaks_forwarding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StoreReloadPeepholeSound.neg_ctrl_rbp_clobber_breaks_forwarding

end ZedVerify.StoreReloadPeepholeSound
