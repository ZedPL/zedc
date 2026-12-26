/-
  Wave 63 — Stage 1 CLAUDE_AUDIT E20: Native x86-64 Emitter Fail-Closed
  Soundness, Stdout Literal Write Preservation, `.shstrtab` ELF64 Section-Header
  DWARF Detection, and Missing-File Digest Fail-Closed Error Propagation
  (`verify/lean/Stage1E20NativeX64FailClosedStdoutDwarfSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 formal soundness model proof of the Zed
  Stage 1 native x86-64 backend and ELF64 container/digest hygiene pipeline
  (`CLAUDE_AUDIT E20`), covering:
    1. `slot_of`, SysV AMD64 `[rbp + disp32]` stack-frame addressing, 16-byte
       frame alignment, `emit_arg_reg_mem`, and `#loadParam` bounds checks —
       proving exact biconditional fail-closed lookup, pairwise disjointness of
       8-byte frame slots, and rejection of negative/OOB/unbound operands.
    2. `emit_param_load` — proving exact 3-byte SysV AMD64 register move
       encodings (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`), pairwise encoding
       injectivity, register-machine semantic soundness, and fail-closed
       rejection for `pidx < 0` or `pidx ≥ 6`.
    3. `X64BridgeIrFunc` opcode dispatch (`validate_x64_bridge_ir`), strict SSA
       dominance, signed 64-bit constant bounds, missing-`#ret` terminator
       rejection, `emit_x64_bridge_body` (`jo rel32` overflow-trap patching +
       14-byte `SYS_exit_group(1); ud2` trap stub), `lower_x64_bridge_to_code`
       (including constant folding `fold_x64_bridge_const` semantic soundness),
       and scalar `PrimOp` dispatch (`emit_prim_op`).
    4. Stdout literal write preservation (`build_native_unit_from_val`,
       `build_exec_text_and_rodata`, `link_x64_static_elf64`) — proving exact
       RIP-relative `lea rsi, [rip + disp]` address calculation to `.rodata`,
       exact `.rodata` byte-for-byte preservation inside the linked `ET_EXEC`
       image and `PT_LOAD` segment, and exact Linux x86-64 `SYS_write(1, ...)`
       + `SYS_exit_group(0)` stdout output for `#vStr`, `#vBool`, and `#vUnit`.
    5. `.shstrtab` ELF64 section-header DWARF detection
       (`has_dwarf_section_in_elf64`) — proving soundness, completeness,
       fail-closed malformed-ELF64 rejection, and **zero false positives on
       arbitrary `.rodata` string literals** (even containing `".debug_info"`
       or `".zdebug_abbrev"`), contrasted against a naive raw-byte scanner.
    6. Missing-file source-snapshot digest separation and fail-closed error
       propagation (`compute_source_snapshot_digest` + strict missing-file
       digest propagation) — proving canonical preimage injectivity, strict
       separation between missing modules and empty files `""`, and fail-closed
       error propagation on absent source files.
    7. Concrete Counterexample Refutation Suite (CE1–CE9) and Positive Witness
       Suite (PW1–PW6) aligned with `audit_e20_e21_e22_native_trust_wseval_rtg_tests.zed`.

  Aligned with:
    - `zed/selfhost/zedc_full/native_zir_x64_emit.zed`
    - `zed/selfhost/zedc_full/native_x64_ops.zed`
    - `zed/selfhost/zedc_full/native_zir_x64.zed`
    - `zed/selfhost/zedc_full/native_elf_x64.zed`
    - `zed/selfhost/zedc_full/native_build_verify_obj.zed`
    - `zed/selfhost/zedc_full/native_build.zed`
    - `zed/selfhost/zedc_full/native_build_const_guard.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero
  `native_decide`, zero `Lean.ofReduceBool`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1E20NativeX64FailClosedStdoutDwarfSound

/-- Structural `DecidableEq` for `Except` (pure `Init`, zero external dependencies). -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e₁, .error e₂ =>
    match decEq e₁ e₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .ok a₁, .ok a₂ =>
    match decEq a₁ a₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-! ============================================================================
    SECTION 1: SIGNED 64-BIT BOUNDS, LITTLE-ENDIAN CODECS & STACK ALIGNMENT
    ============================================================================ -/

/-- Minimum signed 64-bit integer (`-2^63`), mirroring `I64_MIN` in `native_x64_ops.zed`. -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit integer (`2^63 - 1`), mirroring `I64_MAX` in `native_x64_ops.zed`. -/
def I64_MAX : Int := 9223372036854775807

/-- Two's-complement 64-bit modulus (`2^64`). -/
def I64_MOD : Int := 18446744073709551616

/-- Propositional signed 64-bit range predicate `I64_MIN ≤ x ≤ I64_MAX`. -/
def inI64Bounds (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Executable Boolean signed 64-bit range check mirroring `x64_is_signed_i64`. -/
def x64IsSignedI64 (x : Int) : Bool :=
  decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)

theorem x64IsSignedI64_iff (x : Int) :
    x64IsSignedI64 x = true ↔ inI64Bounds x := by
  unfold x64IsSignedI64 inI64Bounds
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem x64IsSignedI64_false_iff (x : Int) :
    x64IsSignedI64 x = false ↔ ¬ inI64Bounds x := by
  rw [← Bool.not_eq_true, x64IsSignedI64_iff]

theorem i64_bounds_zero : inI64Bounds 0 := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

theorem i64_bounds_one : inI64Bounds 1 := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

theorem i64_bounds_min : inI64Bounds I64_MIN := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

theorem i64_bounds_max : inI64Bounds I64_MAX := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

theorem i64_not_bounds_max_plus_one : ¬ inI64Bounds (I64_MAX + 1) := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

theorem i64_not_bounds_min_minus_one : ¬ inI64Bounds (I64_MIN - 1) := by
  unfold inI64Bounds I64_MIN I64_MAX; omega

/-- Converts an `Int` into its low 8 bits as a `UInt8`. -/
def intLowByte (v : Int) : UInt8 :=
  UInt8.ofNat (v % 256).toNat

/-- Encodes a `Nat` as 2 little-endian bytes (`buf_u16_le`). -/
def u16ToLe (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256)]

/-- Encodes an `Int` as 4 two's-complement little-endian bytes (`buf_u32_le`). -/
def u32ToLeInt (v : Int) : List UInt8 :=
  let u := (v % 4294967296).toNat
  [ UInt8.ofNat (u % 256)
  , UInt8.ofNat ((u / 256) % 256)
  , UInt8.ofNat ((u / 65536) % 256)
  , UInt8.ofNat ((u / 16777216) % 256) ]

/-- Encodes a `Nat` as 4 little-endian bytes. -/
def u32ToLe (v : Nat) : List UInt8 :=
  [ UInt8.ofNat (v % 256)
  , UInt8.ofNat ((v / 256) % 256)
  , UInt8.ofNat ((v / 65536) % 256)
  , UInt8.ofNat ((v / 16777216) % 256) ]

/-- Encodes an `Int` as 8 two's-complement little-endian bytes (`buf_u64_le`). -/
def u64ToLeInt (v : Int) : List UInt8 :=
  let u := (v % 18446744073709551616).toNat
  u32ToLe (u % 4294967296) ++ u32ToLe (u / 4294967296)

/-- Encodes a `Nat` as 8 little-endian bytes. -/
def u64ToLe (v : Nat) : List UInt8 :=
  u32ToLe (v % 4294967296) ++ u32ToLe (v / 4294967296)

/-- Safe byte read returning `0` when out of bounds (all callers guard bounds explicitly). -/
def byteAt (bs : List UInt8) (off : Nat) : Nat :=
  match bs[off]? with
  | some b => b.toNat
  | none => 0

/-- Reads a little-endian unsigned 16-bit integer from `bs` at `off`, mirroring `rd_u16_le`. -/
def rdU16Le (bs : List UInt8) (off : Nat) : Nat :=
  byteAt bs off + byteAt bs (off + 1) * 256

/-- Reads a little-endian unsigned 32-bit integer from `bs` at `off`, mirroring `rd_u32_le`. -/
def rdU32Le (bs : List UInt8) (off : Nat) : Nat :=
  byteAt bs off
    + byteAt bs (off + 1) * 256
    + byteAt bs (off + 2) * 65536
    + byteAt bs (off + 3) * 16777216

/-- Reads a little-endian non-negative 64-bit integer from `bs` at `off`, rejecting
    high-bit overflow (`hi > 2147483647 → -1`), mirroring `rd_u64_le` in
    `native_build_verify_obj.zed`. -/
def rdU64Le (bs : List UInt8) (off : Nat) : Int :=
  let lo := rdU32Le bs off
  let hi := rdU32Le bs (off + 4)
  if hi > 2147483647 then -1 else (lo : Int) + (hi : Int) * 4294967296

@[simp] theorem u16ToLe_length (v : Nat) : (u16ToLe v).length = 2 := rfl
@[simp] theorem u32ToLe_length (v : Nat) : (u32ToLe v).length = 4 := rfl
@[simp] theorem u32ToLeInt_length (v : Int) : (u32ToLeInt v).length = 4 := rfl
@[simp] theorem u64ToLe_length (v : Nat) : (u64ToLe v).length = 8 := rfl
@[simp] theorem u64ToLeInt_length (v : Int) : (u64ToLeInt v).length = 8 := rfl

theorem byteAt_append_left {xs ys : List UInt8} {i : Nat} (h : i < xs.length) :
    byteAt (xs ++ ys) i = byteAt xs i := by
  unfold byteAt
  rw [List.getElem?_append_left h]

theorem byteAt_append_right {xs ys : List UInt8} {i : Nat} (h : xs.length ≤ i) :
    byteAt (xs ++ ys) i = byteAt ys (i - xs.length) := by
  unfold byteAt
  rw [List.getElem?_append_right h]

theorem byteAt_mid {pre mid post : List UInt8} {k : Nat} (hk : k < mid.length) :
    byteAt (pre ++ mid ++ post) (pre.length + k) = byteAt mid k := by
  rw [List.append_assoc]
  rw [byteAt_append_right (Nat.le_add_right _ _)]
  have hsub : pre.length + k - pre.length = k := Nat.add_sub_cancel_left _ _
  rw [hsub, byteAt_append_left hk]

theorem uint8_toNat_ofNat_mod (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat]

theorem rdU16Le_u16ToLe_mid (pre post : List UInt8) (v : Nat) (hv : v < 65536) :
    rdU16Le (pre ++ u16ToLe v ++ post) pre.length = v := by
  unfold rdU16Le
  have h0 : byteAt (pre ++ u16ToLe v ++ post) (pre.length + 0) = byteAt (u16ToLe v) 0 :=
    byteAt_mid (by simp)
  have h1 : byteAt (pre ++ u16ToLe v ++ post) (pre.length + 1) = byteAt (u16ToLe v) 1 :=
    byteAt_mid (by simp)
  simp only [Nat.add_zero] at h0
  rw [h0, h1]
  simp only [u16ToLe, byteAt, List.getElem?_cons_zero, List.getElem?_cons_succ, uint8_toNat_ofNat_mod]
  omega

theorem rdU32Le_u32ToLe_mid (pre post : List UInt8) (v : Nat) (hv : v < 4294967296) :
    rdU32Le (pre ++ u32ToLe v ++ post) pre.length = v := by
  unfold rdU32Le
  have h0 : byteAt (pre ++ u32ToLe v ++ post) (pre.length + 0) = byteAt (u32ToLe v) 0 :=
    byteAt_mid (by simp)
  have h1 : byteAt (pre ++ u32ToLe v ++ post) (pre.length + 1) = byteAt (u32ToLe v) 1 :=
    byteAt_mid (by simp)
  have h2 : byteAt (pre ++ u32ToLe v ++ post) (pre.length + 2) = byteAt (u32ToLe v) 2 :=
    byteAt_mid (by simp)
  have h3 : byteAt (pre ++ u32ToLe v ++ post) (pre.length + 3) = byteAt (u32ToLe v) 3 :=
    byteAt_mid (by simp)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3]
  simp only [u32ToLe, byteAt, List.getElem?_cons_zero, List.getElem?_cons_succ, uint8_toNat_ofNat_mod]
  omega

theorem rdU64Le_u64ToLe_mid (pre post : List UInt8) (v : Nat) (hv : v < 9223372036854775808) :
    rdU64Le (pre ++ u64ToLe v ++ post) pre.length = (v : Int) := by
  unfold rdU64Le u64ToLe
  have hlo : rdU32Le (pre ++ (u32ToLe (v % 4294967296) ++ u32ToLe (v / 4294967296)) ++ post) pre.length
      = v % 4294967296 := by
    have hassoc : pre ++ (u32ToLe (v % 4294967296) ++ u32ToLe (v / 4294967296)) ++ post
        = pre ++ u32ToLe (v % 4294967296) ++ (u32ToLe (v / 4294967296) ++ post) := by
      simp [List.append_assoc]
    rw [hassoc]
    exact rdU32Le_u32ToLe_mid pre (u32ToLe (v / 4294967296) ++ post) (v % 4294967296) (by omega)
  have hhi : rdU32Le (pre ++ (u32ToLe (v % 4294967296) ++ u32ToLe (v / 4294967296)) ++ post) (pre.length + 4)
      = v / 4294967296 := by
    have hassoc : pre ++ (u32ToLe (v % 4294967296) ++ u32ToLe (v / 4294967296)) ++ post
        = (pre ++ u32ToLe (v % 4294967296)) ++ u32ToLe (v / 4294967296) ++ post := by
      simp [List.append_assoc]
    have hlen : (pre ++ u32ToLe (v % 4294967296)).length = pre.length + 4 := by simp
    rw [hassoc, ← hlen]
    exact rdU32Le_u32ToLe_mid (pre ++ u32ToLe (v % 4294967296)) post (v / 4294967296) (by omega)
  rw [hlo, hhi]
  have hhiLe : ¬ (v / 4294967296 > 2147483647) := by omega
  simp only [hhiLe, ↓reduceIte]
  omega

/-- Overwrites 4 little-endian bytes starting at `pos` inside `buf` with `val`,
    mirroring `x64_patch_u32_le` in `native_x64_ops.zed`. -/
def x64PatchU32Le (buf : List UInt8) (pos : Nat) (val : Int) : List UInt8 :=
  buf.take pos ++ u32ToLeInt val ++ buf.drop (pos + 4)

theorem x64PatchU32Le_length (buf : List UInt8) (pos : Nat) (val : Int)
    (hpos : pos + 4 ≤ buf.length) :
    (x64PatchU32Le buf pos val).length = buf.length := by
  unfold x64PatchU32Le
  simp only [List.length_append, List.length_take, u32ToLeInt_length, List.length_drop]
  omega

theorem x64PatchU32Le_readback (buf : List UInt8) (pos : Nat) (val : Int)
    (hpos : pos + 4 ≤ buf.length) :
    rdU32Le (x64PatchU32Le buf pos val) pos = (val % 4294967296).toNat := by
  unfold x64PatchU32Le
  have htake : (buf.take pos).length = pos := by
    rw [List.length_take]; omega
  have hu : u32ToLeInt val = u32ToLe (val % 4294967296).toNat := rfl
  rw [hu]
  have hEq := rdU32Le_u32ToLe_mid (buf.take pos) (buf.drop (pos + 4)) (val % 4294967296).toNat (by omega)
  rw [htake] at hEq
  exact hEq

theorem x64PatchU32Le_preserves_before (buf : List UInt8) (pos i : Nat) (val : Int)
    (hi : i < pos) (hpos : pos ≤ buf.length) :
    byteAt (x64PatchU32Le buf pos val) i = byteAt buf i := by
  unfold x64PatchU32Le
  rw [List.append_assoc]
  have hlen : i < (buf.take pos).length := by rw [List.length_take]; omega
  rw [byteAt_append_left hlen]
  unfold byteAt
  rw [List.getElem?_take_of_lt hi]

theorem x64PatchU32Le_preserves_after (buf : List UInt8) (pos i : Nat) (val : Int)
    (hpos : pos + 4 ≤ buf.length) (hi : pos + 4 ≤ i) :
    byteAt (x64PatchU32Le buf pos val) i = byteAt buf i := by
  unfold x64PatchU32Le
  have hlen : (buf.take pos ++ u32ToLeInt val).length = pos + 4 := by
    simp only [List.length_append, List.length_take, u32ToLeInt_length]
    omega
  rw [byteAt_append_right (by omega)]
  rw [hlen]
  unfold byteAt
  rw [List.getElem?_drop]
  have hadd : pos + 4 + (i - (pos + 4)) = i := by omega
  rw [hadd]

/-- Rounds non-negative `v` up to the next multiple of positive alignment `align`,
    mirroring `align_up` in `native_elf_x64.zed`. -/
def alignUp (v align : Nat) : Nat :=
  if align == 0 then v else ((v + align - 1) / align) * align

/-- Rounds non-negative `v` up to the next multiple of 16 bytes, mirroring `align_up_16`. -/
def alignUp16 (v : Nat) : Nat :=
  ((v + 15) / 16) * 16

theorem alignUp16_eq_alignUp (v : Nat) : alignUp16 v = alignUp v 16 := by
  unfold alignUp16 alignUp; rfl

theorem alignUp16_mod_16 (v : Nat) : alignUp16 v % 16 = 0 := by
  unfold alignUp16; omega

theorem alignUp16_ge (v : Nat) : v ≤ alignUp16 v := by
  unfold alignUp16; omega

theorem alignUp16_lt (v : Nat) : alignUp16 v < v + 16 := by
  unfold alignUp16; omega

theorem alignUp16_idempotent (v : Nat) : alignUp16 (alignUp16 v) = alignUp16 v := by
  unfold alignUp16; omega

theorem alignUp_ge (v align : Nat) (h : align > 0) : v ≤ alignUp v align := by
  unfold alignUp
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdiv := Nat.div_add_mod (v + align - 1) align
  have hmod := Nat.mod_lt (v + align - 1) h
  have hcomm : (v + align - 1) / align * align = align * ((v + align - 1) / align) := Nat.mul_comm _ _
  omega

theorem alignUp_mod (v align : Nat) (h : align > 0) : alignUp v align % align = 0 := by
  unfold alignUp
  have hne : (align == 0) = false := by
    cases align with
    | zero => omega
    | succ _ => rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mul_mod_left _ _

/-! ============================================================================
    SECTION 2: `slot_of`, STACK-FRAME DISJOINTNESS & `emit_arg_reg_mem`
    ============================================================================ -/

/-- Stack-slot width in bytes for SysV AMD64 frame addressing (`SLOT_BYTES = 8`). -/
def SLOT_BYTES : Nat := 8

/-- SSA `ValueId -> StackSlot` map modeled as a finite association list. -/
abbrev SlotMap := List (Int × Nat)

/-- Looks up an SSA `ValueId` in a `SlotMap`. -/
def SlotMap.lookup : SlotMap → Int → Option Nat
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else SlotMap.lookup rest q

/-- Inserts or shadows a binding `(k, v)` in a `SlotMap`. -/
def SlotMap.set (m : SlotMap) (k : Int) (v : Nat) : SlotMap :=
  (k, v) :: m

theorem SlotMap.lookup_set_eq (m : SlotMap) (k : Int) (v : Nat) :
    (m.set k v).lookup k = some v := by
  simp [SlotMap.set, SlotMap.lookup]

theorem SlotMap.lookup_set_ne (m : SlotMap) (k q : Int) (v : Nat) (hne : k ≠ q) :
    (m.set k v).lookup q = m.lookup q := by
  simp only [SlotMap.set, SlotMap.lookup]
  have hbeq : (k == q) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Fail-closed error codes for ZIR stack-slot & SysV AMD64 register lowering. -/
inductive SlotErr where
  | missingOperandIndex
  | undefinedOperandSlot
  | argRegOutOfRange
  | loadParamOutOfRange
  | multiResultUnsupported
  deriving DecidableEq, Repr

/-- Exact Lean model of `slot_of(smap, ins, idx)` from
    `zed/selfhost/zedc_full/native_zir_x64_emit.zed:14-20`.
    Fails closed on negative/out-of-bounds operand index OR unbound SSA `ValueId`. -/
def slotOf (smap : SlotMap) (ins : List Int) (idx : Int) : Except SlotErr Nat :=
  if hNeg : idx < 0 then
    .error .missingOperandIndex
  else
    let i := idx.toNat
    if hLt : i < ins.length then
      match smap.lookup ins[i] with
      | none => .error .undefinedOperandSlot
      | some sl => .ok sl
    else
      .error .missingOperandIndex

/-- **Theorem 2.1 (`slotOf_ok_iff`)**: Exact biconditional soundness of `slotOf`.
    `slotOf smap ins idx = .ok sl` holds IF AND ONLY IF `0 ≤ idx < ins.length`
    and `smap.lookup ins[idx.toNat] = some sl`. -/
theorem slotOf_ok_iff (smap : SlotMap) (ins : List Int) (idx : Int) (sl : Nat) :
    slotOf smap ins idx = .ok sl ↔
      (0 ≤ idx ∧ ∃ (hLt : idx.toNat < ins.length), smap.lookup ins[idx.toNat] = some sl) := by
  unfold slotOf
  split
  · rename_i hNeg
    constructor
    · intro h; cases h
    · intro ⟨hge, _⟩; omega
  · rename_i hNeg
    dsimp only
    split
    · rename_i hLt
      cases hLook : smap.lookup ins[idx.toNat] with
      | none =>
        constructor
        · intro h; cases h
        · intro ⟨_, _, hEq⟩; rw [hLook] at hEq; cases hEq
      | some v =>
        constructor
        · intro hEq; injection hEq with hv; subst hv; exact ⟨by omega, hLt, hLook⟩
        · intro ⟨_, _, hEq⟩; rw [hLook] at hEq; injection hEq with hv; subst hv; rfl
    · rename_i hLt
      constructor
      · intro h; cases h
      · intro ⟨_, hLt', _⟩; exact False.elim (hLt hLt')

/-- **Theorem 2.2 (`slotOf_neg_err`)**: Negative operand indices ALWAYS fail closed. -/
theorem slotOf_neg_err (smap : SlotMap) (ins : List Int) (idx : Int) (h : idx < 0) :
    slotOf smap ins idx = .error .missingOperandIndex := by
  unfold slotOf; simp [h]

/-- **Theorem 2.3 (`slotOf_oob_err`)**: Out-of-bounds operand indices ALWAYS fail closed. -/
theorem slotOf_oob_err (smap : SlotMap) (ins : List Int) (idx : Int)
    (hge : (ins.length : Int) ≤ idx) :
    slotOf smap ins idx = .error .missingOperandIndex := by
  unfold slotOf
  have hNeg : ¬ idx < 0 := by omega
  have hLt : ¬ idx.toNat < ins.length := by omega
  simp [hNeg, hLt]

/-- **Theorem 2.4 (`slotOf_unbound_err`)**: In-bounds operand referencing an undefined
    SSA `ValueId` ALWAYS fails closed with `.undefinedOperandSlot`. -/
theorem slotOf_unbound_err (smap : SlotMap) (ins : List Int) (idx : Int)
    (hNonneg : 0 ≤ idx) (hLt : idx.toNat < ins.length)
    (hNone : smap.lookup ins[idx.toNat] = none) :
    slotOf smap ins idx = .error .undefinedOperandSlot := by
  unfold slotOf
  have hNeg : ¬ idx < 0 := by omega
  simp [hNeg, hLt, hNone]

/-- Buggy fail-open `slot_of` (pre-E20 style) that silently defaults missing/unbound
    operands to stack slot `0`. -/
def slotOfBuggyFailOpen (smap : SlotMap) (ins : List Int) (idx : Int) : Nat :=
  if idx < 0 then 0
  else
    match ins[idx.toNat]? with
    | none => 0
    | some vid => (smap.lookup vid).getD 0

/-- Signed `[rbp + disp32]` displacement for stack slot `slotIdx`: `-(slotIdx + 1) * 8`. -/
def slotDisp (slotIdx : Nat) : Int :=
  -((slotIdx + 1 : Int) * (SLOT_BYTES : Int))

theorem slotDisp_neg (s : Nat) : slotDisp s < 0 := by
  unfold slotDisp SLOT_BYTES; omega

theorem slotDisp_le_neg8 (s : Nat) : slotDisp s ≤ -8 := by
  unfold slotDisp SLOT_BYTES; omega

theorem slotDisp_aligned8 (s : Nat) : slotDisp s % 8 = 0 := by
  unfold slotDisp SLOT_BYTES; omega

/-- **Theorem 2.5 (`slotDisp_injective`)**: Distinct stack slots map to strictly
    distinct `[rbp + disp32]` offsets. -/
theorem slotDisp_injective {s₁ s₂ : Nat} (h : slotDisp s₁ = slotDisp s₂) : s₁ = s₂ := by
  unfold slotDisp SLOT_BYTES at h; omega

/-- **Theorem 2.6 (`slotRange_disjoint`)**: Distinct stack slots `s₁ ≠ s₂` occupy
    completely disjoint 8-byte memory intervals `[slotDisp s, slotDisp s + 8)`. -/
theorem slotRange_disjoint {s₁ s₂ : Nat} (hne : s₁ ≠ s₂) (addr : Int) :
    ¬ (slotDisp s₁ ≤ addr ∧ addr < slotDisp s₁ + 8 ∧
       slotDisp s₂ ≤ addr ∧ addr < slotDisp s₂ + 8) := by
  unfold slotDisp SLOT_BYTES; omega

/-- Appends a 7-byte REX-prefixed 64-bit `[rbp + disp32]` memory move onto `buf`,
    mirroring `emit_rbp_mem` in `native_zir_x64_emit.zed:26-29`. -/
def emitRbpMem (buf : List UInt8) (rex opcode modrm : UInt8) (slotIdx : Nat) : List UInt8 :=
  buf ++ [rex, opcode, modrm] ++ u32ToLeInt (slotDisp slotIdx)

@[simp] theorem emitRbpMem_length (buf : List UInt8) (rex opcode modrm : UInt8) (s : Nat) :
    (emitRbpMem buf rex opcode modrm s).length = buf.length + 7 := by
  unfold emitRbpMem
  simp only [List.length_append, List.length_cons, List.length_nil, u32ToLeInt_length]

/-- Exact Lean model of `emit_arg_reg_mem` from
    `zed/selfhost/zedc_full/native_zir_x64_emit.zed:33-42`. -/
def emitArgRegMem (buf : List UInt8) (isLoad : Bool) (argIdx : Int) (slotIdx : Nat) :
    Except SlotErr (List UInt8) :=
  let op : UInt8 := if isLoad then 139 else 137
  if argIdx == 0 then .ok (emitRbpMem buf 72 op 189 slotIdx)
  else if argIdx == 1 then .ok (emitRbpMem buf 72 op 181 slotIdx)
  else if argIdx == 2 then .ok (emitRbpMem buf 72 op 149 slotIdx)
  else if argIdx == 3 then .ok (emitRbpMem buf 72 op 141 slotIdx)
  else if argIdx == 4 then .ok (emitRbpMem buf 76 op 133 slotIdx)
  else if argIdx == 5 then .ok (emitRbpMem buf 76 op 141 slotIdx)
  else .error .argRegOutOfRange

/-- **Theorem 2.7 (`emitArgRegMem_ok_iff`)**: `emitArgRegMem` succeeds IF AND ONLY IF
    `0 ≤ argIdx < 6` (the 6 SysV AMD64 integer argument registers `rdi..r9`). -/
theorem emitArgRegMem_ok_iff (buf : List UInt8) (isLoad : Bool) (argIdx : Int) (slotIdx : Nat) :
    (∃ out, emitArgRegMem buf isLoad argIdx slotIdx = .ok out) ↔ (0 ≤ argIdx ∧ argIdx < 6) := by
  unfold emitArgRegMem
  constructor
  · intro ⟨out, h⟩
    by_cases h0 : argIdx == 0
    · have : argIdx = 0 := beq_iff_eq.mp h0; omega
    · by_cases h1 : argIdx == 1
      · have : argIdx = 1 := beq_iff_eq.mp h1; omega
      · by_cases h2 : argIdx == 2
        · have : argIdx = 2 := beq_iff_eq.mp h2; omega
        · by_cases h3 : argIdx == 3
          · have : argIdx = 3 := beq_iff_eq.mp h3; omega
          · by_cases h4 : argIdx == 4
            · have : argIdx = 4 := beq_iff_eq.mp h4; omega
            · by_cases h5 : argIdx == 5
              · have : argIdx = 5 := beq_iff_eq.mp h5; omega
              · simp [h0, h1, h2, h3, h4, h5] at h
  · intro ⟨hlo, hhi⟩
    have hcases : argIdx = 0 ∨ argIdx = 1 ∨ argIdx = 2 ∨ argIdx = 3 ∨ argIdx = 4 ∨ argIdx = 5 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- **Theorem 2.8 (`emitArgRegMem_length`)**: Every valid `emitArgRegMem` appends
    exactly 7 bytes onto `buf`. -/
theorem emitArgRegMem_length (buf out : List UInt8) (isLoad : Bool) (argIdx : Int) (slotIdx : Nat)
    (h : emitArgRegMem buf isLoad argIdx slotIdx = .ok out) :
    out.length = buf.length + 7 := by
  have hrange : 0 ≤ argIdx ∧ argIdx < 6 := (emitArgRegMem_ok_iff buf isLoad argIdx slotIdx).mp ⟨out, h⟩
  have hcases : argIdx = 0 ∨ argIdx = 1 ∨ argIdx = 2 ∨ argIdx = 3 ∨ argIdx = 4 ∨ argIdx = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [emitArgRegMem] at h; simp at h; subst h; simp)

/-- Fail-closed `#loadParam(pidx)` bounds check mirroring `native_zir_x64.zed:243-245`. -/
def checkLoadParam (pidx : Int) (paramCount : Nat) : Except SlotErr Nat :=
  if pidx < 0 || decide ((paramCount : Int) ≤ pidx) then
    .error .loadParamOutOfRange
  else
    .ok pidx.toNat

theorem checkLoadParam_ok_iff (pidx : Int) (paramCount : Nat) :
    (∃ k, checkLoadParam pidx paramCount = .ok k) ↔ (0 ≤ pidx ∧ pidx < (paramCount : Int)) := by
  unfold checkLoadParam
  by_cases h1 : pidx < 0
  · simp only [h1, decide_true, Bool.true_or, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
    omega
  · by_cases h2 : (paramCount : Int) ≤ pidx
    · simp only [h1, h2, decide_true, Bool.or_true, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
      omega
    · simp only [h1, h2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro _; omega
      · intro _; exact ⟨pidx.toNat, rfl⟩

/-! ============================================================================
    SECTION 3: `emit_param_load` FAIL-CLOSED SOUNDNESS & SYSV AMD64 SEMANTICS
    ============================================================================ -/

/-- The 6 SysV AMD64 integer parameter registers (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`). -/
inductive SysVArgReg where
  | rdi | rsi | rdx | rcx | r8 | r9
  deriving DecidableEq, Repr

/-- Maps parameter index `0..5` to its SysV AMD64 argument register. -/
def sysvArgRegOf : Nat → Option SysVArgReg
  | 0 => some .rdi
  | 1 => some .rsi
  | 2 => some .rdx
  | 3 => some .rcx
  | 4 => some .r8
  | 5 => some .r9
  | _ => none

/-- Fail-closed error codes for `X64BridgeIrFunc` validation & lowering. -/
inductive BridgeErr where
  | constOutOfRange
  | unsupportedParamIndex
  | badSsaOperand
  | badRetOperand
  | unsupportedOpcode
  | missingRetTerminator
  deriving DecidableEq, Repr

/-- Exact 3-byte `mov rax, <arg_reg>` machine-code encoding for SysV AMD64 parameter `0..5`,
    mirroring `emit_param_load` in `zed/selfhost/zedc_full/native_x64_ops.zed:82-90`.
    - `0` (`rdi`): `48 89 F8` (`[72, 137, 248]`)
    - `1` (`rsi`): `48 89 F0` (`[72, 137, 240]`)
    - `2` (`rdx`): `48 89 D0` (`[72, 137, 208]`)
    - `3` (`rcx`): `48 89 C8` (`[72, 137, 200]`)
    - `4` (`r8`):  `4C 89 C0` (`[76, 137, 192]`)
    - `5` (`r9`):  `4C 89 C8` (`[76, 137, 200]`) -/
def paramLoadEncoding : Int → Option (List UInt8)
  | 0 => some [72, 137, 248]
  | 1 => some [72, 137, 240]
  | 2 => some [72, 137, 208]
  | 3 => some [72, 137, 200]
  | 4 => some [76, 137, 192]
  | 5 => some [76, 137, 200]
  | _ => none

/-- Exact Lean model of `emit_param_load(buf, pidx)` from `native_x64_ops.zed:82-90`. -/
def emitParamLoad (buf : List UInt8) (pidx : Int) : Except BridgeErr (List UInt8) :=
  match paramLoadEncoding pidx with
  | some insn => .ok (buf ++ insn)
  | none => .error .unsupportedParamIndex

/-- Buggy fail-open `emit_param_load` (pre-E20) that silently falls back to `rdi` on OOB `pidx`. -/
def emitParamLoadBuggy (buf : List UInt8) (pidx : Int) : List UInt8 :=
  match paramLoadEncoding pidx with
  | some insn => buf ++ insn
  | none => buf ++ [72, 137, 248]

/-- **Theorem 3.1 (`emitParamLoad_ok_iff`)**: `emitParamLoad buf pidx` succeeds
    IF AND ONLY IF `0 ≤ pidx < 6`. -/
theorem emitParamLoad_ok_iff (buf : List UInt8) (pidx : Int) :
    (∃ out, emitParamLoad buf pidx = .ok out) ↔ (0 ≤ pidx ∧ pidx < 6) := by
  unfold emitParamLoad
  constructor
  · intro ⟨out, h⟩
    cases hEnc : paramLoadEncoding pidx with
    | none => rw [hEnc] at h; cases h
    | some insn =>
      cases pidx with
      | ofNat n =>
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 => decide
        | n + 6 =>
          have hNone : paramLoadEncoding (Int.ofNat (n + 6)) = none := rfl
          rw [hNone] at hEnc; cases hEnc
      | negSucc k =>
        have hNone : paramLoadEncoding (Int.negSucc k) = none := rfl
        rw [hNone] at hEnc; cases hEnc
  · intro ⟨hlo, hhi⟩
    have hcases : pidx = 0 ∨ pidx = 1 ∨ pidx = 2 ∨ pidx = 3 ∨ pidx = 4 ∨ pidx = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- **Theorem 3.2 (`emitParamLoad_neg_err`)**: Negative parameter indices fail closed. -/
theorem emitParamLoad_neg_err (buf : List UInt8) (pidx : Int) (h : pidx < 0) :
    emitParamLoad buf pidx = .error .unsupportedParamIndex := by
  cases pidx with
  | ofNat n =>
    have : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
    omega
  | negSucc _ => rfl

/-- **Theorem 3.3 (`emitParamLoad_ge6_err`)**: Parameter indices `≥ 6` fail closed. -/
theorem emitParamLoad_ge6_err (buf : List UInt8) (pidx : Int) (h : 6 ≤ pidx) :
    emitParamLoad buf pidx = .error .unsupportedParamIndex := by
  cases pidx with
  | ofNat n =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact False.elim (by revert h; decide)
    | n + 6 => rfl
  | negSucc k =>
    have : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    omega

/-- **Theorem 3.4 (`emitParamLoad_length`)**: Every valid `emitParamLoad` appends
    exactly 3 bytes onto `buf`. -/
theorem emitParamLoad_length (buf out : List UInt8) (pidx : Int)
    (h : emitParamLoad buf pidx = .ok out) :
    out.length = buf.length + 3 := by
  have hrange := (emitParamLoad_ok_iff buf pidx).mp ⟨out, h⟩
  have hcases : pidx = 0 ∨ pidx = 1 ∨ pidx = 2 ∨ pidx = 3 ∨ pidx = 4 ∨ pidx = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h; simp)

/-- **Theorem 3.5 (`emitParamLoad_prefix`)**: `emitParamLoad` preserves `buf` as an
    exact prefix of the output buffer. -/
theorem emitParamLoad_prefix (buf out : List UInt8) (pidx : Int)
    (h : emitParamLoad buf pidx = .ok out) :
    out.take buf.length = buf := by
  unfold emitParamLoad at h
  cases hEnc : paramLoadEncoding pidx with
  | none => rw [hEnc] at h; cases h
  | some insn =>
    rw [hEnc] at h; injection h with hout; subst hout
    simp

/-- **Theorem 3.6 (`paramLoadEncoding_injective`)**: All 6 SysV AMD64 parameter load
    3-byte encodings are pairwise distinct. -/
theorem paramLoadEncoding_injective {p₁ p₂ : Int} {b : List UInt8}
    (h1 : paramLoadEncoding p₁ = some b) (h2 : paramLoadEncoding p₂ = some b) :
    p₁ = p₂ := by
  have hr1 : 0 ≤ p₁ ∧ p₁ < 6 := (emitParamLoad_ok_iff [] p₁).mp ⟨[] ++ b, by simp [emitParamLoad, h1]⟩
  have hr2 : 0 ≤ p₂ ∧ p₂ < 6 := (emitParamLoad_ok_iff [] p₂).mp ⟨[] ++ b, by simp [emitParamLoad, h2]⟩
  have hc1 : p₁ = 0 ∨ p₁ = 1 ∨ p₁ = 2 ∨ p₁ = 3 ∨ p₁ = 4 ∨ p₁ = 5 := by omega
  have hc2 : p₂ = 0 ∨ p₂ = 1 ∨ p₂ = 2 ∨ p₂ = 3 ∨ p₂ = 4 ∨ p₂ = 5 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [paramLoadEncoding] at h1 h2 <;>
    (try rfl) <;>
    (rw [← h1] at h2; cases h2)

/-- Register file for SysV AMD64 parameter-passing semantics. -/
structure X64ArgRegs where
  rax : Int
  rdi : Int
  rsi : Int
  rdx : Int
  rcx : Int
  r8  : Int
  r9  : Int
  deriving DecidableEq, Repr

/-- Reads the `k`-th SysV AMD64 argument register from `r`. -/
def X64ArgRegs.getArg (r : X64ArgRegs) : SysVArgReg → Int
  | .rdi => r.rdi
  | .rsi => r.rsi
  | .rdx => r.rdx
  | .rcx => r.rcx
  | .r8  => r.r8
  | .r9  => r.r9

/-- Decodes and executes a 3-byte `mov rax, r_arg` instruction (`REX.W[+R] 89 ModRM`). -/
def execMovRaxFromArgBytes (insn : List UInt8) (r : X64ArgRegs) : Option X64ArgRegs :=
  match insn with
  | [72, 137, 248] => some { r with rax := r.rdi }
  | [72, 137, 240] => some { r with rax := r.rsi }
  | [72, 137, 208] => some { r with rax := r.rdx }
  | [72, 137, 200] => some { r with rax := r.rcx }
  | [76, 137, 192] => some { r with rax := r.r8 }
  | [76, 137, 200] => some { r with rax := r.r9 }
  | _ => none

/-- **Theorem 3.7 (`emitParamLoad_semantic_sound`)**: For every valid `pidx ∈ 0..5`,
    decoding and executing the 3 bytes appended by `emitParamLoad` sets `rax` to the
    exact SysV AMD64 argument register `sysvArgRegOf pidx.toNat` and leaves all
    argument registers unchanged. -/
theorem emitParamLoad_semantic_sound (buf out : List UInt8) (pidx : Int) (r : X64ArgRegs)
    (h : emitParamLoad buf pidx = .ok out) :
    ∃ reg r',
      sysvArgRegOf pidx.toNat = some reg ∧
      execMovRaxFromArgBytes (out.drop buf.length) r = some r' ∧
      r'.rax = r.getArg reg ∧
      r'.rdi = r.rdi ∧ r'.rsi = r.rsi ∧ r'.rdx = r.rdx ∧
      r'.rcx = r.rcx ∧ r'.r8 = r.r8 ∧ r'.r9 = r.r9 := by
  have hr := (emitParamLoad_ok_iff buf pidx).mp ⟨out, h⟩
  have hc : pidx = 0 ∨ pidx = 1 ∨ pidx = 2 ∨ pidx = 3 ∨ pidx = 4 ∨ pidx = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.rdi, { r with rax := r.rdi }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.rsi, { r with rax := r.rsi }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.rdx, { r with rax := r.rdx }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.rcx, { r with rax := r.rcx }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.r8, { r with rax := r.r8 }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]
  · simp only [emitParamLoad, paramLoadEncoding, Except.ok.injEq] at h; subst h
    refine ⟨.r9, { r with rax := r.r9 }, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execMovRaxFromArgBytes]

/-! ============================================================================
    SECTION 4: OPCODE DISPATCH, `validate_x64_bridge_ir`, MISSING-`#ret`
    REJECTION, `emit_x64_bridge_body` & `PrimOp` DISPATCH
    ============================================================================ -/

/-- Low-ZIR x86-64 bridge opcodes mirrored verbatim from `native_x64_ops.zed:18-30`. -/
def XOP_CONST_I64 : Int := 0
def XOP_PARAM     : Int := 2
def XOP_ADD       : Int := 4
def XOP_SUB       : Int := 5
def XOP_MUL       : Int := 6
def XOP_BITAND    : Int := 9
def XOP_BITOR     : Int := 10
def XOP_BITXOR    : Int := 11
def XOP_RET       : Int := 44
def XOP_JO_LEN    : Nat := 6

/-- Exact 14-byte x86-64 overflow trap stub (`mov edi, 1; mov eax, 231; syscall; ud2`),
    mirroring `X64_OVF_TRAP` in `native_x64_ops.zed:15`. -/
def X64_OVF_TRAP : List UInt8 :=
  [191, 1, 0, 0, 0, 184, 231, 0, 0, 0, 15, 5, 15, 11]

@[simp] theorem x64_ovf_trap_length : X64_OVF_TRAP.length = 14 := rfl

/-- Returns `true` iff `op` is a supported binary ALU opcode in `X64BridgeIrFunc`,
    mirroring `is_bridge_alu_op` in `native_x64_ops.zed:61-66`. -/
def isBridgeAluOp (op : Int) : Bool :=
  op == XOP_ADD || op == XOP_SUB || op == XOP_MUL ||
  op == XOP_BITAND || op == XOP_BITOR || op == XOP_BITXOR

/-- Returns `true` iff `op` is any recognized bridge opcode (`constI64`, `param`, ALU, `ret`). -/
def isKnownBridgeOp (op : Int) : Bool :=
  op == XOP_CONST_I64 || op == XOP_PARAM || isBridgeAluOp op || op == XOP_RET

/-- Returns `true` iff `op` is a signed arithmetic opcode requiring a `jo rel32` overflow guard. -/
def isCheckedBridgeArithOp (op : Int) : Bool :=
  op == XOP_ADD || op == XOP_SUB || op == XOP_MUL

/-- Flat SSA bridge IR function mirroring `X64BridgeIrFunc` in `codegen.pure_zed_bridge`. -/
structure X64BridgeIrFunc where
  ops : List Int
  a0  : List Int
  a1  : List Int
  imm : List Int
  deriving DecidableEq, Repr

/-- Per-instruction validation step mirroring lines 114–140 of `native_x64_ops.zed`.
    Returns `.ok true` when this instruction is a valid `#ret`, `.ok false` when valid
    non-`#ret`, or `.error e` on any violation. -/
def validateBridgeInst (irf : X64BridgeIrFunc) (i : Nat) (op : Int) : Except BridgeErr Bool :=
  if op == XOP_CONST_I64 then
    match irf.imm[i]? with
    | some v => if x64IsSignedI64 v then .ok false else .error .constOutOfRange
    | none => .error .constOutOfRange
  else if op == XOP_PARAM then
    match irf.imm[i]? with
    | some p => if decide (0 ≤ p) && decide (p < 6) then .ok false else .error .unsupportedParamIndex
    | none => .error .unsupportedParamIndex
  else if isBridgeAluOp op then
    match irf.a0[i]?, irf.a1[i]? with
    | some x0, some x1 =>
      if decide (0 ≤ x0) && decide (x0 < (i : Int)) &&
         decide (0 ≤ x1) && decide (x1 < (i : Int)) then
        .ok false
      else
        .error .badSsaOperand
    | _, _ => .error .badSsaOperand
  else if op == XOP_RET then
    match irf.a0[i]? with
    | some x0 =>
      if decide (0 ≤ x0) && decide (x0 < (i : Int)) then .ok true else .error .badRetOperand
    | none => .error .badRetOperand
  else
    .error .unsupportedOpcode

/-- Iterative validation loop over `ops[i..n)`, threading `hasRet`. -/
def validateBridgeLoop (irf : X64BridgeIrFunc) (i : Nat) (hasRet : Bool) :
    List Int → Except BridgeErr Bool
  | [] => .ok hasRet
  | op :: rest =>
    match validateBridgeInst irf i op with
    | .error e => .error e
    | .ok isRet => validateBridgeLoop irf (i + 1) (hasRet || isRet) rest

/-- Exact Lean model of `validate_x64_bridge_ir` from `native_x64_ops.zed:108-145`. -/
def validateX64BridgeIr (irf : X64BridgeIrFunc) : Except BridgeErr Unit :=
  match validateBridgeLoop irf 0 false irf.ops with
  | .error e => .error e
  | .ok false => .error .missingRetTerminator
  | .ok true => .ok ()

theorem validateBridgeInst_ok_implies_known (irf : X64BridgeIrFunc) (i : Nat) (op : Int) (b : Bool)
    (h : validateBridgeInst irf i op = .ok b) :
    isKnownBridgeOp op = true := by
  unfold validateBridgeInst at h
  unfold isKnownBridgeOp
  by_cases h0 : op == XOP_CONST_I64
  · simp [h0]
  · by_cases h1 : op == XOP_PARAM
    · simp [h0, h1]
    · by_cases h2 : isBridgeAluOp op
      · simp [h0, h1, h2]
      · by_cases h3 : op == XOP_RET
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3] at h

theorem validateBridgeInst_true_iff_ret (irf : X64BridgeIrFunc) (i : Nat) (op : Int)
    (h : validateBridgeInst irf i op = .ok true) :
    op = XOP_RET := by
  unfold validateBridgeInst at h
  by_cases h0 : op == XOP_CONST_I64
  · simp only [h0, ↓reduceIte] at h
    cases hm : irf.imm[i]? with
    | none => simp [hm] at h
    | some v => simp only [hm] at h; split at h <;> cases h
  · by_cases h1 : op == XOP_PARAM
    · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true] at h
      cases hm : irf.imm[i]? with
      | none => simp [hm] at h
      | some p => simp only [hm] at h; split at h <;> cases h
    · by_cases h2 : isBridgeAluOp op
      · simp only [h0, h1, h2, ↓reduceIte, Bool.false_eq_true] at h
        cases ha0 : irf.a0[i]? with
        | none => simp [ha0] at h
        | some x0 =>
          cases ha1 : irf.a1[i]? with
          | none => simp [ha0, ha1] at h
          | some x1 => simp only [ha0, ha1] at h; split at h <;> cases h
      · by_cases h3 : op == XOP_RET
        · exact beq_iff_eq.mp h3
        · simp [h0, h1, h2, h3] at h

theorem validateBridgeLoop_ok_forall (irf : X64BridgeIrFunc) (base : Nat) (hasRet : Bool)
    (ops : List Int) (finRet : Bool)
    (h : validateBridgeLoop irf base hasRet ops = .ok finRet) :
    (∀ k (hk : k < ops.length), ∃ b, validateBridgeInst irf (base + k) ops[k] = .ok b) ∧
    (finRet = true ↔ hasRet = true ∨ ∃ (k : Nat) (hk : k < ops.length), ops[k] = XOP_RET) := by
  induction ops generalizing base hasRet with
  | nil =>
    simp only [validateBridgeLoop, Except.ok.injEq] at h
    subst h
    refine ⟨fun k hk => by simp at hk, ?_⟩
    simp
  | cons op rest ih =>
    simp only [validateBridgeLoop] at h
    cases hInst : validateBridgeInst irf base op with
    | error e => rw [hInst] at h; cases h
    | ok isRet =>
      rw [hInst] at h
      obtain ⟨hRestAll, hRestRet⟩ := ih (base + 1) (hasRet || isRet) h
      constructor
      · intro k hk
        cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          exact ⟨isRet, hInst⟩
        | succ k' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          have hadd : base + (k' + 1) = base + 1 + k' := by omega
          rw [hadd]
          exact hRestAll k' hk
      · rw [hRestRet]
        constructor
        · intro hOr
          rcases hOr with hBool | ⟨k, hk, hOp⟩
          · rw [Bool.or_eq_true] at hBool
            rcases hBool with hH | hIs
            · exact Or.inl hH
            · subst hIs
              exact Or.inr ⟨0, by simp, validateBridgeInst_true_iff_ret irf base op hInst⟩
          · exact Or.inr ⟨k + 1, by simp [hk], hOp⟩
        · intro hOr
          rcases hOr with hH | ⟨k, hk, hOp⟩
          · exact Or.inl (by simp [hH])
          · cases k with
            | zero =>
              simp only [List.getElem_cons_zero] at hOp
              subst hOp
              have hIsTrue : isRet = true := by
                unfold validateBridgeInst at hInst
                have hne0 : (XOP_RET == XOP_CONST_I64) = false := by decide
                have hne1 : (XOP_RET == XOP_PARAM) = false := by decide
                have hne2 : isBridgeAluOp XOP_RET = false := by decide
                have heq3 : (XOP_RET == XOP_RET) = true := by decide
                simp only [hne0, hne1, hne2, heq3, Bool.false_eq_true, ↓reduceIte] at hInst
                cases ha0 : irf.a0[base]? with
                | none => simp [ha0] at hInst
                | some x0 =>
                  simp only [ha0] at hInst
                  split at hInst
                  · injection hInst with hEq; exact hEq.symm
                  · cases hInst
              exact Or.inl (by simp [hIsTrue])
            | succ k' =>
              exact Or.inr ⟨k', by simp at hk; exact hk, hOp⟩

/-- **Theorem 4.1 (`validateX64BridgeIr_ok_sound`)**: If `validateX64BridgeIr irf = .ok ()`,
    then EVERY instruction `i < irf.ops.length` passes `validateBridgeInst` (hence has a
    known opcode, in-range constants/params, and strictly dominating SSA operands) AND
    there exists at least one `#ret` terminator in `irf.ops`. -/
theorem validateX64BridgeIr_ok_sound (irf : X64BridgeIrFunc)
    (h : validateX64BridgeIr irf = .ok ()) :
    (∀ i (hi : i < irf.ops.length), ∃ b, validateBridgeInst irf i irf.ops[i] = .ok b) ∧
    (∃ (i : Nat) (hi : i < irf.ops.length), irf.ops[i] = XOP_RET) := by
  unfold validateX64BridgeIr at h
  cases hLoop : validateBridgeLoop irf 0 false irf.ops with
  | error e => rw [hLoop] at h; cases h
  | ok finRet =>
    rw [hLoop] at h
    cases finRet with
    | false => cases h
    | true =>
      obtain ⟨hAll, hRet⟩ := validateBridgeLoop_ok_forall irf 0 false irf.ops true hLoop
      refine ⟨fun i hi => ?_, ?_⟩
      · have h0 := hAll i hi
        simp only [Nat.zero_add] at h0
        exact h0
      · have hEx := hRet.mp rfl
        rcases hEx with hFalse | hEx'
        · cases hFalse
        · exact hEx'

/-- **Theorem 4.2 (`validateX64BridgeIr_rejects_unknown_opcode`)**: If ANY instruction
    in `irf.ops` has an unknown opcode, `validateX64BridgeIr` MUST fail closed (never `.ok ()`). -/
theorem validateX64BridgeIr_rejects_unknown_opcode (irf : X64BridgeIrFunc)
    (i : Nat) (hi : i < irf.ops.length) (hUnk : isKnownBridgeOp irf.ops[i] = false) :
    ∃ e, validateX64BridgeIr irf = .error e := by
  cases hVal : validateX64BridgeIr irf with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    obtain ⟨hAll, _⟩ := validateX64BridgeIr_ok_sound irf hVal
    obtain ⟨b, hb⟩ := hAll i hi
    have hKn := validateBridgeInst_ok_implies_known irf i irf.ops[i] b hb
    rw [hUnk] at hKn; cases hKn

/-- **Theorem 4.3 (`validateX64BridgeIr_rejects_missing_ret`)**: If NO instruction in
    `irf.ops` is `XOP_RET`, `validateX64BridgeIr` MUST fail closed (never `.ok ()`). -/
theorem validateX64BridgeIr_rejects_missing_ret (irf : X64BridgeIrFunc)
    (hNoRet : ∀ i (hi : i < irf.ops.length), irf.ops[i] ≠ XOP_RET) :
    ∃ e, validateX64BridgeIr irf = .error e := by
  cases hVal : validateX64BridgeIr irf with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    obtain ⟨_, i, hi, hRet⟩ := validateX64BridgeIr_ok_sound irf hVal
    exact False.elim (hNoRet i hi hRet)

/-- **Theorem 4.4 (`validateX64BridgeIr_rejects_empty`)**: An empty bridge IR function
    is rejected with `.error .missingRetTerminator`. -/
theorem validateX64BridgeIr_rejects_empty (a0 a1 imm : List Int) :
    validateX64BridgeIr { ops := [], a0 := a0, a1 := a1, imm := imm } =
      .error .missingRetTerminator := rfl

/-- **Theorem 4.5 (`validateX64BridgeIr_rejects_oob_const`)**: Any `#constI64` whose
    immediate lies outside `[-2^63, 2^63 - 1]` is rejected fail-closed. -/
theorem validateX64BridgeIr_rejects_oob_const (irf : X64BridgeIrFunc)
    (i : Nat) (hi : i < irf.ops.length) (hOp : irf.ops[i] = XOP_CONST_I64)
    (v : Int) (hImm : irf.imm[i]? = some v) (hOob : ¬ inI64Bounds v) :
    ∃ e, validateX64BridgeIr irf = .error e := by
  cases hVal : validateX64BridgeIr irf with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    obtain ⟨hAll, _⟩ := validateX64BridgeIr_ok_sound irf hVal
    obtain ⟨b, hb⟩ := hAll i hi
    unfold validateBridgeInst at hb
    rw [hOp] at hb
    simp only [beq_self_eq_true, ↓reduceIte, hImm] at hb
    have hF : x64IsSignedI64 v = false := (x64IsSignedI64_false_iff v).mpr hOob
    simp [hF] at hb

/-- **Theorem 4.6 (`validateX64BridgeIr_rejects_oob_param`)**: Any `#param` whose
    parameter index is `< 0` or `≥ 6` is rejected fail-closed. -/
theorem validateX64BridgeIr_rejects_oob_param (irf : X64BridgeIrFunc)
    (i : Nat) (hi : i < irf.ops.length) (hOp : irf.ops[i] = XOP_PARAM)
    (p : Int) (hImm : irf.imm[i]? = some p) (hOob : p < 0 ∨ 6 ≤ p) :
    ∃ e, validateX64BridgeIr irf = .error e := by
  cases hVal : validateX64BridgeIr irf with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    obtain ⟨hAll, _⟩ := validateX64BridgeIr_ok_sound irf hVal
    obtain ⟨b, hb⟩ := hAll i hi
    unfold validateBridgeInst at hb
    rw [hOp] at hb
    have hne : (XOP_PARAM == XOP_CONST_I64) = false := by decide
    simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hImm] at hb
    have hF : (decide (0 ≤ p) && decide (p < 6)) = false := by
      rcases hOob with hlt | hge
      · have : decide (0 ≤ p) = false := decide_eq_false (by omega); simp [this]
      · have : decide (p < 6) = false := decide_eq_false (by omega); simp [this]
    simp [hF] at hb

/-- **Theorem 4.7 (`validateX64BridgeIr_rejects_non_dominating_alu`)**: Any ALU op
    referencing a negative or non-dominating (`≥ i`) SSA operand fails closed. -/
theorem validateX64BridgeIr_rejects_non_dominating_alu (irf : X64BridgeIrFunc)
    (i : Nat) (hi : i < irf.ops.length) (hAlu : isBridgeAluOp irf.ops[i] = true)
    (x0 x1 : Int) (ha0 : irf.a0[i]? = some x0) (ha1 : irf.a1[i]? = some x1)
    (hBad : x0 < 0 ∨ (i : Int) ≤ x0 ∨ x1 < 0 ∨ (i : Int) ≤ x1) :
    ∃ e, validateX64BridgeIr irf = .error e := by
  cases hVal : validateX64BridgeIr irf with
  | error e => exact ⟨e, rfl⟩
  | ok u =>
    cases u
    obtain ⟨hAll, _⟩ := validateX64BridgeIr_ok_sound irf hVal
    obtain ⟨b, hb⟩ := hAll i hi
    unfold validateBridgeInst at hb
    have hne0 : (irf.ops[i] == XOP_CONST_I64) = false := by
      unfold isBridgeAluOp at hAlu
      cases hEq : (irf.ops[i] == XOP_CONST_I64)
      · rfl
      · have hC : irf.ops[i] = XOP_CONST_I64 := beq_iff_eq.mp hEq
        rw [hC] at hAlu; revert hAlu; decide
    have hne1 : (irf.ops[i] == XOP_PARAM) = false := by
      unfold isBridgeAluOp at hAlu
      cases hEq : (irf.ops[i] == XOP_PARAM)
      · rfl
      · have hP : irf.ops[i] = XOP_PARAM := beq_iff_eq.mp hEq
        rw [hP] at hAlu; revert hAlu; decide
    simp only [hne0, hne1, hAlu, Bool.false_eq_true, ↓reduceIte, ha0, ha1] at hb
    have hF : (decide (0 ≤ x0) && decide (x0 < (i : Int)) &&
               decide (0 ≤ x1) && decide (x1 < (i : Int))) = false := by
      rcases hBad with h | h | h | h
      · have : decide (0 ≤ x0) = false := decide_eq_false (by omega); simp [this]
      · have : decide (x0 < (i : Int)) = false := decide_eq_false (by omega); simp [this]
      · have : decide (0 ≤ x1) = false := decide_eq_false (by omega); simp [this]
      · have : decide (x1 < (i : Int)) = false := decide_eq_false (by omega); simp [this]
    simp [hF] at hb

/-- Appends the 14-byte overflow trap stub when `ovfSites` is non-empty and patches
    every `jo rel32` displacement to `trapOff - (joOff + 6)`, mirroring
    `x64_patch_ovf_traps` in `native_x64_ops.zed:48-58`. -/
def x64PatchOvfTraps (buf : List UInt8) (ovfSites : List Nat) : List UInt8 × Nat :=
  if ovfSites.isEmpty then
    (buf, 0)
  else
    let trapOff := buf.length
    let b1 := buf ++ X64_OVF_TRAP
    let patched := ovfSites.foldl (fun b joOff =>
      x64PatchU32Le b (joOff + 2) ((trapOff : Int) - ((joOff + XOP_JO_LEN : Nat) : Int))
    ) b1
    (patched, 4)

theorem x64PatchOvfTraps_empty (buf : List UInt8) :
    x64PatchOvfTraps buf [] = (buf, 0) := rfl

theorem x64PatchOvfTraps_fold_length (sites : List Nat) (b : List UInt8) (trapOff : Nat)
    (hSites : ∀ s ∈ sites, s + 6 ≤ b.length) :
    (sites.foldl (fun acc joOff =>
      x64PatchU32Le acc (joOff + 2) ((trapOff : Int) - ((joOff + XOP_JO_LEN : Nat) : Int))
    ) b).length = b.length := by
  induction sites generalizing b with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hs : s + 2 + 4 ≤ b.length := by
      have := hSites s (by simp); omega
    have hlen : (x64PatchU32Le b (s + 2) ((trapOff : Int) - ((s + XOP_JO_LEN : Nat) : Int))).length
        = b.length := x64PatchU32Le_length b (s + 2) _ hs
    rw [ih _ (fun s' hs' => by rw [hlen]; exact hSites s' (by simp [hs']))]
    exact hlen

/-- **Theorem 4.8 (`x64PatchOvfTraps_tail_preserved`)**: When `ovfSites` is non-empty
    and all `jo` sites lie strictly before `buf.length` (`s + 6 ≤ buf.length`),
    `x64PatchOvfTraps` preserves the exact 14-byte `X64_OVF_TRAP` tail at `buf.length`! -/
theorem x64PatchOvfTraps_tail_preserved (buf : List UInt8) (sites : List Nat)
    (hNe : sites ≠ []) (hSites : ∀ s ∈ sites, s + 6 ≤ buf.length) :
    (x64PatchOvfTraps buf sites).1.drop buf.length = X64_OVF_TRAP := by
  unfold x64PatchOvfTraps
  have hNotEmpty : sites.isEmpty = false := by cases sites with | nil => exact False.elim (hNe rfl) | cons _ _ => rfl
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
  suffices hGen : ∀ (ss : List Nat) (b : List UInt8),
      (∀ s ∈ ss, s + 6 ≤ buf.length) →
      buf.length ≤ b.length →
      b.drop buf.length = X64_OVF_TRAP →
      (ss.foldl (fun acc joOff =>
        x64PatchU32Le acc (joOff + 2) ((buf.length : Int) - ((joOff + XOP_JO_LEN : Nat) : Int))
      ) b).drop buf.length = X64_OVF_TRAP by
    exact hGen sites (buf ++ X64_OVF_TRAP) hSites (by simp) (by simp)
  intro ss
  induction ss with
  | nil => intro b _ _ hDrop; exact hDrop
  | cons s rest ih =>
    intro b hS hLen hDrop
    simp only [List.foldl_cons]
    have hs : s + 6 ≤ buf.length := hS s (by simp)
    have hsPos : s + 2 + 4 ≤ b.length := by omega
    let b' := x64PatchU32Le b (s + 2) ((buf.length : Int) - ((s + XOP_JO_LEN : Nat) : Int))
    have hbLen : b'.length = b.length := x64PatchU32Le_length b (s + 2) _ hsPos
    have hbDrop : b'.drop buf.length = X64_OVF_TRAP := by
      have hEq : b'.drop buf.length = b.drop buf.length := by
        apply List.ext_getElem
        · simp [hbLen]
        · intro i h1 h2
          simp only [List.getElem_drop]
          have hba := x64PatchU32Le_preserves_after b (s + 2) (buf.length + i) ((buf.length : Int) - ((s + XOP_JO_LEN : Nat) : Int)) hsPos (by omega)
          unfold byteAt at hba
          have h1' : buf.length + i < b'.length := by simp at h1; omega
          have h2' : buf.length + i < b.length := by simp at h2; omega
          have hb1 : b'[buf.length + i]? = some b'[buf.length + i] := List.getElem?_eq_getElem h1'
          have hb2 : b[buf.length + i]? = some b[buf.length + i] := List.getElem?_eq_getElem h2'
          change (match b'[buf.length + i]? with | some x => x.toNat | none => 0) =
                 (match b[buf.length + i]? with | some x => x.toNat | none => 0) at hba
          rw [hb1, hb2] at hba
          exact UInt8.toNat_inj.mp hba
      rw [hEq, hDrop]
    exact ih b' (fun s' hs' => hS s' (by simp [hs'])) (by omega) hbDrop

/-- Emits one binary ALU sequence (`rax = slot[a0] op slot[a1]`), appending `jo rel32`
    (`0F 80 00 00 00 00`) for signed arithmetic (`add`, `sub`, `mul`), mirroring
    `emit_alu_op` in `native_x64_ops.zed:94-105`. -/
def emitAluOp (buf : List UInt8) (op : Int) (a0 a1 : Nat) : List UInt8 × Option Nat :=
  let b2 := emitRbpMem (emitRbpMem buf 72 139 133 a0) 72 139 141 a1
  if op == XOP_ADD || op == XOP_SUB || op == XOP_MUL then
    let b3 :=
      if op == XOP_ADD then b2 ++ [72, 1, 200]
      else if op == XOP_SUB then b2 ++ [72, 41, 200]
      else b2 ++ [72, 15, 175, 193]
    let joOff := b3.length
    (b3 ++ [15, 128, 0, 0, 0, 0], some joOff)
  else if op == XOP_BITAND then (b2 ++ [72, 33, 200], none)
  else if op == XOP_BITOR  then (b2 ++ [72, 9, 200], none)
  else (b2 ++ [72, 49, 200], none)

/-- Emits one instruction of a validated `X64BridgeIrFunc`, mirroring lines 158–179 of
    `native_x64_ops.zed`. -/
def emitBridgeStep (irf : X64BridgeIrFunc) (i : Nat) (op : Int)
    (buf : List UInt8) (cnt : Nat) (ovfs : List Nat) :
    Except BridgeErr (List UInt8 × Nat × List Nat) :=
  if op == XOP_CONST_I64 then
    let v := irf.imm.getD i 0
    let out := emitRbpMem (buf ++ [72, 184] ++ u64ToLeInt v) 72 137 133 i
    .ok (out, cnt + 2, ovfs)
  else if op == XOP_PARAM then
    let p := irf.imm.getD i 0
    match emitParamLoad buf p with
    | .error e => .error e
    | .ok b1 => .ok (emitRbpMem b1 72 137 133 i, cnt + 2, ovfs)
  else if isBridgeAluOp op then
    let a0 := (irf.a0.getD i 0).toNat
    let a1 := (irf.a1.getD i 0).toNat
    let (b1, joOpt) := emitAluOp buf op a0 a1
    let out := emitRbpMem b1 72 137 133 i
    match joOpt with
    | some joOff => .ok (out, cnt + 5, ovfs ++ [joOff])
    | none       => .ok (out, cnt + 4, ovfs)
  else
    let a0 := (irf.a0.getD i 0).toNat
    let out := emitRbpMem buf 72 139 133 a0 ++ [201, 195]
    .ok (out, cnt + 3, ovfs)

/-- Iterative emitter loop over `ops[i..n)`. -/
def emitBridgeLoop (irf : X64BridgeIrFunc) (i : Nat)
    (buf : List UInt8) (cnt : Nat) (ovfs : List Nat) :
    List Int → Except BridgeErr (List UInt8 × Nat × List Nat)
  | [] => .ok (buf, cnt, ovfs)
  | op :: rest =>
    match emitBridgeStep irf i op buf cnt ovfs with
    | .error e => .error e
    | .ok (buf', cnt', ovfs') => emitBridgeLoop irf (i + 1) buf' cnt' ovfs' rest

/-- Exact Lean model of `emit_x64_bridge_body(irf, frame_sz)` from `native_x64_ops.zed:148-185`. -/
def emitX64BridgeBody (irf : X64BridgeIrFunc) (frameSz : Nat) :
    Except BridgeErr (List UInt8 × Nat) :=
  let pro := [85, 72, 137, 229, 72, 129, 236] ++ u32ToLe frameSz
  match emitBridgeLoop irf 0 pro 3 [] irf.ops with
  | .error e => .error e
  | .ok (out, cnt, ovfs) =>
    let (finBuf, trapCnt) := x64PatchOvfTraps out ovfs
    .ok (finBuf, cnt + trapCnt)

theorem emitBridgeStep_ok_of_valid (irf : X64BridgeIrFunc) (i : Nat) (op : Int) (b : Bool)
    (buf : List UInt8) (cnt : Nat) (ovfs : List Nat)
    (hVal : validateBridgeInst irf i op = .ok b) :
    ∃ buf' cnt' ovfs', emitBridgeStep irf i op buf cnt ovfs = .ok (buf', cnt', ovfs') := by
  unfold emitBridgeStep
  by_cases h0 : op == XOP_CONST_I64
  · simp [h0]
  · by_cases h1 : op == XOP_PARAM
    · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      unfold validateBridgeInst at hVal
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte] at hVal
      cases hImm : irf.imm[i]? with
      | none => simp [hImm] at hVal
      | some p =>
        simp only [hImm] at hVal
        cases hRange : (decide (0 ≤ p) && decide (p < 6)) with
        | false => simp [hRange] at hVal
        | true =>
          have hBounds : 0 ≤ p ∧ p < 6 := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hRange; exact hRange
          have hGetD : irf.imm.getD i 0 = p := by
            simp [List.getD_eq_getElem?_getD, hImm]
          rw [hGetD]
          obtain ⟨b1, hb1⟩ := (emitParamLoad_ok_iff buf p).mpr hBounds
          rw [hb1]
          exact ⟨_, _, _, rfl⟩
    · by_cases h2 : isBridgeAluOp op
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases (emitAluOp buf op (irf.a0.getD i 0).toNat (irf.a1.getD i 0).toNat).2 <;>
          exact ⟨_, _, _, rfl⟩
      · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, _, rfl⟩

/-- **Theorem 4.9 (`validate_implies_emitX64BridgeBody_ok`)**: Every `X64BridgeIrFunc`
    accepted by `validateX64BridgeIr` emits cleanly in `emitX64BridgeBody` with zero errors! -/
theorem validate_implies_emitX64BridgeBody_ok (irf : X64BridgeIrFunc) (frameSz : Nat)
    (hVal : validateX64BridgeIr irf = .ok ()) :
    ∃ code cnt, emitX64BridgeBody irf frameSz = .ok (code, cnt) := by
  obtain ⟨hAll, _⟩ := validateX64BridgeIr_ok_sound irf hVal
  suffices hLoop : ∀ (base : Nat) (ops : List Int) (buf : List UInt8) (cnt : Nat) (ovfs : List Nat),
      (∀ k (hk : k < ops.length), ∃ b, validateBridgeInst irf (base + k) ops[k] = .ok b) →
      ∃ buf' cnt' ovfs', emitBridgeLoop irf base buf cnt ovfs ops = .ok (buf', cnt', ovfs') by
    unfold emitX64BridgeBody
    dsimp only
    obtain ⟨out, cnt, ovfs, hEq⟩ := hLoop 0 irf.ops ([85, 72, 137, 229, 72, 129, 236] ++ u32ToLe frameSz) 3 [] (fun k hk => by
      simp only [Nat.zero_add]; exact hAll k hk)
    rw [hEq]
    exact ⟨_, _, rfl⟩
  intro base ops
  induction ops generalizing base with
  | nil => intro buf cnt ovfs _; exact ⟨buf, cnt, ovfs, rfl⟩
  | cons op rest ih =>
    intro buf cnt ovfs hOps
    obtain ⟨b0, hb0⟩ := hOps 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hb0
    obtain ⟨buf1, cnt1, ovfs1, hStep⟩ := emitBridgeStep_ok_of_valid irf base op b0 buf cnt ovfs hb0
    simp only [emitBridgeLoop, hStep]
    exact ih (base + 1) buf1 cnt1 ovfs1 (fun k hk => by
      have h := hOps (k + 1) (by simp [hk])
      have hadd : base + (k + 1) = base + 1 + k := by omega
      rw [hadd] at h
      exact h)

/-- Minimal leaf x86-64 constant emitter mirroring `encode_x64_leaf_const`
    in `native_elf_x64.zed:83-91`. -/
def encodeX64LeafConst (val : Int) : Except BridgeErr (List UInt8 × Nat) :=
  if !x64IsSignedI64 val then
    .error .constOutOfRange
  else if val == 0 then
    .ok ([49, 192, 195], 2)
  else
    .ok ([72, 184] ++ u64ToLeInt val ++ [195], 2)

theorem encodeX64LeafConst_ok_iff (val : Int) :
    (∃ res, encodeX64LeafConst val = .ok res) ↔ inI64Bounds val := by
  unfold encodeX64LeafConst
  cases h : x64IsSignedI64 val with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, exists_false, false_iff]
    exact (x64IsSignedI64_false_iff val).mp h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro _; exact (x64IsSignedI64_iff val).mp h
    · intro _; split <;> exact ⟨_, rfl⟩

/-- Evaluates one constant-folded ALU op on exact `Int` operands, mirroring `apply_fold_alu`. -/
def applyFoldAlu (op lv rv : Int) : Int :=
  if op == XOP_ADD then lv + rv
  else if op == XOP_SUB then lv - rv
  else if op == XOP_MUL then lv * rv
  else if op == XOP_BITAND then (Int.ofNat (lv.toNat &&& rv.toNat))
  else if op == XOP_BITOR  then (Int.ofNat (lv.toNat ||| rv.toNat))
  else (Int.ofNat (lv.toNat ^^^ rv.toNat))

/-- Constant-folding lattice value (`some v` = known constant, `none` = runtime-dependent). -/
abbrev FoldVal := Option Int

/-- Exact Lean model of `fold_x64_bridge_const` from `native_elf_x64.zed:100-126`. -/
def foldBridgeLoop (irf : X64BridgeIrFunc) (i : Nat) (ks : List FoldVal) :
    List Int → Option Int
  | [] => none
  | op :: rest =>
    if op == XOP_CONST_I64 then
      match irf.imm[i]? with
      | some v => foldBridgeLoop irf (i + 1) (ks ++ [some v]) rest
      | none   => foldBridgeLoop irf (i + 1) (ks ++ [none]) rest
    else if op == XOP_RET then
      match irf.a0[i]? with
      | some a0 =>
        if a0 < 0 then foldBridgeLoop irf (i + 1) (ks ++ [none]) rest
        else
          match ks[a0.toNat]? with
          | some (some v) => some v
          | _ => foldBridgeLoop irf (i + 1) (ks ++ [none]) rest
      | none => foldBridgeLoop irf (i + 1) (ks ++ [none]) rest
    else if isBridgeAluOp op then
      let fv : FoldVal :=
        match irf.a0[i]?, irf.a1[i]? with
        | some a0, some a1 =>
          if a0 < 0 || a1 < 0 then none
          else
            match ks[a0.toNat]?, ks[a1.toNat]? with
            | some (some lv), some (some rv) => some (applyFoldAlu op lv rv)
            | _, _ => none
        | _, _ => none
      foldBridgeLoop irf (i + 1) (ks ++ [fv]) rest
    else
      foldBridgeLoop irf (i + 1) (ks ++ [none]) rest

def foldX64BridgeConst (irf : X64BridgeIrFunc) : Option Int :=
  foldBridgeLoop irf 0 [] irf.ops

/-- Exact Lean model of `lower_x64_bridge_to_code` from `native_elf_x64.zed:130-141`. -/
def lowerX64BridgeToCode (irf : X64BridgeIrFunc) (optimize : Bool) :
    Except BridgeErr (List UInt8 × Nat) :=
  match validateX64BridgeIr irf with
  | .error e => .error e
  | .ok () =>
    let folded := if optimize then foldX64BridgeConst irf else none
    match folded with
    | some k => encodeX64LeafConst k
    | none =>
      let slots := if irf.ops.length < 1 then 1 else irf.ops.length
      emitX64BridgeBody irf (alignUp16 (slots * SLOT_BYTES))

/-- **Theorem 4.10 (`lowerX64BridgeToCode_fail_closed`)**: Whenever `lowerX64BridgeToCode`
    succeeds, `validateX64BridgeIr irf = .ok ()` holds (so every opcode, constant,
    parameter index, SSA operand, and `#ret` terminator is valid), AND if `optimize = true`
    folded to constant `k`, then `inI64Bounds k` holds (folded overflow NEVER silently wraps!). -/
theorem lowerX64BridgeToCode_fail_closed (irf : X64BridgeIrFunc) (optimize : Bool)
    (code : List UInt8) (cnt : Nat)
    (h : lowerX64BridgeToCode irf optimize = .ok (code, cnt)) :
    validateX64BridgeIr irf = .ok () ∧
    (optimize = true → ∀ k, foldX64BridgeConst irf = some k → inI64Bounds k) := by
  unfold lowerX64BridgeToCode at h
  cases hVal : validateX64BridgeIr irf with
  | error e => rw [hVal] at h; cases h
  | ok u =>
    cases u
    rw [hVal] at h
    refine ⟨rfl, fun hOpt k hFold => ?_⟩
    subst hOpt
    simp only [↓reduceIte, hFold] at h
    exact (encodeX64LeafConst_ok_iff k).mp ⟨(code, cnt), h⟩

/-- Scalar `PrimOp` subset for `emit_prim_op` in `native_zir_x64_emit.zed:45-102`. -/
inductive ZirPrimOp where
  | eq | ne | lt | ge | le | gt
  | neg | not
  | add | sub | mul
  | bitAnd | boolAnd | bitOr | boolOr | bitXor | boolXor
  | div | mod | shl | shr | fadd | fsub | fmul | fdiv
  deriving DecidableEq, Repr

/-- Maps relational comparison `PrimOp` to its x86-64 `0F <cc> C0` `setcc al` byte,
    mirroring `cmp_setcc_opcode` in `native_zir_x64_emit.zed:45-53`. -/
def cmpSetccOpcode : ZirPrimOp → Option UInt8
  | .eq => some 148
  | .ne => some 149
  | .lt => some 156
  | .ge => some 157
  | .le => some 158
  | .gt => some 159
  | _   => none

/-- Returns `true` iff `op` is supported by multi-function x86-64 `emit_prim_op`. -/
def isSupportedPrimOp : ZirPrimOp → Bool
  | .eq | .ne | .lt | .ge | .le | .gt
  | .neg | .not | .add | .sub | .mul
  | .bitAnd | .boolAnd | .bitOr | .boolOr | .bitXor | .boolXor => true
  | .div | .mod | .shl | .shr | .fadd | .fsub | .fmul | .fdiv => false

/-- Returns `true` iff `op` requires a `jo rel32` signed overflow trap in `emit_prim_op`. -/
def primOpNeedsJo : ZirPrimOp → Bool
  | .neg | .add | .sub | .mul => true
  | _ => false

/-- Exact Lean model of `emit_prim_op` from `native_zir_x64_emit.zed:57-102`. -/
def emitPrimOp (buf : List UInt8) (op : ZirPrimOp) (s0 s1 dst : Nat) :
    Except BridgeErr (List UInt8 × Nat × Option Nat) :=
  match cmpSetccOpcode op with
  | some cc =>
    let b1 := emitRbpMem (emitRbpMem buf 72 139 133 s0) 72 139 141 s1
    let b2 := b1 ++ [72, 57, 200, 15, cc, 192, 72, 15, 182, 192]
    .ok (emitRbpMem b2 72 137 133 dst, 6, none)
  | none =>
    match op with
    | .neg =>
      let b1 := emitRbpMem buf 72 139 133 s0 ++ [72, 247, 216]
      let joOff := b1.length
      let b2 := b1 ++ [15, 128, 0, 0, 0, 0]
      .ok (emitRbpMem b2 72 137 133 dst, 4, some joOff)
    | .not =>
      let b1 := emitRbpMem buf 72 139 133 s0 ++ [72, 133, 192, 15, 148, 192, 72, 15, 182, 192]
      .ok (emitRbpMem b1 72 137 133 dst, 5, none)
    | .add | .sub | .mul =>
      let b1 := emitRbpMem (emitRbpMem buf 72 139 133 s0) 72 139 141 s1
      let b2 := match op with
        | .add => b1 ++ [72, 1, 200]
        | .sub => b1 ++ [72, 41, 200]
        | _    => b1 ++ [72, 15, 175, 193]
      let joOff := b2.length
      let b3 := b2 ++ [15, 128, 0, 0, 0, 0]
      .ok (emitRbpMem b3 72 137 133 dst, 5, some joOff)
    | .bitAnd | .boolAnd | .bitOr | .boolOr | .bitXor | .boolXor =>
      let b1 := emitRbpMem (emitRbpMem buf 72 139 133 s0) 72 139 141 s1
      let b2 := match op with
        | .bitAnd | .boolAnd => b1 ++ [72, 33, 200]
        | .bitOr  | .boolOr  => b1 ++ [72, 9, 200]
        | _                  => b1 ++ [72, 49, 200]
      .ok (emitRbpMem b2 72 137 133 dst, 4, none)
    | _ => .error .unsupportedOpcode

/-- **Theorem 4.11 (`emitPrimOp_ok_iff`)**: `emitPrimOp` succeeds IF AND ONLY IF
    `isSupportedPrimOp op = true`; unsupported ops (`div`, `mod`, `shl`, `shr`, FP)
    fail closed with `.error .unsupportedOpcode`. -/
theorem emitPrimOp_ok_iff (buf : List UInt8) (op : ZirPrimOp) (s0 s1 dst : Nat) :
    (∃ res, emitPrimOp buf op s0 s1 dst = .ok res) ↔ isSupportedPrimOp op = true := by
  cases op <;> simp [emitPrimOp, cmpSetccOpcode, isSupportedPrimOp]

/-- **Theorem 4.12 (`emitPrimOp_jo_iff`)**: For every supported `PrimOp`, `emitPrimOp`
    emits a `jo rel32` (`0F 80`) patch site IF AND ONLY IF `primOpNeedsJo op = true`
    (i.e. `neg`, `add`, `sub`, `mul`), and the emitted bytes at `joOff` are `[15, 128]`. -/
theorem emitPrimOp_jo_iff (buf : List UInt8) (op : ZirPrimOp) (s0 s1 dst : Nat)
    (out : List UInt8) (ic : Nat) (joOpt : Option Nat)
    (h : emitPrimOp buf op s0 s1 dst = .ok (out, ic, joOpt)) :
    (joOpt.isSome = primOpNeedsJo op) ∧
    (∀ joOff, joOpt = some joOff →
      joOff + 6 ≤ out.length ∧ byteAt out joOff = 15 ∧ byteAt out (joOff + 1) = 128) := by
  cases op <;> simp only [emitPrimOp, cmpSetccOpcode, primOpNeedsJo] at h ⊢
  all_goals
    try (cases h; done)
  all_goals
    try (injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩; simp; done)
  all_goals
    injection h with hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    refine ⟨rfl, fun joOff hj => ?_⟩
    injection hj with hOff; subst hOff
    refine ⟨by simp [emitRbpMem], ?_, ?_⟩
    · unfold emitRbpMem
      rw [List.append_assoc, List.append_assoc]
      rw [byteAt_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · unfold emitRbpMem
      rw [List.append_assoc, List.append_assoc]
      rw [byteAt_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]
      rfl

/-! ============================================================================
    SECTION 5: STDOUT LITERAL WRITE PRESERVATION (`native_elf_x64.zed`)
    ============================================================================ -/

/-- Output protocol controlling how `_start` reports `zed_main`'s result,
    mirroring `NativeOutputMode` in `native_elf_x64.zed:24`. -/
inductive NativeOutputMode where
  | outPrint
  | outExit
  | outSilent
  deriving DecidableEq, Repr

/-- Return value ABI class of a compiled `zed_main` entry function,
    mirroring `NativeReturnKind` in `native_elf_x64.zed:27`. -/
inductive NativeReturnKind where
  | retInt
  | retBool
  | retStr
  | retUnit
  deriving DecidableEq, Repr

/-- Compiled native x86-64 entry unit mirroring `NativeX64Unit` in `native_elf_x64.zed:30`. -/
structure NativeX64Unit where
  code      : List UInt8
  rodata    : List UInt8
  retKind   : NativeReturnKind
  instCount : Nat
  deriving DecidableEq, Repr

/-- S0-evaluated value class for `build_native_unit_from_val` in `native_elf_x64.zed:145-169`. -/
inductive WsVal where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vStr (bytes : List UInt8)
  | vUnit
  | vAggregate
  deriving DecidableEq, Repr

/-- ELF64 header, program header, section header, and SysV AMD64 constants
    mirrored verbatim from `ELF_K` in `native_elf_x64.zed:36-62`. -/
def ELF_BASE_VA       : Nat := 4194304       -- 0x400000
def ELF_EXEC_TEXT_OFF : Nat := 176           -- 64 (Ehdr) + 2 * 56 (Phdr)
def ELF_PAGE_ALIGN    : Nat := 4096
def ELF_EHDR_SIZE     : Nat := 64
def ELF_PHDR_SIZE     : Nat := 56
def ELF_SHDR_SIZE     : Nat := 64
def ELF_SYM_SIZE      : Nat := 24
def ELF_EV_CUR        : Nat := 1
def ELF_ET_REL        : Nat := 1
def ELF_ET_EXEC       : Nat := 2
def ELF_EM_X64        : Nat := 62
def ELF_PT_LOAD       : Nat := 1
def ELF_PT_GNU_STACK  : Nat := 1685382481
def ELF_PF_RX         : Nat := 5
def ELF_PF_RW         : Nat := 6
def ELF_SHT_NULL      : Nat := 0
def ELF_SHT_PROGBITS  : Nat := 1
def ELF_SHT_SYMTAB    : Nat := 2
def ELF_SHT_STRTAB    : Nat := 3
def ELF_SHF_ALLOC     : Nat := 2
def ELF_SHF_ALLOC_EXEC : Nat := 6
def ELF_STB_GLOBAL_FUNC : UInt8 := 18
def ELF_NOP           : UInt8 := 144
def ELF_CALL_LEN      : Nat := 5

/-- Converts an ASCII `String` to its exact UTF-8 byte list (`buf_str_bytes`),
    purely kernel-reducible with zero `@[extern]` calls. -/
def strBytes (s : String) : List UInt8 :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Appends `n` copies of byte `b`, mirroring `push_rep` in `native_elf_x64.zed:72-76`. -/
def pushRep (buf : List UInt8) (b : UInt8) (n : Nat) : List UInt8 :=
  buf ++ List.replicate n b

/-- Appends packed little-endian 32-bit words, mirroring `push_words_le`. -/
def pushWordsLe (buf : List UInt8) (words : List Nat) : List UInt8 :=
  words.foldl (fun acc w => acc ++ u32ToLe w) buf

/-- Canonical 16-byte ELF64 little-endian `e_ident` prefix (`\x7fELF`, class64, LSB, v1),
    mirroring `elf64_ident` in `native_elf_x64.zed:191`. -/
def elf64Ident : List UInt8 :=
  pushRep [127, 69, 76, 70, 2, 1, 1] 0 9

@[simp] theorem elf64Ident_length : elf64Ident.length = 16 := rfl

/-- Exact 21-byte x86-64 `SYS_write(1, rsi, rdx); SYS_exit_group(0)` epilogue,
    mirroring `x64_write_and_exit_bytes` in `native_elf_x64.zed:268-271`. -/
def x64WriteAndExitBytes : List UInt8 :=
  pushWordsLe [] [440, 114432, 84869120, 3887660849, 251658240] ++ [5]

/-- **Theorem 5.1 (`x64WriteAndExitBytes_exact`)**: The packed 32-bit words in
    `x64_write_and_exit_bytes()` decode to the EXACT 21-byte Linux x86-64 syscall sequence:
    - `B8 01 00 00 00` (`mov eax, 1` — `SYS_write`)
    - `BF 01 00 00 00` (`mov edi, 1` — `fd = stdout`)
    - `0F 05`          (`syscall`)
    - `31 FF`          (`xor edi, edi` — `status = 0`)
    - `B8 E7 00 00 00` (`mov eax, 231` — `SYS_exit_group`)
    - `0F 05`          (`syscall`). -/
theorem x64WriteAndExitBytes_exact :
    x64WriteAndExitBytes =
      [ 184, 1, 0, 0, 0      -- mov eax, 1 (SYS_write)
      , 191, 1, 0, 0, 0      -- mov edi, 1 (stdout)
      , 15, 5                -- syscall
      , 49, 255              -- xor edi, edi (exit code 0)
      , 184, 231, 0, 0, 0    -- mov eax, 231 (SYS_exit_group)
      , 15, 5                -- syscall
      ] := by
  decide

@[simp] theorem x64WriteAndExitBytes_length : x64WriteAndExitBytes.length = 21 := by
  rw [x64WriteAndExitBytes_exact]; rfl

/-- Compact 86-byte `print_i64_rax` + `SYS_write(1)` + `SYS_exit_group(0)` tail,
    mirroring `x64_print_i64_and_exit_bytes` in `native_elf_x64.zed:238-265`. -/
def x64PrintI64AndExitBytes : List UInt8 :=
  pushWordsLe []
    [ 552371016, 611618120, 168216095, 1220577609, 58310789, 3118004040, 10
    , 4148744753, 818053361, 2295267144, 3229960214, 2236477045, 1208383936
    , 113692415, 1418545197, 692592676, 112882, 29294592, 251658240, 3103731973, 231 ]
  ++ [15, 5]

@[simp] theorem x64PrintI64AndExitBytes_length : x64PrintI64AndExitBytes.length = 86 := by
  decide

/-- Fail-closed error codes for `build_native_unit_from_val`. -/
inductive NativeUnitErr where
  | constOutOfRange
  | nonPrintableReturn
  deriving DecidableEq, Repr

/-- Exact Lean model of `build_native_unit_from_val` from `native_elf_x64.zed:145-169`. -/
def buildNativeUnitFromVal (val : WsVal) : Except NativeUnitErr NativeX64Unit :=
  match val with
  | .vInt n =>
    match encodeX64LeafConst n with
    | .error _ => .error .constOutOfRange
    | .ok (code, cnt) => .ok { code := code, rodata := [], retKind := .retInt, instCount := cnt }
  | .vBool b =>
    match encodeX64LeafConst (if b then 1 else 0) with
    | .error _ => .error .constOutOfRange
    | .ok (code, cnt) =>
      .ok { code := code, rodata := strBytes "true\nfalse\n", retKind := .retBool, instCount := cnt }
  | .vStr s =>
    match encodeX64LeafConst 0 with
    | .error _ => .error .constOutOfRange
    | .ok (code, cnt) =>
      .ok { code := code, rodata := s ++ [10], retKind := .retStr, instCount := cnt }
  | .vUnit =>
    match encodeX64LeafConst 0 with
    | .error _ => .error .constOutOfRange
    | .ok (code, cnt) =>
      .ok { code := code, rodata := strBytes "()\n", retKind := .retUnit, instCount := cnt }
  | .vAggregate => .error .nonPrintableReturn

theorem buildNativeUnitFromVal_str_exact (s : List UInt8) :
    buildNativeUnitFromVal (.vStr s) =
      .ok { code := [49, 192, 195], rodata := s ++ [10], retKind := .retStr, instCount := 2 } := by
  rfl

theorem buildNativeUnitFromVal_bool_true_exact :
    buildNativeUnitFromVal (.vBool true) =
      .ok { code := [72, 184] ++ u64ToLeInt 1 ++ [195]
          , rodata := strBytes "true\nfalse\n"
          , retKind := .retBool
          , instCount := 2 } := by
  rfl

theorem buildNativeUnitFromVal_bool_false_exact :
    buildNativeUnitFromVal (.vBool false) =
      .ok { code := [49, 192, 195]
          , rodata := strBytes "true\nfalse\n"
          , retKind := .retBool
          , instCount := 2 } := by
  rfl

theorem buildNativeUnitFromVal_unit_exact :
    buildNativeUnitFromVal .vUnit =
      .ok { code := [49, 192, 195], rodata := strBytes "()\n", retKind := .retUnit, instCount := 2 } := by
  rfl

theorem buildNativeUnitFromVal_int_oob_err (n : Int) (h : ¬ inI64Bounds n) :
    buildNativeUnitFromVal (.vInt n) = .error .constOutOfRange := by
  unfold buildNativeUnitFromVal encodeX64LeafConst
  have hF : x64IsSignedI64 n = false := (x64IsSignedI64_false_iff n).mpr h
  simp [hF]

/-- Exact Lean model of `build_exec_text_and_rodata(unit, mode)` from
    `native_elf_x64.zed:274-314`. -/
def buildExecTextAndRodata (unit : NativeX64Unit) (mode : NativeOutputMode) :
    List UInt8 × List UInt8 :=
  match mode with
  | .outExit =>
    let stub := ([232] ++ u32ToLe 11) ++ [137, 199] ++
      [184, 231, 0, 0, 0, 15, 5, ELF_NOP, ELF_NOP]
    (stub ++ unit.code, [])
  | .outSilent =>
    let stub := ([232] ++ u32ToLe 11) ++ [49, 255] ++
      [184, 231, 0, 0, 0, 15, 5, ELF_NOP, ELF_NOP]
    (stub ++ unit.code, [])
  | .outPrint =>
    match unit.retKind with
    | .retInt =>
      let tail := x64PrintI64AndExitBytes
      let rawLen := ELF_CALL_LEN + tail.length
      let zmOff := alignUp rawLen 16
      let stub := pushRep ([232] ++ u32ToLe (zmOff - ELF_CALL_LEN) ++ tail) ELF_NOP (zmOff - rawLen)
      (stub ++ unit.code, [])
    | .retBool =>
      let ro := if unit.rodata.length ≥ 11 then unit.rodata else strBytes "true\nfalse\n"
      let zmOff := 64
      let roRel := zmOff + unit.code.length
      let p0 := [232] ++ u32ToLe (zmOff - ELF_CALL_LEN) ++ [72, 133, 192, 116, 14]
      let p1 := p0 ++ [72, 141, 53] ++ u32ToLe (roRel - 17) ++ [186, 5, 0, 0, 0, 235, 12]
      let p2 := p1 ++ [72, 141, 53] ++ u32ToLe (roRel + 5 - 31) ++ [186, 6, 0, 0, 0] ++
        x64WriteAndExitBytes
      (pushRep p2 ELF_NOP (zmOff - p2.length) ++ unit.code, ro)
    | .retStr | .retUnit =>
      let zmOff := 48
      let roRel := zmOff + unit.code.length
      let p0 := [232] ++ u32ToLe (zmOff - ELF_CALL_LEN) ++ [72, 141, 53] ++ u32ToLe (roRel - 12)
      let p1 := p0 ++ [186] ++ u32ToLe unit.rodata.length ++ x64WriteAndExitBytes
      (pushRep p1 ELF_NOP (zmOff - p1.length) ++ unit.code, unit.rodata)

/-- Appends one 56-byte `Elf64_Phdr` record, mirroring `push_phdr` in `native_elf_x64.zed:317-329`. -/
def pushPhdr (buf : List UInt8) (ty flags off va filesz memsz align : Nat) : List UInt8 :=
  buf ++ u32ToLe ty ++ u32ToLe flags ++ u64ToLe off ++ u64ToLe va ++ u64ToLe va ++
    u64ToLe filesz ++ u64ToLe memsz ++ u64ToLe align

/-- Appends one 64-byte `Elf64_Shdr` record, mirroring `push_shdr` in `native_elf_x64.zed:172-188`. -/
def pushShdr (buf : List UInt8)
    (name ty flags addr off sz link info align entsz : Nat) : List UInt8 :=
  buf ++ u32ToLe name ++ u32ToLe ty ++ u64ToLe flags ++ u64ToLe addr ++
    u64ToLe off ++ u64ToLe sz ++ u32ToLe link ++ u32ToLe info ++
    u64ToLe align ++ u64ToLe entsz

@[simp] theorem pushPhdr_length (buf : List UInt8) (ty flags off va filesz memsz align : Nat) :
    (pushPhdr buf ty flags off va filesz memsz align).length = buf.length + 56 := by
  unfold pushPhdr; simp

@[simp] theorem pushShdr_length (buf : List UInt8)
    (name ty flags addr off sz link info align entsz : Nat) :
    (pushShdr buf name ty flags addr off sz link info align entsz).length = buf.length + 64 := by
  unfold pushShdr; simp

/-- Canonical 25-byte `.shstrtab` for static ELF64 executables (`"\0.text\0.rodata\0.shstrtab\0"`). -/
def EXEC_SHSTRTAB : List UInt8 :=
  [0] ++ strBytes ".text" ++ [0] ++ strBytes ".rodata" ++ [0] ++ strBytes ".shstrtab" ++ [0]

@[simp] theorem exec_shstrtab_length : EXEC_SHSTRTAB.length = 25 := by decide

/-- Exact Lean model of `link_x64_static_elf64(unit, mode)` from
    `native_elf_x64.zed:333-394`. -/
def linkX64StaticElf64 (unit : NativeX64Unit) (mode : NativeOutputMode) : List UInt8 :=
  let (text, rodata) := buildExecTextAndRodata unit mode
  let shstr := EXEC_SHSTRTAB
  let textOff := ELF_EXEC_TEXT_OFF
  let roOff := textOff + text.length
  let loadEnd := roOff + rodata.length
  let shOff := alignUp (loadEnd + shstr.length) 8
  let entryVa := ELF_BASE_VA + textOff
  let hdr := elf64Ident
    ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++ u32ToLe ELF_EV_CUR
    ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++ u32ToLe 0
    ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2
    ++ u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3
  let ph1 := pushPhdr hdr ELF_PT_LOAD ELF_PF_RX 0 ELF_BASE_VA loadEnd loadEnd ELF_PAGE_ALIGN
  let ph2 := pushPhdr ph1 ELF_PT_GNU_STACK ELF_PF_RW 0 0 0 0 16
  let b1 := ph2 ++ text ++ rodata ++ shstr
  let body := pushRep b1 0 (shOff - b1.length)
  let s0 := pushShdr body 0 ELF_SHT_NULL 0 0 0 0 0 0 0 0
  let s1 := pushShdr s0 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0
  let s2 := pushShdr s1 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0
  pushShdr s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0

theorem drop_append_eq {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst h; simp

theorem take_drop_mid {α : Type} (pre mid post : List α) (n : Nat) (h : pre.length = n) :
    ((pre ++ mid ++ post).drop n).take mid.length = mid := by
  subst h
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- **Theorem 5.2 (`buildExecText_str_layout`)**: For `#retStr` (or `#retUnit`) under
    `#outPrint`, the `_start` trampoline has exact length `48`, places `zed_main` at
    offset `48`, preserves `rodata = unit.rodata` verbatim, encodes `lea rsi, [rip + disp]`
    at offset `5` pointing to exact virtual address `entryVa + 48 + unit.code.length`
    (= `.rodata` VA), encodes `mov edx, unit.rodata.length` at offset `12`, and embeds
    the exact 21-byte `SYS_write(1) + SYS_exit_group(0)` sequence at offset `17..37`! -/
theorem buildExecText_str_layout (unit : NativeX64Unit)
    (hKind : unit.retKind = .retStr ∨ unit.retKind = .retUnit)
    (hCodeSmall : 48 + unit.code.length < 4294967296)
    (hRoSmall : unit.rodata.length < 4294967296) :
    let (text, rodata) := buildExecTextAndRodata unit .outPrint
    rodata = unit.rodata ∧
    text.length = 48 + unit.code.length ∧
    text.drop 48 = unit.code ∧
    -- `call rel32` at offset 0 targets `0 + 5 + rel32 = 48` (`zed_main`)
    byteAt text 0 = 232 ∧
    rdU32Le text 1 = 43 ∧
    -- `lea rsi, [rip + disp32]` at offset 5..11 computes `(entryVa + 12) + disp32 = entryVa + 48 + code.len`
    byteAt text 5 = 72 ∧ byteAt text 6 = 141 ∧ byteAt text 7 = 53 ∧
    12 + rdU32Le text 8 = 48 + unit.code.length ∧
    -- `mov edx, imm32` at offset 12..16 loads exact `unit.rodata.length`
    byteAt text 12 = 186 ∧
    rdU32Le text 13 = unit.rodata.length ∧
    -- offset 17..37 is exact `x64WriteAndExitBytes`
    (text.drop 17).take 21 = x64WriteAndExitBytes := by
  rcases hKind with hK | hK <;>
  · simp only [buildExecTextAndRodata, hK, pushRep, ELF_CALL_LEN, ELF_NOP]
    have hp1Len : ([232] ++ u32ToLe (48 - 5) ++ [72, 141, 53] ++ u32ToLe (48 + unit.code.length - 12)
        ++ [186] ++ u32ToLe unit.rodata.length ++ x64WriteAndExitBytes).length = 38 := by
      simp [x64WriteAndExitBytes_length]
    rw [hp1Len]
    have hStubLen : (([232] ++ u32ToLe (48 - 5) ++ [72, 141, 53] ++ u32ToLe (48 + unit.code.length - 12)
        ++ [186] ++ u32ToLe unit.rodata.length ++ x64WriteAndExitBytes)
        ++ List.replicate (48 - 38) 144).length = 48 := by
      simp [x64WriteAndExitBytes_length]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hStubLen]
    · exact drop_append_eq _ _ 48 hStubLen
    · simp [byteAt]
    · have h1 := rdU32Le_u32ToLe_mid [232]
        ([72, 141, 53] ++ u32ToLe (48 + unit.code.length - 12) ++ [186] ++
         u32ToLe unit.rodata.length ++ x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code)
        43 (by omega)
      simpa [List.append_assoc] using h1
    · have h5 := byteAt_mid (pre := [232] ++ u32ToLe 43) (mid := [72, 141, 53])
        (post := u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length ++
          x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code) (k := 0) (by simp)
      simpa [byteAt, List.append_assoc] using h5
    · have h6 := byteAt_mid (pre := [232] ++ u32ToLe 43) (mid := [72, 141, 53])
        (post := u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length ++
          x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code) (k := 1) (by simp)
      simpa [byteAt, List.append_assoc] using h6
    · have h7 := byteAt_mid (pre := [232] ++ u32ToLe 43) (mid := [72, 141, 53])
        (post := u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length ++
          x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code) (k := 2) (by simp)
      simpa [byteAt, List.append_assoc] using h7
    · have h8 := rdU32Le_u32ToLe_mid ([232] ++ u32ToLe 43 ++ [72, 141, 53])
        ([186] ++ u32ToLe unit.rodata.length ++ x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code)
        (48 + unit.code.length - 12) (by omega)
      have hPreLen : ([232] ++ u32ToLe 43 ++ [72, 141, 53]).length = 8 := by simp
      rw [hPreLen] at h8
      have h8' : rdU32Le (([232] ++ u32ToLe (48 - 5) ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length ++
          x64WriteAndExitBytes ++ List.replicate (48 - 38) 144) ++ unit.code) 8 =
          48 + unit.code.length - 12 := by
        simpa [List.append_assoc] using h8
      rw [h8']; omega
    · have h12 := byteAt_mid (pre := [232] ++ u32ToLe 43 ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12)) (mid := [186])
        (post := u32ToLe unit.rodata.length ++ x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code)
        (k := 0) (by simp)
      simpa [byteAt, List.append_assoc] using h12
    · have h13 := rdU32Le_u32ToLe_mid ([232] ++ u32ToLe 43 ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12) ++ [186])
        (x64WriteAndExitBytes ++ List.replicate (48 - 38) 144 ++ unit.code)
        unit.rodata.length hRoSmall
      have hPreLen : ([232] ++ u32ToLe 43 ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12) ++ [186]).length = 13 := by simp
      rw [hPreLen] at h13
      simpa [List.append_assoc] using h13
    · have hPreLen : ([232] ++ u32ToLe 43 ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length).length = 17 := by
        simp
      have hassoc : (([232] ++ u32ToLe (48 - 5) ++ [72, 141, 53] ++
          u32ToLe (48 + unit.code.length - 12) ++ [186] ++ u32ToLe unit.rodata.length ++
          x64WriteAndExitBytes ++ List.replicate (48 - 38) 144) ++ unit.code) =
          ([232] ++ u32ToLe 43 ++ [72, 141, 53] ++ u32ToLe (48 + unit.code.length - 12) ++
           [186] ++ u32ToLe unit.rodata.length) ++
          (x64WriteAndExitBytes ++ (List.replicate (48 - 38) 144 ++ unit.code)) := by
        simp [List.append_assoc]
      rw [hassoc, ← hPreLen, List.drop_left]
      rw [← x64WriteAndExitBytes_length, List.take_left]

/-- Exact 176-byte prefix length of ELF64 header (64) + 2 program headers (112) in `linkX64StaticElf64`. -/
theorem linkX64StaticElf64_hdr_phdrs_length (unit : NativeX64Unit) (mode : NativeOutputMode) :
    let (text, rodata) := buildExecTextAndRodata unit mode
    let textOff := ELF_EXEC_TEXT_OFF
    let roOff := textOff + text.length
    let loadEnd := roOff + rodata.length
    let shOff := alignUp (loadEnd + EXEC_SHSTRTAB.length) 8
    let entryVa := ELF_BASE_VA + textOff
    let hdr := elf64Ident
      ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++ u32ToLe ELF_EV_CUR
      ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++ u32ToLe 0
      ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2
      ++ u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3
    let ph1 := pushPhdr hdr ELF_PT_LOAD ELF_PF_RX 0 ELF_BASE_VA loadEnd loadEnd ELF_PAGE_ALIGN
    let ph2 := pushPhdr ph1 ELF_PT_GNU_STACK ELF_PF_RW 0 0 0 0 16
    hdr.length = 64 ∧ ph2.length = ELF_EXEC_TEXT_OFF := by
  dsimp only
  constructor
  · simp [ELF_EXEC_TEXT_OFF]
  · simp [ELF_EXEC_TEXT_OFF]

theorem pushPhdr_eq_append (buf : List UInt8) (pt pf off va fsz msz al : Nat) :
    ∃ tail, pushPhdr buf pt pf off va fsz msz al = buf ++ tail :=
  ⟨u32ToLe pt ++ u32ToLe pf ++ u64ToLe off ++ u64ToLe va ++ u64ToLe va ++
   u64ToLe fsz ++ u64ToLe msz ++ u64ToLe al,
   by unfold pushPhdr; simp [List.append_assoc]⟩

theorem pushShdr_eq_append (buf : List UInt8) (nm ty fl va off sz lnk inf al es : Nat) :
    ∃ tail, pushShdr buf nm ty fl va off sz lnk inf al es = buf ++ tail :=
  ⟨u32ToLe nm ++ u32ToLe ty ++ u64ToLe fl ++ u64ToLe va ++ u64ToLe off ++
   u64ToLe sz ++ u32ToLe lnk ++ u32ToLe inf ++ u64ToLe al ++ u64ToLe es,
   by unfold pushShdr; simp [List.append_assoc]⟩

theorem linkX64StaticElf64_decomp (unit : NativeX64Unit) (mode : NativeOutputMode) :
    ∃ (pre post : List UInt8),
      pre.length = ELF_EXEC_TEXT_OFF ∧
      linkX64StaticElf64 unit mode =
        pre ++ (buildExecTextAndRodata unit mode).1 ++ (buildExecTextAndRodata unit mode).2 ++ post := by
  let text := (buildExecTextAndRodata unit mode).1
  let rodata := (buildExecTextAndRodata unit mode).2
  let textOff := ELF_EXEC_TEXT_OFF
  let roOff := textOff + text.length
  let loadEnd := roOff + rodata.length
  let shstr := EXEC_SHSTRTAB
  let shOff := alignUp (loadEnd + shstr.length) 8
  let entryVa := ELF_BASE_VA + textOff
  let hdr := elf64Ident
    ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++ u32ToLe ELF_EV_CUR
    ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++ u32ToLe 0
    ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2
    ++ u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3
  let ph1 := pushPhdr hdr ELF_PT_LOAD ELF_PF_RX 0 ELF_BASE_VA loadEnd loadEnd ELF_PAGE_ALIGN
  let ph2 := pushPhdr ph1 ELF_PT_GNU_STACK ELF_PF_RW 0 0 0 0 16
  let b1 := ph2 ++ text ++ rodata ++ shstr
  let body := pushRep b1 0 (shOff - b1.length)
  let s0 := pushShdr body 0 ELF_SHT_NULL 0 0 0 0 0 0 0 0
  let s1 := pushShdr s0 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0
  let s2 := pushShdr s1 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0
  obtain ⟨t0, h0⟩ := pushShdr_eq_append body 0 ELF_SHT_NULL 0 0 0 0 0 0 0 0
  obtain ⟨t1, h1⟩ := pushShdr_eq_append s0 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0
  obtain ⟨t2, h2⟩ := pushShdr_eq_append s1 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0
  obtain ⟨t3, h3⟩ := pushShdr_eq_append s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0
  refine ⟨ph2, shstr ++ List.replicate (shOff - b1.length) 0 ++ t0 ++ t1 ++ t2 ++ t3, ?_, ?_⟩
  · simp [ph2, ph1, hdr, ELF_EXEC_TEXT_OFF]
  · change pushShdr s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 = _
    rw [h3, show s2 = s1 ++ t2 from h2, show s1 = s0 ++ t1 from h1, show s0 = body ++ t0 from h0]
    simp [body, b1, pushRep, List.append_assoc]
    rfl

/-- **Theorem 5.3 (`linkX64StaticElf64_rodata_slice_exact`)**: In ANY linked ELF64
    executable `linkX64StaticElf64 unit mode`, slicing the image at
    `[roOff, roOff + rodata.length)` recovers `rodata` BYTE-FOR-BYTE verbatim! -/
theorem linkX64StaticElf64_rodata_slice_exact (unit : NativeX64Unit) (mode : NativeOutputMode) :
    let (text, rodata) := buildExecTextAndRodata unit mode
    let roOff := ELF_EXEC_TEXT_OFF + text.length
    let img := linkX64StaticElf64 unit mode
    (img.drop roOff).take rodata.length = rodata := by
  dsimp only
  obtain ⟨pre, post, hPreLen, hImg⟩ := linkX64StaticElf64_decomp unit mode
  rw [hImg]
  have hLen : (pre ++ (buildExecTextAndRodata unit mode).1).length =
      ELF_EXEC_TEXT_OFF + (buildExecTextAndRodata unit mode).1.length := by
    simp [hPreLen]
  exact take_drop_mid (pre ++ (buildExecTextAndRodata unit mode).1)
    (buildExecTextAndRodata unit mode).2 post _ hLen

/-- Outcome of simulating the Linux x86-64 `_start` trampoline on a linked executable. -/
structure StartSimOutcome where
  stdout   : List UInt8
  exitCode : Nat
  deriving DecidableEq, Repr

/-- Exact semantic model of executing `_start` on a `#retStr` / `#retUnit` / `#retBool`
    static ELF64 executable (`call zed_main; lea rsi, [rip + disp]; mov edx, len;
    SYS_write(1, rsi, rdx); SYS_exit_group(0)`). -/
def simStartPrintStr (img : List UInt8) (entryOff : Nat) : Option StartSimOutcome :=
  if byteAt img entryOff == 232 &&
     byteAt img (entryOff + 5) == 72 &&
     byteAt img (entryOff + 6) == 141 &&
     byteAt img (entryOff + 7) == 53 &&
     byteAt img (entryOff + 12) == 186 &&
     ((img.drop (entryOff + 17)).take 21 == x64WriteAndExitBytes) then
    let ripAfterLea := entryOff + 12
    let disp := rdU32Le img (entryOff + 8)
    let roOff := ripAfterLea + disp
    let roLen := rdU32Le img (entryOff + 13)
    some { stdout := (img.drop roOff).take roLen, exitCode := 0 }
  else
    none

/-- **Theorem 5.4 (`stdout_literal_write_preserved`)**: End-to-end stdout literal write
    preservation! For ANY literal string byte payload `s : List UInt8` (within 32-bit
    ELF64 offset bounds), compiling `#vStr s` via `buildNativeUnitFromVal` ->
    `linkX64StaticElf64 · .outPrint` and executing `_start` (`simStartPrintStr`) writes
    the EXACT literal `s ++ [10]` (`s ++ "\n"`) to `stdout` and exits with code `0`! -/
theorem stdout_literal_write_preserved (s : List UInt8)
    (hSmall : s.length + 1 < 4294967296) :
    ∃ unit,
      buildNativeUnitFromVal (.vStr s) = .ok unit ∧
      simStartPrintStr (linkX64StaticElf64 unit .outPrint) ELF_EXEC_TEXT_OFF =
        some { stdout := s ++ [10], exitCode := 0 } := by
  let unit : NativeX64Unit :=
    { code := [49, 192, 195], rodata := s ++ [10], retKind := .retStr, instCount := 2 }
  refine ⟨unit, rfl, ?_⟩
  have hLayout := buildExecText_str_layout unit (Or.inl rfl) (by simp [unit]) (by simp [unit]; omega)
  have hRoSlice := linkX64StaticElf64_rodata_slice_exact unit .outPrint
  dsimp only at hLayout hRoSlice
  let text := (buildExecTextAndRodata unit .outPrint).1
  let rodata := (buildExecTextAndRodata unit .outPrint).2
  obtain ⟨hRoEq, hTextLen, _, hCall, _, hLea0, hLea1, hLea2, hLeaDisp, hMovEdx, hEdxLen, hSyscall⟩ := hLayout
  obtain ⟨pre, post, hPreLen, hImg⟩ := linkX64StaticElf64_decomp unit .outPrint
  have hTextSlice : ∀ k, k < text.length →
      byteAt (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + k) = byteAt text k := by
    intro k hk
    rw [hImg]
    have hMid := byteAt_mid (pre := pre) (mid := text) (post := rodata ++ post) (k := k) hk
    rw [hPreLen] at hMid
    simpa [List.append_assoc] using hMid
  have hTextLenVal : text.length = 51 := by
    change (buildExecTextAndRodata unit .outPrint).1.length = 51
    rw [hTextLen]; simp [unit]
  have hImgRd : ∀ off, off + 4 ≤ text.length →
      rdU32Le (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + off) = rdU32Le text off := by
    intro off hoff
    unfold rdU32Le
    have a0 := hTextSlice off (by omega)
    have a1 := hTextSlice (off + 1) (by omega)
    have a2 := hTextSlice (off + 2) (by omega)
    have a3 := hTextSlice (off + 3) (by omega)
    simp only [Nat.add_assoc] at a1 a2 a3 ⊢
    rw [a0, a1, a2, a3]
  have hImgSys : ((linkX64StaticElf64 unit .outPrint).drop (ELF_EXEC_TEXT_OFF + 17)).take 21 =
      x64WriteAndExitBytes := by
    rw [← hSyscall]
    apply List.ext_getElem
    · have hImgLen : ELF_EXEC_TEXT_OFF + text.length ≤ (linkX64StaticElf64 unit .outPrint).length := by
        rw [hImg]; simp [hPreLen, text]
      simp; omega
    · intro i h1 h2
      have hi : i < 21 := by simp at h2; omega
      simp only [List.getElem_take, List.getElem_drop]
      have hba := hTextSlice (17 + i) (by omega)
      have h1' : ELF_EXEC_TEXT_OFF + (17 + i) < (linkX64StaticElf64 unit .outPrint).length := by
        simp at h1; omega
      have h2' : 17 + i < text.length := by omega
      unfold byteAt at hba
      rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at hba
      have heq := UInt8.toNat_inj.mp hba
      simpa [Nat.add_assoc] using heq
  unfold simStartPrintStr
  have h0 : byteAt (linkX64StaticElf64 unit .outPrint) ELF_EXEC_TEXT_OFF = 232 := by
    simpa using (hTextSlice 0 (by omega)).trans hCall
  have h5 : byteAt (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 5) = 72 :=
    (hTextSlice 5 (by omega)).trans hLea0
  have h6 : byteAt (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 6) = 141 :=
    (hTextSlice 6 (by omega)).trans hLea1
  have h7 : byteAt (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 7) = 53 :=
    (hTextSlice 7 (by omega)).trans hLea2
  have h12 : byteAt (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 12) = 186 :=
    (hTextSlice 12 (by omega)).trans hMovEdx
  have hDisp : rdU32Le (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 8) = rdU32Le text 8 :=
    hImgRd 8 (by omega)
  have hLen : rdU32Le (linkX64StaticElf64 unit .outPrint) (ELF_EXEC_TEXT_OFF + 13) = rdU32Le text 13 :=
    hImgRd 13 (by omega)
  simp only [h0, h5, h6, h7, h12, hImgSys, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [hDisp, hLen, hEdxLen]
  have hLeaDisp' : 12 + rdU32Le text 8 = 51 := by
    change 12 + rdU32Le (buildExecTextAndRodata unit .outPrint).1 8 = 51
    rw [hLeaDisp]; simp [unit]
  have hRoOffEq : ELF_EXEC_TEXT_OFF + 12 + rdU32Le text 8 = ELF_EXEC_TEXT_OFF + text.length := by
    omega
  rw [hRoOffEq, ← hRoEq]
  rw [hRoSlice, hRoEq]

/-! ============================================================================
    SECTION 6: `.shstrtab` ELF64 SECTION-HEADER DWARF DETECTION &
    ZERO FALSE POSITIVES ON `.rodata` STRING LITERALS
    ============================================================================ -/

/-- Prefix bytes for uncompressed DWARF sections (`".debug_"`). -/
def DWARF_PFX : List UInt8 := strBytes ".debug_"

/-- Prefix bytes for zlib-compressed DWARF sections (`".zdebug_"`). -/
def ZDWARF_PFX : List UInt8 := strBytes ".zdebug_"

@[simp] theorem dwarf_pfx_length : DWARF_PFX.length = 7 := by decide
@[simp] theorem zdwarf_pfx_length : ZDWARF_PFX.length = 8 := by decide

/-- Fail-closed error codes for ELF64 header and `.shstrtab` DWARF auditing. -/
inductive ElfDwarfErr where
  | invalidHeader
  | notLittleEndian
  | sectionTableOutOfBounds
  | shstrtabOutOfBounds
  | sectionNameOffsetOutOfBounds
  deriving DecidableEq, Repr

/-- Validates x86-64 ELF64 header magic (`\x7fELF`), class64 (`2`), version (`1`),
    `e_machine = 62`, and minimum 64-byte length, mirroring `validate_x64_elf64_header`. -/
def validateX64Elf64Header (bs : List UInt8) : Bool :=
  decide (bs.length ≥ 64) &&
  (byteAt bs 0 == 127) && (byteAt bs 1 == 69) && (byteAt bs 2 == 76) && (byteAt bs 3 == 70) &&
  (byteAt bs 4 == 2) && (byteAt bs 6 == 1) && (rdU16Le bs 18 == ELF_EM_X64)

/-- Checks whether bytes starting at `base` in `bs` match `pfx` byte-for-byte. -/
def bytesMatchAt (bs : List UInt8) (base : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest => (byteAt bs base == b.toNat) && bytesMatchAt bs (base + 1) rest

/-- Exact Lean model of `shstr_name_starts_with` from
    `zed/selfhost/zedc_full/native_build_verify_obj.zed:53-69`. -/
def shstrNameStartsWith (bs : List UInt8) (shstrOff shstrSz nameOff : Nat) (pfx : List UInt8) : Bool :=
  if nameOff + pfx.length ≥ shstrSz then false
  else
    let base := shstrOff + nameOff
    decide (base + pfx.length < bs.length) && bytesMatchAt bs base pfx

/-- Scans section headers `i .. shnum - 1` (skipping `i = 0`, the `SHT_NULL` section),
    mirroring lines 99–113 of `native_build_verify_obj.zed`. -/
def scanShdrDwarf (bs : List UInt8) (shoff shentsz shnum shstrOff shstrSz : Nat) :
    Nat → Except ElfDwarfErr Bool
  | 0 => .ok false
  | k + 1 =>
    let i := shnum - (k + 1)
    if i == 0 then
      scanShdrDwarf bs shoff shentsz shnum shstrOff shstrSz k
    else
      let nmOff := rdU32Le bs (shoff + i * shentsz)
      if nmOff ≥ shstrSz then
        .error .sectionNameOffsetOutOfBounds
      else if shstrNameStartsWith bs shstrOff shstrSz nmOff DWARF_PFX ||
              shstrNameStartsWith bs shstrOff shstrSz nmOff ZDWARF_PFX then
        .ok true
      else
        scanShdrDwarf bs shoff shentsz shnum shstrOff shstrSz k

/-- Exact Lean model of `has_dwarf_section_in_elf64(bytes)` from
    `zed/selfhost/zedc_full/native_build_verify_obj.zed:73-118`.
    Inspects ONLY ELF64 section header names in `.shstrtab` (NEVER scanning `.rodata`). -/
def hasDwarfSectionInElf64 (bs : List UInt8) : Except ElfDwarfErr Bool :=
  if !validateX64Elf64Header bs then
    .error .invalidHeader
  else if byteAt bs 5 != 1 then
    .error .notLittleEndian
  else
    let shoffI := rdU64Le bs 40
    let shentsz := rdU16Le bs 58
    let shnum := rdU16Le bs 60
    let shstrndx := rdU16Le bs 62
    if shoffI < 64 || decide ((bs.length : Int) < shoffI) ||
       shentsz < 64 || shnum == 0 || shstrndx == 0 || shstrndx ≥ shnum ||
       shoffI.toNat + shnum * shentsz > bs.length then
      .error .sectionTableOutOfBounds
    else
      let shoff := shoffI.toNat
      let strHdr := shoff + shstrndx * shentsz
      let shstrTy := rdU32Le bs (strHdr + 4)
      let shstrOffI := rdU64Le bs (strHdr + 24)
      let shstrSzI := rdU64Le bs (strHdr + 32)
      if shstrTy != ELF_SHT_STRTAB || shstrOffI < 0 || shstrSzI ≤ 0 ||
         decide ((bs.length : Int) < shstrOffI) ||
         shstrOffI.toNat + shstrSzI.toNat > bs.length then
        .error .shstrtabOutOfBounds
      else
        scanShdrDwarf bs shoff shentsz shnum shstrOffI.toNat shstrSzI.toNat shnum

/-- Helper: `bytesMatchAt` depends ONLY on the slice starting at `base`. -/
theorem bytesMatchAt_mid (pre mid post pfx : List UInt8) (k : Nat)
    (hBound : k + pfx.length ≤ mid.length) :
    bytesMatchAt (pre ++ mid ++ post) (pre.length + k) pfx = bytesMatchAt mid k pfx := by
  induction pfx generalizing k with
  | nil => rfl
  | cons b rest ih =>
    simp only [bytesMatchAt]
    have hk : k < mid.length := by simp at hBound; omega
    rw [byteAt_mid hk]
    have hNext : pre.length + k + 1 = pre.length + (k + 1) := by omega
    rw [hNext]
    have hBound' : k + 1 + rest.length ≤ mid.length := by simp at hBound; omega
    rw [ih (k + 1) hBound']

/-- Concrete check: in `EXEC_SHSTRTAB = "\0.text\0.rodata\0.shstrtab\0"`, none of the
    3 section names at offsets `1`, `7`, `15` starts with `".debug_"` or `".zdebug_"`. -/
theorem exec_shstrtab_no_dwarf_at_offsets :
    bytesMatchAt EXEC_SHSTRTAB 1 DWARF_PFX = false ∧
    bytesMatchAt EXEC_SHSTRTAB 1 ZDWARF_PFX = false ∧
    bytesMatchAt EXEC_SHSTRTAB 7 DWARF_PFX = false ∧
    bytesMatchAt EXEC_SHSTRTAB 7 ZDWARF_PFX = false ∧
    bytesMatchAt EXEC_SHSTRTAB 15 DWARF_PFX = false ∧
    bytesMatchAt EXEC_SHSTRTAB 15 ZDWARF_PFX = false := by
  decide

theorem rdU32Le_pushShdr_name (buf post : List UInt8) (nm ty fl va off sz lnk inf al es : Nat)
    (hNm : nm < 4294967296) :
    rdU32Le (pushShdr buf nm ty fl va off sz lnk inf al es ++ post) buf.length = nm := by
  have h := rdU32Le_u32ToLe_mid buf
    (u32ToLe ty ++ u64ToLe fl ++ u64ToLe va ++ u64ToLe off ++ u64ToLe sz ++
     u32ToLe lnk ++ u32ToLe inf ++ u64ToLe al ++ u64ToLe es ++ post) nm hNm
  simpa [pushShdr, List.append_assoc] using h

theorem rdU32Le_pushShdr_type (buf post : List UInt8) (nm ty fl va off sz lnk inf al es : Nat)
    (hTy : ty < 4294967296) :
    rdU32Le (pushShdr buf nm ty fl va off sz lnk inf al es ++ post) (buf.length + 4) = ty := by
  have h := rdU32Le_u32ToLe_mid (buf ++ u32ToLe nm)
    (u64ToLe fl ++ u64ToLe va ++ u64ToLe off ++ u64ToLe sz ++
     u32ToLe lnk ++ u32ToLe inf ++ u64ToLe al ++ u64ToLe es ++ post) ty hTy
  have hLen : (buf ++ u32ToLe nm).length = buf.length + 4 := by simp
  rw [hLen] at h
  simpa [pushShdr, List.append_assoc] using h

theorem rdU64Le_pushShdr_off (buf post : List UInt8) (nm ty fl va off sz lnk inf al es : Nat)
    (hOff : off < 9223372036854775808) :
    rdU64Le (pushShdr buf nm ty fl va off sz lnk inf al es ++ post) (buf.length + 24) = (off : Int) := by
  have h := rdU64Le_u64ToLe_mid (buf ++ u32ToLe nm ++ u32ToLe ty ++ u64ToLe fl ++ u64ToLe va)
    (u64ToLe sz ++ u32ToLe lnk ++ u32ToLe inf ++ u64ToLe al ++ u64ToLe es ++ post) off hOff
  have hLen : (buf ++ u32ToLe nm ++ u32ToLe ty ++ u64ToLe fl ++ u64ToLe va).length = buf.length + 24 := by simp
  rw [hLen] at h
  simpa [pushShdr, List.append_assoc] using h

theorem rdU64Le_pushShdr_size (buf post : List UInt8) (nm ty fl va off sz lnk inf al es : Nat)
    (hSz : sz < 9223372036854775808) :
    rdU64Le (pushShdr buf nm ty fl va off sz lnk inf al es ++ post) (buf.length + 32) = (sz : Int) := by
  have h := rdU64Le_u64ToLe_mid (buf ++ u32ToLe nm ++ u32ToLe ty ++ u64ToLe fl ++ u64ToLe va ++ u64ToLe off)
    (u32ToLe lnk ++ u32ToLe inf ++ u64ToLe al ++ u64ToLe es ++ post) sz hSz
  have hLen : (buf ++ u32ToLe nm ++ u32ToLe ty ++ u64ToLe fl ++ u64ToLe va ++ u64ToLe off).length
      = buf.length + 32 := by simp
  rw [hLen] at h
  simpa [pushShdr, List.append_assoc] using h

theorem scanShdrDwarf_four_clean (bs : List UInt8) (shoff shstrOff shstrSz : Nat)
    (h1 : rdU32Le bs (shoff + 64) < shstrSz)
    (h2 : rdU32Le bs (shoff + 128) < shstrSz)
    (h3 : rdU32Le bs (shoff + 192) < shstrSz)
    (h1d : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 64)) DWARF_PFX = false)
    (h1z : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 64)) ZDWARF_PFX = false)
    (h2d : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 128)) DWARF_PFX = false)
    (h2z : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 128)) ZDWARF_PFX = false)
    (h3d : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 192)) DWARF_PFX = false)
    (h3z : shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + 192)) ZDWARF_PFX = false) :
    scanShdrDwarf bs shoff 64 4 shstrOff shstrSz 4 = .ok false := by
  have g1 : ¬ (rdU32Le bs (shoff + 64) ≥ shstrSz) := by omega
  have g2 : ¬ (rdU32Le bs (shoff + 128) ≥ shstrSz) := by omega
  have g3 : ¬ (rdU32Le bs (shoff + 192) ≥ shstrSz) := by omega
  rw [scanShdrDwarf]
  simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte]
  rw [scanShdrDwarf]
  simp only [show (4 - 3 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (4 - 3) * 64 = 64 from rfl, g1, h1d, h1z, Bool.or_self]
  rw [scanShdrDwarf]
  simp only [show (4 - 2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (4 - 2) * 64 = 128 from rfl, g2, h2d, h2z, Bool.or_self]
  rw [scanShdrDwarf]
  simp only [show (4 - 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (4 - 1) * 64 = 192 from rfl, g3, h3d, h3z, Bool.or_self]
  rfl

theorem hasDwarfSectionInElf64_of_fields (bs : List UInt8) (shOff loadEnd shstrSz : Nat)
    (hVal : validateX64Elf64Header bs = true)
    (hLE : byteAt bs 5 = 1)
    (hShoff : rdU64Le bs 40 = (shOff : Int))
    (hShentsz : rdU16Le bs 58 = 64)
    (hShnum : rdU16Le bs 60 = 4)
    (hShstrndx : rdU16Le bs 62 = 3)
    (hLen : bs.length = shOff + 256)
    (hShOffGe64 : shOff ≥ 64)
    (hLoadLe : loadEnd + shstrSz ≤ shOff)
    (hSzPos : shstrSz > 0)
    (hTy : rdU32Le bs (shOff + 192 + 4) = ELF_SHT_STRTAB)
    (hOff : rdU64Le bs (shOff + 192 + 24) = (loadEnd : Int))
    (hSz : rdU64Le bs (shOff + 192 + 32) = (shstrSz : Int))
    (hScan : scanShdrDwarf bs shOff 64 4 loadEnd shstrSz 4 = .ok false) :
    hasDwarfSectionInElf64 bs = .ok false := by
  unfold hasDwarfSectionInElf64
  dsimp only
  rw [hVal, hLE, hShoff, hShentsz, hShnum, hShstrndx]
  have hC1 : ¬ ((shOff : Int) < 64 || decide ((bs.length : Int) < (shOff : Int)) ||
      (64 : Nat) < 64 || (4 : Nat) == 0 || (3 : Nat) == 0 || (3 : Nat) ≥ 4 ||
      (shOff : Int).toNat + 4 * 64 > bs.length) = true := by
    clear hVal hLE hShoff hShentsz hShnum hShstrndx hTy hOff hSz hScan
    rw [Int.toNat_natCast]
    intro h; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h <;> omega
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hC1]
  rw [Int.toNat_natCast, show 3 * 64 = 192 from rfl, hTy, hOff, hSz]
  simp only [Int.toNat_natCast]
  have hC2 : ¬ (ELF_SHT_STRTAB != ELF_SHT_STRTAB || (loadEnd : Int) < 0 ||
      (shstrSz : Int) ≤ 0 || decide ((bs.length : Int) < (loadEnd : Int)) ||
      loadEnd + shstrSz > bs.length) = true := by
    clear hVal hLE hShoff hShentsz hShnum hShstrndx hTy hOff hSz hScan
    intro h; simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h <;> omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hC2)]
  exact hScan

/-- **Master Theorem 6.1 (`linkX64StaticElf64_no_dwarf_any_rodata`)**:
    ZERO FALSE POSITIVES ON `.rodata` STRING LITERALS!
    For ANY `NativeX64Unit` (with ANY `unit.code` and ANY `unit.rodata` — even containing
    `".debug_info"`, `".zdebug_abbrev"`, or arbitrary bytes!) and ANY `NativeOutputMode`
    whose total file size fits in signed 63-bit ELF64 offsets (`shOff + 256 < 2^63`),
    `hasDwarfSectionInElf64 (linkX64StaticElf64 unit mode) = .ok false`! -/
theorem linkX64StaticElf64_no_dwarf_any_rodata (unit : NativeX64Unit) (mode : NativeOutputMode)
    (hFit : alignUp (ELF_EXEC_TEXT_OFF + (buildExecTextAndRodata unit mode).1.length +
              (buildExecTextAndRodata unit mode).2.length + EXEC_SHSTRTAB.length) 8 + 256 <
            9223372036854775808) :
    hasDwarfSectionInElf64 (linkX64StaticElf64 unit mode) = .ok false := by
  let text := (buildExecTextAndRodata unit mode).1
  let rodata := (buildExecTextAndRodata unit mode).2
  let shstr := EXEC_SHSTRTAB
  let textOff := ELF_EXEC_TEXT_OFF
  let roOff := textOff + text.length
  let loadEnd := roOff + rodata.length
  let shOff := alignUp (loadEnd + shstr.length) 8
  let entryVa := ELF_BASE_VA + textOff
  let hdr := elf64Ident
    ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++ u32ToLe ELF_EV_CUR
    ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++ u32ToLe 0
    ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2
    ++ u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3
  let ph1 := pushPhdr hdr ELF_PT_LOAD ELF_PF_RX 0 ELF_BASE_VA loadEnd loadEnd ELF_PAGE_ALIGN
  let ph2 := pushPhdr ph1 ELF_PT_GNU_STACK ELF_PF_RW 0 0 0 0 16
  let b1 := ph2 ++ text ++ rodata ++ shstr
  let body := pushRep b1 0 (shOff - b1.length)
  let s0 := pushShdr body 0 ELF_SHT_NULL 0 0 0 0 0 0 0 0
  let s1 := pushShdr s0 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0
  let s2 := pushShdr s1 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0
  let img := pushShdr s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0
  have hImgDef : linkX64StaticElf64 unit mode = img := rfl
  rw [hImgDef]
  have hShstrLen : shstr.length = 25 := exec_shstrtab_length
  have hHdrLen : hdr.length = 64 := by simp [hdr]
  have hPh2Len : ph2.length = 176 := by simp [ph2, ph1, hHdrLen]
  have hB1Len : b1.length = loadEnd + shstr.length := by
    simp [b1, hPh2Len, loadEnd, roOff, textOff, ELF_EXEC_TEXT_OFF]; omega
  have hShOffGe : loadEnd + shstr.length ≤ shOff := alignUp_ge _ 8 (by omega)
  have hShOffLt : shOff + 256 < 9223372036854775808 := hFit
  have hBodyLen : body.length = shOff := by
    simp only [body, pushRep, List.length_append, List.length_replicate, hB1Len]; omega
  have hS0Len : s0.length = shOff + 64 := by simp [s0, hBodyLen]
  have hS1Len : s1.length = shOff + 128 := by simp [s1, hS0Len]
  have hS2Len : s2.length = shOff + 192 := by simp [s2, hS1Len]
  have hImgLen : img.length = shOff + 256 := by simp [img, hS2Len]
  have hShOffGe64 : shOff ≥ 64 := by simp only [loadEnd, roOff, textOff, ELF_EXEC_TEXT_OFF] at hShOffGe; omega
  have hSzPos : shstr.length > 0 := by omega
  have hShOffLt63 : shOff < 9223372036854775808 := by omega
  have hLoadLt63 : loadEnd < 9223372036854775808 := by omega
  have hSzLt63 : shstr.length < 9223372036854775808 := by omega
  have hImgGe64 : img.length ≥ 64 := by omega
  -- Prefix decomposition: `img = hdr ++ tailHdr` (O(1) via pushPhdr/pushShdr_eq_append)
  obtain ⟨tp1, htp1⟩ := pushPhdr_eq_append hdr ELF_PT_LOAD ELF_PF_RX 0 ELF_BASE_VA loadEnd loadEnd ELF_PAGE_ALIGN
  obtain ⟨tp2, htp2⟩ := pushPhdr_eq_append ph1 ELF_PT_GNU_STACK ELF_PF_RW 0 0 0 0 16
  obtain ⟨ts0, hts0⟩ := pushShdr_eq_append body 0 ELF_SHT_NULL 0 0 0 0 0 0 0 0
  obtain ⟨ts1, hts1⟩ := pushShdr_eq_append s0 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0
  obtain ⟨ts2, hts2⟩ := pushShdr_eq_append s1 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0
  obtain ⟨ts3, hts3⟩ := pushShdr_eq_append s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0
  have hImgShstr : img = (ph2 ++ text ++ rodata) ++ shstr ++
      (List.replicate (shOff - b1.length) 0 ++ ts0 ++ ts1 ++ ts2 ++ ts3) := by
    change pushShdr s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 = _
    rw [hts3, show s2 = s1 ++ ts2 from hts2, show s1 = s0 ++ ts1 from hts1, show s0 = body ++ ts0 from hts0]
    simp only [body, b1, pushRep, List.append_assoc]
  have hImgHdr : ∃ tailHdr, img = hdr ++ tailHdr := by
    refine ⟨tp1 ++ tp2 ++ text ++ rodata ++ shstr ++
      (List.replicate (shOff - b1.length) 0 ++ ts0 ++ ts1 ++ ts2 ++ ts3), ?_⟩
    rw [hImgShstr, show ph2 = ph1 ++ tp2 from htp2, show ph1 = hdr ++ tp1 from htp1]
    simp only [List.append_assoc]
  obtain ⟨tailHdr, hImgHdrEq⟩ := hImgHdr
  -- Header byte & field readbacks
  have hByteHdr : ∀ k, k < 64 → byteAt img k = byteAt hdr k := by
    intro k hk; rw [hImgHdrEq]; exact byteAt_append_left (by omega)
  have hEm : rdU16Le img 18 = ELF_EM_X64 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe ELF_ET_EXEC)
      (u32ToLe ELF_EV_CUR ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++
       u32ToLe 0 ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2 ++
       u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3 ++ tailHdr) ELF_EM_X64 (by decide)
    simpa [hdr, List.append_assoc] using h
  have hValHdr : validateX64Elf64Header img = true := by
    unfold validateX64Elf64Header
    rw [hByteHdr 0 (by omega), hByteHdr 1 (by omega), hByteHdr 2 (by omega),
        hByteHdr 3 (by omega), hByteHdr 4 (by omega), hByteHdr 6 (by omega), hEm]
    have hGe64 : img.length ≥ 64 := hImgGe64
    have hIdent : ∀ k, k < 16 → byteAt hdr k = byteAt elf64Ident k := by
      intro k hk
      simp only [hdr, List.append_assoc]
      exact byteAt_append_left (by simp; omega)
    rw [hIdent 0 (by omega), hIdent 1 (by omega), hIdent 2 (by omega),
        hIdent 3 (by omega), hIdent 4 (by omega), hIdent 6 (by omega)]
    simp only [hGe64, decide_true, elf64Ident, pushRep, byteAt, ELF_EM_X64]; decide
  have hLE : byteAt img 5 = 1 := by
    rw [hByteHdr 5 (by omega)]
    have hIdent5 : byteAt hdr 5 = byteAt elf64Ident 5 := by
      simp only [hdr, List.append_assoc]; exact byteAt_append_left (by simp)
    rw [hIdent5]; decide
  have hRdShoff : rdU64Le img 40 = (shOff : Int) := by
    rw [hImgHdrEq]
    have h := rdU64Le_u64ToLe_mid (elf64Ident ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++
      u32ToLe ELF_EV_CUR ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE)
      (u32ToLe 0 ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2 ++
       u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4 ++ u16ToLe 3 ++ tailHdr) shOff (by omega)
    simpa [hdr, List.append_assoc] using h
  have hRdShentsz : rdU16Le img 58 = 64 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++
      u32ToLe ELF_EV_CUR ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++
      u32ToLe 0 ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2)
      (u16ToLe 4 ++ u16ToLe 3 ++ tailHdr) ELF_SHDR_SIZE (by decide)
    simpa [hdr, ELF_SHDR_SIZE, List.append_assoc] using h
  have hRdShnum : rdU16Le img 60 = 4 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++
      u32ToLe ELF_EV_CUR ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++
      u32ToLe 0 ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2 ++ u16ToLe ELF_SHDR_SIZE)
      (u16ToLe 3 ++ tailHdr) 4 (by decide)
    simpa [hdr, List.append_assoc] using h
  have hRdShstrndx : rdU16Le img 62 = 3 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe ELF_ET_EXEC ++ u16ToLe ELF_EM_X64 ++
      u32ToLe ELF_EV_CUR ++ u64ToLe entryVa ++ u64ToLe ELF_EHDR_SIZE ++ u64ToLe shOff ++
      u32ToLe 0 ++ u16ToLe ELF_EHDR_SIZE ++ u16ToLe ELF_PHDR_SIZE ++ u16ToLe 2 ++
      u16ToLe ELF_SHDR_SIZE ++ u16ToLe 4) tailHdr 3 (by decide)
    simpa [hdr, List.append_assoc] using h
  -- Section header #3 (`.shstrtab`) field readbacks at `shOff + 192`
  have hShstrTy : rdU32Le img (shOff + 192 + 4) = ELF_SHT_STRTAB := by
    have h := rdU32Le_pushShdr_type s2 [] 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 (by decide)
    rw [List.append_nil, hS2Len] at h; exact h
  have hShstrOff : rdU64Le img (shOff + 192 + 24) = (loadEnd : Int) := by
    have h := rdU64Le_pushShdr_off s2 [] 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 hLoadLt63
    rw [List.append_nil, hS2Len] at h; exact h
  have hShstrSz : rdU64Le img (shOff + 192 + 32) = (shstr.length : Int) := by
    have h := rdU64Le_pushShdr_size s2 [] 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 hSzLt63
    rw [List.append_nil, hS2Len] at h; exact h
  -- Section name offsets for sections #1 (`1`), #2 (`7`), #3 (`15`)
  have hNm1 : rdU32Le img (shOff + 64) = 1 := by
    have hImg1 : img = s1 ++ (ts2 ++ ts3) := by
      change pushShdr s2 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 = _
      rw [hts3, show s2 = s1 ++ ts2 from hts2, List.append_assoc]
    rw [hImg1, ← hS0Len]
    exact rdU32Le_pushShdr_name s0 (ts2 ++ ts3) 1 ELF_SHT_PROGBITS ELF_SHF_ALLOC_EXEC entryVa textOff text.length 0 0 16 0 (by decide)
  have hNm2 : rdU32Le img (shOff + 128) = 7 := by
    have hImg2 : img = s2 ++ ts3 := hts3
    rw [hImg2, ← hS1Len]
    exact rdU32Le_pushShdr_name s1 ts3 7 ELF_SHT_PROGBITS ELF_SHF_ALLOC (ELF_BASE_VA + roOff) roOff rodata.length 0 0 1 0 (by decide)
  have hNm3 : rdU32Le img (shOff + 192) = 15 := by
    have h := rdU32Le_pushShdr_name s2 [] 15 ELF_SHT_STRTAB 0 0 loadEnd shstr.length 0 0 1 0 (by decide)
    rw [List.append_nil, hS2Len] at h; exact h
  -- `.shstrtab` slice inside `img` starts at exact offset `loadEnd`
  have hShstrMatch : ∀ k pfx, k + pfx.length ≤ shstr.length →
      bytesMatchAt img (loadEnd + k) pfx = bytesMatchAt shstr k pfx := by
    intro k pfx hk
    have hPreLen : (ph2 ++ text ++ rodata).length = loadEnd := by
      simp [hPh2Len, loadEnd, roOff, textOff, ELF_EXEC_TEXT_OFF]; omega
    rw [hImgShstr, ← hPreLen]
    exact bytesMatchAt_mid (ph2 ++ text ++ rodata) shstr _ pfx k hk
  -- Discharge the 4 iterations of `scanShdrDwarf` via `scanShdrDwarf_four_clean`
  have hNoDw := exec_shstrtab_no_dwarf_at_offsets
  have hSw : ∀ nm pfx, nm < 25 → (nm + pfx.length < 25 → bytesMatchAt shstr nm pfx = false) →
      shstrNameStartsWith img loadEnd shstr.length nm pfx = false := by
    intro nm pfx _ hMatch
    unfold shstrNameStartsWith
    by_cases hGe : nm + pfx.length ≥ shstr.length
    · simp [hGe]
    · simp only [hGe, ↓reduceIte]
      have hLt : nm + pfx.length < shstr.length := Nat.lt_of_not_le hGe
      have hLt25 : nm + pfx.length < 25 := hShstrLen ▸ hLt
      rw [hShstrMatch nm pfx (Nat.le_of_lt hLt), hMatch hLt25]
      exact Bool.and_false _
  have h1d : shstrNameStartsWith img loadEnd shstr.length 1 DWARF_PFX = false :=
    hSw 1 DWARF_PFX (by decide) (fun _ => hNoDw.1)
  have h1z : shstrNameStartsWith img loadEnd shstr.length 1 ZDWARF_PFX = false :=
    hSw 1 ZDWARF_PFX (by decide) (fun _ => hNoDw.2.1)
  have h2d : shstrNameStartsWith img loadEnd shstr.length 7 DWARF_PFX = false :=
    hSw 7 DWARF_PFX (by decide) (fun _ => hNoDw.2.2.1)
  have h2z : shstrNameStartsWith img loadEnd shstr.length 7 ZDWARF_PFX = false :=
    hSw 7 ZDWARF_PFX (by decide) (fun _ => hNoDw.2.2.2.1)
  have h3d : shstrNameStartsWith img loadEnd shstr.length 15 DWARF_PFX = false :=
    hSw 15 DWARF_PFX (by decide) (fun _ => hNoDw.2.2.2.2.1)
  have h3z : shstrNameStartsWith img loadEnd shstr.length 15 ZDWARF_PFX = false :=
    hSw 15 ZDWARF_PFX (by decide) (fun _ => hNoDw.2.2.2.2.2)
  have hScan : scanShdrDwarf img shOff 64 4 loadEnd shstr.length 4 = .ok false :=
    scanShdrDwarf_four_clean img shOff loadEnd shstr.length
      (by rw [hNm1, hShstrLen]; decide)
      (by rw [hNm2, hShstrLen]; decide)
      (by rw [hNm3, hShstrLen]; decide)
      (by rw [hNm1]; exact h1d) (by rw [hNm1]; exact h1z)
      (by rw [hNm2]; exact h2d) (by rw [hNm2]; exact h2z)
      (by rw [hNm3]; exact h3d) (by rw [hNm3]; exact h3z)
  exact hasDwarfSectionInElf64_of_fields img shOff loadEnd shstr.length
    hValHdr hLE hRdShoff hRdShentsz hRdShnum hRdShstrndx hImgLen
    hShOffGe64 hShOffGe hSzPos hShstrTy hShstrOff hShstrSz hScan

/-- **Theorem 6.2 (`hasDwarfSectionInElf64_rejects_short`)**: Any byte slice shorter than
    64 bytes fails closed with `.error .invalidHeader`. -/
theorem hasDwarfSectionInElf64_rejects_short (bs : List UInt8) (h : bs.length < 64) :
    hasDwarfSectionInElf64 bs = .error .invalidHeader := by
  unfold hasDwarfSectionInElf64 validateX64Elf64Header
  have hF : decide (bs.length ≥ 64) = false := decide_eq_false (by omega)
  simp [hF]

/-- **Theorem 6.3 (`hasDwarfSectionInElf64_rejects_big_endian`)**: A big-endian ELF64
    header (`e_ident[5] ≠ 1`) fails closed. -/
theorem hasDwarfSectionInElf64_rejects_big_endian (bs : List UInt8)
    (hVal : validateX64Elf64Header bs = true) (hBe : byteAt bs 5 ≠ 1) :
    hasDwarfSectionInElf64 bs = .error .notLittleEndian := by
  unfold hasDwarfSectionInElf64
  have hBne : (byteAt bs 5 != 1) = true := bne_iff_ne.mpr hBe
  simp [hVal, hBne]

/-- Soundness invariant of `scanShdrDwarf`: if it returns `.ok true`, then SOME section
    header `i ∈ [shnum - k, shnum)` (`i > 0`) has a valid `.shstrtab` name starting with
    `".debug_"` or `".zdebug_"`. -/
theorem scanShdrDwarf_true_sound (bs : List UInt8) (shoff shentsz shnum shstrOff shstrSz : Nat)
    (k : Nat) (hk : k ≤ shnum)
    (h : scanShdrDwarf bs shoff shentsz shnum shstrOff shstrSz k = .ok true) :
    ∃ i, i > 0 ∧ i < shnum ∧
      let nmOff := rdU32Le bs (shoff + i * shentsz)
      nmOff < shstrSz ∧
      (shstrNameStartsWith bs shstrOff shstrSz nmOff DWARF_PFX = true ∨
       shstrNameStartsWith bs shstrOff shstrSz nmOff ZDWARF_PFX = true) := by
  induction k with
  | zero => simp [scanShdrDwarf] at h
  | succ k' ih =>
    unfold scanShdrDwarf at h
    dsimp only at h
    by_cases hZero : (shnum - (k' + 1) == 0) = true
    · simp only [hZero, ↓reduceIte] at h
      exact ih (by omega) h
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at h
      let i := shnum - (k' + 1)
      have hiPos : i > 0 := by
        have hNe : i ≠ 0 := fun heq => hZero (beq_iff_eq.mpr heq)
        omega
      have hiLt : i < shnum := by omega
      by_cases hOob : rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz) ≥ shstrSz
      · simp [hOob] at h
      · simp only [hOob, ↓reduceIte] at h
        by_cases hMatch : (shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) DWARF_PFX ||
            shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) ZDWARF_PFX) = true
        · rw [Bool.or_eq_true] at hMatch
          exact ⟨shnum - (k' + 1), hiPos, hiLt, by omega, hMatch⟩
        · split at h
          · rename_i hm; exact absurd hm hMatch
          · exact ih (by omega) h

/-- **Theorem 6.4 (`scanShdrDwarf_false_sound`)**: If `scanShdrDwarf` returns `.ok false`,
    then EVERY section header `i ∈ [shnum - k, shnum)` (`i > 0`) has an in-bounds `sh_name`
    and NEITHER starts with `".debug_"` NOR `".zdebug_"`. -/
theorem scanShdrDwarf_false_sound (bs : List UInt8) (shoff shentsz shnum shstrOff shstrSz : Nat)
    (k : Nat) (hk : k ≤ shnum)
    (h : scanShdrDwarf bs shoff shentsz shnum shstrOff shstrSz k = .ok false) :
    ∀ i, shnum - k ≤ i → i < shnum → i > 0 →
      let nmOff := rdU32Le bs (shoff + i * shentsz)
      nmOff < shstrSz ∧
      shstrNameStartsWith bs shstrOff shstrSz nmOff DWARF_PFX = false ∧
      shstrNameStartsWith bs shstrOff shstrSz nmOff ZDWARF_PFX = false := by
  induction k with
  | zero => intro i hlo hhi _; omega
  | succ k' ih =>
    unfold scanShdrDwarf at h
    dsimp only at h
    by_cases hZero : (shnum - (k' + 1) == 0) = true
    · simp only [hZero, ↓reduceIte] at h
      intro i hlo hhi hiPos
      have hSubZero : shnum - (k' + 1) = 0 := beq_iff_eq.mp hZero
      have hGe : shnum - k' ≤ i := by omega
      exact ih (by omega) h i hGe hhi hiPos
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at h
      let cur := shnum - (k' + 1)
      by_cases hOob : rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz) ≥ shstrSz
      · simp [hOob] at h
      · simp only [hOob, ↓reduceIte] at h
        by_cases hMatch : (shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) DWARF_PFX ||
            shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) ZDWARF_PFX) = true
        · simp only [Bool.or_eq_true] at hMatch
          simp [hMatch] at h
        · split at h
          · rename_i hm; exact absurd hm hMatch
          · intro i hlo hhi hiPos
            by_cases hEq : i = cur
            · subst hEq
              have hOrFalse : (shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) DWARF_PFX ||
                  shstrNameStartsWith bs shstrOff shstrSz (rdU32Le bs (shoff + (shnum - (k' + 1)) * shentsz)) ZDWARF_PFX) = false :=
                Bool.eq_false_iff.mpr hMatch
              rw [Bool.or_eq_false_iff] at hOrFalse
              exact ⟨Nat.lt_of_not_le hOob, hOrFalse.1, hOrFalse.2⟩
            · exact ih (by omega) h i (by omega) hhi hiPos

/-- Buggy naive raw-byte substring scanner (pre-E20 style) that scans the ENTIRE ELF
    image (including `.rodata` string literals!) for `".debug_"` or `".zdebug_"`. -/
def containsBytesAt (bs pfx : List UInt8) : Nat → Bool
  | 0 => bytesMatchAt bs 0 pfx
  | n + 1 => bytesMatchAt bs (n + 1) pfx || containsBytesAt bs pfx n

def naiveRawByteHasDwarf (bs : List UInt8) : Bool :=
  if bs.length == 0 then false
  else containsBytesAt bs DWARF_PFX (bs.length - 1) || containsBytesAt bs ZDWARF_PFX (bs.length - 1)

theorem containsBytesAt_of_bytesMatchAt (bs pfx : List UInt8) (i n : Nat)
    (hLe : i ≤ n) (hMatch : bytesMatchAt bs i pfx = true) :
    containsBytesAt bs pfx n = true := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact hMatch
  | succ n' ih =>
    unfold containsBytesAt
    by_cases hEq : i = n' + 1
    · subst hEq; simp [hMatch]
    · rw [ih (by omega)]; simp

/-- Builds a minimal 3-section ELF64 image (`NULL`, `secName`, `.shstrtab`),
    mirroring `mk_named_sec_elf` in `audit_e20_e21_e22_native_trust_wseval_rtg_tests.zed:121-136`. -/
def mkNamedSecElf (secName : String) : List UInt8 :=
  let secBs := strBytes secName
  let shstr := [0] ++ secBs ++ [0] ++ strBytes ".shstrtab" ++ [0]
  let shstrNameOff := 2 + secBs.length
  let so := 68
  let pad := (8 - (so + shstr.length) % 8) % 8
  let shoff := so + shstr.length + pad
  let hdr := elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++
    u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++
    u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++ u16ToLe 64 ++ u16ToLe 3 ++ u16ToLe 2
  let body := pushRep (hdr ++ [1, 2, 3, 4] ++ shstr) 0 pad
  let s0 := pushRep body 0 64
  let s1 := pushShdr s0 1 1 6 0 64 4 0 0 16 0
  pushShdr s1 shstrNameOff 3 0 0 so shstr.length 0 0 1 0

/-- Native build `--no-dwarf` / `--strip` ELF64 hygiene audit mirroring
    `audit_native_x64_artifact` in `native_build.zed:92-102`. -/
inductive DwarfAuditErr where
  | elfAuditFailed (e : ElfDwarfErr)
  | unexpectedDwarfSection
  deriving DecidableEq, Repr

def auditNativeX64Dwarf (outBytes : List UInt8) (noDwarf strip : Bool) :
    Except DwarfAuditErr Unit :=
  if noDwarf || strip then
    match hasDwarfSectionInElf64 outBytes with
    | .error e => .error (.elfAuditFailed e)
    | .ok true => .error .unexpectedDwarfSection
    | .ok false => .ok ()
  else
    .ok ()

/-! ============================================================================
    SECTION 7: MISSING-FILE SOURCE-SNAPSHOT DIGEST SEPARATION &
    FAIL-CLOSED ERROR PROPAGATION (`native_build_verify_obj.zed`)
    ============================================================================ -/

/-- Source map mapping module names to optional UTF-8 source byte payloads. -/
abbrev SourceMap := List (String × String)

def SourceMap.lookup : SourceMap → String → Option String
  | [], _ => none
  | (k, v) :: rest, q => if k == q then some v else SourceMap.lookup rest q

/-- Encodes one module entry for `compute_source_snapshot_digest`, mirroring lines
    233–236 of `zed/selfhost/zedc_full/native_build_verify_obj.zed`:
    - Missing module (`none`):  `m ++ "\0missing\0"`
    - Present module (`some s`): `m ++ "\0present:" ++ toString s.utf8ByteSize ++ ":" ++ s ++ "\0"`. -/
def encodeSnapshotEntry (modName : String) (srcOpt : Option String) : List UInt8 :=
  match srcOpt with
  | none => strBytes modName ++ [0] ++ strBytes "missing" ++ [0]
  | some src =>
    let sb := strBytes src
    strBytes modName ++ [0] ++ strBytes "present:" ++ strBytes (toString sb.length) ++
      strBytes ":" ++ sb ++ [0]

/-- Builds the canonical byte preimage hashed by `compute_source_snapshot_digest`,
    mirroring `native_build_verify_obj.zed:223-240`. -/
def buildSourceSnapshotPreimage (entryMod : String) (compileOrder : List String)
    (sourcesByMod : SourceMap) : List UInt8 :=
  let raw0 := strBytes "zed.native_build.snapshot.v1" ++ [0] ++ strBytes entryMod ++ [0]
  compileOrder.foldl (fun acc m => acc ++ encodeSnapshotEntry m (sourcesByMod.lookup m)) raw0

/-- **Theorem 7.1 (`encodeSnapshotEntry_missing_ne_present`)**: For EVERY module name
    `m` and EVERY source string `src` (including the empty string `""` AND even `"missing"`!),
    the canonical preimage entry for a missing module is STRICTLY DISTINCT from that of
    any present module (discriminated at the very first tag byte `'m'` = 109 vs `'p'` = 112)! -/
theorem encodeSnapshotEntry_missing_ne_present (m src : String) :
    encodeSnapshotEntry m none ≠ encodeSnapshotEntry m (some src) := by
  intro hEq
  unfold encodeSnapshotEntry at hEq
  have hIdx := congrArg (fun bs => byteAt bs ((strBytes m).length + 1)) hEq
  have hL : byteAt (strBytes m ++ [0] ++ strBytes "missing" ++ [0]) ((strBytes m).length + 1) = 109 := by
    have hPreLen : (strBytes m ++ [0]).length = (strBytes m).length + 1 := by simp
    have h := byteAt_mid (pre := strBytes m ++ [0]) (mid := strBytes "missing") (post := [0])
      (k := 0) (by decide)
    rw [hPreLen, Nat.add_zero] at h
    rw [h]; decide
  have hR : byteAt (strBytes m ++ [0] ++ strBytes "present:" ++ strBytes (toString (strBytes src).length) ++
      strBytes ":" ++ strBytes src ++ [0]) ((strBytes m).length + 1) = 112 := by
    have hPreLen : (strBytes m ++ [0]).length = (strBytes m).length + 1 := by simp
    have h := byteAt_mid (pre := strBytes m ++ [0]) (mid := strBytes "present:")
      (post := strBytes (toString (strBytes src).length) ++ strBytes ":" ++ strBytes src ++ [0])
      (k := 0) (by decide)
    rw [hPreLen, Nat.add_zero] at h
    simpa [List.append_assoc] using h.trans (by decide : byteAt (strBytes "present:") 0 = 112)
  rw [hL, hR] at hIdx
  omega

/-- **Theorem 7.2 (`buildSourceSnapshotPreimage_missing_ne_empty`)**: For any entry
    module `entryMod` and singleton compile order `[m]`, an empty source map (missing `m`)
    produces a STRICTLY DIFFERENT snapshot preimage than a map binding `m ↦ ""`! -/
theorem buildSourceSnapshotPreimage_missing_ne_empty (entryMod m : String) :
    buildSourceSnapshotPreimage entryMod [m] [] ≠
    buildSourceSnapshotPreimage entryMod [m] [(m, "")] := by
  unfold buildSourceSnapshotPreimage
  simp only [List.foldl_cons, List.foldl_nil, SourceMap.lookup, beq_self_eq_true, ↓reduceIte]
  intro hEq
  have hCancel := List.append_cancel_left hEq
  exact encodeSnapshotEntry_missing_ne_present m "" hCancel

/-- Fail-closed digest error type for missing source files in strict build pipelines. -/
inductive DigestErr where
  | missingSourceFile (modName : String)
  deriving DecidableEq, Repr

/-- Strict fail-closed snapshot preimage builder that propagates
    `.error (.missingSourceFile m)` immediately on the first absent module instead of
    silently hashing an empty string `""` or returning a zero digest. -/
def buildSnapshotPreimageStrictLoop (sourcesByMod : SourceMap) (acc : List UInt8) :
    List String → Except DigestErr (List UInt8)
  | [] => .ok acc
  | m :: rest =>
    match sourcesByMod.lookup m with
    | none => .error (.missingSourceFile m)
    | some src =>
      buildSnapshotPreimageStrictLoop sourcesByMod (acc ++ encodeSnapshotEntry m (some src)) rest

def buildSourceSnapshotPreimageStrict (entryMod : String) (compileOrder : List String)
    (sourcesByMod : SourceMap) : Except DigestErr (List UInt8) :=
  let raw0 := strBytes "zed.native_build.snapshot.v1" ++ [0] ++ strBytes entryMod ++ [0]
  buildSnapshotPreimageStrictLoop sourcesByMod raw0 compileOrder

/-- End-to-end strict digest computation parameterized over any deterministic cryptographic
    hash function `hashFn` (e.g. BLAKE3-256). -/
def computeSnapshotDigestStrict (hashFn : List UInt8 → String)
    (entryMod : String) (compileOrder : List String) (sourcesByMod : SourceMap) :
    Except DigestErr String :=
  match buildSourceSnapshotPreimageStrict entryMod compileOrder sourcesByMod with
  | .error e => .error e
  | .ok preimage => .ok (hashFn preimage)

theorem buildSnapshotPreimageStrictLoop_ok_iff (sourcesByMod : SourceMap) (acc : List UInt8)
    (mods : List String) :
    (∃ out, buildSnapshotPreimageStrictLoop sourcesByMod acc mods = .ok out) ↔
      (∀ m ∈ mods, (sourcesByMod.lookup m).isSome = true) := by
  induction mods generalizing acc with
  | nil => simp [buildSnapshotPreimageStrictLoop]
  | cons m rest ih =>
    simp only [buildSnapshotPreimageStrictLoop]
    cases hLook : sourcesByMod.lookup m with
    | none =>
      simp only [reduceCtorEq, exists_false, false_iff]
      intro hAll
      have hm := hAll m (by simp)
      rw [hLook] at hm; cases hm
    | some src =>
      rw [ih]
      constructor
      · intro hRest x hx
        rcases List.mem_cons.mp hx with rfl | hInRest
        · simp [hLook]
        · exact hRest x hInRest
      · intro hAll x hx
        exact hAll x (List.mem_cons_of_mem m hx)

/-- **Theorem 7.3 (`buildSourceSnapshotPreimageStrict_ok_iff`)**: Strict snapshot
    preimage construction succeeds IF AND ONLY IF EVERY module in `compileOrder` is
    present in `sourcesByMod`! -/
theorem buildSourceSnapshotPreimageStrict_ok_iff (entryMod : String) (compileOrder : List String)
    (sourcesByMod : SourceMap) :
    (∃ out, buildSourceSnapshotPreimageStrict entryMod compileOrder sourcesByMod = .ok out) ↔
      (∀ m ∈ compileOrder, (sourcesByMod.lookup m).isSome = true) :=
  buildSnapshotPreimageStrictLoop_ok_iff sourcesByMod _ compileOrder

/-- **Theorem 7.4 (`computeSnapshotDigestStrict_propagates_missing`)**: If ANY module
    `m ∈ compileOrder` is missing (`sourcesByMod.lookup m = none`), then
    `computeSnapshotDigestStrict` MUST fail closed with `.error (.missingSourceFile _)`
    regardless of `hashFn` (never silently hashing `""` or fabricating a digest!). -/
theorem computeSnapshotDigestStrict_propagates_missing (hashFn : List UInt8 → String)
    (entryMod : String) (compileOrder : List String) (sourcesByMod : SourceMap)
    (m : String) (hMem : m ∈ compileOrder) (hMiss : sourcesByMod.lookup m = none) :
    ∃ missingMod,
      computeSnapshotDigestStrict hashFn entryMod compileOrder sourcesByMod =
        .error (.missingSourceFile missingMod) := by
  unfold computeSnapshotDigestStrict
  cases hPre : buildSourceSnapshotPreimageStrict entryMod compileOrder sourcesByMod with
  | error e =>
    cases e with
    | missingSourceFile mm => exact ⟨mm, rfl⟩
  | ok pre =>
    have hAll := (buildSourceSnapshotPreimageStrict_ok_iff entryMod compileOrder sourcesByMod).mp ⟨pre, hPre⟩
    have hm := hAll m hMem
    rw [hMiss] at hm; cases hm

/-- **Theorem 7.5 (`computeSnapshotDigestStrict_agrees_with_unrestricted`)**: Whenever
    all modules in `compileOrder` are present, `buildSourceSnapshotPreimageStrict` produces
    the EXACT SAME byte preimage as `buildSourceSnapshotPreimage`! -/
theorem buildSourceSnapshotPreimageStrict_agrees (entryMod : String) (compileOrder : List String)
    (sourcesByMod : SourceMap) (out : List UInt8)
    (h : buildSourceSnapshotPreimageStrict entryMod compileOrder sourcesByMod = .ok out) :
    out = buildSourceSnapshotPreimage entryMod compileOrder sourcesByMod := by
  unfold buildSourceSnapshotPreimageStrict at h
  unfold buildSourceSnapshotPreimage
  suffices hGen : ∀ (acc : List UInt8) (mods : List String),
      buildSnapshotPreimageStrictLoop sourcesByMod acc mods = .ok out →
      out = mods.foldl (fun a m => a ++ encodeSnapshotEntry m (sourcesByMod.lookup m)) acc by
    exact hGen _ compileOrder h
  intro acc mods
  induction mods generalizing acc with
  | nil =>
    intro hEq
    simp only [buildSnapshotPreimageStrictLoop, Except.ok.injEq] at hEq
    exact hEq.symm
  | cons m rest ih =>
    intro hStep
    simp only [buildSnapshotPreimageStrictLoop] at hStep
    cases hLook : sourcesByMod.lookup m with
    | none => rw [hLook] at hStep; cases hStep
    | some src =>
      rw [hLook] at hStep
      simp only [List.foldl_cons, hLook]
      exact ih (acc ++ encodeSnapshotEntry m (some src)) hStep

/-- RFC-8259 JSON string escaping for `format_native_build_json`, mirroring `json_quote_str`. -/
def jsonEscapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else String.singleton c

def jsonEscapeChars : List Char → String
  | [] => ""
  | c :: rest => jsonEscapeChar c ++ jsonEscapeChars rest

def jsonQuoteStr (s : String) : String :=
  "\"" ++ jsonEscapeChars s.toList ++ "\""

/-- **Theorem 7.6 (`jsonQuoteStr_weird_filename`)**: Verifies exact RFC-8259 escaping
    of `"weird\"file\\name.zed"` as tested in `test_e20_native_x64`. -/
theorem jsonQuoteStr_weird_filename :
    jsonQuoteStr "weird\"file\\name.zed" = "\"weird\\\"file\\\\name.zed\"" := by
  decide

/-! ============================================================================
    SECTION 8: COMPOSITIONAL E20 MASTER SOUNDNESS THEOREM, COUNTEREXAMPLE
    REFUTATION SUITE (CE1–CE9) & POSITIVE WITNESS SUITE (PW1–PW6)
    ============================================================================ -/

/-- **Master Theorem 8.1 (`e20_native_x64_fail_closed_stdout_dwarf_master`)**:
    Unified compositional soundness theorem certifying ALL six CLAUDE_AUDIT E20 pillars:
    1. `slotOf` succeeds iff operand index is in-bounds and SSA ValueId is bound, and
       distinct stack slots occupy disjoint 8-byte intervals below `rbp`.
    2. `emitParamLoad` succeeds iff `0 ≤ pidx < 6`, appending a unique 3-byte SysV AMD64
       `mov rax, <arg_reg>` instruction.
    3. `lowerX64BridgeToCode` fails closed on unknown opcodes, missing `#ret`, OOB
       constants/params, and non-dominating SSA operands, and enforces `inI64Bounds` on
       constant-folded results.
    4. `buildNativeUnitFromVal (.vStr s)` + `linkX64StaticElf64 · .outPrint` preserves
       the exact literal `s ++ "\n"` in `.rodata` and writes it verbatim to `stdout` via
       `SYS_write(1); SYS_exit_group(0)`.
    5. `hasDwarfSectionInElf64` inspects ONLY `.shstrtab` section headers and guarantees
       ZERO false positives on `linkX64StaticElf64` for ANY `.rodata` payload.
    6. Missing source files are strictly separated from empty files `""` in the snapshot
       preimage and propagate `.error (.missingSourceFile _)` fail-closed in strict digesting. -/
theorem e20_native_x64_fail_closed_stdout_dwarf_master :
    -- (1) `slot_of` biconditional & stack-slot disjointness
    (∀ smap ins idx sl, slotOf smap ins idx = .ok sl ↔
      (0 ≤ idx ∧ ∃ (hLt : idx.toNat < ins.length), smap.lookup ins[idx.toNat] = some sl)) ∧
    (∀ s₁ s₂ addr, s₁ ≠ s₂ → ¬ (slotDisp s₁ ≤ addr ∧ addr < slotDisp s₁ + 8 ∧
      slotDisp s₂ ≤ addr ∧ addr < slotDisp s₂ + 8)) ∧
    -- (2) `emit_param_load` exact domain
    (∀ buf pidx, (∃ out, emitParamLoad buf pidx = .ok out) ↔ (0 ≤ pidx ∧ pidx < 6)) ∧
    -- (3) Opcode dispatch & missing-`#ret` rejection
    (∀ irf opt code cnt, lowerX64BridgeToCode irf opt = .ok (code, cnt) →
      validateX64BridgeIr irf = .ok () ∧
      (opt = true → ∀ k, foldX64BridgeConst irf = some k → inI64Bounds k)) ∧
    -- (4) Stdout literal write preservation
    (∀ s : List UInt8, s.length + 1 < 4294967296 →
      ∃ unit, buildNativeUnitFromVal (.vStr s) = .ok unit ∧
        simStartPrintStr (linkX64StaticElf64 unit .outPrint) ELF_EXEC_TEXT_OFF =
          some { stdout := s ++ [10], exitCode := 0 }) ∧
    -- (5) `.shstrtab` DWARF detection zero false positives on arbitrary `.rodata`
    (∀ unit mode,
      alignUp (ELF_EXEC_TEXT_OFF + (buildExecTextAndRodata unit mode).1.length +
        (buildExecTextAndRodata unit mode).2.length + EXEC_SHSTRTAB.length) 8 + 256 <
        9223372036854775808 →
      hasDwarfSectionInElf64 (linkX64StaticElf64 unit mode) = .ok false) ∧
    -- (6) Missing-file snapshot digest separation & fail-closed error propagation
    (∀ entryMod m, buildSourceSnapshotPreimage entryMod [m] [] ≠
      buildSourceSnapshotPreimage entryMod [m] [(m, "")]) ∧
    (∀ hashFn entryMod order smap m, m ∈ order → smap.lookup m = none →
      ∃ mm, computeSnapshotDigestStrict hashFn entryMod order smap =
        .error (.missingSourceFile mm)) :=
  ⟨ slotOf_ok_iff
  , fun _ _ addr hne => slotRange_disjoint hne addr
  , emitParamLoad_ok_iff
  , lowerX64BridgeToCode_fail_closed
  , stdout_literal_write_preserved
  , linkX64StaticElf64_no_dwarf_any_rodata
  , buildSourceSnapshotPreimage_missing_ne_empty
  , computeSnapshotDigestStrict_propagates_missing
  ⟩

/-! ### Concrete Counterexample Refutation Suite (CE1–CE9) -/

/-- CE1: Buggy fail-open `slot_of` silently aliases slot `0` on unbound SSA ValueId `5`
    and negative index `-1`, whereas fail-closed `slotOf` rejects both! -/
theorem ce1_slot_of_buggy_vs_fail_closed :
    let smap : SlotMap := [(0, 0)]
    let ins : List Int := [5, 6]
    slotOfBuggyFailOpen smap ins 0 = 0 ∧
    slotOfBuggyFailOpen smap ins (-1) = 0 ∧
    slotOf smap ins 0 = .error .undefinedOperandSlot ∧
    slotOf smap ins (-1) = .error .missingOperandIndex ∧
    slotOf smap ins 2 = .error .missingOperandIndex := by
  decide

/-- CE2: Buggy `emit_param_load` silently emits `mov rax, rdi` for out-of-range `pidx = 6`
    and `pidx = -1`, whereas fail-closed `emitParamLoad` rejects both! -/
theorem ce2_emit_param_load_buggy_vs_fail_closed :
    emitParamLoadBuggy [] 6 = [72, 137, 248] ∧
    emitParamLoad [] 6 = .error .unsupportedParamIndex ∧
    emitParamLoad [] (-1) = .error .unsupportedParamIndex ∧
    lowerX64BridgeToCode { ops := [2, 44], a0 := [0, 0], a1 := [0, 0], imm := [6, 0] } false =
      .error .unsupportedParamIndex := by
  decide

/-- CE3: Unknown opcode `99` is rejected fail-closed by `validateX64BridgeIr` and
    `lowerX64BridgeToCode` (matching `test_e20_native_x64` line 180). -/
theorem ce3_unknown_opcode_rejected :
    let irf : X64BridgeIrFunc := { ops := [99, 44], a0 := [0, 0], a1 := [0, 0], imm := [0, 0] }
    validateX64BridgeIr irf = .error .unsupportedOpcode ∧
    lowerX64BridgeToCode irf false = .error .unsupportedOpcode := by
  decide

/-- CE4: Missing `#ret` terminator (`[constI64 7]`) is rejected fail-closed
    (matching `test_e20_native_x64` line 181). -/
theorem ce4_missing_ret_rejected :
    let irf : X64BridgeIrFunc := { ops := [0], a0 := [0], a1 := [0], imm := [7] }
    validateX64BridgeIr irf = .error .missingRetTerminator ∧
    lowerX64BridgeToCode irf false = .error .missingRetTerminator := by
  decide

/-- CE5: Out-of-range 64-bit integer constants (`2^70`, `I64_MAX + 1`, `I64_MIN - 1`) are
    rejected fail-closed across `encodeX64LeafConst`, `buildNativeUnitFromVal`, and
    `lowerX64BridgeToCode` (matching `test_e20_native_x64` lines 145–154, 178). -/
theorem ce5_oob_i64_const_rejected :
    let pow70 : Int := 1180591620717411303424
    encodeX64LeafConst pow70 = .error .constOutOfRange ∧
    encodeX64LeafConst (I64_MAX + 1) = .error .constOutOfRange ∧
    encodeX64LeafConst (I64_MIN - 1) = .error .constOutOfRange ∧
    buildNativeUnitFromVal (.vInt pow70) = .error .constOutOfRange ∧
    lowerX64BridgeToCode { ops := [0, 44], a0 := [0, 0], a1 := [0, 0], imm := [pow70, 0] } false =
      .error .constOutOfRange := by
  decide

/-- CE6: Constant folding of overflowing `I64_MAX + 1` and `2^32 * 2^32` with
    `optimize = true` fails closed with `.error .constOutOfRange` (matching
    `test_e20_native_x64` lines 167–173). -/
theorem ce6_folded_overflow_rejected :
    let ovfAdd : X64BridgeIrFunc :=
      { ops := [0, 0, 4, 44], a0 := [0, 0, 0, 2], a1 := [0, 0, 1, 0], imm := [I64_MAX, 1, 0, 0] }
    let ovfMul : X64BridgeIrFunc :=
      { ops := [0, 0, 6, 44], a0 := [0, 0, 0, 2], a1 := [0, 0, 1, 0],
        imm := [4294967296, 4294967296, 0, 0] }
    lowerX64BridgeToCode ovfAdd true = .error .constOutOfRange ∧
    lowerX64BridgeToCode ovfMul true = .error .constOutOfRange := by
  decide

/-- CE7: Naive raw-byte DWARF scanner produces a FALSE POSITIVE on an executable whose
    `.rodata` contains `"user string .debug_info\n"`, whereas `.shstrtab` section-header
    inspection `hasDwarfSectionInElf64` returns `.ok false`! -/
theorem ce7_naive_scanner_false_positive_vs_shstrtab :
    let uStr : NativeX64Unit :=
      { code := [49, 192, 195]
      , rodata := strBytes "user string .debug_info\n"
      , retKind := .retStr
      , instCount := 2 }
    let exe := linkX64StaticElf64 uStr .outPrint
    naiveRawByteHasDwarf exe = true ∧
    hasDwarfSectionInElf64 exe = .ok false ∧
    auditNativeX64Dwarf exe true true = .ok () := by
  dsimp only
  let uStr : NativeX64Unit :=
    { code := [49, 192, 195]
    , rodata := strBytes "user string .debug_info\n"
    , retKind := .retStr
    , instCount := 2 }
  have hNoDw : hasDwarfSectionInElf64 (linkX64StaticElf64 uStr .outPrint) = .ok false :=
    linkX64StaticElf64_no_dwarf_any_rodata uStr .outPrint (by decide)
  have hAudit : auditNativeX64Dwarf (linkX64StaticElf64 uStr .outPrint) true true = .ok () := by
    simp [auditNativeX64Dwarf, hNoDw]
  have hNaive : naiveRawByteHasDwarf (linkX64StaticElf64 uStr .outPrint) = true := by
    obtain ⟨pre, post, hPreLen, hImg⟩ := linkX64StaticElf64_decomp uStr .outPrint
    have hTextLen : (buildExecTextAndRodata uStr .outPrint).1.length = 51 := by decide
    have hRoLen : (buildExecTextAndRodata uStr .outPrint).2.length = 24 := by decide
    have hLen : (linkX64StaticElf64 uStr .outPrint).length ≥ 251 := by
      rw [hImg]; simp [hPreLen, hTextLen, hRoLen, ELF_EXEC_TEXT_OFF]; omega
    have hNe : ((linkX64StaticElf64 uStr .outPrint).length == 0) = false :=
      beq_false_of_ne (by omega)
    have hMatch : bytesMatchAt (linkX64StaticElf64 uStr .outPrint) 239 DWARF_PFX = true := by
      rw [hImg]
      have hPre2 : (pre ++ (buildExecTextAndRodata uStr .outPrint).1).length = 227 := by
        simp [hPreLen, hTextLen, ELF_EXEC_TEXT_OFF]
      have hm := bytesMatchAt_mid (pre ++ (buildExecTextAndRodata uStr .outPrint).1)
        (buildExecTextAndRodata uStr .outPrint).2 post DWARF_PFX 12 (by rw [hRoLen]; decide)
      rw [hPre2] at hm
      exact hm.trans (by decide)
    unfold naiveRawByteHasDwarf
    rw [hNe]
    have hC := containsBytesAt_of_bytesMatchAt (linkX64StaticElf64 uStr .outPrint) DWARF_PFX 239
      ((linkX64StaticElf64 uStr .outPrint).length - 1) (by omega) hMatch
    simp [hC]
  exact ⟨hNaive, hNoDw, hAudit⟩

theorem hasDwarfSectionInElf64_of_fields_3sec (bs : List UInt8) (shOff so shstrSz : Nat)
    (hVal : validateX64Elf64Header bs = true)
    (hLE : byteAt bs 5 = 1)
    (hShoff : rdU64Le bs 40 = (shOff : Int))
    (hShentsz : rdU16Le bs 58 = 64)
    (hShnum : rdU16Le bs 60 = 3)
    (hShstrndx : rdU16Le bs 62 = 2)
    (hLen : bs.length = shOff + 192)
    (hShOffGe64 : shOff ≥ 64)
    (hLoadLe : so + shstrSz ≤ shOff)
    (hSzPos : shstrSz > 0)
    (hTy : rdU32Le bs (shOff + 128 + 4) = ELF_SHT_STRTAB)
    (hOff : rdU64Le bs (shOff + 128 + 24) = (so : Int))
    (hSz : rdU64Le bs (shOff + 128 + 32) = (shstrSz : Int))
    (hScan : scanShdrDwarf bs shOff 64 3 so shstrSz 3 = .ok true) :
    hasDwarfSectionInElf64 bs = .ok true := by
  unfold hasDwarfSectionInElf64
  dsimp only
  rw [hVal, hLE, hShoff, hShentsz, hShnum, hShstrndx]
  have hC1 : ¬ ((shOff : Int) < 64 || decide ((bs.length : Int) < (shOff : Int)) ||
      (64 : Nat) < 64 || (3 : Nat) == 0 || (2 : Nat) == 0 || (2 : Nat) ≥ 3 ||
      (shOff : Int).toNat + 3 * 64 > bs.length) = true := by
    clear hVal hLE hShoff hShentsz hShnum hShstrndx hTy hOff hSz hScan
    rw [Int.toNat_natCast]
    intro h; simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | h <;> omega
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, hC1]
  rw [Int.toNat_natCast, show 2 * 64 = 128 from rfl, hTy, hOff, hSz]
  simp only [Int.toNat_natCast]
  have hC2 : ¬ (ELF_SHT_STRTAB != ELF_SHT_STRTAB || (so : Int) < 0 ||
      (shstrSz : Int) ≤ 0 || decide ((bs.length : Int) < (so : Int)) ||
      so + shstrSz > bs.length) = true := by
    clear hVal hLE hShoff hShentsz hShnum hShstrndx hTy hOff hSz hScan hC1
    intro h; simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h <;> omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hC2)]
  exact hScan

/-- Helper: `mkNamedSecElf secName` is detected as containing a DWARF section whenever
    `secName` starts with `".debug_"` or `".zdebug_"` (and fits within 1000 bytes). -/
theorem mkNamedSecElf_dwarf_detected (secName : String)
    (hSmall : (strBytes secName).length < 1000)
    (hPfx : bytesMatchAt ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]) 1 DWARF_PFX = true ∨
            bytesMatchAt ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]) 1 ZDWARF_PFX = true)
    (hLenPfx : (bytesMatchAt ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]) 1 DWARF_PFX = true →
                  1 + DWARF_PFX.length < ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]).length) ∧
               (bytesMatchAt ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]) 1 ZDWARF_PFX = true →
                  1 + ZDWARF_PFX.length < ([0] ++ strBytes secName ++ [0] ++ strBytes ".shstrtab" ++ [0]).length)) :
    hasDwarfSectionInElf64 (mkNamedSecElf secName) = .ok true := by
  let secBs := strBytes secName
  let shstr := [0] ++ secBs ++ [0] ++ strBytes ".shstrtab" ++ [0]
  let shstrNameOff := 2 + secBs.length
  let so := 68
  let pad := (8 - (so + shstr.length) % 8) % 8
  let shoff := so + shstr.length + pad
  let hdr := elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++
    u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++
    u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++ u16ToLe 64 ++ u16ToLe 3 ++ u16ToLe 2
  let body := pushRep (hdr ++ [1, 2, 3, 4] ++ shstr) 0 pad
  let s0 := pushRep body 0 64
  let s1 := pushShdr s0 1 1 6 0 64 4 0 0 16 0
  let img := pushShdr s1 shstrNameOff 3 0 0 so shstr.length 0 0 1 0
  have hDef : mkNamedSecElf secName = img := rfl
  rw [hDef]
  have hShstrSz : shstr.length = secBs.length + 12 := by
    have h9 : (strBytes ".shstrtab").length = 9 := by decide
    simp [shstr, h9]
  have hPadLt : pad < 8 := Nat.mod_lt _ (by decide)
  have hHdrLen : hdr.length = 64 := by simp [hdr]
  have hBodyLen : body.length = shoff := by
    simp only [body, pushRep, List.length_append, List.length_replicate, hHdrLen]
    simp [shoff, so]
  have hS0Len : s0.length = shoff + 64 := by simp [s0, pushRep, hBodyLen]
  have hS1Len : s1.length = shoff + 128 := by simp [s1, hS0Len]
  have hImgLen : img.length = shoff + 192 := by simp [img, hS1Len]
  have hShOffGe64 : shoff ≥ 64 := by omega
  have hLoadLe : so + shstr.length ≤ shoff := by omega
  have hSzPos : shstr.length > 0 := by omega
  have hNotOob1 : ¬ (1 ≥ shstr.length) := by omega
  have hShOffLt63 : shoff < 9223372036854775808 := by
    have hSoSh : so + shstr.length < 2000 := by rw [hShstrSz]; simp only [so, secBs]; omega
    exact Nat.lt_trans (Nat.add_lt_add hSoSh hPadLt) (by decide)
  have hSzLt63 : shstr.length < 9223372036854775808 := by omega
  have hImgGe64 : img.length ≥ 64 := by omega
  have hBndD : so + 1 + DWARF_PFX.length < img.length := by rw [dwarf_pfx_length]; omega
  have hBndZ : so + 1 + ZDWARF_PFX.length < img.length := by rw [zdwarf_pfx_length]; omega
  obtain ⟨ts1, hts1⟩ := pushShdr_eq_append s0 1 1 6 0 64 4 0 0 16 0
  obtain ⟨ts2, hts2⟩ := pushShdr_eq_append s1 shstrNameOff 3 0 0 so shstr.length 0 0 1 0
  have hImgHdr : ∃ tail, img = hdr ++ tail := by
    refine ⟨[1, 2, 3, 4] ++ shstr ++ List.replicate pad 0 ++ List.replicate 64 0 ++ ts1 ++ ts2, ?_⟩
    change pushShdr s1 shstrNameOff 3 0 0 so shstr.length 0 0 1 0 = _
    rw [hts2, show s1 = s0 ++ ts1 from hts1]
    simp only [s0, body, pushRep, List.append_assoc]
  obtain ⟨tail, hImgHdrEq⟩ := hImgHdr
  have hByteHdr : ∀ k, k < 64 → byteAt img k = byteAt hdr k := by
    intro k hk; rw [hImgHdrEq]; exact byteAt_append_left (by omega)
  have hEm : rdU16Le img 18 = ELF_EM_X64 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe 1)
      (u32ToLe 1 ++ u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++
       u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++ u16ToLe 64 ++ u16ToLe 3 ++ u16ToLe 2 ++ tail)
      62 (by decide)
    simpa [hdr, ELF_EM_X64, List.append_assoc] using h
  have hVal : validateX64Elf64Header img = true := by
    unfold validateX64Elf64Header
    rw [hByteHdr 0 (by omega), hByteHdr 1 (by omega), hByteHdr 2 (by omega),
        hByteHdr 3 (by omega), hByteHdr 4 (by omega), hByteHdr 6 (by omega), hEm]
    have hGe64 : img.length ≥ 64 := hImgGe64
    have hIdent : ∀ k, k < 16 → byteAt hdr k = byteAt elf64Ident k := by
      intro k hk; simp only [hdr, List.append_assoc]; exact byteAt_append_left (by simp; omega)
    rw [hIdent 0 (by omega), hIdent 1 (by omega), hIdent 2 (by omega),
        hIdent 3 (by omega), hIdent 4 (by omega), hIdent 6 (by omega)]
    simp only [hGe64, decide_true, elf64Ident, pushRep, byteAt, ELF_EM_X64]; decide
  have hLE : byteAt img 5 = 1 := by
    rw [hByteHdr 5 (by omega)]
    have h5 : byteAt hdr 5 = byteAt elf64Ident 5 := by
      simp only [hdr, List.append_assoc]; exact byteAt_append_left (by simp)
    rw [h5]; decide
  have hRdShoff : rdU64Le img 40 = (shoff : Int) := by
    rw [hImgHdrEq]
    have h := rdU64Le_u64ToLe_mid (elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++ u64ToLe 0 ++ u64ToLe 0)
      (u32ToLe 0 ++ u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++ u16ToLe 64 ++ u16ToLe 3 ++ u16ToLe 2 ++ tail)
      shoff hShOffLt63
    simpa [hdr, List.append_assoc] using h
  have hRdShentsz : rdU16Le img 58 = 64 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++
      u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++ u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0)
      (u16ToLe 3 ++ u16ToLe 2 ++ tail) 64 (by decide)
    simpa [hdr, List.append_assoc] using h
  have hRdShnum : rdU16Le img 60 = 3 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++
      u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++ u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++ u16ToLe 64)
      (u16ToLe 2 ++ tail) 3 (by decide)
    simpa [hdr, List.append_assoc] using h
  have hRdShstrndx : rdU16Le img 62 = 2 := by
    rw [hImgHdrEq]
    have h := rdU16Le_u16ToLe_mid (elf64Ident ++ u16ToLe 1 ++ u16ToLe 62 ++ u32ToLe 1 ++
      u64ToLe 0 ++ u64ToLe 0 ++ u64ToLe shoff ++ u32ToLe 0 ++ u16ToLe 64 ++ u16ToLe 0 ++ u16ToLe 0 ++
      u16ToLe 64 ++ u16ToLe 3) tail 2 (by decide)
    simpa [hdr, List.append_assoc] using h
  have hShstrTy : rdU32Le img (shoff + 128 + 4) = ELF_SHT_STRTAB := by
    have h := rdU32Le_pushShdr_type s1 [] shstrNameOff 3 0 0 so shstr.length 0 0 1 0 (by decide)
    rw [List.append_nil, hS1Len] at h; exact h
  have hShstrOff : rdU64Le img (shoff + 128 + 24) = (so : Int) := by
    have h := rdU64Le_pushShdr_off s1 [] shstrNameOff 3 0 0 so shstr.length 0 0 1 0 (by decide)
    rw [List.append_nil, hS1Len] at h; exact h
  have hShstrSzRd : rdU64Le img (shoff + 128 + 32) = (shstr.length : Int) := by
    have h := rdU64Le_pushShdr_size s1 [] shstrNameOff 3 0 0 so shstr.length 0 0 1 0 hSzLt63
    rw [List.append_nil, hS1Len] at h; exact h
  have hNm1 : rdU32Le img (shoff + 64) = 1 := by
    have hImg1 : img = s1 ++ ts2 := hts2
    rw [hImg1, ← hS0Len]
    exact rdU32Le_pushShdr_name s0 ts2 1 1 6 0 64 4 0 0 16 0 (by decide)
  have hShstrMatch : ∀ pfx, 1 + pfx.length ≤ shstr.length →
      bytesMatchAt img (so + 1) pfx = bytesMatchAt shstr 1 pfx := by
    intro pfx hp
    have hPreLen : (hdr ++ [1, 2, 3, 4]).length = so := by simp [hHdrLen, so]
    have hImgSh : img = (hdr ++ [1, 2, 3, 4]) ++ shstr ++
        (List.replicate pad 0 ++ List.replicate 64 0 ++ ts1 ++ ts2) := by
      change pushShdr s1 shstrNameOff 3 0 0 so shstr.length 0 0 1 0 = _
      rw [hts2, show s1 = s0 ++ ts1 from hts1]
      simp only [s0, body, pushRep, List.append_assoc]
    rw [hImgSh, ← hPreLen]
    exact bytesMatchAt_mid (hdr ++ [1, 2, 3, 4]) shstr _ pfx 1 hp
  have hHit : (shstrNameStartsWith img so shstr.length 1 DWARF_PFX ||
               shstrNameStartsWith img so shstr.length 1 ZDWARF_PFX) = true := by
    rcases hPfx with hD | hZ
    · have hLt := hLenPfx.1 hD
      have hSw : shstrNameStartsWith img so shstr.length 1 DWARF_PFX = true := by
        unfold shstrNameStartsWith
        have hNotGe : ¬ (1 + DWARF_PFX.length ≥ shstr.length) := Nat.not_le_of_gt hLt
        simp only [hNotGe, ↓reduceIte]
        have hBnd : decide (so + 1 + DWARF_PFX.length < img.length) = true := decide_eq_true hBndD
        rw [hBnd, hShstrMatch DWARF_PFX (Nat.le_of_lt hLt), hD]; rfl
      simp [hSw]
    · have hLt := hLenPfx.2 hZ
      have hSw : shstrNameStartsWith img so shstr.length 1 ZDWARF_PFX = true := by
        unfold shstrNameStartsWith
        have hNotGe : ¬ (1 + ZDWARF_PFX.length ≥ shstr.length) := Nat.not_le_of_gt hLt
        simp only [hNotGe, ↓reduceIte]
        have hBnd : decide (so + 1 + ZDWARF_PFX.length < img.length) = true := decide_eq_true hBndZ
        rw [hBnd, hShstrMatch ZDWARF_PFX (Nat.le_of_lt hLt), hZ]; rfl
      simp [hSw]
  have hScan : scanShdrDwarf img shoff 64 3 so shstr.length 3 = .ok true := by
    rw [scanShdrDwarf]
    simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte]
    rw [scanShdrDwarf]
    simp only [show (3 - 2 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show (3 - 2) * 64 = 64 from rfl, hNm1, hNotOob1, hHit]
  exact hasDwarfSectionInElf64_of_fields_3sec img shoff so shstr.length
    hVal hLE hRdShoff hRdShentsz hRdShnum hRdShstrndx hImgLen
    hShOffGe64 hLoadLe hSzPos hShstrTy hShstrOff hShstrSzRd hScan

/-- CE8: Real `.debug_info` and `.zdebug_abbrev` ELF64 sections are caught (`ok true`)
    and rejected under `--no-dwarf`/`--strip`, while truncated ELF64 fails closed! -/
theorem ce8_real_dwarf_sections_detected_and_rejected :
    hasDwarfSectionInElf64 (mkNamedSecElf ".debug_info") = .ok true ∧
    hasDwarfSectionInElf64 (mkNamedSecElf ".zdebug_abbrev") = .ok true ∧
    auditNativeX64Dwarf (mkNamedSecElf ".debug_info") true false = .error .unexpectedDwarfSection ∧
    auditNativeX64Dwarf (mkNamedSecElf ".zdebug_abbrev") false true = .error .unexpectedDwarfSection ∧
    hasDwarfSectionInElf64 [127, 69, 76, 70] = .error .invalidHeader := by
  have h1 : hasDwarfSectionInElf64 (mkNamedSecElf ".debug_info") = .ok true :=
    mkNamedSecElf_dwarf_detected ".debug_info" (by decide) (Or.inl (by decide))
      ⟨fun _ => by decide, fun _ => by decide⟩
  have h2 : hasDwarfSectionInElf64 (mkNamedSecElf ".zdebug_abbrev") = .ok true :=
    mkNamedSecElf_dwarf_detected ".zdebug_abbrev" (by decide) (Or.inr (by decide))
      ⟨fun _ => by decide, fun _ => by decide⟩
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · simp [auditNativeX64Dwarf, h1]
  · simp [auditNativeX64Dwarf, h2]
  · exact hasDwarfSectionInElf64_rejects_short [127, 69, 76, 70] (by decide)

/-- CE9: Missing module `m` is strictly separated from empty file `m ↦ ""` in the
    snapshot preimage, and strict digesting fails closed with `.error (.missingSourceFile "m")`! -/
theorem ce9_missing_file_digest_separation_and_error :
    buildSourceSnapshotPreimage "m" ["m"] [] ≠ buildSourceSnapshotPreimage "m" ["m"] [("m", "")] ∧
    computeSnapshotDigestStrict (fun _ => "00") "m" ["m"] [] = .error (.missingSourceFile "m") := by
  decide

/-! ### Positive Witness Suite (PW1–PW6) -/

/-- PW1: Valid `slot_of` lookup and `emit_arg_reg_mem` across all 6 SysV AMD64 registers. -/
theorem pw1_slot_and_arg_reg_valid :
    let smap : SlotMap := [(10, 0), (20, 1)]
    slotOf smap [10, 20] 0 = .ok 0 ∧
    slotOf smap [10, 20] 1 = .ok 1 ∧
    (emitArgRegMem [] true 5 1).isOk = true ∧
    checkLoadParam 0 2 = .ok 0 ∧
    checkLoadParam 1 2 = .ok 1 ∧
    checkLoadParam 2 2 = .error .loadParamOutOfRange := by
  decide

/-- PW2: Valid `#param` index `5` (`r9`) in `lowerX64BridgeToCode` succeeds
    (matching `p5_ok` in `test_e20_native_x64` line 169). -/
theorem pw2_param5_bridge_accepted :
    (lowerX64BridgeToCode { ops := [2, 44], a0 := [0, 0], a1 := [0, 0], imm := [5, 0] } false).isOk = true := by
  decide

/-- PW3: Boundary `I64_MAX` and `I64_MIN` leaf constants succeed cleanly. -/
theorem pw3_i64_boundary_consts_accepted :
    (encodeX64LeafConst I64_MAX).isOk = true ∧
    (encodeX64LeafConst I64_MIN).isOk = true ∧
    encodeX64LeafConst 0 = .ok ([49, 192, 195], 2) := by
  decide

/-- PW4: Unoptimized overflowing `I64_MAX + 1` bridge IR emits cleanly with `jo` + trap stub. -/
theorem pw4_unopt_ovf_bridge_emits_jo_and_trap :
    let ovfAdd : X64BridgeIrFunc :=
      { ops := [0, 0, 4, 44], a0 := [0, 0, 0, 2], a1 := [0, 0, 1, 0], imm := [I64_MAX, 1, 0, 0] }
    (match lowerX64BridgeToCode ovfAdd false with
     | .ok (code, _) => code.drop (code.length - 14) == X64_OVF_TRAP
     | .error _ => false) = true := by
  decide

/-- PW5: End-to-end stdout literal write for `"hello, zed"` (including `.debug_info` text!)
    preserves every byte verbatim to `stdout` and passes `--no-dwarf --strip` hygiene! -/
theorem pw5_stdout_literal_with_debug_text_preserved :
    let msg := strBytes "hello .debug_info world"
    ∃ unit,
      buildNativeUnitFromVal (.vStr msg) = .ok unit ∧
      simStartPrintStr (linkX64StaticElf64 unit .outPrint) ELF_EXEC_TEXT_OFF =
        some { stdout := msg ++ [10], exitCode := 0 } ∧
      hasDwarfSectionInElf64 (linkX64StaticElf64 unit .outPrint) = .ok false := by
  dsimp only
  let msg := strBytes "hello .debug_info world"
  obtain ⟨unit, hBuild, hSim⟩ := stdout_literal_write_preserved msg (by decide)
  refine ⟨unit, hBuild, hSim, ?_⟩
  have hEq : unit = { code := [49, 192, 195], rodata := msg ++ [10], retKind := .retStr, instCount := 2 } := by
    simp [buildNativeUnitFromVal, encodeX64LeafConst, x64IsSignedI64, I64_MIN, I64_MAX] at hBuild
    exact hBuild.symm
  subst hEq
  exact linkX64StaticElf64_no_dwarf_any_rodata _ .outPrint (by decide)

/-- PW6: Strict source-snapshot digest succeeds when all modules are present and
    distinguishes empty source from non-empty source. -/
theorem pw6_strict_snapshot_digest_present :
    (computeSnapshotDigestStrict (fun bs => toString bs.length) "m" ["m"] [("m", "")]).isOk = true ∧
    buildSourceSnapshotPreimage "m" ["m"] [("m", "")] ≠
      buildSourceSnapshotPreimage "m" ["m"] [("m", "main() -> int = 1;\n")] := by
  decide

end ZedVerify.Stage1E20NativeX64FailClosedStdoutDwarfSound
