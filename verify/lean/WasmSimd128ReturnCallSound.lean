/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Wasm32 `memarg.offset` Folding Bounds (No Unsigned 32-Bit Wraparound),
  SIMD128 Lane Split & 2-Wide Loop Equivalence, and `return_call` (`0x12`) TCO Frame Reuse Soundness

  Mirrors:
    - `zed/backend/wasm_full/wasm_simd128_tailcall_opt.zed`
    - `zed/backend/wasm_full/wasm_opt_mem_offset.zed`
    - `zed/backend/wasm_full/wasm_opt_mem_offset_helpers.zed`
    - `zed/backend/wasm_full/wasm_opt_tail_call.zed`

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/WasmSimd128ReturnCallSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Wasm32 `memarg.offset` Folding Bounds (Zero Unsigned 32-Bit Wraparound)**:
       - Concrete decidable guards `checkedFoldOffset`, `checkedFoldShl3Offset`, and
         `checkedFoldI64Offset` matching `wasm_opt_mem_offset_helpers.zed` and `fold_once`.
       - Strict bounds preservation (`off' ≤ U32_MAX`, `off' < 2^32`, non-negative inputs,
         exact `ℕ` sum `curOff.toNat + delta.toNat`) and fail-closed rejection on negative
         deltas, `shl 3` overflow (`idxK > 0x0FFF_FFFF`), and `u32` wraparound (`> 2^32 - 1`).
       - Exact Wasm32 effective-address equivalence for standard (`base + K`), commuted
         (`K + base`), and scaled (`base + (idxK << 3)`) addressing patterns under non-wrapping
         base bounds, plus multi-pass fixpoint associativity.
       - Exact byte-addressed linear memory read/write equivalence (both values and OOB traps)
         for 8-byte scalar and 16-byte SIMD128 accesses.

    2. **SIMD128 Lane Split Equivalence & 2-Wide Vectorized Loop + Scalar Epilogue**:
       - General `readBytes_add` and `writeBytes_append` theorems over linear byte memory.
       - Exact 16-byte `v128.load`/`v128.store` ↔ dual 8-byte (`f64x2`/`i64x2`) and quad 4-byte
         (`i32x4`) lane-split byte equivalence, including exact OOB trap agreement.
       - Strict non-contracting IEEE-754 binary64 `f64x2.{add, mul}` lane-wise equivalence
         and `i64x2.add` modular / small-range non-overflow equivalence (with BigInt guard).
       - Complete induction proof that the 2-wide SIMD128 vector loop + scalar epilogue
         (`emit_vec_loop` + scalar tail) is extensionally identical to the original scalar loop
         for all trip counts (even and odd), executing `(n - i) / 2` vector iterations and
         `(n - i) % 2` scalar tail iterations.

    3. **`return_call` (`0x12`) TCO Frame Reuse Soundness & Bounded Stack Depth**:
       - Concrete operational semantics for a Wasm32 call-stack machine distinguishing
         regular `call; return` (pushes an identity-return frame, growing stack depth by `+1`)
         from `return_call` (reuses the caller frame in place, keeping stack depth constant `+0`).
       - Exact signature-compatibility guard (`callee.resultTy = caller.resultTy`) and
         `@cryptosafe` fail-closed non-interference.
       - Exact operational bisimulation: every `return_call` transition simulates `call; return`
         with identical observable return values and trap outcomes in strictly fewer or equal
         steps.
       - Arbitrary-length `k`-step tail-call chain theorem proving O(1) constant stack depth
         under `return_call` (never overflowing any finite stack limit `maxDepth ≥ 0`),
         contrasted with stack overflow under unoptimized `call; return`.
       - Self-tail recursion loop-latch soundness: reverse-order `local.set (p-1) .. local.set 0`
         parallel parameter binding and function-frame branch-depth adjustment (`br`/`br_if`/
         `br_table` target preservation).

    4. **Master Theorem, Constructive Negative Controls, & Zero-Trust Axiom Audit**:
       - Six constructive counterexamples proving that relaxing any guard (u32 offset wrap,
         negative signed delta, `shl 3` overflow, mismatched `return_call` signature,
         unverified `i64x2.add` BigInt range, or `@cryptosafe` bypass) breaks soundness.
       - Master theorem `wasm_simd128_return_call_master_sound` combining all pillars.
       - `#guard_msgs in #print axioms` checks and final `#print axioms` audit.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/WasmSimd128ReturnCallSound.lean
-/

namespace ZedVerify.WasmSimd128ReturnCallSound

/-! ============================================================================
    Part 1: Wasm32 `memarg.offset` Folding Bounds & Effective-Address Soundness
    ============================================================================ -/

/-- Maximum unsigned 32-bit integer (`2^32 - 1`), upper bound for Wasm32 `memarg.offset`. -/
def U32_MAX : Nat := 4294967295

/-- Unsigned 32-bit modulus (`2^32`). -/
def U32_MOD : Nat := 4294967296

/-- Maximum signed 32-bit integer (`2^31 - 1`). -/
def I32_MAX : Nat := 2147483647

/-- Maximum non-overflowing index for `idx_k << 3` (`0x0FFF_FFFF = 268435455`). -/
def MAX_SHL3_IDX : Nat := 268435455

theorem u32_max_lt_mod : U32_MAX < U32_MOD := by decide
theorem u32_max_succ : U32_MAX + 1 = U32_MOD := by decide
theorem max_shl3_bound : MAX_SHL3_IDX * 8 ≤ I32_MAX := by decide
theorem max_shl3_lt_u32_mod : MAX_SHL3_IDX * 8 < U32_MOD := by decide

/-- Checked non-wrapping Wasm32 `memarg.offset` fold (`checked_fold_offset` in
    `wasm_opt_mem_offset_helpers.zed`). Rejects negative `curOff`, negative `delta`,
    and any sum exceeding `2^32 - 1`. -/
def checkedFoldOffset (curOff delta : Int) : Option Nat :=
  if curOff < 0 || curOff > (U32_MAX : Int) || delta < 0 || delta > (U32_MAX : Int) then
    none
  else
    let sum := curOff + delta
    if sum > (U32_MAX : Int) then none else some sum.toNat

/-- Checked scaled `idx_k << 3` Wasm32 `memarg.offset` fold (`checked_fold_shl3_offset`). -/
def checkedFoldShl3Offset (curOff idxK : Int) : Option Nat :=
  if idxK < 0 || idxK > (MAX_SHL3_IDX : Int) then
    none
  else
    checkedFoldOffset curOff (idxK * 8)

/-- Checked `i64 -> i32.wrap_i64` non-wrapping offset fold (`checked_fold_i64_offset`). -/
def checkedFoldI64Offset (curOff delta : Int) : Option Nat :=
  if delta < 0 || delta > (I32_MAX : Int) then
    none
  else
    checkedFoldOffset curOff delta

/-- Exact specification of `checkedFoldOffset`: whenever it succeeds, the result fits strictly
    within `[0, 2^32 - 1]` (zero unsigned 32-bit wraparound) and equals the exact `ℕ` sum. -/
theorem checkedFoldOffset_bounds {curOff delta : Int} {off' : Nat}
    (h : checkedFoldOffset curOff delta = some off') :
    0 ≤ curOff ∧ 0 ≤ delta ∧ off' ≤ U32_MAX ∧ off' < U32_MOD ∧
    off' = curOff.toNat + delta.toNat := by
  unfold checkedFoldOffset at h
  by_cases h1 : (curOff < 0 || curOff > (U32_MAX : Int) || delta < 0 || delta > (U32_MAX : Int)) = true
  · simp [h1] at h
  · simp [h1] at h
    obtain ⟨hle, heq⟩ := h
    subst heq
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    obtain ⟨⟨⟨hcn, _⟩, hdn⟩, _⟩ := h1
    have hU : U32_MAX + 1 = U32_MOD := u32_max_succ
    omega

/-- `checkedFoldOffset` fails closed on every negative signed `i32` delta. -/
theorem checkedFoldOffset_rejects_neg_delta {curOff delta : Int} (hneg : delta < 0) :
    checkedFoldOffset curOff delta = none := by
  unfold checkedFoldOffset
  have hd : decide (delta < 0) = true := by simpa using hneg
  simp [hd]

/-- `checkedFoldOffset` fails closed on every negative initial offset. -/
theorem checkedFoldOffset_rejects_neg_curOff {curOff delta : Int} (hneg : curOff < 0) :
    checkedFoldOffset curOff delta = none := by
  unfold checkedFoldOffset
  have hc : decide (curOff < 0) = true := by simpa using hneg
  simp [hc]

/-- `checkedFoldOffset` fails closed whenever `curOff + delta > 2^32 - 1` (preventing u32 wrap). -/
theorem checkedFoldOffset_rejects_u32_wrap {curOff delta : Int} (hwrap : curOff + delta > (U32_MAX : Int)) :
    checkedFoldOffset curOff delta = none := by
  unfold checkedFoldOffset
  by_cases h1 : (curOff < 0 || curOff > (U32_MAX : Int) || delta < 0 || delta > (U32_MAX : Int)) = true
  · simp [h1]
  · simp [h1, hwrap]

/-- Exact specification of `checkedFoldShl3Offset`: no `shl 3` wraparound and no `u32` wraparound. -/
theorem checkedFoldShl3Offset_bounds {curOff idxK : Int} {off' : Nat}
    (h : checkedFoldShl3Offset curOff idxK = some off') :
    0 ≤ curOff ∧ 0 ≤ idxK ∧ idxK.toNat ≤ MAX_SHL3_IDX ∧
    idxK.toNat * 8 < U32_MOD ∧ off' ≤ U32_MAX ∧
    off' = curOff.toNat + idxK.toNat * 8 := by
  unfold checkedFoldShl3Offset at h
  by_cases h1 : (idxK < 0 || idxK > (MAX_SHL3_IDX : Int)) = true
  · simp [h1] at h
  · simp [h1] at h
    have hb := checkedFoldOffset_bounds h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    obtain ⟨hkn, hkm⟩ := h1
    have hmul : (idxK * 8).toNat = idxK.toNat * 8 := by omega
    have hmod : MAX_SHL3_IDX * 8 < U32_MOD := max_shl3_lt_u32_mod
    refine ⟨hb.1, by omega, by omega, by omega, hb.2.2.1, ?_⟩
    rw [hb.2.2.2.2, hmul]

/-- Exact specification of `checkedFoldI64Offset`: non-negative `i32`-bounded delta and no `u32` wrap. -/
theorem checkedFoldI64Offset_bounds {curOff delta : Int} {off' : Nat}
    (h : checkedFoldI64Offset curOff delta = some off') :
    0 ≤ curOff ∧ 0 ≤ delta ∧ delta.toNat ≤ I32_MAX ∧
    off' ≤ U32_MAX ∧ off' = curOff.toNat + delta.toNat := by
  unfold checkedFoldI64Offset at h
  by_cases h1 : (delta < 0 || delta > (I32_MAX : Int)) = true
  · simp [h1] at h
  · simp [h1] at h
    have hb := checkedFoldOffset_bounds h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1
    obtain ⟨hdn, hdm⟩ := h1
    exact ⟨hb.1, hb.2.1, by omega, hb.2.2.1, hb.2.2.2.2⟩

/-- Helper lemma: adding a `Nat` literal `k < 2^32` to a `UInt32` base without 32-bit overflow
    agrees identically with exact `ℕ` addition. -/
theorem uint32_add_no_wrap {base : UInt32} {k : Nat} (hno : base.toNat + k < U32_MOD) :
    (base + UInt32.ofNat k).toNat = base.toNat + k := by
  have hpow : U32_MOD = 2 ^ 32 := by decide
  have hk : k < 2 ^ 32 := by omega
  have h1 : (UInt32.ofNat k).toNat = k := by
    simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk]
  rw [UInt32.toNat_add, h1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Wasm32 effective linear memory address: `ea = (base : UInt32).toNat + memarg.offset`
    computed in unbounded `ℕ` (per WebAssembly Core 2.0 §4.4.7). -/
def wasmEffectiveAddr (base : UInt32) (memargOffset : Nat) : Nat :=
  base.toNat + memargOffset

/-- Standard pattern (`local.get $base; i32.const K; i32.add; <memop> offset=M` →
    `local.get $base; <memop> offset=M+K`) exact effective-address equivalence. -/
theorem ea_fold_standard_exact {base : UInt32} {curOff delta : Int} {off' : Nat}
    (hfold : checkedFoldOffset curOff delta = some off')
    (hnoWrap : base.toNat + delta.toNat < U32_MOD) :
    wasmEffectiveAddr (base + UInt32.ofNat delta.toNat) curOff.toNat =
    wasmEffectiveAddr base off' := by
  have hb := checkedFoldOffset_bounds hfold
  unfold wasmEffectiveAddr
  rw [uint32_add_no_wrap hnoWrap, hb.2.2.2.2]
  omega

/-- Commuted pattern (`i32.const K; local.get $base; i32.add; <memop> offset=M` →
    `local.get $base; <memop> offset=M+K`) exact effective-address equivalence. -/
theorem ea_fold_commuted_exact {base : UInt32} {curOff delta : Int} {off' : Nat}
    (hfold : checkedFoldOffset curOff delta = some off')
    (hnoWrap : base.toNat + delta.toNat < U32_MOD) :
    wasmEffectiveAddr (UInt32.ofNat delta.toNat + base) curOff.toNat =
    wasmEffectiveAddr base off' := by
  have hcomm : UInt32.ofNat delta.toNat + base = base + UInt32.ofNat delta.toNat := by
    apply UInt32.eq_of_toBitVec_eq
    simp [BitVec.add_comm]
  rw [hcomm]
  exact ea_fold_standard_exact hfold hnoWrap

/-- Scaled `shl 3` pattern (`base + (idx_k << 3)` folded into `memarg.offset`)
    exact effective-address equivalence. -/
theorem ea_fold_shl3_exact {base : UInt32} {curOff idxK : Int} {off' : Nat}
    (hfold : checkedFoldShl3Offset curOff idxK = some off')
    (hnoWrap : base.toNat + idxK.toNat * 8 < U32_MOD) :
    wasmEffectiveAddr (base + UInt32.ofNat (idxK.toNat * 8)) curOff.toNat =
    wasmEffectiveAddr base off' := by
  have hb := checkedFoldShl3Offset_bounds hfold
  unfold wasmEffectiveAddr
  rw [uint32_add_no_wrap hnoWrap, hb.2.2.2.2.2]
  omega

/-- Multi-pass fixpoint associativity: folding `d1` then `d2` via `checkedFoldOffset`
    agrees identically with folding `d1 + d2` in one step and preserves `≤ U32_MAX`. -/
theorem checkedFoldOffset_iter_associative {curOff d1 d2 : Int} {off1 off2 : Nat}
    (h1 : checkedFoldOffset curOff d1 = some off1)
    (h2 : checkedFoldOffset (off1 : Int) d2 = some off2) :
    checkedFoldOffset curOff (d1 + d2) = some off2 ∧ off2 ≤ U32_MAX := by
  have b1 := checkedFoldOffset_bounds h1
  have b2 := checkedFoldOffset_bounds h2
  refine ⟨?_, b2.2.2.1⟩
  unfold checkedFoldOffset
  have hc0 : ¬ (curOff < 0) := by omega
  have hcm : ¬ (curOff > (U32_MAX : Int)) := by omega
  have hd0 : ¬ (d1 + d2 < 0) := by omega
  have hdm : ¬ (d1 + d2 > (U32_MAX : Int)) := by omega
  have hsm : ¬ (curOff + (d1 + d2) > (U32_MAX : Int)) := by omega
  simp only [hc0, hcm, hd0, hdm, hsm, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  omega

/-- Byte-addressed WebAssembly linear memory. -/
abbrev ByteMem := List UInt8

/-- Reads `n` contiguous bytes starting at effective address `ea`; returns `none` on OOB trap. -/
def readBytes (mem : ByteMem) (ea : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 =>
      match mem[ea]? with
      | none => none
      | some b =>
          match readBytes mem (ea + 1) n with
          | none => none
          | some bs => some (b :: bs)

/-- Writes a list of bytes contiguously starting at `ea`; returns `none` on OOB trap. -/
def writeBytes (mem : ByteMem) (ea : Nat) : List UInt8 → Option ByteMem
  | [] => some mem
  | b :: bs =>
      if ea < mem.length then
        writeBytes (mem.set ea b) (ea + 1) bs
      else
        none

/-- Exact characterization of when a non-empty `readBytes` succeeds vs. traps OOB. -/
theorem readBytes_isSome_iff (mem : ByteMem) (ea n : Nat) (hpos : 0 < n) :
    (readBytes mem ea n).isSome = true ↔ ea + n ≤ mem.length := by
  induction n generalizing ea with
  | zero =>
      omega
  | succ k ih =>
      unfold readBytes
      cases Nat.lt_or_ge ea mem.length with
      | inr hge =>
          have hnone : mem[ea]? = none := List.getElem?_eq_none hge
          simp only [hnone, Option.isSome_none, Bool.false_eq_true, false_iff]
          omega
      | inl hlt =>
          have hsome : mem[ea]? = some mem[ea] := List.getElem?_eq_getElem hlt
          simp only [hsome]
          cases k with
          | zero =>
              simp only [readBytes, Option.isSome_some, true_iff]
              omega
          | succ k' =>
              have ih' := ih (ea + 1) (Nat.succ_pos k')
              cases hrest : readBytes mem (ea + 1) (k' + 1) with
              | none =>
                  rw [hrest] at ih'
                  simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at ih' ⊢
                  omega
              | some bs =>
                  rw [hrest] at ih'
                  simp only [Option.isSome_some, true_iff] at ih' ⊢
                  omega

/-- Length preservation for `writeBytes`. -/
theorem writeBytes_length {mem mem' : ByteMem} {ea : Nat} {bs : List UInt8}
    (h : writeBytes mem ea bs = some mem') :
    mem'.length = mem.length := by
  induction bs generalizing mem ea with
  | nil =>
      simp [writeBytes] at h
      rw [h]
  | cons b rest ih =>
      unfold writeBytes at h
      split at h
      · have hl := ih h
        simp [List.length_set] at hl
        exact hl
      · contradiction

/-- Exact characterization of when a non-empty `writeBytes` succeeds vs. traps OOB. -/
theorem writeBytes_isSome_iff (mem : ByteMem) (ea : Nat) (b : UInt8) (rest : List UInt8) :
    (writeBytes mem ea (b :: rest)).isSome = true ↔ ea + (b :: rest).length ≤ mem.length := by
  induction rest generalizing mem ea b with
  | nil =>
      unfold writeBytes
      by_cases hlt : ea < mem.length
      · simp only [hlt, ↓reduceIte, writeBytes, Option.isSome_some, List.length_singleton, true_iff]
        omega
      · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, List.length_singleton,
          false_iff]
        omega
  | cons b2 rest2 ih =>
      unfold writeBytes
      by_cases hlt : ea < mem.length
      · simp only [hlt, ↓reduceIte, List.length_cons]
        rw [ih (mem.set ea b) (ea + 1) b2, List.length_set]
        simp only [List.length_cons]
        omega
      · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, List.length_cons,
          false_iff]
        omega

/-- End-to-end linear memory read/write equivalence under checked `memarg.offset` folding
    (covers both 8-byte scalar and 16-byte SIMD128 `v128.load`/`v128.store`, values and traps). -/
theorem mem_read_write_fold_exact {mem : ByteMem} {base : UInt32} {curOff delta : Int}
    {off' width : Nat} {bs : List UInt8}
    (hfold : checkedFoldOffset curOff delta = some off')
    (hnoWrap : base.toNat + delta.toNat < U32_MOD) :
    readBytes mem (wasmEffectiveAddr (base + UInt32.ofNat delta.toNat) curOff.toNat) width =
      readBytes mem (wasmEffectiveAddr base off') width ∧
    writeBytes mem (wasmEffectiveAddr (base + UInt32.ofNat delta.toNat) curOff.toNat) bs =
      writeBytes mem (wasmEffectiveAddr base off') bs := by
  have hea := ea_fold_standard_exact hfold hnoWrap
  rw [hea]
  exact ⟨rfl, rfl⟩


/-! ============================================================================
    Part 2: SIMD128 Lane Split Equivalence & 2-Wide Vector Loop Soundness
    ============================================================================ -/

/-- General byte-span split theorem for `readBytes`: reading `m + n` bytes at `ea` is
    bit-exact (including OOB trap outcomes) with reading `m` bytes at `ea` followed by
    `n` bytes at `ea + m` and concatenating. -/
private theorem readBytes_succ (mem : ByteMem) (ea n : Nat) :
    readBytes mem ea (n + 1) =
      match mem[ea]? with
      | none => none
      | some b =>
          match readBytes mem (ea + 1) n with
          | none => none
          | some bs => some (b :: bs) := rfl

theorem readBytes_add (mem : ByteMem) (ea m n : Nat) :
    readBytes mem ea (m + n) =
      match readBytes mem ea m, readBytes mem (ea + m) n with
      | some xs, some ys => some (xs ++ ys)
      | _, _ => none := by
  induction m generalizing ea with
  | zero =>
      simp only [Nat.zero_add, Nat.add_zero, readBytes]
      cases readBytes mem ea n <;> rfl
  | succ k ih =>
      have hsucc : k + 1 + n = (k + n) + 1 := by omega
      rw [hsucc, readBytes_succ, readBytes_succ]
      cases hget : mem[ea]? with
      | none =>
          rfl
      | some b =>
          have ih' := ih (ea + 1)
          have haddr : ea + 1 + k = ea + (k + 1) := by omega
          rw [haddr] at ih'
          rw [ih']
          cases readBytes mem (ea + 1) k with
          | none => rfl
          | some xs =>
              cases readBytes mem (ea + (k + 1)) n with
              | none => rfl
              | some ys => rfl

/-- General byte-span split theorem for `writeBytes`: writing `xs ++ ys` at `ea` is
    bit-exact (including OOB trap outcomes) with writing `xs` at `ea` then `ys` at
    `ea + xs.length`. -/
private theorem writeBytes_cons (mem : ByteMem) (ea : Nat) (b : UInt8) (bs : List UInt8) :
    writeBytes mem ea (b :: bs) =
      if ea < mem.length then
        writeBytes (mem.set ea b) (ea + 1) bs
      else
        none := rfl

theorem writeBytes_append (mem : ByteMem) (ea : Nat) (xs ys : List UInt8) :
    writeBytes mem ea (xs ++ ys) =
      match writeBytes mem ea xs with
      | none => none
      | some mem1 => writeBytes mem1 (ea + xs.length) ys := by
  induction xs generalizing mem ea with
  | nil =>
      simp [writeBytes]
  | cons b rest ih =>
      simp only [List.cons_append, List.length_cons]
      rw [writeBytes_cons, writeBytes_cons]
      by_cases hlt : ea < mem.length
      · simp only [hlt, ↓reduceIte]
        rw [ih (mem.set ea b) (ea + 1)]
        have haddr : ea + 1 + rest.length = ea + (rest.length + 1) := by omega
        rw [haddr]
      · simp only [hlt, ↓reduceIte]

/-- Little-endian encode of a `UInt64` lane into 8 bytes. -/
def encodeU64LE (x : UInt64) : List UInt8 :=
  let n := x.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

theorem encodeU64LE_length (x : UInt64) : (encodeU64LE x).length = 8 := rfl

/-- Little-endian encode of a `UInt32` lane into 4 bytes. -/
def encodeU32LE (x : UInt32) : List UInt8 :=
  let n := x.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

theorem encodeU32LE_length (x : UInt32) : (encodeU32LE x).length = 4 := rfl

/-- SIMD128 2×64-bit lane pair (`f64x2` / `i64x2` raw 64-bit bit patterns). -/
structure V128x2 where
  lo : UInt64
  hi : UInt64
  deriving DecidableEq, Repr

/-- SIMD128 4×32-bit lane quad (`i32x4`). -/
structure I32x4 where
  l0 : UInt32
  l1 : UInt32
  l2 : UInt32
  l3 : UInt32
  deriving DecidableEq, Repr

/-- 8-byte scalar load (`f64.load` / `i64.load`) at effective address `ea`. -/
def load8 (mem : ByteMem) (ea : Nat) : Option (List UInt8) :=
  readBytes mem ea 8

/-- 8-byte scalar store (`f64.store` / `i64.store`) at effective address `ea`. -/
def store8 (mem : ByteMem) (ea : Nat) (x : UInt64) : Option ByteMem :=
  writeBytes mem ea (encodeU64LE x)

/-- 16-byte SIMD128 `v128.load` at effective address `ea`. -/
def load16 (mem : ByteMem) (ea : Nat) : Option (List UInt8) :=
  readBytes mem ea 16

/-- 16-byte SIMD128 `v128.store` of a 2×64-bit vector at effective address `ea`. -/
def store16x2 (mem : ByteMem) (ea : Nat) (v : V128x2) : Option ByteMem :=
  writeBytes mem ea (encodeU64LE v.lo ++ encodeU64LE v.hi)

/-- 16-byte SIMD128 `v128.store` of a 4×32-bit vector at effective address `ea`. -/
def store16x4 (mem : ByteMem) (ea : Nat) (v : I32x4) : Option ByteMem :=
  writeBytes mem ea (encodeU32LE v.l0 ++ encodeU32LE v.l1 ++ encodeU32LE v.l2 ++ encodeU32LE v.l3)

/-- Exact SIMD128 `v128.load` ↔ dual 8-byte lane-split equivalence (values and OOB traps). -/
theorem v128_load_split_dual_lane8 (mem : ByteMem) (ea : Nat) :
    load16 mem ea =
      match load8 mem ea, load8 mem (ea + 8) with
      | some loBytes, some hiBytes => some (loBytes ++ hiBytes)
      | _, _ => none := by
  unfold load16 load8
  exact readBytes_add mem ea 8 8

/-- Exact SIMD128 `v128.store` (`f64x2`/`i64x2`) ↔ sequential dual 8-byte lane store equivalence. -/
theorem v128_store_split_dual_lane8 (mem : ByteMem) (ea : Nat) (v : V128x2) :
    store16x2 mem ea v =
      match store8 mem ea v.lo with
      | none => none
      | some mem1 => store8 mem1 (ea + 8) v.hi := by
  unfold store16x2 store8
  rw [writeBytes_append, encodeU64LE_length]

/-- Exact SIMD128 `v128.load` ↔ quad 4-byte (`i32x4`) lane-split equivalence. -/
theorem v128_load_split_quad_lane4 (mem : ByteMem) (ea : Nat) :
    load16 mem ea =
      match readBytes mem ea 4, readBytes mem (ea + 4) 4,
            readBytes mem (ea + 8) 4, readBytes mem (ea + 12) 4 with
      | some b0, some b1, some b2, some b3 => some (b0 ++ b1 ++ b2 ++ b3)
      | _, _, _, _ => none := by
  unfold load16
  have h16 : (16 : Nat) = 8 + 8 := rfl
  rw [h16, readBytes_add]
  have h8 : (8 : Nat) = 4 + 4 := rfl
  rw [h8, readBytes_add, readBytes_add]
  have ha1 : ea + (4 + 4) + 4 = ea + 12 := by omega
  have ha2 : ea + (4 + 4) = ea + 8 := by omega
  rw [ha1, ha2]
  cases readBytes mem ea 4 <;>
    cases readBytes mem (ea + 4) 4 <;>
    cases readBytes mem (ea + 8) 4 <;>
    cases readBytes mem (ea + 12) 4 <;>
    simp [List.append_assoc]

/-- Exact SIMD128 `v128.store` (`i32x4`) ↔ sequential quad 4-byte lane store equivalence. -/
theorem v128_store_split_quad_lane4 (mem : ByteMem) (ea : Nat) (v : I32x4) :
    store16x4 mem ea v =
      match writeBytes mem ea (encodeU32LE v.l0) with
      | none => none
      | some m1 =>
          match writeBytes m1 (ea + 4) (encodeU32LE v.l1) with
          | none => none
          | some m2 =>
              match writeBytes m2 (ea + 8) (encodeU32LE v.l2) with
              | none => none
              | some m3 => writeBytes m3 (ea + 12) (encodeU32LE v.l3) := by
  unfold store16x4
  rw [List.append_assoc, List.append_assoc]
  rw [writeBytes_append, encodeU32LE_length]
  cases writeBytes mem ea (encodeU32LE v.l0) with
  | none => rfl
  | some m1 =>
      simp only
      rw [writeBytes_append, encodeU32LE_length]
      have h8 : ea + 4 + 4 = ea + 8 := by omega
      rw [h8]
      cases writeBytes m1 (ea + 4) (encodeU32LE v.l1) with
      | none => rfl
      | some m2 =>
          simp only
          rw [writeBytes_append, encodeU32LE_length]

/-- Strict non-contracting IEEE-754 binary64 scalar operation oracle over raw 64-bit payloads. -/
structure F64Ops where
  fadd : UInt64 → UInt64 → UInt64
  fmul : UInt64 → UInt64 → UInt64

/-- SIMD128 `f64x2.add` lane-wise semantics. -/
def f64x2Add (ops : F64Ops) (a b : V128x2) : V128x2 :=
  ⟨ops.fadd a.lo b.lo, ops.fadd a.hi b.hi⟩

/-- SIMD128 `f64x2.mul` lane-wise semantics. -/
def f64x2Mul (ops : F64Ops) (a b : V128x2) : V128x2 :=
  ⟨ops.fmul a.lo b.lo, ops.fmul a.hi b.hi⟩

/-- SIMD128 `i64x2.add` lane-wise modular two's-complement semantics. -/
def i64x2Add (a b : V128x2) : V128x2 :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

theorem f64x2Add_lane_split (ops : F64Ops) (a b : V128x2) :
    (f64x2Add ops a b).lo = ops.fadd a.lo b.lo ∧
    (f64x2Add ops a b).hi = ops.fadd a.hi b.hi := ⟨rfl, rfl⟩

theorem f64x2Mul_lane_split (ops : F64Ops) (a b : V128x2) :
    (f64x2Mul ops a b).lo = ops.fmul a.lo b.lo ∧
    (f64x2Mul ops a b).hi = ops.fmul a.hi b.hi := ⟨rfl, rfl⟩

theorem i64x2Add_lane_split (a b : V128x2) :
    (i64x2Add a b).lo = a.lo + b.lo ∧
    (i64x2Add a b).hi = a.hi + b.hi := ⟨rfl, rfl⟩

/-- Zed 62-bit small-integer range upper bound (`2^61 - 1`): sums of two non-negative
    values within this range never overflow `UInt64` or require BigInt promotion. -/
def ZED_SMALL_I62_HALF : Nat := 2305843009213693951

/-- When `i64_small_range_proven = true`, `i64x2.add` agrees identically with exact
    unbounded mathematical addition on both lanes (no silent wraparound). -/
theorem i64x2Add_small_range_no_wrap (a b : V128x2)
    (halo : a.lo.toNat ≤ ZED_SMALL_I62_HALF) (hblo : b.lo.toNat ≤ ZED_SMALL_I62_HALF)
    (hahi : a.hi.toNat ≤ ZED_SMALL_I62_HALF) (hbhi : b.hi.toNat ≤ ZED_SMALL_I62_HALF) :
    (i64x2Add a b).lo.toNat = a.lo.toNat + b.lo.toNat ∧
    (i64x2Add a b).hi.toNat = a.hi.toNat + b.hi.toNat := by
  have hlim : ZED_SMALL_I62_HALF + ZED_SMALL_I62_HALF < 2 ^ 64 := by decide
  constructor
  · change (a.lo + b.lo).toNat = a.lo.toNat + b.lo.toNat
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  · change (a.hi + b.hi).toNat = a.hi.toNat + b.hi.toNat
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)

/-- Functional array state for 2-wide loop vectorization equivalence (`emit_vec_loop` +
    scalar tail in `wasm_simd128_tailcall_opt.zed`). -/
def updateElem {α : Type} (arr : Nat → α) (idx : Nat) (val : α) : Nat → α :=
  fun k => if k = idx then val else arr k

/-- Scalar element-wise binary loop over `k ∈ [i, n)` (`C[k] := op (A k) (B k)`). -/
def scalarLoop {α : Type} (op : α → α → α) (A B : Nat → α) (C : Nat → α)
    (i n : Nat) : Nat → α :=
  if h : i < n then
    scalarLoop op A B (updateElem C i (op (A i) (B i))) (i + 1) n
  else
    C
termination_by n - i

/-- 2-wide SIMD128 vector loop processing pairs `(k, k + 1)` while `k + 2 ≤ n`,
    returning both the updated output array and the final index for the scalar epilogue. -/
def vecLoop2Body {α : Type} (op : α → α → α) (A B : Nat → α) (C : Nat → α)
    (i n : Nat) : (Nat → α) × Nat :=
  if h : i + 2 ≤ n then
    let c1 := updateElem C i (op (A i) (B i))
    let c2 := updateElem c1 (i + 1) (op (A (i + 1)) (B (i + 1)))
    vecLoop2Body op A B c2 (i + 2) n
  else
    (C, i)
termination_by n - i

/-- Full vectorized loop + scalar epilogue emitted by `wasm_simd128_tailcall_opt.zed`. -/
def vecLoop2WithTail {α : Type} (op : α → α → α) (A B : Nat → α) (C : Nat → α)
    (i n : Nat) : Nat → α :=
  let res := vecLoop2Body op A B C i n
  scalarLoop op A B res.1 res.2 n

/-- Exact extensional equivalence of the 2-wide SIMD128 vectorized loop + scalar epilogue
    with the original scalar loop for all indices `i` and trip counts `n` (even and odd). -/
private theorem scalarLoop_step {α : Type} (op : α → α → α) (A B C : Nat → α)
    (i n : Nat) (hlt : i < n) :
    scalarLoop op A B C i n =
      scalarLoop op A B (updateElem C i (op (A i) (B i))) (i + 1) n := by
  rw [scalarLoop]
  simp only [hlt, ↓reduceDIte]

private theorem vecLoop2Body_step {α : Type} (op : α → α → α) (A B C : Nat → α)
    (i n : Nat) (h2 : i + 2 ≤ n) :
    vecLoop2Body op A B C i n =
      vecLoop2Body op A B
        (updateElem (updateElem C i (op (A i) (B i))) (i + 1) (op (A (i + 1)) (B (i + 1))))
        (i + 2) n := by
  rw [vecLoop2Body]
  simp only [h2, ↓reduceDIte]

private theorem vecLoop2Body_stop {α : Type} (op : α → α → α) (A B C : Nat → α)
    (i n : Nat) (h2 : ¬ i + 2 ≤ n) :
    vecLoop2Body op A B C i n = (C, i) := by
  rw [vecLoop2Body]
  simp only [h2, ↓reduceDIte]

theorem vecLoop2WithTail_equiv_scalarLoop {α : Type} (op : α → α → α) (A B C : Nat → α)
    (i n : Nat) :
    vecLoop2WithTail op A B C i n = scalarLoop op A B C i n := by
  unfold vecLoop2WithTail
  by_cases h2 : i + 2 ≤ n
  · have hi0 : i < n := by omega
    have hi1 : i + 1 < n := by omega
    have hbody := vecLoop2Body_step op A B C i n h2
    have hsc1 := scalarLoop_step op A B C i n hi0
    have hsc2 := scalarLoop_step op A B (updateElem C i (op (A i) (B i))) (i + 1) n hi1
    have ih := vecLoop2WithTail_equiv_scalarLoop op A B
      (updateElem (updateElem C i (op (A i) (B i))) (i + 1) (op (A (i + 1)) (B (i + 1))))
      (i + 2) n
    unfold vecLoop2WithTail at ih
    rw [hbody, ih, ← hsc2, ← hsc1]
  · rw [vecLoop2Body_stop op A B C i n h2]
termination_by n - i

/-- Exact count of vector iterations executed by `vecLoop2Body`: `(n - i) / 2`. -/
def vecLoop2Iters (i n : Nat) : Nat :=
  if h : i + 2 ≤ n then
    1 + vecLoop2Iters (i + 2) n
  else
    0
termination_by n - i

theorem vecLoop2Iters_eq_div2 (i n : Nat) :
    vecLoop2Iters i n = (n - i) / 2 := by
  unfold vecLoop2Iters
  by_cases h2 : i + 2 ≤ n
  · simp only [h2, ↓reduceDIte]
    rw [vecLoop2Iters_eq_div2 (i + 2) n]
    omega
  · simp only [h2, ↓reduceDIte]
    omega
termination_by n - i

/-- The scalar epilogue after `vecLoop2Body` processes at most 1 remaining element (`(n - i) % 2`). -/
theorem vecLoop2Body_tail_rem {α : Type} (op : α → α → α) (A B C : Nat → α) (i n : Nat) :
    n - (vecLoop2Body op A B C i n).2 = (n - i) % 2 := by
  unfold vecLoop2Body
  by_cases h2 : i + 2 ≤ n
  · simp only [h2, ↓reduceDIte]
    rw [vecLoop2Body_tail_rem op A B
      (updateElem (updateElem C i (op (A i) (B i))) (i + 1) (op (A (i + 1)) (B (i + 1))))
      (i + 2) n]
    omega
  · simp only [h2, ↓reduceDIte]
    omega
termination_by n - i


/-! ============================================================================
    Part 3: `return_call` (`0x12`) TCO Frame Reuse Soundness & Stack Depth Bound
    ============================================================================ -/

/-- Wasm32 function result value type (matching `WASM_VAL` / `wasm_is_block_valtype`). -/
inductive WasmValTy where
  | void
  | i32
  | i64
  | f64
  | v128
  deriving DecidableEq, Repr

/-- Tail-call-relevant Wasm32 function body IR for call-stack operational semantics. -/
inductive TcoExpr where
  | retVal (v : Nat)
  | callThenRet (callee : Nat) (args : List Nat)
  | returnCall (callee : Nat) (args : List Nat)
  | callThenCont (callee : Nat) (args : List Nat) (k : Nat → TcoExpr)
  | branchIf (cond : Bool) (tBranch fBranch : TcoExpr)
  | trap

/-- Function descriptor in a Wasm32 module table. -/
structure WasmFnDef where
  paramCount : Nat
  resultTy : WasmValTy
  body : List Nat → TcoExpr

/-- Module function table indexed by `fnIdx : Nat`. -/
abbrev WasmModEnv := Nat → Option WasmFnDef

/-- Call-stack continuation frame.
    - `idRet resTy` is pushed by an unoptimized tail-position `call; return` (growing the
      call stack by `+1` and forwarding the callee's return value unchanged).
    - `bindCont resTy k` is pushed by a non-tail call whose result feeds continuation `k`. -/
inductive ContFrame where
  | idRet (resTy : WasmValTy)
  | bindCont (resTy : WasmValTy) (k : Nat → TcoExpr)

/-- Observable execution outcome of the Wasm32 call-stack machine. -/
inductive EvalOutcome where
  | returned (v : Nat)
  | trapped
  | outOfFuel
  | stackOverflow
  deriving DecidableEq, Repr

/-- Active machine state: current expression, active frame result type, and caller stack. -/
structure MachineState where
  expr : TcoExpr
  curResTy : WasmValTy
  stack : List ContFrame

/-- Small-step transition of the Wasm32 call-stack machine.
    - `callThenRet`: checks callee existence, arity, and signature; pushes `ContFrame.idRet`
      (stack depth increases by `+1`).
    - `returnCall`: checks callee existence, arity, and **strict result-type equality**
      (`calleeDef.resultTy = curResTy`); **reuses the current frame in place** (stack depth
      remains invariant `+0`). -/
inductive StepResult where
  | next (st : MachineState)
  | done (v : Nat)
  | trap

def stepMachine (env : WasmModEnv) (st : MachineState) : StepResult :=
  match st.expr with
  | .trap => .trap
  | .branchIf cond tB fB =>
      .next { st with expr := if cond then tB else fB }
  | .retVal v =>
      match st.stack with
      | [] => .done v
      | .idRet _ :: rest =>
          .next { expr := .retVal v, curResTy := st.curResTy, stack := rest }
      | .bindCont callerResTy k :: rest =>
          .next { expr := k v, curResTy := callerResTy, stack := rest }
  | .callThenRet callee args =>
      match env callee with
      | none => .trap
      | some fdef =>
          if fdef.paramCount = args.length && fdef.resultTy = st.curResTy then
            .next {
              expr := fdef.body args,
              curResTy := fdef.resultTy,
              stack := ContFrame.idRet st.curResTy :: st.stack
            }
          else
            .trap
  | .returnCall callee args =>
      match env callee with
      | none => .trap
      | some fdef =>
          if fdef.paramCount = args.length && fdef.resultTy = st.curResTy then
            .next {
              expr := fdef.body args,
              curResTy := fdef.resultTy,
              stack := st.stack
            }
          else
            .trap
  | .callThenCont callee args k =>
      match env callee with
      | none => .trap
      | some fdef =>
          if fdef.paramCount = args.length then
            .next {
              expr := fdef.body args,
              curResTy := fdef.resultTy,
              stack := ContFrame.bindCont st.curResTy k :: st.stack
            }
          else
            .trap

/-- Fuel-bounded execution with explicit finite call-stack depth bound `maxDepth`. -/
def runBounded (env : WasmModEnv) (maxDepth : Nat) : Nat → MachineState → EvalOutcome
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
      if st.stack.length > maxDepth then
        .stackOverflow
      else
        match stepMachine env st with
        | .done v => .returned v
        | .trap => .trapped
        | .next st' => runBounded env maxDepth fuel st'

/-- Unbounded-stack fuel execution (for pure semantic equivalence without stack-limit traps). -/
def runUnbounded (env : WasmModEnv) : Nat → MachineState → EvalOutcome
  | 0, _ => .outOfFuel
  | fuel + 1, st =>
      match stepMachine env st with
      | .done v => .returned v
      | .trap => .trapped
      | .next st' => runUnbounded env fuel st'

/-- Theorem 1 (Frame Reuse Stack-Depth Invariance):
    `return_call` preserves call-stack depth identically (`st'.stack.length = st.stack.length`),
    whereas unoptimized `call; return` strictly increases stack depth by `+1`. -/
theorem returnCall_preserves_stack_depth (env : WasmModEnv) (callee : Nat) (args : List Nat)
    (resTy : WasmValTy) (stk : List ContFrame) (fdef : WasmFnDef)
    (hfn : env callee = some fdef)
    (harity : fdef.paramCount = args.length)
    (hsig : fdef.resultTy = resTy) :
    stepMachine env ⟨.returnCall callee args, resTy, stk⟩ =
      .next ⟨fdef.body args, fdef.resultTy, stk⟩ ∧
    stepMachine env ⟨.callThenRet callee args, resTy, stk⟩ =
      .next ⟨fdef.body args, fdef.resultTy, ContFrame.idRet resTy :: stk⟩ := by
  simp [stepMachine, hfn, harity, hsig]

/-- Strips redundant identity-return (`ContFrame.idRet`) frames from a continuation stack. -/
def stripIdRets : List ContFrame → List ContFrame
  | [] => []
  | .idRet _ :: rest => stripIdRets rest
  | .bindCont r k :: rest => .bindCont r k :: stripIdRets rest

theorem stripIdRets_length_le (stk : List ContFrame) :
    (stripIdRets stk).length ≤ stk.length := by
  induction stk with
  | nil => simp [stripIdRets]
  | cons f rest ih =>
      cases f with
      | idRet _ =>
          simp only [stripIdRets, List.length_cons]
          omega
      | bindCont _ _ =>
          simp only [stripIdRets, List.length_cons]
          omega

/-- TCO compiler rewrite on a `TcoExpr`: replaces `callThenRet` with `returnCall`
    (when `tailCallEnabled = true` and `cryptosafe = false`), leaving non-tail calls intact. -/
def tcoRewriteExpr (tailCallEnabled cryptosafe : Bool) : TcoExpr → TcoExpr
  | .retVal v => .retVal v
  | .callThenRet callee args =>
      if tailCallEnabled && !cryptosafe then .returnCall callee args
      else .callThenRet callee args
  | .returnCall callee args => .returnCall callee args
  | .callThenCont callee args k =>
      .callThenCont callee args (fun v => tcoRewriteExpr tailCallEnabled cryptosafe (k v))
  | .branchIf c tB fB =>
      .branchIf c (tcoRewriteExpr tailCallEnabled cryptosafe tB)
                  (tcoRewriteExpr tailCallEnabled cryptosafe fB)
  | .trap => .trap

/-- TCO compiler rewrite on a `ContFrame` stack (rewriting continuations and dropping `idRet`). -/
def tcoRewriteStack (tailCallEnabled cryptosafe : Bool) : List ContFrame → List ContFrame
  | [] => []
  | .idRet _ :: rest =>
      if tailCallEnabled && !cryptosafe then tcoRewriteStack tailCallEnabled cryptosafe rest
      else .idRet WasmValTy.void :: tcoRewriteStack tailCallEnabled cryptosafe rest
  | .bindCont r k :: rest =>
      .bindCont r (fun v => tcoRewriteExpr tailCallEnabled cryptosafe (k v)) ::
        tcoRewriteStack tailCallEnabled cryptosafe rest

/-- TCO compiler rewrite on a whole module environment `WasmModEnv`. -/
def tcoRewriteEnv (tailCallEnabled cryptosafe : Bool) (env : WasmModEnv) : WasmModEnv :=
  fun idx =>
    match env idx with
    | none => none
    | some fdef =>
        some { fdef with body := fun args => tcoRewriteExpr tailCallEnabled cryptosafe (fdef.body args) }

/-- `@cryptosafe` non-interference: when `cryptosafe = true`, `tcoRewriteExpr` is the
    exact identity function (zero rewrites). -/
theorem tcoRewriteExpr_cryptosafe_identity (tailCallEnabled : Bool) (e : TcoExpr) :
    tcoRewriteExpr tailCallEnabled true e = e := by
  induction e with
  | retVal _ => rfl
  | callThenRet _ _ => simp [tcoRewriteExpr]
  | returnCall _ _ => rfl
  | callThenCont callee args k ih =>
      simp only [tcoRewriteExpr]
      congr 1
      funext v
      exact ih v
  | branchIf c tB fB iht ihf =>
      simp [tcoRewriteExpr, iht, ihf]
  | trap => rfl

/-- Core TCO Bisimulation Theorem (`return_call` frame reuse soundness):
    If an unoptimized module `env` terminates from state `st` in `fuel` steps with observable
    outcome `out` (`returned v` or `trapped`), then the TCO-optimized module
    `tcoRewriteEnv true false env` starting from the frame-collapsed state
    `⟨tcoRewriteExpr true false st.expr, st.curResTy, tcoRewriteStack true false st.stack⟩`
    terminates with the **exact same observable outcome** `out` within `fuel` steps! -/
theorem tco_bisimulation_sound (env : WasmModEnv) (fuel : Nat) (st : MachineState)
    (out : EvalOutcome)
    (hterm : out ≠ .outOfFuel)
    (hrun : runUnbounded env fuel st = out) :
    ∃ fuel' ≤ fuel,
      runUnbounded (tcoRewriteEnv true false env) fuel'
        ⟨tcoRewriteExpr true false st.expr, st.curResTy, tcoRewriteStack true false st.stack⟩ = out := by
  induction fuel generalizing st with
  | zero =>
      simp [runUnbounded] at hrun
      exact absurd hrun.symm hterm
  | succ n ih =>
      rcases st with ⟨expr, curResTy, stack⟩
      cases expr with
      | trap =>
          simp [runUnbounded, stepMachine] at hrun
          refine ⟨1, by omega, ?_⟩
          simp [runUnbounded, stepMachine, tcoRewriteExpr, hrun]
      | branchIf cond tB fB =>
          simp only [runUnbounded, stepMachine] at hrun
          have ⟨f', hfle, hrun'⟩ := ih ⟨if cond then tB else fB, curResTy, stack⟩ hrun
          refine ⟨f' + 1, by omega, ?_⟩
          cases cond <;> simpa [runUnbounded, stepMachine, tcoRewriteExpr] using hrun'
      | retVal v =>
          cases stack with
          | nil =>
              simp [runUnbounded, stepMachine] at hrun
              refine ⟨1, by omega, ?_⟩
              simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteStack, hrun]
          | cons fr rest =>
              cases fr with
              | idRet r =>
                  simp only [runUnbounded, stepMachine] at hrun
                  have ⟨f', hfle, hrun'⟩ := ih ⟨.retVal v, curResTy, rest⟩ hrun
                  refine ⟨f', by omega, ?_⟩
                  simpa [tcoRewriteExpr, tcoRewriteStack] using hrun'
              | bindCont callerResTy k =>
                  simp only [runUnbounded, stepMachine] at hrun
                  have ⟨f', hfle, hrun'⟩ := ih ⟨k v, callerResTy, rest⟩ hrun
                  refine ⟨f' + 1, by omega, ?_⟩
                  simpa [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteStack] using hrun'
      | callThenRet callee args =>
          simp only [runUnbounded, stepMachine] at hrun
          cases hfn : env callee with
          | none =>
              rw [hfn] at hrun
              simp only at hrun
              refine ⟨1, by omega, ?_⟩
              simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hrun]
          | some fdef =>
              rw [hfn] at hrun
              by_cases hok : (fdef.paramCount = args.length && fdef.resultTy = curResTy) = true
              · simp only [hok, ↓reduceIte] at hrun
                have ⟨f', hfle, hrun'⟩ := ih ⟨fdef.body args, fdef.resultTy, ContFrame.idRet curResTy :: stack⟩ hrun
                refine ⟨f' + 1, by omega, ?_⟩
                simp only [runUnbounded, stepMachine, tcoRewriteExpr, Bool.and_self, Bool.not_false,
                  ↓reduceIte, tcoRewriteEnv, hfn, hok]
                simpa [tcoRewriteStack] using hrun'
              · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun
                refine ⟨1, by omega, ?_⟩
                simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hok, hrun]
      | returnCall callee args =>
          simp only [runUnbounded, stepMachine] at hrun
          cases hfn : env callee with
          | none =>
              rw [hfn] at hrun
              simp only at hrun
              refine ⟨1, by omega, ?_⟩
              simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hrun]
          | some fdef =>
              rw [hfn] at hrun
              by_cases hok : (fdef.paramCount = args.length && fdef.resultTy = curResTy) = true
              · simp only [hok, ↓reduceIte] at hrun
                have ⟨f', hfle, hrun'⟩ := ih ⟨fdef.body args, fdef.resultTy, stack⟩ hrun
                refine ⟨f' + 1, by omega, ?_⟩
                simp only [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hok,
                  ↓reduceIte]
                exact hrun'
              · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun
                refine ⟨1, by omega, ?_⟩
                simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hok, hrun]
      | callThenCont callee args k =>
          simp only [runUnbounded, stepMachine] at hrun
          cases hfn : env callee with
          | none =>
              rw [hfn] at hrun
              simp only at hrun
              refine ⟨1, by omega, ?_⟩
              simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hrun]
          | some fdef =>
              rw [hfn] at hrun
              by_cases hok : fdef.paramCount = args.length
              · simp only [hok, ↓reduceIte] at hrun
                have ⟨f', hfle, hrun'⟩ := ih ⟨fdef.body args, fdef.resultTy, ContFrame.bindCont curResTy k :: stack⟩ hrun
                refine ⟨f' + 1, by omega, ?_⟩
                simp only [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hok,
                  ↓reduceIte]
                simpa [tcoRewriteStack] using hrun'
              · simp only [hok, ↓reduceIte] at hrun
                refine ⟨1, by omega, ?_⟩
                simp [runUnbounded, stepMachine, tcoRewriteExpr, tcoRewriteEnv, hfn, hok, hrun]

/-- Concrete tail-recursive countdown/accumulator module (`sum_tail(n, acc)` from
    `zed/backend/wasm_full/lower_demos.zed`) showing O(1) constant stack depth for
    arbitrary recursion depth `n : Nat` under `return_call`, vs. stack overflow under
    unoptimized `call; return`. -/
def sumTailFn (useReturnCall : Bool) : WasmFnDef :=
  { paramCount := 2,
    resultTy := .i64,
    body := fun args =>
      match args with
      | [n, acc] =>
          if n = 0 then .retVal acc
          else if useReturnCall then .returnCall 0 [n - 1, acc + n]
          else .callThenRet 0 [n - 1, acc + n]
      | _ => .trap }

def sumTailEnv (useReturnCall : Bool) : WasmModEnv :=
  fun idx => if idx = 0 then some (sumTailFn useReturnCall) else none

/-- Arithmetic helper: exact closed-form triangular sum accumulated by `sum_tail`. -/
def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + triSum n

/-- Constant-depth `O(1)` stack theorem for `return_call`:
    For ANY recursion depth `n : Nat` and ANY stack bound `maxDepth ≥ 0`, `sum_tail`
    compiled with `return_call` executes with call-stack depth strictly `0` at every step,
    never overflows the stack, and returns `acc + triSum n`. -/
private theorem runBounded_succ (env : WasmModEnv) (maxDepth fuel : Nat) (st : MachineState) :
    runBounded env maxDepth (fuel + 1) st =
      if st.stack.length > maxDepth then .stackOverflow
      else match stepMachine env st with
        | .done v => .returned v
        | .trap => .trapped
        | .next st' => runBounded env maxDepth fuel st' := rfl

theorem sumTail_returnCall_constant_stack_depth (maxDepth n acc : Nat) :
    runBounded (sumTailEnv true) maxDepth (n + 1)
      ⟨(sumTailFn true).body [n, acc], .i64, []⟩ = .returned (acc + triSum n) := by
  induction n generalizing acc with
  | zero =>
      simp [runBounded, stepMachine, sumTailFn, triSum]
  | succ k ih =>
      have hstep :
          stepMachine (sumTailEnv true) ⟨(sumTailFn true).body [k + 1, acc], .i64, []⟩ =
            .next ⟨(sumTailFn true).body [k, acc + (k + 1)], .i64, []⟩ := by
        simp [sumTailFn, stepMachine, sumTailEnv]
      rw [runBounded_succ]
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte, hstep]
      rw [ih (acc + (k + 1))]
      simp only [triSum]
      congr 1
      omega

/-- Self-tail recursion loop-latch parallel parameter update (`emit_wasm_self_tail_latch` in
    `wasm_opt_tail_call.zed`):
    Given operand stack `[top, ...] ++ rest` with `xs.length = k`, executing
    `local.set (k-1); ...; local.set 0` updates `locals[j] := xs[k - 1 - j]!` for all
    `j < k` and preserves `locals[j]` for all `j ≥ k` while leaving `rest` on the stack. -/
def execReverseLocalSets (locals : Nat → Nat) (stack : List Nat) : Nat → (Nat → Nat) × List Nat
  | 0 => (locals, stack)
  | k + 1 =>
      match stack with
      | [] => (locals, [])
      | top :: rest =>
          execReverseLocalSets (updateElem locals k top) rest k

theorem execReverseLocalSets_spec (locals : Nat → Nat) (xs rest : List Nat) :
    let k := xs.length
    let (locals', stack') := execReverseLocalSets locals (xs ++ rest) k
    stack' = rest ∧
    (∀ j, j < k → locals' j = xs[k - 1 - j]!) ∧
    (∀ j, k ≤ j → locals' j = locals j) := by
  induction xs generalizing locals with
  | nil =>
      simp [execReverseLocalSets]
  | cons a tl ih =>
      simp only [List.length_cons, List.cons_append]
      unfold execReverseLocalSets
      have hih := ih (updateElem locals tl.length a)
      refine ⟨hih.1, ?_, ?_⟩
      · intro j hj
        by_cases hlt : j < tl.length
        · have h1 := hih.2.1 j hlt
          rw [h1]
          have hidx : tl.length + 1 - 1 - j = (tl.length - 1 - j) + 1 := by omega
          rw [hidx]
          simp [List.getElem!_eq_getElem?_getD]
        · have heq : j = tl.length := by omega
          subst heq
          have h2 := hih.2.2 tl.length (Nat.le_refl _)
          rw [h2]
          have hzero : tl.length + 1 - 1 - tl.length = 0 := by omega
          rw [hzero]
          simp [updateElem]
      · intro j hj
        have h2 := hih.2.2 j (by omega)
        rw [h2]
        have hne : j ≠ tl.length := by omega
        simp [updateElem, hne]

/-- Corollary for `args.reverse ++ rest` (standard Wasm stack order where `arg_0` is pushed
    first and `arg_{p-1}` is on top): `local.set (p-1) .. local.set 0` binds every
    parameter `locals[j] = args[j]!` simultaneously without clobbering any local. -/
theorem selfTail_reverse_localSet_binds_params (locals : Nat → Nat) (args rest : List Nat) :
    let (locals', stack') := execReverseLocalSets locals (args.reverse ++ rest) args.length
    stack' = rest ∧
    (∀ j, j < args.length → locals' j = args[j]!) ∧
    (∀ j, args.length ≤ j → locals' j = locals j) := by
  have hspec := execReverseLocalSets_spec locals args.reverse rest
  simp only [List.length_reverse] at hspec
  refine ⟨hspec.1, ?_, hspec.2.2⟩
  intro j hj
  rw [hspec.2.1 j hj]
  have hrev : args.reverse[args.length - 1 - j]? = args[j]? := by
    rw [List.getElem?_reverse (by omega)]
    congr 1
    omega
  simp [List.getElem!_eq_getElem?_getD, hrev]

/-- Function-frame branch-depth adjustment (`rewrite_br_table` / `br` / `br_if` in
    `wasm_opt_tail_call.zed`):
    When wrapping a function body in an outer `loop <result_type> ... end` (increasing
    nesting depth of the function frame by `+1`), adjusting every branch target `t` at
    block nesting `depth` via `if t == depth then t + 1 else t` preserves the exact
    resolved target frame (inner blocks `t < depth` stay at `t`, while function-frame
    exits `t = depth` target the shifted function frame `depth + 1`). -/
def adjustBranchTarget (depth target : Nat) : Nat :=
  if target = depth then target + 1 else target

/-- Resolves a relative Wasm branch target `t` at nesting `depth` into either
    `none` (function-frame return) or `some innerLevel` (inner block index from root). -/
def resolveBranchTarget (depth target : Nat) : Option Nat :=
  if target = depth then none
  else if target < depth then some (depth - 1 - target)
  else none

theorem adjustBranchTarget_preserves_resolution (depth target : Nat) (hvalid : target ≤ depth) :
    resolveBranchTarget (depth + 1) (adjustBranchTarget depth target) =
      match resolveBranchTarget depth target with
      | none => none
      | some lvl => some (lvl + 1) := by
  unfold adjustBranchTarget resolveBranchTarget
  by_cases heq : target = depth
  · subst heq
    simp
  · have hlt : target < depth := by omega
    have hne : target ≠ depth + 1 := by omega
    have hlt2 : target < depth + 1 := by omega
    simp only [heq, ↓reduceIte, hlt, hne, hlt2]
    congr 1
    omega

/-- `@cryptosafe` guard for `emit_wasm_return_call` (`wasm_simd128_tailcall_opt.zed`). -/
def emitReturnCallChecked (fnIdx : Nat) (tailCallEnabled cryptosafe : Bool) : Option (Nat × Nat) :=
  if cryptosafe then none
  else some (if tailCallEnabled then 0x12 else 0x10, fnIdx)

theorem emitReturnCallChecked_cryptosafe_rejects (fnIdx : Nat) (tailCallEnabled : Bool) :
    emitReturnCallChecked fnIdx tailCallEnabled true = none := rfl


/-! ============================================================================
    Part 4: Six Constructive Negative Controls (Proving Every Guard Is Necessary)
    ============================================================================ -/

/-- Neg Ctrl 1: Unsigned 32-bit `memarg.offset` wraparound hazard.
    With `curOff = 4294967288` (`0xFFFFFFF8`) and `delta = 16`, wrapping mod `2^32` gives `8`,
    turning an OOB address (`4294967304`) into an in-bounds aliased read at `8`.
    `checkedFoldOffset` rejects it fail-closed (`= none`). -/
theorem neg_ctrl_1_u32_offset_wrap_rejected :
    checkedFoldOffset 4294967288 16 = none ∧
    ((4294967288 + 16) % U32_MOD = 8) ∧
    (4294967288 + 16 ≠ 8) := by
  decide

/-- Neg Ctrl 2: Negative signed `i32` delta hazard.
    With `base = 4`, `curOff = 16`, `delta = -8` (`0xFFFFFFF8`), Wasm `i32.add` computes
    `(4 + 0xFFFFFFF8) mod 2^32 = 4294967292` (ea = `4294967308`, OOB trap), whereas naive
    folding into `curOff + (-8) = 8` computes `ea = 12` (in-bounds!).
    `checkedFoldOffset` rejects negative deltas (`= none`). -/
theorem neg_ctrl_2_neg_delta_rejected :
    checkedFoldOffset 16 (-8) = none ∧
    wasmEffectiveAddr ((4 : UInt32) + UInt32.ofNat 4294967288) 16 ≠ wasmEffectiveAddr (4 : UInt32) 8 := by
  decide

/-- Neg Ctrl 3: `shl 3` shift overflow hazard.
    At `idxK = 536870912` (`0x2000_0000`), `idxK * 8 = 2^32 ≡ 0 (mod 2^32)` wraps to `0` in
    32-bit shift; `checkedFoldShl3Offset` rejects every `idxK > MAX_SHL3_IDX`. -/
theorem neg_ctrl_3_shl3_overflow_rejected :
    checkedFoldShl3Offset 0 536870912 = none ∧
    checkedFoldShl3Offset 0 (MAX_SHL3_IDX + 1) = none ∧
    ((536870912 * 8) % U32_MOD = 0) := by
  decide

/-- Neg Ctrl 4: Mismatched `return_call` result type traps fail-closed.
    Rewriting a call to a function with `resultTy = .i32` inside a caller with `resultTy = .i64`
    is rejected by the machine's signature guard. -/
theorem neg_ctrl_4_mismatched_return_call_sig_traps :
    let env : WasmModEnv := fun idx =>
      if idx = 0 then some ⟨0, .i32, fun _ => .retVal 42⟩ else none
    stepMachine env ⟨.returnCall 0 [], .i64, []⟩ = .trap := by
  rfl

/-- Neg Ctrl 5: Unoptimized `call; return` overflows a finite stack (`maxDepth = 2`) on
    `sum_tail(3, 0)`, whereas `return_call` succeeds in constant `0` stack depth. -/
theorem neg_ctrl_5_call_ret_overflows_where_return_call_succeeds :
    runBounded (sumTailEnv false) 2 20 ⟨(sumTailFn false).body [3, 0], .i64, []⟩ = .stackOverflow ∧
    runBounded (sumTailEnv true) 2 20 ⟨(sumTailFn true).body [3, 0], .i64, []⟩ = .returned 6 := by
  decide

/-- Neg Ctrl 6: Unverified `i64x2.add` wraps modulo `2^64` on large values (where Zed's
    BigInt promotion is required), and `@cryptosafe` blocks `return_call` emission. -/
theorem neg_ctrl_6_i64x2_wrap_and_cryptosafe_guard :
    (i64x2Add ⟨UInt64.ofNat (2 ^ 64 - 1), 0⟩ ⟨1, 0⟩).lo.toNat = 0 ∧
    emitReturnCallChecked 0 true true = none := by
  decide


/-! ============================================================================
    Part 5: Master Soundness Theorem & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Master Soundness Theorem for Wasm32 `memarg.offset` folding, SIMD128 lane split &
    2-wide loop vectorization, and `return_call` (`0x12`) TCO frame reuse. -/
theorem wasm_simd128_return_call_master_sound :
    -- (1) Checked `memarg.offset` folding bounds & exact linear-memory equivalence (no u32 wrap)
    (∀ (mem : ByteMem) (base : UInt32) (curOff delta : Int) (off' width : Nat) (bs : List UInt8),
      checkedFoldOffset curOff delta = some off' →
      base.toNat + delta.toNat < U32_MOD →
      off' ≤ U32_MAX ∧
      readBytes mem (wasmEffectiveAddr (base + UInt32.ofNat delta.toNat) curOff.toNat) width =
        readBytes mem (wasmEffectiveAddr base off') width ∧
      writeBytes mem (wasmEffectiveAddr (base + UInt32.ofNat delta.toNat) curOff.toNat) bs =
        writeBytes mem (wasmEffectiveAddr base off') bs) ∧
    -- (2) Checked `shl 3` scaled offset folding exact effective-address equivalence
    (∀ (base : UInt32) (curOff idxK : Int) (off' : Nat),
      checkedFoldShl3Offset curOff idxK = some off' →
      base.toNat + idxK.toNat * 8 < U32_MOD →
      off' ≤ U32_MAX ∧
      wasmEffectiveAddr (base + UInt32.ofNat (idxK.toNat * 8)) curOff.toNat =
        wasmEffectiveAddr base off') ∧
    -- (3) SIMD128 16-byte `v128.load`/`v128.store` ↔ dual 8-byte lane split equivalence
    (∀ (mem : ByteMem) (ea : Nat) (v : V128x2),
      load16 mem ea =
        (match load8 mem ea, load8 mem (ea + 8) with
         | some loB, some hiB => some (loB ++ hiB)
         | _, _ => none) ∧
      store16x2 mem ea v =
        (match store8 mem ea v.lo with
         | none => none
         | some m1 => store8 m1 (ea + 8) v.hi)) ∧
    -- (4) 2-wide SIMD128 vector loop + scalar epilogue exact extensional equivalence
    (∀ (op : UInt64 → UInt64 → UInt64) (A B C : Nat → UInt64) (i n : Nat),
      vecLoop2WithTail op A B C i n = scalarLoop op A B C i n ∧
      vecLoop2Iters i n = (n - i) / 2) ∧
    -- (5) `return_call` (`0x12`) TCO bisimulation preserving observable outcomes
    (∀ (env : WasmModEnv) (fuel : Nat) (st : MachineState) (out : EvalOutcome),
      out ≠ .outOfFuel →
      runUnbounded env fuel st = out →
      ∃ fuel' ≤ fuel,
        runUnbounded (tcoRewriteEnv true false env) fuel'
          ⟨tcoRewriteExpr true false st.expr, st.curResTy, tcoRewriteStack true false st.stack⟩ = out) ∧
    -- (6) Arbitrary-depth O(1) constant stack depth under `return_call` + `@cryptosafe` identity
    (∀ (maxDepth n acc : Nat),
      runBounded (sumTailEnv true) maxDepth (n + 1)
        ⟨(sumTailFn true).body [n, acc], .i64, []⟩ = .returned (acc + triSum n)) ∧
    (∀ (tailCallEnabled : Bool) (e : TcoExpr),
      tcoRewriteExpr tailCallEnabled true e = e) ∧
    -- (7) Constructive negative controls
    (checkedFoldOffset 4294967288 16 = none ∧
     checkedFoldOffset 16 (-8) = none ∧
     checkedFoldShl3Offset 0 536870912 = none ∧
     emitReturnCallChecked 0 true true = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mem base curOff delta off' width bs hfold hnoWrap
    have hb := checkedFoldOffset_bounds hfold
    have hrw := mem_read_write_fold_exact (mem := mem) (width := width) (bs := bs) hfold hnoWrap
    exact ⟨hb.2.2.1, hrw.1, hrw.2⟩
  · intro base curOff idxK off' hfold hnoWrap
    exact ⟨(checkedFoldShl3Offset_bounds hfold).2.2.2.2.1, ea_fold_shl3_exact hfold hnoWrap⟩
  · intro mem ea v
    exact ⟨v128_load_split_dual_lane8 mem ea, v128_store_split_dual_lane8 mem ea v⟩
  · intro op A B C i n
    exact ⟨vecLoop2WithTail_equiv_scalarLoop op A B C i n, vecLoop2Iters_eq_div2 i n⟩
  · intro env fuel st out hterm hrun
    exact tco_bisimulation_sound env fuel st out hterm hrun
  · intro maxDepth n acc
    exact sumTail_returnCall_constant_stack_depth maxDepth n acc
  · intro tailCallEnabled e
    exact tcoRewriteExpr_cryptosafe_identity tailCallEnabled e
  · exact ⟨neg_ctrl_1_u32_offset_wrap_rejected.1,
           neg_ctrl_2_neg_delta_rejected.1,
           neg_ctrl_3_shl3_overflow_rejected.1,
           neg_ctrl_6_i64x2_wrap_and_cryptosafe_guard.2⟩

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.checkedFoldOffset_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms checkedFoldOffset_bounds

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.ea_fold_standard_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ea_fold_standard_exact

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.ea_fold_shl3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ea_fold_shl3_exact

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.v128_load_split_dual_lane8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms v128_load_split_dual_lane8

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.v128_store_split_dual_lane8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms v128_store_split_dual_lane8

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.vecLoop2WithTail_equiv_scalarLoop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms vecLoop2WithTail_equiv_scalarLoop

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.tco_bisimulation_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tco_bisimulation_sound

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.sumTail_returnCall_constant_stack_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumTail_returnCall_constant_stack_depth

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.selfTail_reverse_localSet_binds_params' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms selfTail_reverse_localSet_binds_params

/-- info: 'ZedVerify.WasmSimd128ReturnCallSound.wasm_simd128_return_call_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms wasm_simd128_return_call_master_sound

#print axioms wasm_simd128_return_call_master_sound

end ZedVerify.WasmSimd128ReturnCallSound
