/-!
# Standalone 0-Import Playground Wasm Linear-Memory ABI Bounds Safety & Live-Slice Isolation

Wave w94 (`w94_lean_10_playground_wasm_iso`) — Zero-Trust Lean 4.36.0 Formal Soundness Proof.
Models the standalone 0-import browser playground WebAssembly ABI defined in:
- `docs/site/wasm/playground_main.zed` (`PG_HEAP_BASE`, `PG_HEAP_LIMIT`, `PG_U32_MASK`,
  `pack_ptr_len`, `unpack_ptr`, `unpack_len`, `alloc`, `dealloc`, `eval_zed`, `check_zed`,
  `format_zed`)
- `docs/site/runtime/playground_wasm.js` (`REQUIRED_PLAYGROUND_EXPORTS`,
  `validatePlaygroundWasmModule`, `instantiatePlaygroundCompiler` / `invoke`)

## Proved Properties

1. **0-Import Standalone Module Contract**: A validated playground Wasm module imports zero host
   functions/memories/tables/globals (`imports = []`) and exports the exact 6 required ABI
   symbols (`memory` as `.memory`; `alloc`, `dealloc`, `eval_zed`, `check_zed`, `format_zed` as
   `.func`).
2. **64-Bit `(outPtr << 32) | outLen` Packing Bijection & Sentinel Separation**: Proves exact
   `Nat` and `BitVec 64` round-trip (`unpackPtr (packPtrLen ptr len) = ptr`,
   `unpackLen (packPtrLen ptr len) = len`), injectivity on 32-bit operands, and strict separation
   of non-null buffers (`ptr > 0`) from the fail-closed `0` error sentinel.
3. **Linear-Memory Bounds Safety & 64 KiB Page Alignment**: Proves every allocated live slice
   lies strictly above the 64 KiB null-guard/stack region (`[0, PG_HEAP_BASE)`), respects
   `len ≤ PG_HEAP_LIMIT` (`16 MiB`), stays strictly within `memSize < 2^32`, and preserves
   64 KiB page alignment across `memory.grow`.
4. **Fail-Closed `alloc`, `dealloc`, `eval_zed`, `check_zed`, `format_zed` Guards**: Proves
   negative lengths, lengths exceeding `PG_HEAP_LIMIT`, out-of-memory requests, and pointers
   below `PG_HEAP_BASE` fail closed (`0` for `alloc`/`eval_zed`, `-1` for `dealloc`) with zero
   state mutation.
5. **Non-Overlapping Live-Slice Frame Isolation**: Maintains `PairwiseDisjoint` across all live
   slices in `WasmAbiState` across arbitrary traces of `alloc`, `dealloc`, `write`, `eval_zed`,
   and `memory.grow`, proving that writing arbitrary bytes to any live slice leaves every byte
   of every other live slice and the entire null-guard region `[0, PG_HEAP_BASE)` bit-identical.
6. **End-to-End Host `invoke` Lifecycle Soundness**: Proves the full JS host bridge sequence
   (`alloc` -> write input -> `eval_zed` -> `dealloc(in)` -> unpack & read output -> `dealloc(out)`)
   preserves `AbiStateInv`, keeps input and output slices disjoint, returns the exact output
   payload bytes untouched, and leaks zero live slices.
7. **Constructive Negative-Control Counterexamples**: Six negative controls proving that
   relaxing any guard (unexpected WASI import, 32-bit overflow in `pack_ptr_len`, pointer below
   `PG_HEAP_BASE`, negative/oversize lengths, overlapping slices, or OOM allocation) breaks
   the corresponding safety property.

Pure Lean 4 core (`Init` only); zero `sorry`, `admit`, `axiom`, `unsafe`, `partial`, or
`native_decide`. Kernel-verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.PlaygroundWasmAbiIsolationSound

-- ============================================================================
-- Section 1: Standalone 0-Import Module & Playground Linear-Memory Constants
-- ============================================================================

/-- 64 KiB Wasm32 linear-memory page size (`2^16`). -/
def PAGE_SIZE : Nat := 65536

/-- Base byte address of the playground heap (`PG_HEAP_BASE = 65536`), reserving `[0, 65536)` as
    the null-guard and shadow-stack region. -/
def PG_HEAP_BASE : Nat := 65536

/-- Maximum single playground ABI slice length (`PG_HEAP_LIMIT = 16777216`, 16 MiB). -/
def PG_HEAP_LIMIT : Nat := 16777216

/-- 32-bit unsigned bitmask (`PG_U32_MASK = 4294967295 = 2^32 - 1`). -/
def PG_U32_MASK : Nat := 4294967295

/-- Exclusive 32-bit modulus (`2^32 = 4294967296`). -/
def U32_MOD : Nat := 4294967296

/-- Exclusive 64-bit modulus (`2^64`). -/
def U64_MOD : Nat := U32_MOD * U32_MOD

/-- WebAssembly external descriptor kind. -/
inductive WasmExportKind where
  | func
  | memory
  | table
  | global
  deriving DecidableEq, Repr

/-- WebAssembly module import descriptor (`WebAssembly.Module.imports`). -/
structure WasmImport where
  modName : String
  fieldName : String
  kind : WasmExportKind
  deriving DecidableEq, Repr

/-- WebAssembly module export descriptor (`WebAssembly.Module.exports`). -/
structure WasmExport where
  name : String
  kind : WasmExportKind
  deriving DecidableEq, Repr

/-- Standalone playground Wasm module ABI interface. -/
structure PlaygroundAbiModule where
  imports : List WasmImport
  exports : List WasmExport
  deriving DecidableEq, Repr

/-- Exact 6 required ABI exports enforced by `docs/site/runtime/playground_wasm.js`. -/
def REQUIRED_ABI_EXPORTS : List (String × WasmExportKind) :=
  [ ("memory", .memory)
  , ("alloc", .func)
  , ("dealloc", .func)
  , ("eval_zed", .func)
  , ("check_zed", .func)
  , ("format_zed", .func)
  ]

/-- Looks up an export's kind by symbol name in a module's export table. -/
def lookupExportKind (exports : List WasmExport) (name : String) : Option WasmExportKind :=
  match exports with
  | [] => none
  | e :: rest => if e.name == name then some e.kind else lookupExportKind rest name

/-- Checks whether every required playground ABI export is present with its exact kind. -/
def hasAllRequiredExports (m : PlaygroundAbiModule) : Bool :=
  REQUIRED_ABI_EXPORTS.all fun (name, expectedKind) =>
    lookupExportKind m.exports name == some expectedKind

/-- Standalone 0-import playground Wasm module validation predicate. -/
def validateStandaloneModule (m : PlaygroundAbiModule) : Bool :=
  m.imports.isEmpty && hasAllRequiredExports m

/-- Proposition asserting a module is a valid 0-import standalone playground Wasm module. -/
def IsZeroImportStandalone (m : PlaygroundAbiModule) : Prop :=
  validateStandaloneModule m = true

instance (m : PlaygroundAbiModule) : Decidable (IsZeroImportStandalone m) :=
  inferInstanceAs (Decidable (validateStandaloneModule m = true))

/-- Theorem 1: Playground heap constants satisfy strict non-null and 32-bit non-overflow bounds. -/
theorem heap_constants_well_formed :
    0 < PG_HEAP_BASE ∧
    PG_HEAP_BASE = PAGE_SIZE ∧
    PG_HEAP_LIMIT ≤ PG_U32_MASK ∧
    PG_HEAP_BASE + PG_HEAP_LIMIT < U32_MOD ∧
    PG_U32_MASK + 1 = U32_MOD := by
  unfold PG_HEAP_BASE PAGE_SIZE PG_HEAP_LIMIT PG_U32_MASK U32_MOD
  omega

/-- Theorem 2: A validated standalone playground module has strictly zero Wasm imports. -/
theorem standalone_has_zero_imports {m : PlaygroundAbiModule}
    (h : IsZeroImportStandalone m) : m.imports = [] := by
  unfold IsZeroImportStandalone validateStandaloneModule at h
  cases hImp : m.imports with
  | nil => rfl
  | cons hd tl =>
    simp [hImp] at h

/-- Theorem 3: A validated standalone module exports every required ABI symbol with exact kind. -/
theorem standalone_exports_required {m : PlaygroundAbiModule}
    (h : IsZeroImportStandalone m) :
    ∀ p ∈ REQUIRED_ABI_EXPORTS, lookupExportKind m.exports p.1 = some p.2 := by
  unfold IsZeroImportStandalone validateStandaloneModule hasAllRequiredExports at h
  cases h1 : m.imports.isEmpty <;> simp [h1] at h
  intro p hp
  exact h p.1 p.2 hp

/-- Concrete canonical 0-import standalone playground Wasm module. -/
def canonicalPlaygroundModule : PlaygroundAbiModule :=
  { imports := []
  , exports :=
      [ { name := "memory", kind := .memory }
      , { name := "alloc", kind := .func }
      , { name := "dealloc", kind := .func }
      , { name := "eval_zed", kind := .func }
      , { name := "check_zed", kind := .func }
      , { name := "format_zed", kind := .func }
      ]
  }

/-- Theorem 4: The canonical 6-export, 0-import playground module satisfies the standalone contract. -/
theorem canonicalPlaygroundModule_valid : IsZeroImportStandalone canonicalPlaygroundModule := by
  decide

-- ============================================================================
-- Section 2: 64-Bit `(outPtr << 32) | outLen` ABI Packing & Unpacking
-- ============================================================================

/-- Exact unsigned 64-bit packing matching `pack_ptr_len(ptr, len)`:
    `((ptr & 0xFFFFFFFF) << 32) | (len & 0xFFFFFFFF)`. -/
def packPtrLen (ptr len : Nat) : Nat :=
  (ptr % U32_MOD) * U32_MOD + (len % U32_MOD)

/-- Extracts the upper 32-bit pointer from a packed 64-bit ABI word (`unpack_ptr`). -/
def unpackPtr (packed : Nat) : Nat :=
  (packed / U32_MOD) % U32_MOD

/-- Extracts the lower 32-bit byte length from a packed 64-bit ABI word (`unpack_len`). -/
def unpackLen (packed : Nat) : Nat :=
  packed % U32_MOD

/-- Exact `BitVec 64` realization of `pack_ptr_len` using bitwise shift, mask, and OR. -/
def packPtrLenBV (ptr len : Nat) : BitVec 64 :=
  ((BitVec.ofNat 64 ptr &&& BitVec.ofNat 64 PG_U32_MASK) <<< 32) |||
    (BitVec.ofNat 64 len &&& BitVec.ofNat 64 PG_U32_MASK)

/-- Exact `BitVec 64` realization of `unpack_ptr`. -/
def unpackPtrBV (packed : BitVec 64) : Nat :=
  ((packed >>> 32) &&& BitVec.ofNat 64 PG_U32_MASK).toNat

/-- Exact `BitVec 64` realization of `unpack_len`. -/
def unpackLenBV (packed : BitVec 64) : Nat :=
  (packed &&& BitVec.ofNat 64 PG_U32_MASK).toNat

/-- Theorem 5: Every packed `(ptr, len)` word fits strictly within unsigned 64 bits (`< 2^64`). -/
theorem packPtrLen_lt_u64 (ptr len : Nat) : packPtrLen ptr len < U64_MOD := by
  unfold packPtrLen U64_MOD U32_MOD
  have h1 : ptr % 4294967296 < 4294967296 := Nat.mod_lt ptr (by decide)
  have h2 : len % 4294967296 < 4294967296 := Nat.mod_lt len (by decide)
  omega

/-- Theorem 6: `unpackPtr (packPtrLen ptr len) = ptr` for every 32-bit unsigned pointer. -/
theorem unpackPtr_packPtrLen {ptr len : Nat} (hPtr : ptr < U32_MOD) :
    unpackPtr (packPtrLen ptr len) = ptr := by
  unfold unpackPtr packPtrLen U32_MOD at *
  have hModPtr : ptr % 4294967296 = ptr := Nat.mod_eq_of_lt hPtr
  have hModLen : len % 4294967296 < 4294967296 := Nat.mod_lt len (by decide)
  rw [hModPtr]
  have hDiv : (ptr * 4294967296 + len % 4294967296) / 4294967296 = ptr := by
    omega
  rw [hDiv]
  exact Nat.mod_eq_of_lt hPtr

/-- Theorem 7: `unpackLen (packPtrLen ptr len) = len` for every 32-bit unsigned length. -/
theorem unpackLen_packPtrLen {ptr len : Nat} (hLen : len < U32_MOD) :
    unpackLen (packPtrLen ptr len) = len := by
  unfold unpackLen packPtrLen U32_MOD at *
  have hModLen : len % 4294967296 = len := Nat.mod_eq_of_lt hLen
  rw [hModLen]
  omega

/-- Theorem 8: `packPtrLen` is injective on 32-bit unsigned `(ptr, len)` pairs. -/
theorem packPtrLen_injective {p1 l1 p2 l2 : Nat}
    (hp1 : p1 < U32_MOD) (hl1 : l1 < U32_MOD)
    (hp2 : p2 < U32_MOD) (hl2 : l2 < U32_MOD)
    (hEq : packPtrLen p1 l1 = packPtrLen p2 l2) :
    p1 = p2 ∧ l1 = l2 := by
  constructor
  · have h1 := unpackPtr_packPtrLen (len := l1) hp1
    have h2 := unpackPtr_packPtrLen (len := l2) hp2
    rw [hEq] at h1
    omega
  · have h1 := unpackLen_packPtrLen (ptr := p1) hl1
    have h2 := unpackLen_packPtrLen (ptr := p2) hl2
    rw [hEq] at h1
    omega

/-- Theorem 9: Any valid non-null 32-bit pointer packs to a strictly non-zero 64-bit word,
    guaranteeing separation from the fail-closed `0` sentinel returned by `eval_zed`. -/
theorem packPtrLen_ne_zero_of_ptr_pos {ptr len : Nat}
    (hPos : 0 < ptr) (hLt : ptr < U32_MOD) :
    packPtrLen ptr len ≠ 0 := by
  unfold packPtrLen U32_MOD at *
  have hMod : ptr % 4294967296 = ptr := Nat.mod_eq_of_lt hLt
  rw [hMod]
  omega

/-- Theorem 10: The fail-closed sentinel `0` unpacks to `(ptr = 0, len = 0)`. -/
theorem unpack_zero_sentinel : unpackPtr 0 = 0 ∧ unpackLen 0 = 0 := by
  unfold unpackPtr unpackLen U32_MOD
  omega

/-- Lemma: Masking any `BitVec 64` with `0xFFFFFFFF#64` equals its remainder modulo `2^32`. -/
private theorem bv64_and_u32mask_toNat (x : Nat) :
    (BitVec.ofNat 64 x &&& BitVec.ofNat 64 PG_U32_MASK).toNat = x % U32_MOD := by
  have hMask : PG_U32_MASK = 2 ^ 32 - 1 := by decide
  have hMod : U32_MOD = 2 ^ 32 := by decide
  rw [hMask, hMod]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  have hDiv : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  exact Nat.mod_mod_of_dvd x hDiv

/-- Helper: For any `b < 2^k`, bitwise OR of `a * 2^k` and `b` equals exact addition `a * 2^k + b`. -/
private theorem nat_mul_pow2_or_eq_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.shiftLeft_eq]
  by_cases hi : i < k
  · have hGe : ¬(k ≤ i) := by omega
    simp only [hGe, decide_false, Bool.false_and, Bool.false_or]
    have hPow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDiv : (a * 2 ^ k + b) / 2 ^ i = a * 2 ^ (k - i) + b / 2 ^ i := by
      rw [hPow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
    have hEven : 2 ∣ 2 ^ (k - i) := by
      have hSub : 1 ≤ k - i := by omega
      have h1 : 2 ^ 1 ∣ 2 ^ (k - i) := Nat.pow_dvd_pow 2 hSub
      simpa using h1
    have hMod : (a * 2 ^ (k - i) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
      obtain ⟨m, hm⟩ := hEven
      rw [hm, Nat.mul_left_comm]
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hDiv, hMod]
  · have hGe : k ≤ i := by omega
    have hbLtI : b < 2 ^ i := by
      have hPow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hGe
      omega
    have hbZero : b.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hbLtI]
      decide
    simp only [hGe, decide_true, Bool.true_and, hbZero, Bool.or_false]
    have hPow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hInner : (a * 2 ^ k + b) / 2 ^ k = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.zero_add]
    have hDiv : (a * 2 ^ k + b) / 2 ^ i = a / 2 ^ (i - k) := by
      rw [hPow, ← Nat.div_div_eq_div_mul, hInner]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hDiv]

/-- Theorem 11: Exact bit-level equivalence between `packPtrLenBV` (`BitVec 64` shift/mask/OR)
    and the arithmetic specification `packPtrLen`. -/
theorem packPtrLenBV_toNat_eq (ptr len : Nat) :
    (packPtrLenBV ptr len).toNat = packPtrLen ptr len := by
  unfold packPtrLenBV packPtrLen
  let a := BitVec.ofNat 64 ptr &&& BitVec.ofNat 64 PG_U32_MASK
  let b := BitVec.ofNat 64 len &&& BitVec.ofNat 64 PG_U32_MASK
  have ha : a.toNat = ptr % U32_MOD := bv64_and_u32mask_toNat ptr
  have hb : b.toNat = len % U32_MOD := bv64_and_u32mask_toNat len
  have haLt : a.toNat < 2 ^ 32 := by rw [ha]; exact Nat.mod_lt ptr (by decide)
  have hbLt : b.toNat < 2 ^ 32 := by rw [hb]; exact Nat.mod_lt len (by decide)
  change ((a <<< 32) ||| b).toNat = ptr % U32_MOD * U32_MOD + len % U32_MOD
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  have hShift : (a.toNat <<< 32) % 2 ^ 64 = a.toNat * 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]
    have hMulLt : a.toNat * 2 ^ 32 < 2 ^ 64 := by
      have : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      omega
    exact Nat.mod_eq_of_lt hMulLt
  rw [hShift, nat_mul_pow2_or_eq_add a.toNat b.toNat 32 hbLt, ha, hb]
  rfl

/-- Theorem 12: Exact `BitVec 64` round-trip for `unpackPtrBV` and `unpackLenBV`. -/
theorem bitvec64_pack_unpack_roundtrip {ptr len : Nat}
    (hPtr : ptr < U32_MOD) (hLen : len < U32_MOD) :
    unpackPtrBV (packPtrLenBV ptr len) = ptr ∧
    unpackLenBV (packPtrLenBV ptr len) = len := by
  have hPack := packPtrLenBV_toNat_eq ptr len
  have hP := unpackPtr_packPtrLen (len := len) hPtr
  have hL := unpackLen_packPtrLen (ptr := ptr) hLen
  constructor
  · unfold unpackPtrBV
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have h1 : PG_U32_MASK % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hPack]
    exact hP
  · unfold unpackLenBV
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    have h1 : PG_U32_MASK % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod, hPack]
    exact hL

-- ============================================================================
-- Section 3: Linear-Memory Slices, Bounds Safety & Pairwise Disjointness
-- ============================================================================

/-- A half-open linear-memory byte slice `[ptr, ptr + len)`. -/
structure MemSlice where
  ptr : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Exclusive end byte address of a slice (`ptr + len`). -/
def MemSlice.endAddr (s : MemSlice) : Nat :=
  s.ptr + s.len

/-- Byte-membership predicate: `addr ∈ [s.ptr, s.ptr + s.len)`. -/
def MemSlice.contains (s : MemSlice) (addr : Nat) : Prop :=
  s.ptr ≤ addr ∧ addr < s.ptr + s.len

/-- Playground ABI bounds-safety predicate for a slice within linear memory of size `memSize`. -/
def MemSlice.inBounds (s : MemSlice) (memSize : Nat) : Prop :=
  PG_HEAP_BASE ≤ s.ptr ∧
  s.len ≤ PG_HEAP_LIMIT ∧
  s.ptr + s.len ≤ memSize ∧
  s.ptr + s.len < U32_MOD

/-- Half-open interval disjointness between two slices (`a.endAddr ≤ b.ptr ∨ b.endAddr ≤ a.ptr`). -/
def MemSlice.disjoint (a b : MemSlice) : Prop :=
  a.ptr + a.len ≤ b.ptr ∨ b.ptr + b.len ≤ a.ptr

instance (a b : MemSlice) : Decidable (MemSlice.disjoint a b) :=
  inferInstanceAs (Decidable (a.ptr + a.len ≤ b.ptr ∨ b.ptr + b.len ≤ a.ptr))

/-- Pairwise disjointness across a list of live linear-memory slices. -/
def PairwiseDisjoint (slices : List MemSlice) : Prop :=
  slices.Pairwise MemSlice.disjoint

/-- Theorem 13: Interval disjointness is symmetric. -/
theorem MemSlice.disjoint_symm {a b : MemSlice} (h : a.disjoint b) : b.disjoint a := by
  cases h with
  | inl h1 => exact Or.inr h1
  | inr h2 => exact Or.inl h2

/-- Theorem 14: Disjoint slices share zero byte addresses. -/
theorem MemSlice.disjoint_no_shared_byte {a b : MemSlice} (h : a.disjoint b) :
    ∀ addr, ¬(a.contains addr ∧ b.contains addr) := by
  intro addr ⟨ha, hb⟩
  unfold MemSlice.contains at ha hb
  cases h with
  | inl h1 => omega
  | inr h2 => omega

/-- Theorem 15: Every byte of an `inBounds` slice lies strictly above the null-guard region
    `[0, PG_HEAP_BASE)` and strictly below both `memSize` and `2^32`. -/
theorem MemSlice.inBounds_byte_safe {s : MemSlice} {memSize : Nat}
    (h : s.inBounds memSize) :
    ∀ addr, s.contains addr → PG_HEAP_BASE ≤ addr ∧ addr < memSize ∧ addr < U32_MOD := by
  intro addr hIn
  unfold MemSlice.inBounds at h
  unfold MemSlice.contains at hIn
  omega

/-- Theorem 16: Every `inBounds` slice has a strictly non-null base pointer (`s.ptr ≠ 0`). -/
theorem MemSlice.inBounds_non_null {s : MemSlice} {memSize : Nat}
    (h : s.inBounds memSize) : s.ptr ≠ 0 := by
  unfold MemSlice.inBounds PG_HEAP_BASE at h
  omega

/-- Theorem 17: Bounds safety is monotone under `memory.grow` (`m1 ≤ m2`). -/
theorem MemSlice.inBounds_mono {s : MemSlice} {m1 m2 : Nat}
    (h : s.inBounds m1) (hLe : m1 ≤ m2) : s.inBounds m2 := by
  unfold MemSlice.inBounds at *
  omega

-- ============================================================================
-- Section 4: Stateful Linear-Memory Heap & Playground ABI Operations
-- ============================================================================

/-- Stateful Wasm32 linear-memory runtime model for the playground ABI. -/
structure WasmAbiState where
  mem : Nat → UInt8
  memSize : Nat
  bump : Nat
  live : List MemSlice

/-- Core inductive invariant of the standalone playground Wasm linear-memory ABI:
    1. Heap frontier `bump` stays within `[PG_HEAP_BASE, memSize]`.
    2. Linear memory size `memSize` is 64 KiB page-aligned and strictly `< 2^32`.
    3. Every live slice lies in `[PG_HEAP_BASE, bump]` with `len ≤ PG_HEAP_LIMIT`.
    4. All live slices are mutually non-overlapping (`PairwiseDisjoint live`). -/
structure AbiStateInv (st : WasmAbiState) : Prop where
  bump_ge_base : PG_HEAP_BASE ≤ st.bump
  bump_le_memSize : st.bump ≤ st.memSize
  memSize_lt_u32 : st.memSize < U32_MOD
  memSize_page_aligned : st.memSize % PAGE_SIZE = 0
  live_bounded : ∀ s ∈ st.live,
    PG_HEAP_BASE ≤ s.ptr ∧ s.len ≤ PG_HEAP_LIMIT ∧ s.ptr + s.len ≤ st.bump
  live_disjoint : PairwiseDisjoint st.live

/-- Initial clean playground Wasm state with `pages` 64 KiB pages (`pages ≥ 1`, `pages < 65536`). -/
def initAbiState (pages : Nat) : WasmAbiState :=
  { mem := fun _ => 0
  , memSize := pages * PAGE_SIZE
  , bump := PG_HEAP_BASE
  , live := []
  }

/-- Theorem 18: `initAbiState pages` establishes `AbiStateInv` for any valid page count
    `1 ≤ pages < 65536`. -/
theorem initAbiState_inv {pages : Nat} (hLo : 1 ≤ pages) (hHi : pages < 65536) :
    AbiStateInv (initAbiState pages) := by
  refine
    { bump_ge_base := Nat.le_refl PG_HEAP_BASE
    , bump_le_memSize := ?_
    , memSize_lt_u32 := ?_
    , memSize_page_aligned := ?_
    , live_bounded := (by intro s hs; cases hs)
    , live_disjoint := List.Pairwise.nil
    }
  · unfold initAbiState PG_HEAP_BASE PAGE_SIZE
    dsimp only
    omega
  · unfold initAbiState PAGE_SIZE U32_MOD
    dsimp only
    omega
  · unfold initAbiState PAGE_SIZE
    exact Nat.mul_mod_left pages 65536

/-- Theorem 19: Every live slice in a state satisfying `AbiStateInv` is `inBounds st.memSize`. -/
theorem AbiStateInv.live_inBounds {st : WasmAbiState} (hInv : AbiStateInv st)
    {s : MemSlice} (hs : s ∈ st.live) : s.inBounds st.memSize := by
  have ⟨hBase, hLim, hBump⟩ := hInv.live_bounded s hs
  unfold MemSlice.inBounds
  have hLe := hInv.bump_le_memSize
  have hLt := hInv.memSize_lt_u32
  omega

/-- Exact `playground_main.zed` `alloc` length guard: `0 ≤ len ≤ PG_HEAP_LIMIT`. -/
def allocLenValid (len : Int) : Bool :=
  decide (0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int))

/-- Exact `playground_main.zed` `dealloc` argument guard: `0 ≤ ptr ∧ 0 ≤ len ≤ PG_HEAP_LIMIT`. -/
def deallocArgsValid (ptr len : Int) : Bool :=
  decide (0 ≤ ptr ∧ 0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int))

/-- Exact `playground_main.zed` `eval_zed` / `check_zed` / `format_zed` guard:
    `PG_HEAP_BASE ≤ ptr ∧ 0 ≤ len ≤ PG_HEAP_LIMIT`. -/
def evalArgsValid (ptr len : Int) : Bool :=
  decide ((PG_HEAP_BASE : Int) ≤ ptr ∧ 0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int))

/-- Exported `alloc(len: i32) -> i32` operational semantics on `WasmAbiState`.
    Fails closed (`0`, unchanged state) on negative length, `len > PG_HEAP_LIMIT`, or OOM. -/
def abiAlloc (st : WasmAbiState) (len : Int) : Nat × WasmAbiState :=
  if 0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int) then
    let n := len.toNat
    if st.bump + n ≤ st.memSize then
      let s : MemSlice := { ptr := st.bump, len := n }
      (s.ptr, { st with bump := st.bump + n, live := s :: st.live })
    else
      (0, st)
  else
    (0, st)

/-- Removes the first occurrence of slice `target` from a live slice list. -/
def eraseSlice (target : MemSlice) : List MemSlice → List MemSlice
  | [] => []
  | s :: rest => if s == target then rest else s :: eraseSlice target rest

/-- Exported `dealloc(ptr: i32, len: i32) -> i32` operational semantics on `WasmAbiState`.
    Fails closed (`-1`, unchanged state) when `ptr < 0 ∨ len < 0 ∨ len > PG_HEAP_LIMIT`.
    Otherwise returns `0` and removes the exact matching slice from `st.live`. -/
def abiDealloc (st : WasmAbiState) (ptr len : Int) : Int × WasmAbiState :=
  if 0 ≤ ptr ∧ 0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int) then
    let s : MemSlice := { ptr := ptr.toNat, len := len.toNat }
    (0, { st with live := eraseSlice s st.live })
  else
    (-1, st)

/-- Writes `payload (addr - s.ptr)` into `[s.ptr, s.ptr + s.len)`, leaving all other bytes intact. -/
def abiWriteSlice (st : WasmAbiState) (s : MemSlice) (payload : Nat → UInt8) : WasmAbiState :=
  { st with
    mem := fun addr =>
      if s.ptr ≤ addr ∧ addr < s.ptr + s.len then payload (addr - s.ptr) else st.mem addr
  }

/-- Reads the byte at offset `off` within slice `s`. -/
def abiReadSlice (st : WasmAbiState) (s : MemSlice) (off : Nat) : UInt8 :=
  st.mem (s.ptr + off)

/-- Wasm `memory.grow(deltaPages)`: grows linear memory by `deltaPages * 64 KiB` if it stays
    strictly below `2^32`, zero-initializing newly grown bytes while preserving existing memory. -/
def abiMemoryGrow (st : WasmAbiState) (deltaPages : Nat) : Int × WasmAbiState :=
  let newSize := st.memSize + deltaPages * PAGE_SIZE
  if newSize < U32_MOD then
    let oldPages := st.memSize / PAGE_SIZE
    let newMem := fun addr => if addr < st.memSize then st.mem addr else 0
    ((oldPages : Int), { st with mem := newMem, memSize := newSize })
  else
    (-1, st)

-- ============================================================================
-- Section 5: `alloc`, `dealloc`, `memory.grow`, and Frame Isolation Proofs
-- ============================================================================

/-- Helper: every element of `eraseSlice target xs` was already in `xs`. -/
private theorem mem_eraseSlice_of_mem {target s : MemSlice} :
    ∀ {xs : List MemSlice}, s ∈ eraseSlice target xs → s ∈ xs
  | [], h => by cases h
  | x :: rest, h => by
    unfold eraseSlice at h
    by_cases hx : x == target
    · simp [hx] at h
      exact List.mem_cons_of_mem x h
    · simp [hx] at h
      cases h with
      | inl hEq => rw [hEq]; exact List.mem_cons_self
      | inr hIn => exact List.mem_cons_of_mem x (mem_eraseSlice_of_mem hIn)

/-- Helper: any element `s ≠ target` in `xs` remains in `eraseSlice target xs`. -/
private theorem mem_eraseSlice_of_ne {target s : MemSlice} (hNe : s ≠ target) :
    ∀ {xs : List MemSlice}, s ∈ xs → s ∈ eraseSlice target xs
  | [], h => by cases h
  | x :: rest, h => by
    unfold eraseSlice
    by_cases hx : x == target
    · simp only [hx, ↓reduceIte]
      have hEq : x = target := eq_of_beq hx
      cases h with
      | head => exact absurd hEq hNe
      | tail _ hIn => exact hIn
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hIn => exact List.mem_cons_of_mem x (mem_eraseSlice_of_ne hNe hIn)

/-- Helper: `eraseSlice` preserves `PairwiseDisjoint`. -/
private theorem eraseSlice_preserves_pairwiseDisjoint (target : MemSlice) :
    ∀ {xs : List MemSlice}, PairwiseDisjoint xs → PairwiseDisjoint (eraseSlice target xs)
  | [], _ => List.Pairwise.nil
  | x :: rest, h => by
    cases h with
    | cons hHead hTail =>
      unfold eraseSlice
      by_cases hx : x == target
      · simp [hx]
        exact hTail
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        refine List.Pairwise.cons ?_ (eraseSlice_preserves_pairwiseDisjoint target hTail)
        intro y hy
        exact hHead y (mem_eraseSlice_of_mem hy)

/-- Helper: `eraseSlice s (s :: xs) = xs`. -/
private theorem eraseSlice_cons_self (s : MemSlice) (xs : List MemSlice) :
    eraseSlice s (s :: xs) = xs := by
  unfold eraseSlice
  simp

/-- Theorem 20: `abiAlloc` fails closed (`(0, st)`) on negative length. -/
theorem abiAlloc_fail_closed_neg (st : WasmAbiState) {len : Int} (hNeg : len < 0) :
    abiAlloc st len = (0, st) := by
  unfold abiAlloc
  have hNot : ¬(0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int)) := by omega
  simp [hNot]

/-- Theorem 21: `abiAlloc` fails closed (`(0, st)`) when `len > PG_HEAP_LIMIT`. -/
theorem abiAlloc_fail_closed_over_limit (st : WasmAbiState) {len : Int}
    (hOver : (PG_HEAP_LIMIT : Int) < len) :
    abiAlloc st len = (0, st) := by
  unfold abiAlloc
  have hNot : ¬(0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int)) := by omega
  simp [hNot]

/-- Theorem 22: `abiAlloc` fails closed (`(0, st)`) on linear-memory OOM. -/
theorem abiAlloc_fail_closed_oom (st : WasmAbiState) {len : Int}
    (hOom : st.memSize < st.bump + len.toNat) :
    abiAlloc st len = (0, st) := by
  unfold abiAlloc
  split
  · have hNot : ¬(st.bump + len.toNat ≤ st.memSize) := by omega
    simp [hNot]
  · rfl

/-- Theorem 23: `abiAlloc` preserves `AbiStateInv` unconditionally (both on success and failure). -/
theorem abiAlloc_preserves_inv {st : WasmAbiState} (hInv : AbiStateInv st) (len : Int) :
    AbiStateInv (abiAlloc st len).2 := by
  unfold abiAlloc
  split
  · rename_i hRange
    by_cases hFit : st.bump + len.toNat ≤ st.memSize
    · simp only [hFit, ↓reduceIte]
      refine
        { bump_ge_base := ?_
        , bump_le_memSize := hFit
        , memSize_lt_u32 := hInv.memSize_lt_u32
        , memSize_page_aligned := hInv.memSize_page_aligned
        , live_bounded := ?_
        , live_disjoint := ?_
        }
      · dsimp only
        have := hInv.bump_ge_base
        omega
      · intro s hs
        cases hs with
        | head =>
          dsimp only
          refine ⟨hInv.bump_ge_base, ?_, Nat.le_refl _⟩
          omega
        | tail _ hIn =>
          dsimp only
          have ⟨h1, h2, h3⟩ := hInv.live_bounded s hIn
          exact ⟨h1, h2, by omega⟩
      · refine List.Pairwise.cons ?_ hInv.live_disjoint
        intro s hs
        have ⟨_, _, hEnd⟩ := hInv.live_bounded s hs
        exact Or.inr hEnd
    · simp only [hFit, ↓reduceIte]
      exact hInv
  · exact hInv

/-- Theorem 24: Whenever `abiAlloc` returns a non-zero pointer `ptr`, the newly allocated slice
    is `inBounds`, strictly above `PG_HEAP_BASE`, and disjoint from every previously live slice. -/
theorem abiAlloc_success_bounds_and_disjoint {st : WasmAbiState} (hInv : AbiStateInv st)
    {len : Int} {ptr : Nat} {st' : WasmAbiState}
    (hEq : abiAlloc st len = (ptr, st')) (hNonNull : ptr ≠ 0) :
    0 ≤ len ∧
    len ≤ (PG_HEAP_LIMIT : Int) ∧
    ptr = st.bump ∧
    ({ ptr := ptr, len := len.toNat } : MemSlice).inBounds st'.memSize ∧
    st'.live = { ptr := ptr, len := len.toNat } :: st.live ∧
    st'.mem = st.mem ∧
    (∀ s ∈ st.live, ({ ptr := ptr, len := len.toNat } : MemSlice).disjoint s) := by
  unfold abiAlloc at hEq
  split at hEq
  · rename_i hRange
    by_cases hFit : st.bump + len.toNat ≤ st.memSize
    · simp only [hFit, ↓reduceIte, Prod.mk.injEq] at hEq
      obtain ⟨hPtr, hSt⟩ := hEq
      subst hPtr
      subst hSt
      refine ⟨hRange.1, hRange.2, rfl, ?_, rfl, rfl, ?_⟩
      · unfold MemSlice.inBounds
        dsimp only
        have hBase := hInv.bump_ge_base
        have hLt := hInv.memSize_lt_u32
        omega
      · intro s hs
        have ⟨_, _, hEnd⟩ := hInv.live_bounded s hs
        exact Or.inr hEnd
    · simp only [hFit, ↓reduceIte, Prod.mk.injEq] at hEq
      exact absurd hEq.1.symm hNonNull
  · simp only [Prod.mk.injEq] at hEq
    exact absurd hEq.1.symm hNonNull

/-- Theorem 25: `abiDealloc` fails closed (`(-1, st)`) on invalid pointer or length bounds. -/
theorem abiDealloc_fail_closed_invalid (st : WasmAbiState) {ptr len : Int}
    (hBad : ptr < 0 ∨ len < 0 ∨ (PG_HEAP_LIMIT : Int) < len) :
    abiDealloc st ptr len = (-1, st) := by
  unfold abiDealloc
  have hNot : ¬(0 ≤ ptr ∧ 0 ≤ len ∧ len ≤ (PG_HEAP_LIMIT : Int)) := by omega
  simp [hNot]

/-- Theorem 26: `abiDealloc` preserves `AbiStateInv` unconditionally. -/
theorem abiDealloc_preserves_inv {st : WasmAbiState} (hInv : AbiStateInv st) (ptr len : Int) :
    AbiStateInv (abiDealloc st ptr len).2 := by
  unfold abiDealloc
  split
  · refine
      { bump_ge_base := hInv.bump_ge_base
      , bump_le_memSize := hInv.bump_le_memSize
      , memSize_lt_u32 := hInv.memSize_lt_u32
      , memSize_page_aligned := hInv.memSize_page_aligned
      , live_bounded := ?_
      , live_disjoint := eraseSlice_preserves_pairwiseDisjoint _ hInv.live_disjoint
      }
    intro s hs
    exact hInv.live_bounded s (mem_eraseSlice_of_mem hs)
  · exact hInv

/-- Theorem 27: `abiDealloc` preserves every distinct live slice and leaves memory untouched. -/
theorem abiDealloc_preserves_other_live (st : WasmAbiState) {ptr len : Int}
    {other : MemSlice} (hIn : other ∈ st.live)
    (hNe : other ≠ { ptr := ptr.toNat, len := len.toNat }) :
    other ∈ (abiDealloc st ptr len).2.live ∧ (abiDealloc st ptr len).2.mem = st.mem := by
  unfold abiDealloc
  split
  · exact ⟨mem_eraseSlice_of_ne hNe hIn, rfl⟩
  · exact ⟨hIn, rfl⟩

/-- Theorem 28: `abiWriteSlice` preserves `AbiStateInv` unconditionally. -/
theorem abiWriteSlice_preserves_inv {st : WasmAbiState} (hInv : AbiStateInv st)
    (s : MemSlice) (payload : Nat → UInt8) :
    AbiStateInv (abiWriteSlice st s payload) :=
  { bump_ge_base := hInv.bump_ge_base
  , bump_le_memSize := hInv.bump_le_memSize
  , memSize_lt_u32 := hInv.memSize_lt_u32
  , memSize_page_aligned := hInv.memSize_page_aligned
  , live_bounded := hInv.live_bounded
  , live_disjoint := hInv.live_disjoint
  }

/-- Theorem 29 (Non-Overlapping Live-Slice Frame Isolation):
    Writing arbitrary bytes into slice `s1` leaves EVERY byte of any disjoint slice `s2`
    bit-for-bit identical. -/
theorem abiWriteSlice_frame_isolation (st : WasmAbiState) {s1 s2 : MemSlice}
    (hDisj : s1.disjoint s2) (payload : Nat → UInt8) :
    ∀ off < s2.len,
      abiReadSlice (abiWriteSlice st s1 payload) s2 off = abiReadSlice st s2 off := by
  intro off hOff
  unfold abiReadSlice abiWriteSlice
  simp only
  have hOut : ¬(s1.ptr ≤ s2.ptr + off ∧ s2.ptr + off < s1.ptr + s1.len) := by
    cases hDisj with
    | inl h1 => omega
    | inr h2 => omega
  simp [hOut]

/-- Theorem 30: Writing into an `inBounds` slice never modifies any byte in the null-guard /
    shadow-stack region `[0, PG_HEAP_BASE)`. -/
theorem abiWriteSlice_preserves_null_guard (st : WasmAbiState) {s : MemSlice}
    (hBounds : s.inBounds st.memSize) (payload : Nat → UInt8) :
    ∀ addr < PG_HEAP_BASE, (abiWriteSlice st s payload).mem addr = st.mem addr := by
  intro addr hLo
  unfold abiWriteSlice
  simp only
  unfold MemSlice.inBounds at hBounds
  have hOut : ¬(s.ptr ≤ addr ∧ addr < s.ptr + s.len) := by omega
  simp [hOut]

/-- Theorem 31: Reading back offset `off < s.len` after `abiWriteSlice st s payload` yields
    exactly `payload off`. -/
theorem abiWriteSlice_readback (st : WasmAbiState) (s : MemSlice) (payload : Nat → UInt8) :
    ∀ off < s.len, abiReadSlice (abiWriteSlice st s payload) s off = payload off := by
  intro off hOff
  unfold abiReadSlice abiWriteSlice
  have hIn : s.ptr ≤ s.ptr + off ∧ s.ptr + off < s.ptr + s.len := by omega
  simp [hIn]

/-- Theorem 32: `abiMemoryGrow` preserves `AbiStateInv`, preserves all existing bytes in
    `[0, st.memSize)`, and zero-initializes newly grown bytes. -/
theorem abiMemoryGrow_preserves_inv {st : WasmAbiState} (hInv : AbiStateInv st)
    (deltaPages : Nat) :
    AbiStateInv (abiMemoryGrow st deltaPages).2 ∧
    (∀ addr < st.memSize, (abiMemoryGrow st deltaPages).2.mem addr = st.mem addr) ∧
    (∀ addr, st.memSize ≤ addr → (abiMemoryGrow st deltaPages).2.mem addr =
      if st.memSize + deltaPages * PAGE_SIZE < U32_MOD then 0 else st.mem addr) := by
  unfold abiMemoryGrow
  by_cases hFit : st.memSize + deltaPages * PAGE_SIZE < U32_MOD
  · simp only [hFit, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · refine
        { bump_ge_base := hInv.bump_ge_base
        , bump_le_memSize := ?_
        , memSize_lt_u32 := hFit
        , memSize_page_aligned := ?_
        , live_bounded := hInv.live_bounded
        , live_disjoint := hInv.live_disjoint
        }
      · dsimp only
        have := hInv.bump_le_memSize
        omega
      · dsimp only
        have h1 := hInv.memSize_page_aligned
        have h2 : (deltaPages * PAGE_SIZE) % PAGE_SIZE = 0 := Nat.mul_mod_left deltaPages PAGE_SIZE
        rw [Nat.add_mod, h1, h2]
        decide
    · intro addr hAddr
      simp [hAddr]
    · intro addr hGe
      have hNot : ¬(addr < st.memSize) := by omega
      simp [hNot]
  · simp [hFit]
    exact hInv

-- ============================================================================
-- Section 6: `eval_zed`, `check_zed`, `format_zed` & Full Host `invoke` Bridge
-- ============================================================================

/-- Exact pure guard contract of `eval_zed`, `check_zed`, `format_zed` from
    `docs/site/wasm/playground_main.zed`. -/
def evalZedGuardSpec (ptr len : Int) : Nat :=
  if ptr < (PG_HEAP_BASE : Int) ∨ len < 0 ∨ (PG_HEAP_LIMIT : Int) < len then
    0
  else
    packPtrLen ptr.toNat len.toNat

/-- `check_zed` and `format_zed` share the exact `eval_zed` ABI bounds guard. -/
def checkZedGuardSpec (ptr len : Int) : Nat := evalZedGuardSpec ptr len
def formatZedGuardSpec (ptr len : Int) : Nat := evalZedGuardSpec ptr len

/-- Theorem 33: `evalZedGuardSpec` (and `check_zed`/`format_zed`) fails closed (`0`) on any
    out-of-range pointer or length, and round-trips `(ptr, len)` cleanly when in range. -/
theorem evalZedGuardSpec_sound {ptr len : Int} :
    (ptr < (PG_HEAP_BASE : Int) ∨ len < 0 ∨ (PG_HEAP_LIMIT : Int) < len →
      evalZedGuardSpec ptr len = 0) ∧
    ((PG_HEAP_BASE : Int) ≤ ptr → ptr < (U32_MOD : Int) →
      0 ≤ len → len ≤ (PG_HEAP_LIMIT : Int) →
      evalZedGuardSpec ptr len ≠ 0 ∧
      unpackPtr (evalZedGuardSpec ptr len) = ptr.toNat ∧
      unpackLen (evalZedGuardSpec ptr len) = len.toNat) := by
  constructor
  · intro hBad
    unfold evalZedGuardSpec
    simp [hBad]
  · intro hBase hPtrLt hLenGe hLenLe
    unfold evalZedGuardSpec
    have hOk : ¬(ptr < (PG_HEAP_BASE : Int) ∨ len < 0 ∨ (PG_HEAP_LIMIT : Int) < len) := by omega
    simp only [hOk, ↓reduceIte]
    have hPtrPos : 0 < ptr.toNat := by unfold PG_HEAP_BASE at hBase; omega
    have hPtrNatLt : ptr.toNat < U32_MOD := by omega
    have hLenNatLt : len.toNat < U32_MOD := by unfold PG_HEAP_LIMIT U32_MOD at *; omega
    exact ⟨packPtrLen_ne_zero_of_ptr_pos hPtrPos hPtrNatLt,
           unpackPtr_packPtrLen hPtrNatLt,
           unpackLen_packPtrLen hLenNatLt⟩

/-- Stateful operational model of `eval_zed(inPtr, inLen) -> (outPtr << 32) | outLen`:
    1. Enforces fail-closed input bounds (`PG_HEAP_BASE ≤ inPtr`, `0 ≤ inLen ≤ PG_HEAP_LIMIT`,
       and `inPtr + inLen ≤ st.memSize`).
    2. Allocates a fresh, disjoint output buffer of length `outLen` via `abiAlloc`.
    3. Writes the JSON output payload into `[outPtr, outPtr + outLen)`.
    4. Returns `packPtrLen outPtr outLen` (or `0` with unchanged state on any guard/OOM failure). -/
def abiEvalZed (st : WasmAbiState) (inPtr inLen : Int) (outLen : Nat)
    (outPayload : Nat → UInt8) : Nat × WasmAbiState :=
  if inPtr < (PG_HEAP_BASE : Int) ∨ inLen < 0 ∨ (PG_HEAP_LIMIT : Int) < inLen then
    (0, st)
  else if inPtr.toNat + inLen.toNat ≤ st.memSize then
    let (outPtr, st1) := abiAlloc st (outLen : Int)
    if outPtr == 0 then
      (0, st)
    else
      let outSlice : MemSlice := { ptr := outPtr, len := outLen }
      let st2 := abiWriteSlice st1 outSlice outPayload
      (packPtrLen outPtr outLen, st2)
  else
    (0, st)

/-- Theorem 34: `abiEvalZed` fails closed (`(0, st)`) whenever `inPtr < PG_HEAP_BASE`,
    `inLen < 0`, or `inLen > PG_HEAP_LIMIT`. -/
theorem abiEvalZed_fail_closed_bad_args (st : WasmAbiState) {inPtr inLen : Int}
    (outLen : Nat) (outPayload : Nat → UInt8)
    (hBad : inPtr < (PG_HEAP_BASE : Int) ∨ inLen < 0 ∨ (PG_HEAP_LIMIT : Int) < inLen) :
    abiEvalZed st inPtr inLen outLen outPayload = (0, st) := by
  unfold abiEvalZed
  simp [hBad]

/-- Theorem 35: `abiEvalZed` preserves `AbiStateInv` unconditionally. -/
theorem abiEvalZed_preserves_inv {st : WasmAbiState} (hInv : AbiStateInv st)
    (inPtr inLen : Int) (outLen : Nat) (outPayload : Nat → UInt8) :
    AbiStateInv (abiEvalZed st inPtr inLen outLen outPayload).2 := by
  unfold abiEvalZed
  split
  · exact hInv
  · split
    · dsimp only
      split
      · exact hInv
      · exact abiWriteSlice_preserves_inv (abiAlloc_preserves_inv hInv (outLen : Int)) _ _
    · exact hInv

/-- Theorem 36 (Input/Output Slice Isolation in `eval_zed`):
    Whenever `abiEvalZed` succeeds (`packed ≠ 0`) with a live input slice `inSlice ∈ st.live`,
    the unpacked output slice `outSlice` is:
    1. Strictly `inBounds` and non-null (`outSlice.ptr ≥ PG_HEAP_BASE`),
    2. Disjoint from `inSlice` and every other pre-existing live slice in `st.live`,
    3. Readable verbatim as `outPayload`, while every byte of `inSlice` remains untouched! -/
theorem abiEvalZed_success_isolated {st : WasmAbiState} (hInv : AbiStateInv st)
    {inSlice : MemSlice} (hInLive : inSlice ∈ st.live)
    {outLen : Nat} {outPayload : Nat → UInt8}
    {packed : Nat} {st' : WasmAbiState}
    (hEq : abiEvalZed st (inSlice.ptr : Int) (inSlice.len : Int) outLen outPayload = (packed, st'))
    (hPackedNz : packed ≠ 0) :
    let outSlice : MemSlice := { ptr := unpackPtr packed, len := unpackLen packed }
    outSlice.inBounds st'.memSize ∧
    outSlice.ptr ≠ 0 ∧
    outSlice.len = outLen ∧
    outSlice.disjoint inSlice ∧
    (∀ s ∈ st.live, outSlice.disjoint s) ∧
    (∀ off < inSlice.len, abiReadSlice st' inSlice off = abiReadSlice st inSlice off) ∧
    (∀ off < outSlice.len, abiReadSlice st' outSlice off = outPayload off) := by
  unfold abiEvalZed at hEq
  split at hEq
  · simp only [Prod.mk.injEq] at hEq
    exact absurd hEq.1.symm hPackedNz
  · split at hEq
    · cases hAlloc : abiAlloc st (outLen : Int) with
      | mk outPtr st1 =>
        rw [hAlloc] at hEq
        dsimp only at hEq
        by_cases hZero : outPtr == 0
        · simp only [hZero, ↓reduceIte, Prod.mk.injEq] at hEq
          exact absurd hEq.1.symm hPackedNz
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq
          obtain ⟨hPackEq, hStEq⟩ := hEq
          have hOutNz : outPtr ≠ 0 := fun hz => hZero (by simp [hz])
          have ⟨_, hOutLim, _, hOutBounds, _, hMemEq, hOutDisjAll⟩ :=
            abiAlloc_success_bounds_and_disjoint hInv hAlloc hOutNz
          have hOutPtrLt : outPtr < U32_MOD := by
            unfold MemSlice.inBounds at hOutBounds
            dsimp only at hOutBounds
            omega
          have hOutLenLt : outLen < U32_MOD := by
            unfold PG_HEAP_LIMIT U32_MOD at *
            omega
          have hUnpackPtr : unpackPtr packed = outPtr := by
            rw [← hPackEq]
            exact unpackPtr_packPtrLen hOutPtrLt
          have hUnpackLen : unpackLen packed = outLen := by
            rw [← hPackEq]
            exact unpackLen_packPtrLen hOutLenLt
          dsimp only
          rw [hUnpackPtr, hUnpackLen, ← hStEq]
          have hOutSliceDisjAll : ∀ s ∈ st.live, ({ ptr := outPtr, len := outLen } : MemSlice).disjoint s := by
            intro s hs
            have h := hOutDisjAll s hs
            simpa using h
          have hOutDisjIn : ({ ptr := outPtr, len := outLen } : MemSlice).disjoint inSlice :=
            hOutSliceDisjAll inSlice hInLive
          have hOutInBounds : ({ ptr := outPtr, len := outLen } : MemSlice).inBounds st1.memSize := by
            simpa using hOutBounds
          refine ⟨hOutInBounds, hOutNz, rfl, hOutDisjIn, hOutSliceDisjAll, ?_, ?_⟩
          · intro off hOff
            have hFrame := abiWriteSlice_frame_isolation st1 hOutDisjIn outPayload off hOff
            rw [hFrame]
            unfold abiReadSlice
            rw [hMemEq]
          · intro off hOff
            exact abiWriteSlice_readback st1 { ptr := outPtr, len := outLen } outPayload off hOff
    · simp only [Prod.mk.injEq] at hEq
      exact absurd hEq.1.symm hPackedNz

/-- Full 7-step host `invoke` lifecycle from `docs/site/runtime/playground_wasm.js`:
    1. `alloc(inLen)`
    2. write UTF-8 `inPayload` to `[inPtr, inPtr + inLen)`
    3. `eval_zed(inPtr, inLen)` -> `packed`
    4. `finally`: `dealloc(inPtr, inLen)`
    5. unpack `(outPtr, outLen)`
    6. read output slice bytes
    7. `finally`: `dealloc(outPtr, outLen)`
    Returns `some (outBytes, finalState)` on success, or `none` on fail-closed abort. -/
def hostInvokeAfterAlloc (st1 : WasmAbiState) (inPtr inLen : Nat) (inPayload : Nat → UInt8)
    (outLen : Nat) (outPayload : Nat → UInt8) :
    Option ((Nat → UInt8) × WasmAbiState) :=
  let st2 := abiWriteSlice st1 { ptr := inPtr, len := inLen } inPayload
  let evalRes := abiEvalZed st2 (inPtr : Int) (inLen : Int) outLen outPayload
  let deallocInRes := abiDealloc evalRes.2 (inPtr : Int) (inLen : Int)
  let outPtr := unpackPtr evalRes.1
  let outLen' := unpackLen evalRes.1
  if outPtr = 0 then
    none
  else
    let readOut : Nat → UInt8 := fun off => abiReadSlice deallocInRes.2 { ptr := outPtr, len := outLen' } off
    let deallocOutRes := abiDealloc deallocInRes.2 (outPtr : Int) (outLen' : Int)
    some (readOut, deallocOutRes.2)

def hostInvoke (st : WasmAbiState) (inLen : Nat) (inPayload : Nat → UInt8)
    (outLen : Nat) (outPayload : Nat → UInt8) :
    Option ((Nat → UInt8) × WasmAbiState) :=
  let allocRes := abiAlloc st (inLen : Int)
  if allocRes.1 = 0 then
    none
  else
    hostInvokeAfterAlloc allocRes.2 allocRes.1 inLen inPayload outLen outPayload

/-- Helper: `abiAlloc` on valid non-OOM `Nat` length. -/
private theorem abiAlloc_of_valid (st : WasmAbiState) {len : Nat}
    (hLim : len ≤ PG_HEAP_LIMIT) (hFit : st.bump + len ≤ st.memSize) :
    abiAlloc st (len : Int) =
      (st.bump, { st with bump := st.bump + len, live := { ptr := st.bump, len := len } :: st.live }) := by
  unfold abiAlloc
  have hRange : (0 : Int) ≤ (len : Int) ∧ (len : Int) ≤ (PG_HEAP_LIMIT : Int) := by omega
  simp only [hRange, and_self, ↓reduceIte, Int.toNat_natCast, hFit]

/-- Helper: `abiDealloc` on valid `Nat` pointer and length. -/
private theorem abiDealloc_of_valid (st : WasmAbiState) {ptr len : Nat}
    (hLim : len ≤ PG_HEAP_LIMIT) :
    abiDealloc st (ptr : Int) (len : Int) =
      (0, { st with live := eraseSlice { ptr := ptr, len := len } st.live }) := by
  unfold abiDealloc
  have hRange : (0 : Int) ≤ (ptr : Int) ∧ (0 : Int) ≤ (len : Int) ∧
      (len : Int) ≤ (PG_HEAP_LIMIT : Int) := by omega
  simp only [hRange, and_self, ↓reduceIte, Int.toNat_natCast]

/-- Helper: `abiEvalZed` on valid in-bounds input and non-OOM output. -/
private theorem abiEvalZed_of_valid (st : WasmAbiState) {inPtr inLen outLen : Nat}
    (hBase : PG_HEAP_BASE ≤ inPtr)
    (hInLim : inLen ≤ PG_HEAP_LIMIT)
    (hInMem : inPtr + inLen ≤ st.memSize)
    (hOutLim : outLen ≤ PG_HEAP_LIMIT)
    (hOutFit : st.bump + outLen ≤ st.memSize)
    (hBumpPos : st.bump ≠ 0)
    (outPayload : Nat → UInt8) :
    abiEvalZed st (inPtr : Int) (inLen : Int) outLen outPayload =
      (packPtrLen st.bump outLen,
       abiWriteSlice
         { st with bump := st.bump + outLen, live := { ptr := st.bump, len := outLen } :: st.live }
         { ptr := st.bump, len := outLen }
         outPayload) := by
  unfold abiEvalZed
  have hNotBad : ¬((inPtr : Int) < (PG_HEAP_BASE : Int) ∨ (inLen : Int) < 0 ∨
      (PG_HEAP_LIMIT : Int) < (inLen : Int)) := by omega
  have hAlloc := abiAlloc_of_valid st hOutLim hOutFit
  have hBeq : (st.bump == 0) = false := beq_false_of_ne hBumpPos
  simp only [hNotBad, ↓reduceIte, Int.toNat_natCast, hInMem, hAlloc, hBeq, Bool.false_eq_true]

/-- Helper: Erasing `inSlice` then `outSlice` from `outSlice :: inSlice :: rest` always yields `rest`. -/
private theorem eraseSlice_pair (a b : MemSlice) (rest : List MemSlice) :
    eraseSlice a (eraseSlice b (a :: b :: rest)) = rest := by
  by_cases hEq : (a == b) = true
  · have hEq' : a = b := eq_of_beq hEq
    rw [hEq', eraseSlice_cons_self, eraseSlice_cons_self]
  · have hNe : (a == b) = false := Bool.eq_false_iff.mpr hEq
    have hStep1 : eraseSlice b (a :: b :: rest) = a :: rest := by
      unfold eraseSlice
      rw [hNe]
      simp [eraseSlice_cons_self]
    rw [hStep1, eraseSlice_cons_self]

/-- Helper: Pure equational reduction of `hostInvoke` when every step succeeds. -/
private theorem hostInvoke_step_eq
    (st st1 st3 st4 st5 : WasmAbiState)
    (inLen outLen inPtr outPtr : Nat)
    (inPayload outPayload : Nat → UInt8)
    (packed : Nat) (rc1 rc2 : Int)
    (hAlloc : abiAlloc st (inLen : Int) = (inPtr, st1))
    (hInNz : inPtr ≠ 0)
    (hEval : abiEvalZed (abiWriteSlice st1 { ptr := inPtr, len := inLen } inPayload)
      (inPtr : Int) (inLen : Int) outLen outPayload = (packed, st3))
    (hDealloc1 : abiDealloc st3 (inPtr : Int) (inLen : Int) = (rc1, st4))
    (hUpPtr : unpackPtr packed = outPtr)
    (hUpLen : unpackLen packed = outLen)
    (hOutNz : outPtr ≠ 0)
    (hDealloc2 : abiDealloc st4 (outPtr : Int) (outLen : Int) = (rc2, st5)) :
    hostInvoke st inLen inPayload outLen outPayload =
      some (fun off => abiReadSlice st4 { ptr := outPtr, len := outLen } off, st5) := by
  unfold hostInvoke hostInvokeAfterAlloc
  rw [hAlloc]
  simp only [hInNz, ↓reduceIte]
  rw [hEval]
  dsimp only
  rw [hDealloc1]
  dsimp only
  rw [hUpPtr, hUpLen]
  simp only [hOutNz, ↓reduceIte]
  rw [hDealloc2]

/-- Theorem 37 (End-to-End Host `invoke` Bridge Soundness & Zero Live-Slice Leak):
    Whenever `hostInvoke` succeeds on a valid state `st` (with `inLen, outLen ≤ PG_HEAP_LIMIT`
    and sufficient linear memory `st.bump + inLen + outLen ≤ st.memSize`):
    1. The final state `stFinal` preserves `AbiStateInv`.
    2. The returned output bytes match `outPayload` verbatim for every `off < outLen`.
    3. Every pre-existing live slice `s ∈ st.live` retains bit-identical bytes in `stFinal`.
    4. The null-guard/stack region `[0, PG_HEAP_BASE)` is completely untouched.
    5. `stFinal.live = st.live` (both temporary `inSlice` and `outSlice` are cleanly reclaimed,
       with zero leaked live slices!). -/
theorem hostInvoke_end_to_end_sound {st : WasmAbiState} (hInv : AbiStateInv st)
    {inLen outLen : Nat}
    (hInLim : inLen ≤ PG_HEAP_LIMIT) (hOutLim : outLen ≤ PG_HEAP_LIMIT)
    (hFit : st.bump + inLen + outLen ≤ st.memSize)
    (inPayload outPayload : Nat → UInt8) :
    ∃ readOut stFinal,
      hostInvoke st inLen inPayload outLen outPayload = some (readOut, stFinal) ∧
      AbiStateInv stFinal ∧
      (∀ off < outLen, readOut off = outPayload off) ∧
      (∀ s ∈ st.live, ∀ off < s.len, abiReadSlice stFinal s off = abiReadSlice st s off) ∧
      (∀ addr < PG_HEAP_BASE, stFinal.mem addr = st.mem addr) ∧
      stFinal.live = st.live := by
  have hBase := hInv.bump_ge_base
  have hLt := hInv.memSize_lt_u32
  have hInFit : st.bump + inLen ≤ st.memSize := by omega
  have hInPtrNz : st.bump ≠ 0 := by unfold PG_HEAP_BASE at hBase; omega
  have hOutPtrNz : st.bump + inLen ≠ 0 := by unfold PG_HEAP_BASE at hBase; omega
  have hOutPtrLt : st.bump + inLen < U32_MOD := by omega
  have hOutLenLt : outLen < U32_MOD := by unfold PG_HEAP_LIMIT U32_MOD at *; omega
  have hUnpackPtr : unpackPtr (packPtrLen (st.bump + inLen) outLen) = st.bump + inLen :=
    unpackPtr_packPtrLen hOutPtrLt
  have hUnpackLen : unpackLen (packPtrLen (st.bump + inLen) outLen) = outLen :=
    unpackLen_packPtrLen hOutLenLt
  let inSlice : MemSlice := { ptr := st.bump, len := inLen }
  let outSlice : MemSlice := { ptr := st.bump + inLen, len := outLen }
  let st1 : WasmAbiState := { st with bump := st.bump + inLen, live := inSlice :: st.live }
  let st2 : WasmAbiState := abiWriteSlice st1 inSlice inPayload
  let st3 : WasmAbiState :=
    abiWriteSlice { st2 with bump := st2.bump + outLen, live := outSlice :: st2.live } outSlice outPayload
  let st4 : WasmAbiState := { st3 with live := eraseSlice inSlice st3.live }
  let st5 : WasmAbiState := { st4 with live := eraseSlice outSlice st4.live }
  have hAllocIn : abiAlloc st (inLen : Int) = (st.bump, st1) := abiAlloc_of_valid st hInLim hInFit
  have hInv1 : AbiStateInv st1 := by
    have h := abiAlloc_preserves_inv hInv (inLen : Int)
    rw [hAllocIn] at h; exact h
  have hInv2 : AbiStateInv st2 := abiWriteSlice_preserves_inv hInv1 inSlice inPayload
  have hEval : abiEvalZed st2 (st.bump : Int) (inLen : Int) outLen outPayload =
      (packPtrLen (st.bump + inLen) outLen, st3) :=
    abiEvalZed_of_valid st2 hBase hInLim hInFit hOutLim hFit hOutPtrNz outPayload
  have hInv3 : AbiStateInv st3 := by
    have h := abiEvalZed_preserves_inv hInv2 (st.bump : Int) (inLen : Int) outLen outPayload
    rw [hEval] at h; exact h
  have hDeallocIn : abiDealloc st3 (st.bump : Int) (inLen : Int) = (0, st4) :=
    abiDealloc_of_valid st3 (ptr := st.bump) hInLim
  have hInv4 : AbiStateInv st4 := by
    have h := abiDealloc_preserves_inv hInv3 (st.bump : Int) (inLen : Int)
    rw [hDeallocIn] at h; exact h
  have hDeallocOut : abiDealloc st4 ((st.bump + inLen : Nat) : Int) (outLen : Int) = (0, st5) :=
    abiDealloc_of_valid st4 (ptr := st.bump + inLen) hOutLim
  have hInv5 : AbiStateInv st5 := by
    have h := abiDealloc_preserves_inv hInv4 ((st.bump + inLen : Nat) : Int) (outLen : Int)
    rw [hDeallocOut] at h; exact h
  refine ⟨fun off => abiReadSlice st4 outSlice off, st5, ?_, hInv5, ?_, ?_, ?_, ?_⟩
  · exact hostInvoke_step_eq st st1 st3 st4 st5 inLen outLen st.bump (st.bump + inLen)
      inPayload outPayload (packPtrLen (st.bump + inLen) outLen) 0 0
      hAllocIn hInPtrNz hEval hDeallocIn hUnpackPtr hUnpackLen hOutPtrNz hDeallocOut
  · intro off hOff
    exact abiWriteSlice_readback
      { st2 with bump := st2.bump + outLen, live := outSlice :: st2.live }
      outSlice outPayload off hOff
  · intro s hs off hOff
    have ⟨_, _, hEnd⟩ := hInv.live_bounded s hs
    have hDisjOut : outSlice.disjoint s := Or.inr (by dsimp [outSlice]; omega)
    have hDisjIn : inSlice.disjoint s := Or.inr (by dsimp [inSlice]; omega)
    have h1 := abiWriteSlice_frame_isolation
      { st2 with bump := st2.bump + outLen, live := outSlice :: st2.live }
      hDisjOut outPayload off hOff
    have h2 := abiWriteSlice_frame_isolation st1 hDisjIn inPayload off hOff
    exact Eq.trans h1 h2
  · intro addr hLo
    have hOutBounds : outSlice.inBounds st.memSize := by
      unfold MemSlice.inBounds; dsimp only [outSlice]; omega
    have hInBounds : inSlice.inBounds st.memSize := by
      unfold MemSlice.inBounds; dsimp only [inSlice]; omega
    have h1 := abiWriteSlice_preserves_null_guard
      { st2 with bump := st2.bump + outLen, live := outSlice :: st2.live }
      hOutBounds outPayload addr hLo
    have h2 := abiWriteSlice_preserves_null_guard st1 hInBounds inPayload addr hLo
    exact Eq.trans h1 h2
  · exact eraseSlice_pair { ptr := st.bump + inLen, len := outLen } { ptr := st.bump, len := inLen } st.live

-- ============================================================================
-- Section 7: Multi-Step ABI Trace Preservation & Master Soundness Theorem
-- ============================================================================

/-- Single step in an arbitrary playground Wasm ABI execution trace. -/
inductive AbiOp where
  | allocOp (len : Int)
  | deallocOp (ptr len : Int)
  | writeLive (s : MemSlice) (payload : Nat → UInt8)
  | evalOp (inPtr inLen : Int) (outLen : Nat) (outPayload : Nat → UInt8)
  | growOp (deltaPages : Nat)

/-- Executes one `AbiOp` step. `writeLive` enforces bounds safety
    (`PG_HEAP_BASE ≤ s.ptr ∧ s.len ≤ PG_HEAP_LIMIT ∧ s.ptr + s.len ≤ st.memSize`) before
    mutating linear memory. -/
def execStep (st : WasmAbiState) : AbiOp → WasmAbiState
  | .allocOp len => (abiAlloc st len).2
  | .deallocOp ptr len => (abiDealloc st ptr len).2
  | .writeLive s payload =>
    if PG_HEAP_BASE ≤ s.ptr ∧ s.len ≤ PG_HEAP_LIMIT ∧ s.ptr + s.len ≤ st.memSize then
      abiWriteSlice st s payload
    else
      st
  | .evalOp inPtr inLen outLen outPayload => (abiEvalZed st inPtr inLen outLen outPayload).2
  | .growOp deltaPages => (abiMemoryGrow st deltaPages).2

/-- Executes an arbitrary finite sequence of playground Wasm ABI operations. -/
def execTrace (st : WasmAbiState) : List AbiOp → WasmAbiState
  | [] => st
  | op :: rest => execTrace (execStep st op) rest

/-- Theorem 38: Every single `AbiOp` step preserves `AbiStateInv` and the null-guard region
    `[0, PG_HEAP_BASE)`. -/
theorem execStep_preserves_inv_and_null_guard {st : WasmAbiState} (hInv : AbiStateInv st)
    (op : AbiOp) :
    AbiStateInv (execStep st op) ∧
    (∀ addr < PG_HEAP_BASE, (execStep st op).mem addr = st.mem addr) := by
  cases op with
  | allocOp len =>
    simp only [execStep]
    refine ⟨abiAlloc_preserves_inv hInv len, ?_⟩
    intro addr _
    unfold abiAlloc
    split
    · dsimp only
      split <;> rfl
    · rfl
  | deallocOp ptr len =>
    simp only [execStep]
    refine ⟨abiDealloc_preserves_inv hInv ptr len, ?_⟩
    intro addr _
    unfold abiDealloc
    split <;> rfl
  | writeLive s payload =>
    simp only [execStep]
    split
    · rename_i hOk
      have hBounds : s.inBounds st.memSize := by
        unfold MemSlice.inBounds
        have hLt := hInv.memSize_lt_u32
        omega
      exact ⟨abiWriteSlice_preserves_inv hInv s payload,
             abiWriteSlice_preserves_null_guard st hBounds payload⟩
    · exact ⟨hInv, fun _ _ => rfl⟩
  | evalOp inPtr inLen outLen outPayload =>
    simp only [execStep]
    refine ⟨abiEvalZed_preserves_inv hInv inPtr inLen outLen outPayload, ?_⟩
    intro addr hLo
    unfold abiEvalZed
    split
    · rfl
    · split
      · cases hAlloc : abiAlloc st (outLen : Int) with
        | mk outPtr st1 =>
          dsimp only
          by_cases hZero : outPtr == 0
          · simp [hZero]
          · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
            have hNz : outPtr ≠ 0 := fun hz => hZero (by simp [hz])
            have ⟨_, _, _, hOutBounds, _, hMemEq, _⟩ :=
              abiAlloc_success_bounds_and_disjoint hInv hAlloc hNz
            have hOutB : ({ ptr := outPtr, len := outLen } : MemSlice).inBounds st1.memSize := by
              simpa using hOutBounds
            rw [abiWriteSlice_preserves_null_guard st1 hOutB outPayload addr hLo, hMemEq]
      · rfl
  | growOp deltaPages =>
    simp only [execStep]
    have ⟨hInv', hPres, _⟩ := abiMemoryGrow_preserves_inv hInv deltaPages
    refine ⟨hInv', ?_⟩
    intro addr hLo
    have hLtMem : addr < st.memSize := by
      have h1 := hInv.bump_ge_base
      have h2 := hInv.bump_le_memSize
      omega
    exact hPres addr hLtMem

/-- Theorem 39 (Inductive Trace Invariant Preservation):
    Across ANY finite trace of playground Wasm ABI operations, `AbiStateInv` holds (guaranteeing
    in-bounds, 64 KiB page-aligned, pairwise-disjoint live slices) and the entire null-guard /
    shadow-stack region `[0, PG_HEAP_BASE)` remains bit-identical. -/
theorem execTrace_preserves_inv_and_null_guard {st : WasmAbiState} (hInv : AbiStateInv st)
    (ops : List AbiOp) :
    AbiStateInv (execTrace st ops) ∧
    (∀ addr < PG_HEAP_BASE, (execTrace st ops).mem addr = st.mem addr) := by
  induction ops generalizing st with
  | nil => exact ⟨hInv, fun _ _ => rfl⟩
  | cons op rest ih =>
    simp only [execTrace]
    have ⟨hInv1, hNull1⟩ := execStep_preserves_inv_and_null_guard hInv op
    have ⟨hInv2, hNull2⟩ := ih hInv1
    refine ⟨hInv2, ?_⟩
    intro addr hLo
    rw [hNull2 addr hLo, hNull1 addr hLo]

/-- Theorem 40 (Master Soundness Composition — `playground_wasm_abi_isolation_sound`):
    Composes:
    1. Zero-import standalone module contract (`m.imports = []` + all 6 required exports),
    2. Bijective 64-bit `pack_ptr_len` round-trip and non-zero sentinel separation,
    3. Inductive `AbiStateInv` + pairwise-disjoint live-slice preservation across arbitrary traces,
    4. Bit-exact frame isolation across disjoint live slices and null-guard preservation. -/
theorem playground_wasm_abi_isolation_sound
    {m : PlaygroundAbiModule} (hm : IsZeroImportStandalone m)
    {pages : Nat} (hLo : 1 ≤ pages) (hHi : pages < 65536)
    (ops : List AbiOp) :
    m.imports = [] ∧
    (∀ p ∈ REQUIRED_ABI_EXPORTS, lookupExportKind m.exports p.1 = some p.2) ∧
    (∀ ptr len, 0 < ptr → ptr < U32_MOD → len < U32_MOD →
      packPtrLen ptr len ≠ 0 ∧
      unpackPtr (packPtrLen ptr len) = ptr ∧
      unpackLen (packPtrLen ptr len) = len) ∧
    AbiStateInv (execTrace (initAbiState pages) ops) ∧
    (∀ addr < PG_HEAP_BASE, (execTrace (initAbiState pages) ops).mem addr = 0) := by
  have hInit := initAbiState_inv hLo hHi
  have ⟨hTraceInv, hTraceNull⟩ := execTrace_preserves_inv_and_null_guard hInit ops
  refine ⟨standalone_has_zero_imports hm, standalone_exports_required hm, ?_, hTraceInv, ?_⟩
  · intro ptr len hPos hPtrLt hLenLt
    exact ⟨packPtrLen_ne_zero_of_ptr_pos hPos hPtrLt,
           unpackPtr_packPtrLen hPtrLt,
           unpackLen_packPtrLen hLenLt⟩
  · intro addr hAddr
    exact hTraceNull addr hAddr

-- ============================================================================
-- Section 8: Constructive Negative-Control Counterexamples
-- ============================================================================

/-- Negative Control 1: A playground Wasm module importing `wasi_snapshot_preview1.fd_write`
    violates the 0-import standalone contract and is rejected. -/
theorem neg_ctrl_unexpected_wasi_import_rejected :
    ¬IsZeroImportStandalone
      { canonicalPlaygroundModule with
        imports := [{ modName := "wasi_snapshot_preview1", fieldName := "fd_write", kind := .func }]
      } := by
  decide

/-- Negative Control 2: Omitting the `ptr < 2^32` precondition on `packPtrLen` causes silent
    32-bit truncation collision between `ptr = 2^32 + 65536` and `ptr = 65536`. -/
theorem neg_ctrl_pack_u32_overflow_collides :
    ∃ p1 p2 len, p1 ≠ p2 ∧ packPtrLen p1 len = packPtrLen p2 len := by
  refine ⟨U32_MOD + PG_HEAP_BASE, PG_HEAP_BASE, 16, ?_, ?_⟩
  · unfold U32_MOD PG_HEAP_BASE; omega
  · decide

/-- Negative Control 3: Passing a null or below-heap-base pointer (`ptr = 0` or `PG_HEAP_BASE - 1`)
    to `eval_zed` fails closed (`0`), and omitting the `PG_HEAP_BASE` guard would allow corrupting
    byte `0` of the null-guard region. -/
theorem neg_ctrl_below_heap_base_rejected_and_unguarded_corrupts :
    evalZedGuardSpec 0 16 = 0 ∧
    evalZedGuardSpec ((PG_HEAP_BASE - 1 : Nat) : Int) 16 = 0 ∧
    (abiWriteSlice (initAbiState 4) { ptr := 0, len := 16 } (fun _ => 0xFF)).mem 0 ≠
      (initAbiState 4).mem 0 := by
  decide

/-- Negative Control 4: Negative length (`-1`) and oversize length (`PG_HEAP_LIMIT + 1`)
    fail closed in `alloc` (`0`), `dealloc` (`-1`), and `eval_zed` (`0`). -/
theorem neg_ctrl_negative_and_oversize_rejected :
    (abiAlloc (initAbiState 4) (-1)).1 = 0 ∧
    (abiAlloc (initAbiState 4) ((PG_HEAP_LIMIT + 1 : Nat) : Int)).1 = 0 ∧
    (abiDealloc (initAbiState 4) (PG_HEAP_BASE : Int) (-1)).1 = -1 ∧
    (abiDealloc (initAbiState 4) (PG_HEAP_BASE : Int) ((PG_HEAP_LIMIT + 1 : Nat) : Int)).1 = -1 ∧
    evalZedGuardSpec (PG_HEAP_BASE : Int) (-1) = 0 ∧
    evalZedGuardSpec (PG_HEAP_BASE : Int) ((PG_HEAP_LIMIT + 1 : Nat) : Int) = 0 := by
  decide

/-- Negative Control 5: Without `PairwiseDisjoint`, overlapping slices `[65536, 65552)` and
    `[65544, 65560)` violate isolation: writing `0xAA` to the first slice corrupts byte offset `0`
    of the second slice. -/
theorem neg_ctrl_overlapping_slices_corrupt_bytes :
    let s1 : MemSlice := { ptr := PG_HEAP_BASE, len := 16 }
    let s2 : MemSlice := { ptr := PG_HEAP_BASE + 8, len := 16 }
    ¬s1.disjoint s2 ∧
    abiReadSlice (abiWriteSlice (initAbiState 4) s1 (fun _ => 0xAA)) s2 0 ≠
      abiReadSlice (initAbiState 4) s2 0 := by
  decide

/-- Negative Control 6: Requesting 16 bytes when `bump = memSize` (OOM) fails closed (`0`)
    without advancing `bump` or violating `AbiStateInv`. -/
theorem neg_ctrl_oom_alloc_fails_closed :
    let stOom : WasmAbiState :=
      { mem := fun _ => 0
      , memSize := PAGE_SIZE
      , bump := PAGE_SIZE
      , live := []
      }
    (abiAlloc stOom 16).1 = 0 ∧
    (abiAlloc stOom 16).2.bump = stOom.bump ∧
    (abiAlloc stOom 16).2.live = [] := by
  decide

end ZedVerify.PlaygroundWasmAbiIsolationSound
