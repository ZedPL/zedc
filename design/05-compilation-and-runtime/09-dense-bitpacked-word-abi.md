# Chapter 5.9b: Word-Granularity `@dense` Bit-Packed Array ABI and Per-ISA Lowering Contract

This chapter specifies the memory layout, word-granularity backing invariants, canonical tail-zero contract, cross-width little-endian bit-order equivalence, and exact per-architecture lowering rules for opt-in `@dense [T]` bit-packed arrays (`S1_ARR_AUX_DENSE`, `elem_rc = 0`). It complements the type-level packing rules in [4.5 §8.5](../04-type-system-and-verification/05-numerics-and-approx.md#85-unified-packed-primitive-hurwitz-algebra-unboxed-and-dense-arrays), the zero-copy raw-byte FFI contract in [5.6 §3.2](./06-ffi-and-interoperability.md#32-zero-copy-borrowed-read-only-slice-ffi), and the multi-target codegen architecture in [5.4](./04-codegen-and-targets.md).

---

## 1. Why Native Word Loads Beat Byte Loads

A `@dense [T]` array packs elements of exact bit-width $`W \ge 1`$ contiguously at LSB-first bit offsets `bit_pos = idx * W` (`W = 1` for `@dense [bool]`, `W = 4` for `@dense [f4]`/`[fp4]`/`[nf4]`, `W = 3` for `@dense [int[0..=7]]`, or $`W = \max(1, \lceil \log_2(\text{hi} - \text{lo} + 1) \rceil)`$ for ranged `int[lo..=hi]`). Although the logical FFI byte length is `logical_bytes = (len * W + 7) >> 3`, lowering element accesses through byte-granularity (`u8`) loads and stores is strictly inferior on modern hardware for four reasons:

1. **Hardware already fetches full words and masks to bytes:** L1 data caches and load/store units read 32-bit or 64-bit aligned words (within 64-byte cache lines) and apply an internal alignment-network shift and zero-extension to produce an 8-bit register value. Issuing a byte load forces the hardware to discard the neighboring bits, only for user code to immediately shift and mask again to isolate `W` bits.
2. **Non-power-of-two `W` straddles byte boundaries constantly:** For any width $`W \notin \{1, 2, 4, 8\}`$ (such as `W = 3, 5, 6, 7, 9..63`), elements routinely cross 8-bit boundaries. A byte-oriented implementation must load between 2 and 9 bytes per element, stitch them with shift-OR chains, and perform symmetric multi-byte read-modify-write loops on stores. A native 64-bit word load covers every `W <= 64` element in at most two aligned word loads (or a single unaligned 64-bit load for `W <= 57`).
3. **Power-of-two sub-byte widths never straddle a native word:** When $`W \mid \text{word\_bits}`$ (specifically `W` in `{1, 2, 4}` for sub-byte widths, and `{8, 16, 32, 64}` where applicable), every element `[idx * W, (idx + 1) * W)` lies strictly inside a single aligned native word with zero cross-word straddling and zero control-flow branches.
4. **Full-word bandwidth for bulk operations:** Backing storage rounded to native words enables word-wide equality (`memcmp` / SIMD) and word-wide hashing for discrete types (`bool`, integers, ranges), bitwise vector kernels, and hardware `popcount` directly over the backing words without per-byte edge loops.

---

## 2. Owned-Memory Word Rounding & Guard-Word Invariant

Let `word_bits` be the target's native backing word width (`64` on 64-bit CPUs and Wasm, `32` on 32-bit MCUs and GPUs, `8` on 8-bit MCUs), `word_bytes = word_bits >> 3`, `len >= 0` be the logical element count, and `W` be the element bit-width (`hi48.elem_bits`). In the runtime layout (`zed/prelude/rt_core/abi_layout.zed`, `zed/prelude/rt_core/rt_packed_dense.zed`), `@dense [T]` covers sub-64-bit widths `1 <= W <= 63`; `W = 64` elements (`u64`, `i64`, `f64`, `int`) are **not** `@dense` and lower directly to flat 8-byte arrays (`S1_ARR_AUX_FLAT`, `0` guard words), while the per-ISA lowering engine (`zed/backend/abi/dense_word_lower.zed`) also accepts `W = 64` uniformly with `0` guard words on 64-, 32-, and 8-bit targets.

### 2.1 Normative Allocation Geometry

Every heap-backed `@dense [T]` buffer (header `S1RcHdr` + `S1Arr` with `S1_ARR_AUX_PACKED | S1_ARR_AUX_DENSE`, `S1_ARR_AUX_FLAT = 0`, `S1_ARR_AUX_SHARED_COW = 0`, `elem_rc = 0`; see §2.3 for C runtime integration) MUST satisfy the following single normative sizing and alignment contract (shared by `abi_layout.zed`, `rt_packed_dense.zed`, `dense_word_lower.zed`, and [4.5 §8.5](../04-type-system-and-verification/05-numerics-and-approx.md#85-unified-packed-primitive-hurwitz-algebra-unboxed-and-dense-arrays)):

```text
total_bits    = len * W
logical_bytes = (total_bits + 7) >> 3
data_words    = (total_bits + word_bits - 1) / word_bits      // ceil(len * W / word_bits); 0 when len == 0

alloc_words   = 0                  if len == 0
              = data_words         if len > 0 and ((W divides word_bits) or (W mod word_bits == 0))
              = data_words + 1     if len > 0 otherwise       // +1 zero guard word (all straddling widths)

alloc_bytes   = alloc_words * word_bytes
buffer_align  = word_bytes         // 8 B on 64-bit, 4 B on 32-bit, 1 B on 8-bit
```

| Width Class (`len > 0`) | Examples (`word_bits = 64`) | `alloc_words` | Guard Word? | Max Words Touched per Read |
|---|---|---|---|---|
| Exact divisor/multiple (`W \| word_bits` or `word_bits \| W`) | `W = 1` (`bool`), `W = 2`, `W = 4` (`f4`/`fp4`/`nf4`), `W = 8, 16, 32` | `data_words` | No (`0`) | `max(1, W / word_bits)` aligned word(s) |
| Non-divisor, `W <= 57` | `W = 3, 5, 6, 7, 9..57` | `data_words + 1` | Yes (`+1`) | `1` unaligned `u64` OR `2` aligned `u64` |
| Non-divisor, `58 <= W <= 63` | `W = 58..63` | `data_words + 1` | Yes (`+1`) | `2` aligned `u64` (branchless) |
| Narrow-word target, `W > word_bits` | `W = 33..63` on 32-bit MCU (`word_bits = 32`); `W = 64` uses `0` guard words | `data_words + 1` (`W mod wb != 0`), `data_words` (`W mod wb == 0`) | `+1` (or `0` for multiples) | `ceil(W / word_bits) + 1` (or `W / word_bits` for multiples) |

### 2.2 Memory-Safety Proof: Zero Out-of-Bounds Reads

**Theorem 1 (Branchless 2-Word Aligned Load Safety).**
For any non-power-of-two width `1 <= W <= word_bits` and any valid index `0 <= idx < len`:
1. The starting bit is `bit_pos = idx * W < len * W <= data_words * word_bits`.
2. The primary word index is `w = bit_pos / word_bits <= data_words - 1`.
3. Therefore `w + 1 <= data_words < data_words + 1 = alloc_words`.
4. An unconditional, branchless load of both `words[w]` and `words[w + 1]` ALWAYS accesses owned, allocated, naturally aligned memory — never crossing an unmapped page boundary, never triggering AddressSanitizer/Valgrind OOB errors, and never trapping WebAssembly linear memory.

**Theorem 2 (Unaligned 64-Bit Load Safety for `W <= 57`).**
On 64-bit targets (`word_bits = 64`, `alloc_words = data_words + 1` for non-pow2 `W`), let `byte_off = (idx * W) >> 3` and `bit_in_byte = (idx * W) & 7`:
1. **Coverage:** Because `bit_in_byte <= 7` and `W <= 57`, `bit_in_byte + W <= 64`, so all `W` bits of element `idx` lie strictly within the 8-byte window `[byte_off, byte_off + 8)`.
2. **Owned-memory bound:** Because `idx < len`, `idx * W <= len * W - W <= len * W - 1`, hence `byte_off <= ((len * W - 1) >> 3) = logical_bytes - 1 <= data_words * 8 - 1`.
3. Adding 8 yields `byte_off + 8 <= data_words * 8 + 7 < (data_words + 1) * 8 = alloc_bytes`.
4. Therefore, a single unaligned 64-bit load at `base + byte_off` NEVER reads past `alloc_bytes`, even on the final element `idx = len - 1`.
5. **Why `58 <= W <= 63` route to the 2-word aligned load path:** Because `bit_in_byte = (idx * W) & 7` is always a multiple of `gcd(W, 8)`, its maximum reachable value is `8 - gcd(W, 8)`. Thus `W = 58` (`gcd = 2`, max `bit_in_byte = 6`, `6 + 58 = 64`) and `W = 60` (`gcd = 4`, max `bit_in_byte = 4`, `4 + 60 = 64`) actually fit inside a single unaligned `u64` load; only `W in {59, 61, 62, 63}` can spill into byte `byte_off + 8` (`bit_in_byte + W > 64`). Routing all `58 <= W <= 63` to the branchless 2-word aligned path is a conservative simplification that avoids per-width parity special cases while keeping `59, 61, 62, 63` sound.

### 2.3 Runtime Header Flags & `rt_shim.c` Integration Requirements

In the bootstrap C runtime (`zed/selfhost/stage1_driver/rt_shim.c`), `S1Arr` (`S1_KIND_ARR = 1u`) currently assigns `aux` bits as follows: bit 0 (`0x001`) = `elem_rc`, bits 1–5 (`0x002..0x03E`) = depth of the tree (`s1_arr_alloc_tree` stores `(shift / 3) << 1` and `s1_arr_alloc_wtrie` stores `steps << 1`; readers decode `(meta >> 4) & 31`), bit 6 (`0x040`) = **free** (the only free `aux` bit), bit 7 (`0x080`) = `S1_ARR_AUX_PACKED_F32` (`S1_ARR_META_PACKED_F32`), bit 8 (`0x100`) = `S1_ARR_AUX_UNBOXED`, bit 9 (`0x200`) = `S1_ARR_AUX_WIDE_TRIE`, bit 10 (`0x400`) = `S1_ARR_AUX_SHARED_COW`, and bit 11 (`0x800`) = `S1_ARR_AUX_FLAT`. Moreover, `s1_strict_audit_ptr` traps under `ZED_RT_STRICT=1` with `"invalid S1_ARR_AUX_PACKED_F32 flags"` whenever `S1_ARR_AUX_PACKED_F32` (`0x080`) is combined with `S1_ARR_AUX_FLAT | S1_ARR_AUX_WIDE_TRIE | S1_ARR_AUX_UNBOXED | 1u`. The upper `hi48` (`meta[63:16]`) field is also in use: flat shared-COW arrays store `S1_ARR_COW_PROB_MASK` (`meta[31:16]`) / `S1_ARR_COW_STRIKE_SHIFT` (`meta[35:32]`), and tree-backed lists store a flatten countdown via `s1_arr_init_flatten_cd`.

Accordingly, before any backend emits live heap-allocated `@dense` arrays against `rt_shim.c`, the runtime MUST satisfy three integration rules:
1. **No `S1_ARR_AUX_FLAT` and no `S1_ARR_AUX_SHARED_COW` on `@dense`:** `@dense` arrays MUST leave `S1_ARR_AUX_FLAT = 0` and `S1_ARR_AUX_SHARED_COW = 0` (and are never tree-backed, so `hi48` exclusively encodes `elem_bits` without colliding with `S1_ARR_COW_PROB_MASK` / `S1_ARR_COW_STRIKE_SHIFT` or `s1_arr_init_flatten_cd`).
2. **Disjoint aux-bit assignment:** Either allocate `@dense` the sole free bit `0x040` (bit 6, disjoint from bits 1–5 tree depth, `0x080` `S1_ARR_AUX_PACKED_F32`, and `0x200` `S1_ARR_AUX_WIDE_TRIE`), or update `rt_shim.c` so `(aux & (S1_ARR_AUX_PACKED | S1_ARR_AUX_DENSE)) == (S1_ARR_AUX_PACKED | S1_ARR_AUX_DENSE)` is dispatched ahead of both `S1_ARR_AUX_PACKED_F32` and `S1_ARR_AUX_WIDE_TRIE`.
3. **Required `rt_shim.c` update sites (by symbol name):**
   - Flag constants, tree-depth/countdown initializers & `hi48` header accessors: `S1_KIND_ARR`, `S1_ARR_AUX_PACKED_F32` / `S1_ARR_META_PACKED_F32`, `S1_ARR_AUX_UNBOXED`, `S1_ARR_AUX_WIDE_TRIE`, `S1_ARR_AUX_SHARED_COW`, `S1_ARR_AUX_FLAT`, `S1_ARR_COW_PROB_MASK`, `S1_ARR_COW_STRIKE_SHIFT`, `s1_arr_alloc_tree`, `s1_arr_alloc_wtrie`, `s1_arr_init_flatten_cd`, and `s1_meta_pack` / `s1_hdr_kind` / `s1_hdr_aux` / `s1_hdr_hi48`.
   - Strict flag validator: `s1_strict_audit_ptr` (`"invalid S1_ARR_AUX_PACKED_F32 flags"` / `"invalid S1_ARR_AUX_UNBOXED flags"` checks).
   - Layout & COW guards: `s1_arr_is_flat`, `s1_arr_cow_record_strike`, and `s1_arr_decay_shared_cow` (plus `s1_arr_is_packed_f32` in `rt_shim_ecs_v091.h`).
   - Element get/set, push, & indexing dispatch: `s1_arr_at`, `s1_arr_push_rc_slow`, `s1_arr_push_rc_nonscalar`, `s1_arr_get_unchecked_slow`, `s1_arr_get_unchecked_other`, `s1_arr_get_checked_slow`, `s1_arr_get_checked_other`, `s1_arr_set_checked_rc_slow`, and `s1_arr_set_checked_rc_nonscalar`.
   - Deallocation, equality & hashing dispatch: `s1_try_free_leaf_nostrict`, `s1_drop_push_child`, `s1_rc_drop_iter`, `s1_rc_drop_zero_other`, `s1_rc_drop_zero_nonscalar`, `s1_arr_eq`, `s1_arr_eq_typed`, `s1_val_hash_depth_rc`, and `s1_elem_hash_typed`, backed by a native strict-mode runtime test constructing and freeing a `@dense` `S1Arr`.

---

## 3. Canonical Tail-Zero Invariant

### 3.1 Normative Rule

At every observable runtime boundary (after allocation, element write, slice, resize/truncate, deserialization, or copy-on-write clone), **every bit at global index `b >= len * W` within `words[0 .. alloc_words - 1]` MUST be strictly `0`**:
- **Final data word tail:** Bits `[ (len * W) mod word_bits, word_bits )` of `words[data_words - 1]` (when `(len * W) mod word_bits != 0`) are `0`.
- **Guard word(s):** When `alloc_words > data_words`, `words[data_words .. alloc_words - 1]` are identically `0`.

### 3.2 Unlocked Constant-Factor Fast Paths

Because unused tail bits and guard words are canonically zero, whole-array operations run at native word/SIMD speed with zero tail-masking fixups:

| Operation | Canonical Word-Level Implementation | Tail Mask Needed? |
|---|---|---|
| Structural equality (`a == b`, discrete `bool`/`int`/`uW`/`iW`/range) | Compare `a.len == b.len` and `words[0 .. data_words - 1]` (`memcmp` / SIMD) | **No** |
| Structural hash (`hash(a)`, discrete `bool`/`int`/`uW`/`iW`/range) | Feed `len` and `words[0 .. data_words - 1]` directly into word-wide hasher | **No** |
| Float equality & hash (`f4`/`fp4`/`f16`/`bf16`/`f32`) | Element-wise IEEE equality (`-0.0 == +0.0`, `NaN != NaN`); canonicalize `-0.0 -> +0.0` (and NaN) before hashing | N/A (element-wise) |
| Population count (`popcount`) | Sum `popcnt(words[i])` for `0 <= i < data_words` | **No** |
| Bitwise `and` / `or` / `xor` | Word-wise op over `0 <= i < data_words` (`0 op 0 == 0` preserves invariant) | **No** |
| Bitwise `not` / `fill(nonzero)` | Word-wise op over `0 <= i < data_words`, then mask `words[data_words - 1]` | Final data word only |
| Shrink / truncate (`len' < len`) | Mask trailing bits in `words[data_words' - 1]`; zero `words[data_words' ..]` | Final data word + guard |

### 3.3 Proof That Valid Writes (`idx < len`) Never Touch the Guard Word

**Theorem 3 (Guard-Word Write Isolation).**
For any valid write `set(idx, val)` with `0 <= idx < len` and `1 <= W <= word_bits`:
1. The element spans half-open bit range `[idx * W, (idx + 1) * W)`.
2. Since `idx <= len - 1`, the highest written bit is `(idx + 1) * W - 1 <= len * W - 1 < data_words * word_bits`.
3. A write straddles into word `w + 1` if and only if `bit_off + W > word_bits` (where `w = (idx * W) / word_bits` and `bit_off = (idx * W) mod word_bits`), which implies `(w + 1) * word_bits < (idx + 1) * W <= data_words * word_bits`, hence `w + 1 < data_words` (`w + 1 <= data_words - 1`).
4. Consequently, no valid element write EVER has bits belonging to `words[data_words]`.

**Normative Store Rule (No Spurious Guard-Word Stores):**
Although a masked read-modify-write of `words[w + 1]` with `hi_mask == 0` would preserve `0` in single-threaded code, codegen MUST guard the high-word store on `bit_off + W > word_bits` (never issuing a store to `words[data_words]`). Guarding the store prevents false sharing, satisfies strict data-race freedom for concurrent readers on disjoint slices, and guarantees the guard word stays read-only zero for the entire lifetime of the buffer.

### 3.4 Slicing Semantics (`slice(start, end)`)

Because `@dense [T]` elements are bit-packed rather than byte-addressed, `slice(start, end)` (`0 <= start <= end <= len`) produces a **repacked owning `@dense [T]` copy** whose elements begin at bit `0` (`new_len = end - start`), rather than a borrowed bit-offset view into the parent buffer. The repacked slice preserves natural `word_bytes` alignment, allocates the required guard word when `new_len > 0` and `W` straddles words, and enforces the canonical tail-zero invariant on `words[0 .. alloc_words - 1]` (implemented in `zed/prelude/rt_core/rt_packed_dense.zed`).

---

## 4. Little-Endian Bit-Order Invariance Across 64-Bit, 32-Bit, 8-Bit, and FFI

### 4.1 Canonical Bit Addressing

A `@dense [T]` buffer has a **single, target-independent canonical memory image**. Bit `k` (`0 <= k < W`, with `k = 0` as the least significant bit) of element `idx` (`0 <= idx < len`) resides at global bit index `g = idx * W + k`. On every little-endian architecture, all three word granularities address the exact same physical bit:

```text
Global bit index:   g = idx * W + k

  8-bit view (u8 / FFI):    byte = g >> 3,   bit = g & 7
 32-bit view (u32 LE):      word = g >> 5,   bit = g & 31
 64-bit view (u64 LE):      word = g >> 6,   bit = g & 63
```

Because little-endian memory places byte `b` at bit offset `(b mod word_bytes) * 8` within word `b / word_bytes`:
- A `@dense [T]` buffer produced on `x86_64` (`u64` words) can be DMA-transferred to a `PTX`/`SPIR-V` GPU (`u32` words), serialized to a `Cortex-M` / `RV32` MCU (`u32` words), read byte-by-byte on `AVR8` (`u8`), or passed to a C FFI kernel (`const uint8_t *`) with **zero bit-reordering or transcoding**.
- Only the trailing zero-padding length (`alloc_bytes - logical_bytes`) varies by `word_bytes`; the logical payload prefix `[0, logical_bytes)` is bit-for-bit identical across all targets.
- If a big-endian host is ever targeted, every native word load/store MUST wrap with a byte-swap (`bswap`/`rev`) so the canonical little-endian byte stream is preserved.

### 4.2 Element Value Encoding & Sign Extension

- **Unsigned / boolean / sub-byte float (`bool`, `uW`, `f4`, `fp4`, `nf4`):** Raw `W`-bit pattern stored in bits `[0, W)`. Load zero-extends to the native register width (`val & ((1 << W) - 1)`).
- **Signed two's-complement (`iW`):** Raw `W`-bit two's-complement pattern stored in bits `[0, W)`. Load sign-extends from bit `W - 1` using hardware bitfield sign-extract (`sbfx`, `bfe.s32`, `OpBitFieldSExtract`) or `(val << (word_bits - W)) >>_arith (word_bits - W)`.
- **Biased ranged integers (`int[lo..=hi]`):** Stored as unsigned `W`-bit offset `enc = val - lo` (`0 <= enc <= hi - lo`). Load extracts unsigned `enc` and adds `lo`; store subtracts `lo` and masks to `W` bits.

### 4.3 FFI Raw-Byte Boundary Contract

When a `@dense [T]` array is passed to a `@foreign("c", ...)` function with `@borrowed`:
1. The ABI passes `(const uint8_t *ptr, size_t byte_len)` where `ptr` is the aligned backing buffer base and `byte_len == logical_bytes == (len * W + 7) >> 3`.
2. Any padding bytes in `[logical_bytes, alloc_bytes)` (including the guard word) remain private to the Zed runtime and are NOT included in `byte_len`.
3. Trailing unused bits in byte `logical_bytes - 1` are guaranteed `0` by the canonical tail-zero invariant.
4. Attempting to borrow `@dense [T]` as a typed element pointer `(const T *, size_t)` is statically rejected at compile time with `E_DENSE_ELEM_PTR_BORROW` (enforced in the selfhost checker `zed/selfhost/zedc_full/boot_dense_borrow.zed`).

---

## 5. Exact Per-ISA Lowering Matrix

All backends enforce the same logical semantics (`bit_pos = idx * W`, canonical tail-zero, guard-word safety) while selecting the fastest legal instruction sequence for each ISA's alignment rules and bit-manipulation extensions.

### 5.1 Summary Matrix

| Target ISA | `word_bits` | Alignment Policy | Pow2 `W \| word_bits` Load | Non-Pow2 Load Path | Guard Words (`len > 0`, non-pow2) |
|---|---|---|---|---|---|
| **`x86_64`** | `64` (`u64`) | Unaligned fast (`W <= 57`); aligned `u64` otherwise | `mov` + `shrx` + `bzhi` (BMI2) / `shr`+`and` | `W <= 57`: 1 unaligned `mov`+`shrx`+`bzhi`; `58..63`: 2 aligned `mov` + `shrd` + `bzhi` | `1` (`8` B) |
| **`aarch64`** | `64` (`u64`) | Aligned `ldr`/`ldp` (or unaligned `ldr` `W <= 57`) | `ldr` + `lsr`+`and` (`ubfx`/`sbfx` if static) | `ldp` + `lsr`/`neg`/`lsl`/`csel`/`orr` + `ubfx`/`sbfx`/`and` | `1` (`8` B) |
| **`riscv64`** | `64` (`u64`) | **Strictly 8-byte aligned** (never unaligned `ld`) | `ld` + `srl`+`andi` (`Zbs`: `bext` for `W=1`) | 2 aligned `ld` + shift-combine (guard `sh==0`) + mask | `1` (`8` B) |
| **`wasm32` / `wasm64`** | `64` (`i64`) | Aligned `i64.load align=8` (trap-free via guard) | `i64.load align=8` + `i64.shr_u` + `i64.and` | 2 `i64.load align=8` (`offset=0,8`) + `select` combine (or `align=1` `W <= 57`) | `1` (`8` B) |
| **32-bit MCUs (`Cortex-M0..M7`, `RV32`)** | `32` (`u32`) | **Strictly 4-byte aligned** (`ldr`/`lw` only) | `ldr`/`lw` + `lsr`/`srl` + `and` (`ubfx` M3+) | 2 aligned `u32` `ldr`/`lw` (`W <= 32`) + shift-combine | `1` (`4` B) when `W mod 32 != 0`; `0` when `W mod 32 == 0` |
| **`AVR8`** | `8` (`u8`) | Native 8-bit `ld` / `ldd` (align 1 B) | `ld` + shift + `andi` | `W <= 8`: 2 `ld` + shift-combine; `W > 8`: byte loop | `1` (`1` B) when `W mod 8 != 0`; `0` when `W mod 8 == 0` |
| **GPU (`PTX` / `SPIR-V`)** | `32` (`u32`) | **Strictly 4-byte aligned** coalesced `u32` | `ld.u32` + `bfe.u32`/`bfe.s32` / `OpBitFieldUExtract`/`OpBitFieldSExtract` | 2 aligned `u32` + `shf.r.wrap.b32` (PTX) / shift-OR + `OpBitFieldUExtract`/`OpBitFieldSExtract` | `1` (`4` B) for `W <= 32` |
| **`Kintex-7` FPGA** | Exact `W` | Native `W`-bit wires / `BRAM36E1` port slice | Direct `wire [W-1:0]` / `RAMB36E1` slice | Direct `wire [W-1:0]` / `RAMB36E1` slice (no packing shift) | `0` on-chip; host DMA uses canonical LE ABI |

---

### 5.2 `x86_64` Lowering Contract

- **Baseline `x86_64` vs. BMI2:** Where BMI2 is available, variable shifts use flag-preserving `shrx` and variable/constant width masking uses `bzhi`. On baseline `x86_64`, lower `shrx` to `shr r, cl` and `bzhi` to `and r, mask`.
- **Pow2 `W` in `{1, 2, 4}` (zero straddle):**
  ```asm
  ; bit_pos = idx << log2(W); w = bit_pos >> 6; sh = bit_pos & 63
  mov   rax, [base + w*8]       ; strictly 8-byte aligned
  shrx  rax, rax, rcx           ; rcx = sh (0..63)
  bzhi  rax, rax, rdx           ; rdx = W  (or: and rax, (1<<W)-1)
  ```
- **Non-pow2 `W <= 57` (unaligned single-load fast path):**
  ```asm
  ; bit_pos = idx * W; byte_off = bit_pos >> 3; sh = bit_pos & 7
  mov   rax, [base + byte_off]  ; safe: byte_off + 8 <= alloc_bytes (Theorem 2)
  shrx  rax, rax, rcx           ; rcx = sh (0..7)
  bzhi  rax, rax, rdx           ; rdx = W
  ```
- **Non-pow2 `58 <= W <= 63` (or strict-aligned mode, branchless 2-word):**
  ```asm
  ; bit_pos = idx * W; w = bit_pos >> 6; sh = bit_pos & 63
  mov   rax, [base + w*8]       ; low word (aligned)
  mov   rdx, [base + w*8 + 8]   ; high word (aligned; safe via guard word, Theorem 1)
  shrd  rax, rdx, cl            ; x86 shrd masks cl to 6 bits; cl==0 leaves rax intact!
  bzhi  rax, rax, r8            ; r8 = W
  ```
  *Note:* On `x86_64`, `shrd rax, rdx, cl` with `cl == 0` is architecturally defined as a no-op on `rax`, so no `sh == 0` branch or `cmov` is needed.
- **Write (`set(idx, val)`):** Mask `val` to `W` bits, update `words[w]` with `(words[w] & ~(mask << sh)) | (val << sh)`, and **only if `sh + W > 64`** update `words[w + 1]` with `(words[w + 1] & ~hi_mask) | (val >> (64 - sh))`.

---

### 5.3 `aarch64` Lowering Contract

- **Pow2 `W` in `{1, 2, 4}`:**
  ```asm
  ldr   x0, [base, w, lsl #3]   ; strictly 8-byte aligned
  lsr   x0, x0, x_sh            ; or ubfx/sbfx x0, x0, #const_sh, #W when static
  and   x0, x0, #((1<<W)-1)     ; or sbfx for signed iW
  ```
- **Non-pow2 branchless 2-word aligned path (all `1 <= W <= 63`):**
  ```asm
  add   x2, base, w, lsl #3
  ldp   x0, x1, [x2]            ; single dual-register 8-byte aligned load (guard word safe)
  lsr   x0, x0, x_sh            ; low contribution
  neg   x3, x_sh                ; 64 - sh (mod 64); ARM64 lsl masks shift count to 6 bits
  lsl   x1, x1, x3              ; high contribution (bogus only when x_sh == 0)
  cmp   x_sh, #0
  csel  x1, xzr, x1, eq         ; zero high contribution when x_sh == 0 (branchless)
  orr   x0, x0, x1
  ubfx  x0, x0, #0, #W          ; unsigned extract (or sbfx x0, x0, #0, #W for signed)
  ```
- **Unaligned `W <= 57` fast path:** Permitted on AArch64 targets with `SCTLR_EL1.A == 0` (standard Linux/macOS/Windows user-space): single `ldr x0, [base, byte_off]` + `lsr` + `ubfx`/`sbfx`, guaranteed in-bounds by Theorem 2.

---

### 5.4 `riscv64` Lowering Contract

- **Strict alignment rule:** RISC-V profiles do NOT guarantee fast hardware unaligned loads (many cores trap to M-mode firmware). Codegen MUST emit **strictly 8-byte aligned `ld` and `sd`** for all `@dense` accesses; unaligned `W <= 57` loads are forbidden on `riscv64`.
- **Pow2 `W = 1` with `Zbs`:** `ld t0, 0(addr)` followed by `bext t0, t0, t_sh` (single-instruction bit extract).
- **Pow2 `W` in `{1, 2, 4}` (baseline `RV64I`):** `ld t0, 0(addr)` + `srl t0, t0, t_sh` + `andi t0, t0, mask`.
- **Non-pow2 branchless 2-word aligned path:**
  ```asm
  slli  t2, w, 3
  add   t2, base, t2
  ld    t0, 0(t2)               ; strictly 8-byte aligned
  ld    t1, 8(t2)               ; strictly 8-byte aligned (guard word safe)
  srl   t0, t0, t_sh
  neg   t3, t_sh                ; 64 - sh mod 64 (RV64 sll uses low 6 bits)
  sll   t1, t1, t3
  snez  t4, t_sh                ; 1 if sh != 0, 0 if sh == 0
  neg   t4, t4                  ; all-1s mask if sh != 0, 0 if sh == 0
  and   t1, t1, t4              ; branchless zeroing when sh == 0
  or    t0, t0, t1
  ; mask to W bits (and/slli+srli for unsigned, slli+srai for signed)
  ```

---

### 5.5 `wasm32` / `wasm64` Lowering Contract

- **Linear-memory trap prevention:** WebAssembly traps deterministically on any load touching even one byte beyond `memory.size * 65536`. The guard word (`alloc_words = data_words + 1` for non-pow2 `W`) is therefore a **soundness requirement**, not merely an optimization.
- **Pow2 `W` in `{1, 2, 4}`:** `i64.load align=8` at `base + (w << 3)`, `i64.shr_u`, `i64.and` (with constant `(1 << W) - 1`).
- **Non-pow2 aligned 2-word path:**
  - Load `lo = i64.load offset=0 align=8` and `hi = i64.load offset=8 align=8` from `base + (w << 3)`.
  - Compute `hi_part = select(i64.const 0, i64.shl(hi, i64.sub(64, sh)), i64.eqz(sh))`.
  - Combine `i64.or(i64.shr_u(lo, sh), hi_part)` and mask with `i64.and` (unsigned) or `i64.shl` + `i64.shr_s` (signed).
  - *Alternative (`W <= 57`):* `i64.load align=1` at `base + byte_off` is also trap-free by Theorem 2, though `i64.load align=8` avoids host unaligned-load penalties when JIT-compiled to strict-alignment CPUs.

---

### 5.6 32-Bit MCUs (`Cortex-M0..M7`, `RV32`) and `AVR8`

- **32-bit MCUs (`word_bits = 32`, strictly 4-byte aligned):**
  - `Cortex-M0`/`M0+` raise `HardFault` on unaligned `ldr`/`str`, and many `RV32` cores trap on unaligned `lw`/`sw`. All accesses MUST use strictly 4-byte aligned `u32` `ldr`/`str` (`Cortex-M`) or `lw`/`sw` (`RV32`).
  - `alloc_words` uses `word_bits = 32` (`0` guard words when `W | 32` or `W mod 32 == 0`, including `W = 64`; `+1` guard `u32` word for all other `W` in `1..=63`).
  - Pow2 `W` in `{1, 2, 4}`: single aligned `ldr`/`lw` + `lsr`/`srl` + `and` (or `ubfx`/`sbfx` on `Cortex-M3/M4/M7` when bit offset is static).
  - Non-pow2 `W <= 32`: 2 aligned `u32` loads (`words[w]`, `words[w + 1]`) + branchless shift-combine (using `sh == 0` mask, since 32-bit shift by 32 is UB/zero-wrapped differently across ARM/RV32).
- **`AVR8` (`word_bits = 8`, 1-byte aligned):**
  - Native 8-bit register file means byte loads (`ld`/`ldd`) ARE native word loads.
  - Pow2 `W` in `{1, 2, 4}`: single `ld` + shift + `andi` (`alloc_bytes = logical_bytes`, 0 guard bytes).
  - Non-pow2 `W <= 8`: 2 `ld` bytes with `+1` guard byte; `W > 8`: bounded byte loop over `ceil((bit_in_byte + W) / 8)` bytes (`0` guard bytes when `W mod 8 == 0`, `+1` guard byte when `W mod 8 != 0`).

---

### 5.7 GPU (`PTX` / `SPIR-V`) Lowering Contract

- **Strictly aligned 32-bit words (`word_bits = 32`):** GPU global and shared memory subsystems coalesce 32-bit transactions per warp/subgroup and require natural 4-byte alignment; unaligned 64-bit loads split transactions or fault.
- **Pow2 `W` in `{1, 2, 4}`:**
  - **PTX:** `ld.global.u32` + `bfe.u32 dst, word, sh, W` (or `bfe.s32` for signed `iW`).
  - **SPIR-V:** `OpLoad` (`uint`) + `OpBitFieldUExtract` (or `OpBitFieldSExtract` for signed `iW`).
- **Non-pow2 `W <= 32` (branchless 2-word aligned):**
  - **PTX:** Load aligned `lo = words[w]`, `hi = words[w + 1]` (guard word safe), then single-instruction funnel shift **`shf.r.wrap.b32 comb, lo, hi, sh`** (handles `sh == 0` cleanly with zero branch!), followed by `bfe.u32 dst, comb, 0, W` (or `bfe.s32`).
  - **SPIR-V:** Load aligned `lo`, `hi`; combine `(lo >> sh) | (sh == 0 ? 0 : hi << (32 - sh))` via `OpSelect`; extract with `OpBitFieldUExtract` / `OpBitFieldSExtract`.
- **Concurrent writes across lanes (`u32` atomics):** Because multiple GPU threads/lanes can write distinct `W`-bit elements residing in the same 32-bit word, parallel `@dense` writes MUST lower to **32-bit word atomics** — never plain non-atomic RMW stores:
  - Single-bit (`W = 1`) write of constant bit: `atom.global.and.b32` (clear) or `atom.global.or.b32` (set) in PTX; `OpAtomicAnd` / `OpAtomicOr` in SPIR-V.
  - Multi-bit (`W > 1`) or dynamic value: 32-bit `atom.global.cas.b32` (`OpAtomicCompareExchange`) loop on `words[w]` (and separately on `words[w + 1]` if `sh + W > 32`, never touching the guard word).

---

### 5.8 `Kintex-7` FPGA (`#hdl` / `#fpga`) Lowering Contract

- **Exact `W`-bit hardware representation:** Inside synthesized RTL on `Kintex-7`, bit packing is structural rather than temporal — there is no byte/word memory wall to pack around:
  - Small `@dense [T]` arrays lower to distributed LUTRAM / flip-flop register arrays of exact width `reg [W-1:0] mem [0:LEN-1]`, indexed with zero bit-shift or mask logic.
  - Larger `@dense [T]` arrays lower directly to **`RAMB36E1` (`BRAM36E1`)** primitives configured to the tightest native port width (`1, 2, 4, 9, 18, 36`, or `72` bits in SDP mode) with compile-time bit-slice routing `[W-1:0]` — consuming `0` runtime shift-mask LUTs and `0` on-chip guard words.
- **Host / AXI-DMA boundary:** Whenever a `@dense [T]` buffer crosses between host memory and FPGA fabric over AXI4 / PCIe DMA, the DMA packer/unpacker serializes and deserializes the canonical little-endian bit stream (§4.1), honoring `logical_bytes` and canonical tail-zero padding at the bus boundary.

---

## 6. Verification & Conformance Checklist

Every runtime implementation and backend lowering of `@dense [T]` MUST satisfy the following conformance invariants:

1. **Exact sizing & alignment:** For every `W` in `1..=64` and `len` in `{0, 1, 2, 7, 8, 9, 63, 64, 65, 127, 128, 129}`, `alloc_words` and `logical_bytes` match §2.1, and `base_ptr % word_bytes == 0`.
2. **Guard-word redzone test:** Under strict page-guard / ASan / Wasm linear-memory boundary placement (placing `base_ptr + alloc_bytes` at an unmapped page boundary), reading `idx = len - 1` succeeds with zero faults and writing `idx = len - 1` leaves `words[data_words] == 0` with zero stores to `words[data_words]`.
3. **Canonical tail-zero audit:** After construction, arbitrary writes, COW clones, and truncations, all bits `b >= len * W` in `words[0 .. alloc_words - 1]` are strictly `0`, and word-level `popcount` (plus word-level `==` and `hash` for discrete `bool`/integer/range elements; element-wise IEEE `==` and `-0.0`-canonicalized `hash` for float elements) match reference semantics.
4. **Cross-width bit-exact parity:** Serializing the first `logical_bytes` produced by `u64`, `u32`, and `u8` lowerings yields identical byte sequences for every `(W, len)` pair.
5. **Zero-leak Perceus conservation:** `elem_rc = 0` performs zero per-element RC operations; freeing a `@dense [T]` array releases its backing word slab in $O(1)$ with `live_objects() == 0`.
