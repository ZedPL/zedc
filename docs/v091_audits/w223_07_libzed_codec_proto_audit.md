# Pre-v0.9.1 Security, Bounds & Compiler Cleanliness Audit: `libzed` (`src/codec/`, `src/compress/`, `src/proto/`)

- **Audit ID**: `w223_07_libzed_audit_codec_compress_proto`
- **Target Repository**: `ZedPL/libzed` @ `406dda991c5f037c3546b7e60be1d6ab21d0787d`
- **Scope**: `src/codec/` (63 files), `src/compress/` (6 files), `src/proto/` (10 files) — 79 `.zed` files total (59 production modules, 20 test modules)
- **Compiler Verified**: `s1_v25` (`zed-stage1 0.9.0`, `pure-zed x86_64-linux-elf64`)
- **Audit Focus**: Untrusted wire-input integer-overflow and bounds safety, framing/spec adherence, taint/capability hygiene, Perceus reference-counting (`RC == 1`) copy-on-write (CoW) DoS resistance, and `s1_v25 check` cleanliness.

## 1. Executive Summary & `s1_v25 check` Cleanliness

Every `.zed` module across `src/codec/`, `src/compress/`, and `src/proto/` passes `s1_v25 check` with **0 errors** (**79/79 PASS, 0 FAIL**). All **59 production modules** compile with **0 warnings**. Across the **20 test modules**, **14 test files** emit **42 `W_UNCALLED_TEST_FN` warnings** (35 in `src/codec/tests/`, 0 in `src/compress/tests/`, 7 in `src/proto/tests/`).

Static safety surface across all 79 files:
- `unsafe` blocks: **0** (every lexical match of `unsafe` is the `#unsafeArchivePath` error atom or doc/test comments)
- `extern` FFI declarations: **0**
- `@taint` annotations: **0** (wire decoders accept untrusted `Bytes` / `[int]` buffers directly without explicit `@taint` propagation labels)
- Capability discipline: pure computational modules (`PortCaps = []`) throughout

| Directory | Total Files | Prod / Test | `s1_v25 check` Pass | `s1_v25 check` Fail | Prod Warnings | Test Warnings (`W_UNCALLED_TEST_FN`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/codec/` | 63 | 49 / 14 | 63 | 0 | 0 | 35 (across 12 files) |
| `src/compress/` | 6 | 4 / 2 | 6 | 0 | 0 | 0 |
| `src/proto/` | 10 | 6 / 4 | 10 | 0 | 0 | 7 (across 2 files) |
| **Total** | **79** | **59 / 20** | **79** | **0** | **0** | **42 (across 14 files)** |

### Finding Severity Breakdown

| Severity | Count | Finding IDs |
| --- | ---: | --- |
| **HIGH** | 1 | `LZA-01` |
| **MEDIUM** | 7 | `LZA-02`, `LZA-03`, `LZA-04`, `LZA-05`, `LZA-06`, `LZA-07`, `LZA-08` |
| **LOW** | 5 | `LZA-09`, `LZA-10`, `LZA-11`, `LZA-12`, `LZA-13` |
| **INFO** | 2 | `LZA-14`, `LZA-15` |

## 2. Detailed Security, Bounds, Integer-Overflow, Taint & Perceus RC Findings

### HIGH Findings

#### `LZA-01` — Unchecked 10th-Byte Varint Overflow & Addition-Based Length Bound in `const_stack/lazy_view.zed`
- **Location**: `src/codec/const_stack/lazy_view.zed:53-78` (`scan_varint`), `src/codec/const_stack/lazy_view.zed:102-106` (`skip_payload_non_group`)
- **Category**: Integer Overflow / Bounds Arithmetic on Untrusted Wire Input
- **Root Cause**:
  1. `scan_varint` checks `step >= WIRE_CONST[#varintMaxBytes]` (`10`) at line 64, allowing all 10 iterations (`step = 0..9`) to accumulate `acc' = bitOr(acc, shl(low, shift))` (line 69) without validating that the 10th byte (`step == 9`, `shift == 63`) has `low <= 1` (for unsigned 64-bit) or `low == 0` (for non-negative 63-bit `int`). Unlike `bin_decode_uleb128` (`src/codec/base/bin_ops.zed:127-128`), a 10th byte with `low` in `2..127` shifts into bit 63+ and returns `#ok` instead of `#varintOverflow`.
  2. In `skip_payload_non_group` at line 105, `#len` checks `if lv[0] < 0 || lv[1] + lv[0] > limit` using addition (`lv[1] + lv[0]`) instead of subtraction (`lv[0] > limit - lv[1]`). If `lv[0]` approaches `i64::MAX` on fixed 64-bit lowering, `lv[1] + lv[0]` can wrap negative and bypass `> limit`, contradicting the subtraction-safe pattern enforced in `src/proto/protobuf.zed:205`.
- **Impact**: Malformed 10-byte wire varints with overflow payload bits are silently accepted; length-delimited field skipping violates subtraction-safe bounds checking on untrusted wire input.
- **Remediation**:
  - In `scan_varint`, reject `step == 9 && (low > 1 || bitAnd(b, WIRE_CONST[#varintContBit]) != 0)` (or `low > 0` for non-negative signed 64-bit `int` lengths) with `#varintOverflow` before shifting.
  - In `skip_payload_non_group` line 105, replace `lv[1] + lv[0] > limit` with `lv[0] > limit - lv[1]`.

---

### MEDIUM Findings

#### `LZA-02` — Non-Canonical 10-Byte Varint Emission & Silent Cursor Clamp Overwrite in `const_stack/max_wire_bytes.zed`
- **Location**: `src/codec/const_stack/max_wire_bytes.zed:24-28` (`uleb128_max_bytes_for_u64`), `src/codec/const_stack/max_wire_bytes.zed:114-118` (`proven_write_u8`), `src/codec/const_stack/max_wire_bytes.zed:127-143` (`proven_write_varint`)
- **Category**: Wire Canonicalization / Buffer Integrity
- **Root Cause**:
  1. `uleb128_max_bytes_for_u64` checks thresholds `varint1Max` through `varint8Max` (`2^56 - 1`) and omits the 9-byte threshold (`2^63 - 1`), returning `10` for all `hi > 2^56 - 1`. Because `proven_write_varint` uses `k = uleb128_max_bytes_for_u64(v)` directly as its emitted byte count (lines 133-141), every integer in `[2^56, 2^63 - 1]` is serialized as a non-canonical 10-byte varint with a redundant trailing `0x00` byte.
  2. `proven_write_u8` computes `next_cur = max(0, pb.cursor - 1)` (line 115) and writes unconditionally to `nbuf[next_cur]`. If called beyond proven capacity (`pb.cursor == 0`), it silently clobbers byte `0` rather than failing closed.
- **Impact**: Encoded streams for values in `[2^56, 2^63 - 1]` fail strict canonical varint decoders and consume 1 extra byte beyond the true 9-byte wire size; any capacity miscalculation silently corrupts byte `0`.
- **Remediation**:
  - Add `#varint9Max` (`9223372036854775807` / `2^63 - 1`) to `uleb128_max_bytes_for_u64` returning `9`, or compute exact byte length in `proven_write_varint` via a loop matching `pb_varint_len`.
  - Guard `proven_write_u8` or expose a refinement precondition `pb.cursor >= 1` so underflow cannot silently overwrite index `0`.

#### `LZA-03` — Unbounded Header Size & 8x Memory Amplification Before `max_frame_bytes` Check in `proto/json_rpc.zed`
- **Location**: `src/proto/json_rpc.zed:106-115` (`rpc_decode_frame`), `src/proto/json_rpc.zed:140-151` (`rpc_decode_frame_b`)
- **Category**: Resource Exhaustion / Anti-OOM Bounds Gap
- **Root Cause**: `max_frame_bytes` is only enforced on the parsed `Content-Length` body value inside `rpc_parse_headers`, never on the header block size `sep` preceding `\r\n\r\n`. In `rpc_decode_frame_b` (line 143), `hdr_u8 = codec_bytes_to_u8(raw.slice(0, sep))` expands the entire untrusted header section from `1 B/byte` `Bytes` into `8 B/byte` `[int]` before checking header validity or size.
- **Impact**: An untrusted peer sending an oversized header section before `\r\n\r\n` bypasses `max_frame_bytes` and triggers an 8x memory expansion in `rpc_decode_frame_b`.
- **Remediation**: Enforce an explicit `max_header_bytes` cap (e.g., `8192` or `min(8192, max_frame_bytes)`) inside `rpc_find_header_sep` / `rpc_find_header_sep_b` before slicing or converting headers to `[int]`.

#### `LZA-04` — ZIP64 Central Directory Bound Checked Against Locator Offset Instead of ZIP64 EOCD Offset in `codec/zip/headers.zed`
- **Location**: `src/codec/zip/headers.zed:186-202` (`zip_resolve_cd`)
- **Category**: Archive Structural Boundary / Overlap Safety
- **Root Cause**: After verifying the 56-byte ZIP64 EOCD record at `z64_off` (`56 > eocd - 20 - z64_off` at line 187), line 200-201 validates the Central Directory span against `loc_off = eocd - 20` (`if off > loc_off || sz > loc_off - off`) rather than `z64_off`.
- **Impact**: A crafted ZIP64 archive can place the Central Directory overlapping the ZIP64 EOCD record (`z64_off < off + sz <= loc_off`), creating an ambiguous/polyglot boundary between directory entries and the ZIP64 EOCD header.
- **Remediation**: Tighten line 201 to `if off > z64_off || sz > z64_off - off { #badZip }` so the Central Directory must strictly precede the ZIP64 EOCD record.

#### `LZA-05` — LZ4 Frame Decoder Ignores `BD` Block MaxSize, Block Independence Flag, and `Content Size` in `compress/lz4_frame.zed`
- **Location**: `src/compress/lz4_frame.zed:274-295` (`lz4_decode_frame`), `src/compress/lz4_frame.zed:312-348` (`decode_frame_blocks`)
- **Category**: Wire Spec / Bounds & Isolation Enforcement
- **Root Cause**:
  1. Line 286 checks `bitAnd(bd, LZ4_CFG[#bdResMask]) != 0` (`0x8F`), which leaves bits `6..4` (`BD` Block MaxSize code) unchecked for reserved values `0..3` (`BD` in `0x00, 0x10, 0x20, 0x30`; only `4..7` representing 64 KiB, 256 KiB, 1 MiB, 4 MiB are valid per the LZ4 Frame Specification). Furthermore, `bsz` (line 318) is never bounded against the declared `BD` max block size.
  2. The `FLG` Block Independence bit (`0x20`) is never inspected; `ring` is retained across blocks even when independent blocks are declared.
  3. When `has_csize` is set (line 278), the 8-byte `Content Size` field is skipped (line 282) without verifying that the final decoded byte count equals `Content Size`.
- **Impact**: Reserved header encodings are accepted; oversized single blocks bypass declared `BD` limits (still bounded overall by `max_out`); independent-block frames can cross-reference prior block history; truncated/mismatched `Content Size` frames pass silently.
- **Remediation**: Reject `bd_code < 4 || bd_code > 7` with `#badHeader`, enforce `bsz <= bd_max_block_size`, reset `ring` between blocks when `block_independent == true`, and verify decoded output length against the 8-byte `Content Size` when `has_csize` is set.

#### `LZA-06` — Zstd Frame Checksum Uses `xxh32` Instead of RFC 8878 `XXH64 & 0xFFFFFFFF` and Skips `Frame_Content_Size` Validation in `compress/zstd_block.zed`
- **Location**: `src/compress/zstd_block.zed:425-464` (`zstd_decode_frame`)
- **Category**: Wire Spec Integrity / Frame Size Validation
- **Root Cause**:
  1. At line 462, when `has_chk` is true, the frame trailer is compared against `xxh32(st.out, 0)`. RFC 8878 §3.1.1.1 specifies the low 32 bits of **XXH64** with seed `0` (`XXH64(content, 0) & 0xFFFFFFFF`), which produces different digests from `XXH32`.
  2. `Window_Descriptor` and `Frame_Content_Size` header bytes are skipped (`p0 = ... + dsz + fsz` at line 435) without verifying `st.out.len == frame_content_size` or sizing the ring window from `Window_Descriptor` (hardcoded `defaultRingCap = 65536` at line 440).
- **Impact**: Standard RFC 8878 Zstd frames with content checksums fail verification (`#checksumMismatch`), and frames whose decoded output disagrees with `Frame_Content_Size` are accepted.
- **Remediation**: Implement pure-Zed `xxh64(st.out, 0)` (using split `(hi, lo)` u32 lanes like `Crc64` in `src/codec/crc.zed` to avoid 64-bit signed overflow) and compare its low 32 bits; parse and validate `Frame_Content_Size` against `max_out` before decoding and against `st.out.len` on completion.

#### `LZA-07` — Perceus RC CoW Amplification (`O(N^2)`) in `bzip2_dec/block.zed`
- **Location**: `src/codec/bzip2_dec/block.zed:164-170` (`bz_step_stream_raw`)
- **Category**: Perceus Reference Counting (`RC >= 2`) / Algorithmic Complexity DoS
- **Root Cause**: Line 164 calls `nxt_acc = codec_append(acc, blk[3])`, while line 168 references the pre-append `acc` in the error branch (`if over { (blk[0], blk[1], blk[2], acc, ..., 3) }`). Keeping `acc` live across `codec_append(acc, ...)` forces Perceus to retain `acc` (`RC >= 2`), defeating in-place buffer growth and forcing a full `O(N)` copy of the accumulated output on every bzip2 block.
- **Impact**: A multi-block untrusted bzip2 stream triggers `O(N^2)` copying overhead up to `max_out`.
- **Remediation**: Check `over = !archive_ratio_ok(data.len, acc.len + blk[3].len, max_ratio)` **before** calling `codec_append(acc, blk[3])` (or return `codec_empty()` on the error branch) so `acc` is uniquely owned (`RC == 1`) at `codec_append`.

#### `LZA-08` — Perceus RC CoW Amplification (`O(N * max_depth)`) on JSON Arrays in `proto/json_rpc/json_parser.zed`
- **Location**: `src/proto/json_rpc/json_parser.zed:276-284` (`jp_step_val`)
- **Category**: Perceus Reference Counting (`RC >= 2`) / Algorithmic Complexity DoS
- **Root Cause**: When handling `[`, line 277 executes `ns = st.stack.push(1)` **before** checking whether the array is empty (`[]`, line 281). The empty-array branch (line 282) returns `st with { ... }` retaining the original `st.stack`, keeping `st.stack` live across `.push(1)` (`RC >= 2`) and forcing an `O(depth)` CoW clone of the nesting stack on every `[` token. (By contrast, the `{` branch at lines 263-273 unconditionally writes `stack = ns` and stays `RC == 1`.)
- **Impact**: Deeply nested JSON inputs containing repeated arrays incur `O(N * max_depth)` stack copies.
- **Remediation**: Check `p2 < bs.len && jr_get(bs, p2, 0) == JP[#rbrack]` **before** pushing onto `st.stack`, pushing `1` only in the non-empty array branch so `st.stack` stays uniquely owned (`RC == 1`).

---

### LOW Findings

#### `LZA-09` — XZ Block Declared Dictionary Size Not Propagated to LZMA2 Decoder
- **Location**: `src/codec/xz/block.zed:60,102` (`xz_parse_block_header`, `xz_decode_block`)
- **Category**: Spec Enforcement
- **Root Cause**: Line 60 validates `dict_prop <= 40` per the XZ specification, but the decoded dictionary size is discarded and not passed to `lzma2_decode` (line 102). Back-references are bounded by `out.len - dict_start` (and `dec_cap <= max_out`), so no out-of-bounds read occurs, but distances exceeding the declared XZ dictionary size are accepted.
- **Remediation**: Decode `dict_size` from `dict_prop` and enforce `dist < dict_size` in `lzma2_decode` when invoked from XZ.

#### `LZA-10` — Packed Varint Element Counter Does Not Validate Malformed Trailing/Overlong Varints; Negative Input to Fast Varint Helpers
- **Location**: `src/proto/protobuf.zed:78-84` (`pb_varint_len`), `src/proto/protobuf.zed:213-224` (`pb_count_packed_varints`), `src/proto/protobuf.zed:330` (`pb_scan_field_span`), `src/proto/protobuf_rev.zed:27-41` (`pb_rev_varint_fast`)
- **Category**: Wire Validation / API Defensive Preconditions
- **Root Cause**:
  1. `pb_count_packed_varints` counts bytes with MSB `0` (`1 - shr(b, 7)`) without checking for truncated final varints (last byte with MSB `1`) or >10-byte varints when called from `pb_scan_field_span:330`.
  2. Public `pb_varint_len(val)` returns `1` for negative `val` (line 78: `val < 128`), and public `pb_rev_varint_fast(rev, val)` pushes a raw negative `val` into `rev` (line 28) if a caller omits the documented `0 <= val < 2^64` precondition.
- **Remediation**: Document `pb_count_packed_varints` as an upper-bound/structural count (or validate the final byte has MSB `0` and consecutive MSB-`1` runs stay `< 10`), and refine `pb_varint_len` / `pb_rev_varint_fast` parameter types to `int[0..]`.

#### `LZA-11` — LZMA1 Range Decoder Does Not Reject Initial `code >= range` (`0xFFFFFFFF`)
- **Location**: `src/codec/lzma2/chunk.zed:260` (`lz_decode_chunk_raw`)
- **Category**: Spec Strictness
- **Root Cause**: `rc0` initializes `range = 0xFFFFFFFF` and `code = codec_u32_be(data, c_pos + 1)` without rejecting `code == 0xFFFFFFFF` (the LZMA spec requires the first byte to be `0x00` — checked at line 253 — and `code < range`). No memory/bounds hazard occurs because range depletion fails closed with `#badXz`.
- **Remediation**: Add `|| codec_u32_be(data, c_pos + 1) >= 4294967295` to the chunk header check before entering the decode loop.

#### `LZA-12` — RAR5 LZSS Decoder Does Not Enforce `bflags` Final-Byte Bit Count (`bits 0..2`)
- **Location**: `src/codec/rar_lzss.zed:250-294` (`rar5_unpack_huff_lzss`)
- **Category**: Spec Strictness
- **Root Cause**: The low 3 bits of `bflags` (`bitAnd(bflags, 7)`, specifying valid bits in the last byte of the compressed block) and any trailing unused bytes after EOB (`257`) before `end_pos` are not validated. Bounds safety is preserved by `tpos + sz_st.bsz == comp.len`.
- **Remediation**: Track bit-end boundary using `bitAnd(bflags, 7)` and reject unexpected trailing non-zero padding bits when strict RAR5 conformance is desired.

#### `LZA-13` — Signed 64-Bit Sign-Flip Risk on High-Bit `bin_read_u64` Values
- **Location**: `src/codec/base.zed:166-177` (`bin_read_u64`)
- **Category**: Integer Representation
- **Root Cause**: `bin_read_u64` combines two unsigned 32-bit halves via `bitOr(w0, shl(w1, 32))` into a signed 64-bit `int`. When bit 63 is set (`w1 >= 2^31` in LE or `w0 >= 2^31` in BE), the returned `int` is negative. Bounds checking itself (`8 > r.data.len - r.pos`) is subtraction-safe, and `crc.zed:25` (`Crc64`) already avoids this by splitting 64-bit digests into `(hi, lo)` `u32` lanes.
- **Remediation**: Document the signed-`int` two's-complement behavior on `bin_read_u64` (or provide a `(hi, lo)` pair helper for untrusted 64-bit unsigned offsets/lengths).

---

### Informational Findings

#### `LZA-14` — `42` `W_UNCALLED_TEST_FN` Warnings in 14 Test Suites
- **Location**: 12 files in `src/codec/tests/`, 2 files in `src/proto/tests/` (see Section 4 for exact per-file counts).
- **Root Cause**: Helper/coverage test functions in standalone test modules are not invoked from a `main()` entry point during single-file `s1_v25 check`. All 59 production modules have **0** warnings.
- **Remediation**: Wire uncalled test helpers into each suite's top-level test runner or annotate per project test-runner conventions if zero-warning test checks are desired.

#### `LZA-15` — Zero `@taint` Boundary Annotations on Wire Decoders
- **Location**: All 59 production modules across `src/codec/`, `src/compress/`, `src/proto/`.
- **Root Cause**: None of the wire decoders currently annotate untrusted input buffers or validated outputs with `@taint` / sanitizer contracts.
- **Remediation**: Optional future hardening: tag public archive path validators (`archive_validate_path`), header/frame parsers, and varint decoders once `libzed` adopts crate-wide taint policies.

## 3. Verified Positive Security & Bounds-Safety Controls

The audit confirmed strong defensive engineering across the majority of the codebase:
- **Subtraction-Safe Bounds Arithmetic**: Used consistently across `src/codec/base.zed` (`bin_read_u16/u32/u64/exact`), `src/codec/zip/headers.zed`, `src/codec/tar/header.zed`, `src/codec/rar/rar4.zed`, `src/codec/rar/rar5_dec.zed`, `src/codec/xz/vli_check.zed`, `src/proto/protobuf.zed:205`, and `src/proto/json_rpc.zed:113,149`.
- **Anti-Zip-Bomb & Anti-Expansion Guards**: `archive_effective_max_out` and `archive_ratio_ok` (`src/codec/archive_base.zed`) enforce output caps and division-based overflow-free expansion ratio checks across ZIP, TAR, RAR4/RAR5, GZIP, BZIP2, XZ, and LZMA2.
- **Anti-Path-Traversal (`#unsafeArchivePath`)**: `archive_validate_path` (`src/codec/archive_base.zed:56`) fails closed on absolute paths, `..` traversal components, backslashes, NUL/control bytes, and Windows drive prefixes across TAR, ZIP, and RAR pack/unpack entry points.
- **ZIP Overlap Rejection**: `zip_spans_disjoint` (`src/codec/zip/headers.zed`) prevents overlapping Local File Header / payload spans (zip-bomb overlap attacks).
- **Huffman Kraft Inequality & Symbol Validation**: Deflate dynamic tables (`src/codec/deflate_huff/dynamic.zed`), BZIP2 canonical tables (`src/codec/bzip2_dec/tables.zed`), and RAR5 Huffman tables (`src/codec/rar_lzss.zed`) reject over-subscribed and invalid code-length trees before decoding.
- **64-Bit CRC Split-Lane Safety**: `Crc64` (`src/codec/crc.zed:25`) splits CRC-64-ECMA-182 into `(hi, lo)` `u32` lanes to keep all shifts within non-negative integer bounds.
- **Zero Unsafe / Zero FFI / Pure Capabilities**: 0 `unsafe` blocks, 0 `extern` declarations, `PortCaps = []` across all audited modules.

## 4. Complete `s1_v25 check` Verification Inventory (79/79 PASS, 0 FAIL)

### `src/codec/` (63/63 PASS, 0 FAIL, 35 `W_UNCALLED_TEST_FN` warnings in 12 test files)

- **Production modules (49/49 PASS, 0 warnings)**:
  `archive.zed`, `archive_base.zed`, `base.zed`, `base/bin_ops.zed`, `base/rev_writer.zed`, `base/text_enc.zed`, `bzip2.zed`, `bzip2/encode.zed`, `bzip2/transform.zed`, `bzip2_dec.zed`, `bzip2_dec/bits.zed`, `bzip2_dec/block.zed`, `bzip2_dec/bwt.zed`, `bzip2_dec/tables.zed`, `codec_audit_parity.zed`, `compress.zed`, `const_stack/bench_pmu.zed`, `const_stack/facade.zed`, `const_stack/lazy_view.zed`, `const_stack/max_wire_bytes.zed`, `const_stack/parity_driver.zed`, `const_stack/types.zed`, `crc.zed`, `deflate.zed`, `deflate/compress.zed`, `deflate/inflate.zed`, `deflate_huff.zed`, `deflate_huff/bits.zed`, `deflate_huff/dynamic.zed`, `deflate_huff/tables.zed`, `gzip.zed`, `lzma2.zed`, `lzma2/chunk.zed`, `lzma2/rc.zed`, `lzma2/stream.zed`, `rar.zed`, `rar/rar4.zed`, `rar/rar5_dec.zed`, `rar/vint.zed`, `rar_lzss.zed`, `rar_lzss/encode.zed`, `tar.zed`, `tar/header.zed`, `xz.zed`, `xz/block.zed`, `xz/vli_check.zed`, `zip.zed`, `zip/headers.zed`, `zip/pack.zed`.
- **Test modules (14/14 PASS, 35 `W_UNCALLED_TEST_FN` warnings)**:
  - `src/codec/codec_audit_test.zed` — PASS, 0 warnings
  - `src/codec/const_stack/const_stack_test.zed` — PASS, 0 warnings
  - `src/codec/tests/base_codec_tests.zed` — PASS, 3 warnings
  - `src/codec/tests/bzip2_all_tests.zed` — PASS, 4 warnings
  - `src/codec/tests/const_stack_extra_tests.zed` — PASS, 3 warnings
  - `src/codec/tests/core_codec_tests.zed` — PASS, 5 warnings
  - `src/codec/tests/deflate_gzip_tests.zed` — PASS, 4 warnings
  - `src/codec/tests/lzma2_extra_tests.zed` — PASS, 2 warnings
  - `src/codec/tests/lzma2_tests.zed` — PASS, 1 warning
  - `src/codec/tests/rar_all_tests.zed` — PASS, 4 warnings
  - `src/codec/tests/tar_all_tests.zed` — PASS, 2 warnings
  - `src/codec/tests/xz_tests.zed` — PASS, 3 warnings
  - `src/codec/tests/zip_all_tests.zed` — PASS, 3 warnings
  - `src/codec/tests/zip_extra_tests.zed` — PASS, 1 warning

### `src/compress/` (6/6 PASS, 0 FAIL, 0 warnings)

- **Production modules (4/4 PASS, 0 warnings)**:
  `lz4_frame.zed`, `ring_xxh32.zed`, `zstd_block.zed`, `zstd_tables.zed`.
- **Test modules (2/2 PASS, 0 warnings)**:
  `tests/ring_lz4_cover_tests.zed`, `tests/zstd_cover_tests.zed`.

### `src/proto/` (10/10 PASS, 0 FAIL, 7 `W_UNCALLED_TEST_FN` warnings in 2 test files)

- **Production modules (6/6 PASS, 0 warnings)**:
  `json_rpc.zed`, `json_rpc/framing.zed`, `json_rpc/json_parser.zed`, `parity_driver.zed`, `protobuf.zed`, `protobuf_rev.zed`.
- **Test modules (4/4 PASS, 7 `W_UNCALLED_TEST_FN` warnings)**:
  - `src/proto/proto_audit_test.zed` — PASS, 0 warnings
  - `src/proto/protobuf_wolaz_buffa_test.zed` — PASS, 0 warnings
  - `src/proto/tests/json_rpc_coverage_tests.zed` — PASS, 4 warnings
  - `src/proto/tests/protobuf_coverage_tests.zed` — PASS, 3 warnings
