# Wave 224-05 Audit: Compression Benchmarks (LZ4, Huffman, RLE, ANS, BWT) — Byte-Buffer CoW/RC Churn & C Parity

- **Task ID:** `w224_05_bench_audit_compress_lz_huff`
- **Compiler Under Audit:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed x86-64 ELF64, linked with zero-C-shim `libzed_rt_pure_full.a`)
- **C Reference Compiler:** `gcc -O3 -lm`
- **Repository Baselines:**
  - `ZedPL/zedc` @ `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`
  - `ZedPL/zed-benchmarks` @ `c026069c3933008c009d7cb5172301ff3b9f7583`
- **Runtime Verification:** All 14 executable C-vs-Zed pairs compiled, linked pure-RT, and passed `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` with **14/14 bit-identical stdout/checksum parity** (`0` leaks, `0` mismatches).

---

## 1. Executive Summary & Coverage Matrix

Across the five compression families (**LZ4, Huffman, RLE, ANS, BWT**), we audited **15 benchmark suites**: all **6** compression-bearing suites in `ZedPL/zed-benchmarks` plus **9** canonical C-vs-Zed pairs in `ZedPL/zedc/benchmarks/c_vs_zed/` covering ANS (FSE/tANS/rANS), BWT, Huffman, and LZ4.

### Coverage Gap in `ZedPL/zed-benchmarks`
- **ANS (FSE / tANS / rANS):** **0 dedicated benchmarks** in `ZedPL/zed-benchmarks` (only present in `zedc/benchmarks/c_vs_zed/`).
- **BWT (Burrows-Wheeler Transform):** **0 dedicated benchmarks** in `ZedPL/zed-benchmarks` (only present in `zedc/benchmarks/c_vs_zed/`).
- **Huffman:** **0 standalone benchmarks** in `ZedPL/zed-benchmarks`; only embedded inside `benchmarks/http_arena/zed/net/hpack_huffman.zed` (RFC 7541 Appendix B) and `http_compress.zed` (RFC 1951 **stored-only** BTYPE=00 blocks, no LZ77/Huffman DEFLATE).
- **LZ4 Shootout Caveat:** `zed-benchmarks/benchmarks/lz4_zstd_codec_shootout/zed/lz4_proto_pipeline.zed:105-132` (and its C counterpart `c/lz4_proto_c11.c:86-113`) emits a **literal-only** LZ4 block with zero match-finding, contradicting its own doc comment at `lz4_proto_pipeline.zed:107-108`.

### Quantitative C-vs-Zed Parity, Timing, and Emitted Runtime Call-Site Summary

Measurements are median wall-clock times over 3 runs (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` for Zed; `gcc -O3 -lm` for C). Call-site counts are static x86-64 `R_X86_64_PLT32/PC32` relocations extracted via `objdump -d -r` from `s1_v25 emit-obj` outputs.

| Benchmark ID | Family | Repo | Parity | Zed (ms) | C (ms) | Slowdown | `arr_push_rc` | `arr_set_chk_rc` | `arr_get_chk` / `unchk` | `rc_drop` (+`tagged`) | `int_dup` / `int_drop` | `int_*_slow` + bitops |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `lz4_block_codec` | LZ4 | `zed-benchmarks` | PASS | 101.22 | 2.00 | **50.61x** | 53 | 2 | 26 / 19 | 87 | 15 / 146 | 124 |
| `lz4_zstd_codec_shootout` | LZ4 | `zed-benchmarks` | PASS | 1.95 | 1.42 | **1.37x** | 29 | 0 | 36 / 10 | 105 | 49 / 213 | 98 |
| `ump_codecs/rle_csv_structured` | RLE | `zed-benchmarks` | PASS | 345.21 | 1.94 | **177.94x** | 12 | 0 | 0 / 20 | 198 | 15 / 54 | 20 |
| `ump_codecs_ext/lz77_rle_pipeline` | RLE | `zed-benchmarks` | PASS | 66.83 | 1.20 | **55.69x** | 22 | 0 | 0 / 26 | 231 | 14 / 66 | 29 |
| `ump_sm_rle_early_exit` | RLE | `zed-benchmarks` | PASS | 2.07 | 1.95 | **1.06x** | 4 | 0 | 0 / 4 | 80 | 8 / 35 | 14 |
| `c_vs_zed/lz4_block_codec` | LZ4 | `zedc` | PASS | 162.16 | 5.01 | **32.37x** | 4 | 76 | 82 / 3 | 141 | 36 / 404 | 243 |
| `c_vs_zed/comp_huffman_canonical` | Huffman | `zedc` | PASS | 170.60 | 16.41 | **10.40x** | 0 | 122 | 137 / 1 | 263 | 66 / 377 | 144 |
| `c_vs_zed/zstd_huff` | Huffman | `zedc` | PASS | 37.90 | 8.00 | **4.74x** | 52 | 56 | 108 / 28 | 138 | 47 / 368 | 154 |
| `c_vs_zed/comp_zstd_fse_ans` | ANS | `zedc` | PASS | 46.01 | 16.44 | **2.80x** | 0 | 72 | 148 / 0 | 123 | 59 / 504 | 278 |
| `c_vs_zed/zstd_fse_compress` | ANS | `zedc` | PASS | 126.22 | 5.44 | **23.20x** | 60 | 46 | 164 / 29 | 256 | 66 / 509 | 260 |
| `c_vs_zed/image_dct8_quant_rans` | ANS | `zedc` | PASS | 445.10 | 33.83 | **13.16x** | 0 | 79 | 83 / 4 | 114 | 64 / 424 | 214 |
| `c_vs_zed/comp_bwt_mtf_rle` | BWT | `zedc` | PASS | 155.74 | 55.93 | **2.78x** | 0 | 143 | 131 / 2 | 280 (+143) | 77 / 230 | 122 |
| `c_vs_zed/bwt_huffman` | BWT | `zedc` | PASS | 52.71 | 6.06 | **8.70x** | 4 | 112 | 180 / 2 | 140 | 80 / 394 | 123 |
| `c_vs_zed/text_bwt_mtf_rle` | BWT | `zedc` | PASS | 133.72 | 57.47 | **2.33x** | 0 | 167 | 153 / 4 | 120 (+167) | 91 / 412 | 210 |

---

## 2. Five Systemic Root Causes of Byte-Buffer CoW/RC Churn & C-Parity Loss

### Root Cause A: `Bytes` Tree-Concatenation Storm (`concat_bytes_balanced` + `s1_bytes_single`) — Up to 177.94x Slowdown
- **Affected:** `zed-benchmarks/benchmarks/ump_codecs/rle_csv_structured/zed/main.zed:48-112`, `zed-benchmarks/benchmarks/ump_codecs_ext/lz77_rle_pipeline/zed/main.zed:59-113`, `zed-benchmarks/benchmarks/lz4_block_codec/zed/main.zed:125-174`.
- **Mechanism:** Because Zed lacks a mutable growable `ByteBuf` primitive with `RC=1` in-place byte append (`push_u8`), benchmarks materialize thousands of tiny 1–10 byte immutable `Bytes` heap chunks via `s1_bytes_single` / `s1_bytes_from_words` and then merge them with a manual `O(N log K)` binary tree of `left.concat(right)` (`s1_str_concat` + `s1_rc_drop`).
- **Evidence:**
  - In `rle_csv_structured` (`N=4096`), `rle_expand` (`zed/main.zed:100-112`) calls `repeat_byte` (`zed/main.zed:87-97`) for all `20,480` `(count, byte)` pairs, issuing `s1_bytes_single` / `s1_bytes_from_words` per run and 15 merge levels in `concat_bytes_balanced` (`zed/main.zed:48-69`, `s1_str_concat=4`, `s1_rc_drop=22` in `rle_expand`, `s1_rc_drop=12` in `concat_bytes_balanced`). Meanwhile `c/main.c:40-82` writes directly into a single `ByteBuf` (`uint8_t *`). Result: **345.21ms vs 1.94ms (177.94x)**.
  - Contrast with `ump_sm_rle_early_exit` (`zed/main.zed:62-100`), which skips `Bytes` chunking entirely and appends directly to a single `[int]` (`s1_arr_push_rc=4`, `s1_arr_get_unchecked=2`): **2.07ms vs 1.95ms (1.06x)**.

### Root Cause B: 64-Bit Tagged-`Int` Arrays (`[Byte]` / `[int]`) Instead of Unboxed `u8` / `i32` Buffers — 8x Memory & BigInt Guard Churn
- **Affected:** All 14 benchmarks and `http_arena/zed/net/hpack_huffman.zed`.
- **Mechanism:** Even when annotated as `Byte` or `int[0..=255]`, `s1_v25` lowers `[Byte]` and `[int]` to 64-bit tagged arbitrary-precision `Int` slots (`8 bytes` per logical byte = **8x L1/L2 cache footprint** vs C `uint8_t[]`). Every arithmetic and bitwise operation inside hot bit-packer/hash loops (`+`, `-`, `*`, `&`, `|`, `<<`, `>>`) emits `g_s1_bigint_active` checks, `s1_int_*_slow` fallback calls, and `s1_int_dup`/`s1_int_drop` RC traffic.
- **Evidence:**
  - `zc_zstd_fse_compress`: `509` `s1_int_drop` sites, `66` `s1_int_dup`, `99` `s1_int_add_slow`, `50` `s1_int_bitand`, `30` `s1_int_shr`, `22` `s1_int_shl`.
  - `zc_dct8_rans`: `encode_frame` alone has `139` `g_s1_bigint_active` guards and `127` `s1_int_drop` calls (`445.10ms vs 33.83ms`, **13.16x**).
  - `zb_lz4_block_codec`: `read_u32_le` (`zed/main.zed:183-189`) performs 4 checked `byte_at_or0` calls + 4 `s1_int_bitand` + 3 multiplies/adds instead of C's 4-byte load (`c/main.c:63-68`).

### Root Cause C: `else #outOfBounds -> []` Tagged-Union Fallback on Every `.set()` — 1:1 `s1_arr_empty` + `s1_rc_drop_tagged` Churn
- **Affected:** `zedc/benchmarks/c_vs_zed/comp_bwt_mtf_rle/comp_bwt_mtf_rle.zed:101,111`, `zedc/benchmarks/c_vs_zed/text_bwt_mtf_rle/text_bwt_mtf_rle.zed:29` (`si` helper inlined into `sa_double_step`, `sa_init_pass`, `bwt_decode`).
- **Mechanism:** Writing `a.set(i, v) else #outOfBounds -> []` (instead of `if i >= 0 && i < a.len { a.set(i, v) } else { a }`) forces `s1_v25` to lower every single in-place array write as a tagged-union error check that materializes `s1_arr_empty` and calls `s1_rc_drop_tagged` at every mutation site.
- **Evidence:**
  - `text_bwt_mtf_rle`: exact 1:1 lockstep across the entire binary: `s1_arr_set_checked_rc=167`, `s1_rc_drop_tagged=167`, `s1_arr_empty=176` (`sa_double_step`: 26/26/26; `bwt_decode`: 24/24/24; `sa_init_pass`: 22/22/22).
  - `comp_bwt_mtf_rle`: exact 1:1 lockstep: `s1_arr_set_checked_rc=143`, `s1_rc_drop_tagged=143`, `s1_arr_empty=151`.

### Root Cause D: Missed Bounds-Check Elimination (BCE) & Dynamic CoW Checks on In-Place `arr.set` / `arr.get`
- **Affected:** Every LZ4, Huffman, ANS, and BWT kernel.
- **Mechanism:** Wrapper helpers like `gi(a, i)` / `at0(a, i)` / `hh_get(a, i)` and `si(a, i, v)` / `hh_set(a, i, v)` erase loop-bound invariants across function boundaries or `#outOfBounds` sentinels, preventing BCE. `s1_v25` emits `s1_arr_get_checked` and `s1_arr_set_checked_rc` (which checks bounds AND `rc == 1` on every single element store) instead of raw indexed loads/stores.
- **Evidence:**
  - Across the 9 `zedc/benchmarks/c_vs_zed` suites, `s1_arr_get_checked` outnumbers `s1_arr_get_unchecked` by **1,185 to 73** (94.2% checked!).
  - `comp_zstd_fse_ans`: **148 checked gets, 0 unchecked gets** (`fse_encode_dual`: 40 `s1_arr_get_checked`; `fse_decode_dual_verify`: 34 `s1_arr_get_checked`).
  - `bwt_huffman`: **180 checked gets, 2 unchecked gets** (`bwt_forward`: 32 checked gets + 14 `s1_arr_set_checked_rc`).

### Root Cause E: Accidental Aliasing (`RC=2` CoW Clones) & Per-Call Heap Table Rebuilds in `http_arena` Huffman
- **Affected:** `zed-benchmarks/benchmarks/http_arena/zed/net/hpack_huffman.zed:30-139` and `http_compress.zed:22-125`.
- **Evidence:**
  - `hpack_huff_lengths()` (`hpack_huffman.zed:30-89`) builds the constant 256-entry RFC 7541 length table at runtime via **16** `s1_heap_alloc` + `s1_arr_from_words_rc` + **15** `s1_arr_concat` + **30** `s1_rc_drop` calls instead of static `.rodata` (vs C `static const uint8_t` in `http_arena/c/main.c:994-1014`).
  - `hpack_huff_table()` (`hpack_huffman.zed:120-136`) binds `initial cur_c = meta.fc; initial cur_o = meta.offs;` while `meta.fc` and `meta.offs` remain live for the struct return at lines 135–136, raising `RC` to `2` and forcing CoW clones on the first `hh_set` at lines 128–129 (`s1_arr_set_checked_rc=22`, `s1_rc_drop=16`, `s1_int_drop=52`).
  - `hpack_huff_decode_with()` (`hpack_huffman.zed:176-210`) decodes 1 bit per iteration with 5 `hh_get` (`s1_arr_get_checked=10`) + `out.push(sym)` (`s1_arr_push_rc=2`) per symbol instead of a byte/nibble LUT.

---

## 3. Per-Family Detailed Audit Findings (Exact File + Line Numbers)

### 3.1 LZ4 Family
1. **`zed-benchmarks/benchmarks/lz4_block_codec`** (`zed/main.zed` vs `c/main.c`) — **101.22ms vs 2.00ms (50.61x)**, Parity: **PASS** (`comp=9340 comp_chk=bd2b73b8 dec_chk=8e75506a`).
   - `zed/main.zed:149-174` (`build_input_block`): allocates 8,192 8-byte `Bytes` objects (`s1_bytes_from_words=2`, `s1_bytes_single=2`) and merges them via `concat_bytes_balanced` (`zed/main.zed:125-146`, `s1_rc_drop=14`) vs C single `malloc(n)` (`c/main.c:205`).
   - `zed/main.zed:183-189` (`read_u32_le`): 4× `byte_at_or0` (`s1_str_byte_at`) + `bitAnd` + multiply-add vs C unaligned 32-bit read (`c/main.c:63-68`).
   - `zed/main.zed:262-289` (`lz4_compress`): `ht' = ht.set(h, pos)` at line 276 (`s1_arr_set_checked_rc=2`), `out' = emit_sequence(...)` at line 279 (`s1_arr_push_rc=14` in `lz4_compress` + `10` in `emit_sequence` at lines 248–259), `s1_int_drop=30` in `lz4_compress`, `s1_int_drop=28` in `lz4_decompress` (lines 320–365).
2. **`zed-benchmarks/benchmarks/lz4_zstd_codec_shootout`** (`zed/lz4_proto_pipeline.zed` vs `c/lz4_proto_c11.c`) — **1.95ms vs 1.42ms (1.37x)**, Parity: **PASS** (`n=256 staged=96139306 fused=96139306`).
   - **Algorithmic Parity Gap:** Both `zed/lz4_proto_pipeline.zed:109-132` and `c/lz4_proto_c11.c:86-113` emit a single literal-only LZ4 block (no hash table or match-finder), despite `lz4_proto_pipeline.zed:107-108` claiming authentic back-reference compression.
   - `zed/lz4_proto_pipeline.zed:135-170` (`lz4_decode_frame`): `s1_arr_get_checked=32`, `s1_arr_push_rc=6`, `s1_int_drop=62` on `[int]` wire buffers vs C `uint8_t *` + `memcpy` (`c/lz4_proto_c11.c:108,115-130`).
3. **`zedc/benchmarks/c_vs_zed/lz4_block_codec`** (`lz4_block_codec.zed` vs `lz4_block_codec.c`) — **162.16ms vs 5.01ms (32.37x)**, Parity: **PASS** (`comp_bytes=25451 matches=986 rle_matches=183 raw_xxh32=0169707c comp_xxh32=f70f4ce7`).
   - `lz4_compress_hc` (`s1_arr_set_checked_rc=34`, `s1_int_drop=85`, `s1_int_add_slow=20`) and `find_best_match` (`s1_arr_get_checked=22`, `s1_int_drop=46`) vs C `uint8_t *` hash-chain HC matcher (`lz4_block_codec.c:226-320`).

### 3.2 Huffman Family
1. **`zed-benchmarks/benchmarks/http_arena`** (`zed/net/hpack_huffman.zed` & `http_compress.zed` vs `c/main.c:156,994-1055`):
   - `hpack_huffman.zed:30-89` (`hpack_huff_lengths`): 16 heap array allocations + 15 concats + 30 `s1_rc_drop` per call (no `.rodata` hoisting).
   - `hpack_huffman.zed:120-136` (`hpack_huff_table`): `RC=2` CoW aliasing on `meta.fc` and `meta.offs`.
   - `hpack_huffman.zed:142-210` (`hpack_huff_encode_with` / `hpack_huff_decode_with`): `[int]` byte vector with `s1_arr_push_rc=8`, `s1_arr_get_checked=14`, `s1_int_drop=43` combined.
   - `http_compress.zed:22-91` (`deflate_compress_stream` / `gzip_compress`): stored-only RFC 1951 blocks (`BTYPE=00`) using `[int]` (`s1_arr_push_rc=14` + `s1_arr_concat=2`), matching C `http_arena/c/main.c:156` stored-block GZIP.
2. **`zedc/benchmarks/c_vs_zed/comp_huffman_canonical`** (`comp_huffman_canonical.zed:236-394` vs `.c:186-410`) — **170.60ms vs 16.41ms (10.40x)**, Parity: **PASS** (`comp_bytes=167464 comp_bits=1335596 kraft_ok=4`).
   - `build_code_lengths` (`zed:236-296`): `s1_heap_alloc=20`, `s1_arr_from_words_rc=20`, `s1_arr_set_checked_rc=34`, `s1_rc_drop=42`, `s1_int_drop=64`.
   - `decode_block` (`zed:348-394`): 12-bit LUT decode still pays `s1_arr_get_checked=12`, `s1_arr_set_checked_rc=8`, `s1_int_drop=48`, `s1_int_bitand=7`, `s1_int_shl=5`, `s1_int_shr=4` vs C `uint8_t *` + `int lut[4096]` (`c:391`).
3. **`zedc/benchmarks/c_vs_zed/zstd_huff`** (`zstd_huff.zed` vs `.c:77-240`) — **37.90ms vs 8.00ms (4.74x)**, Parity: **PASS** (`huff_bytes=21049 rc_bytes=17326 huff_mm=0 rc_mm=0`).
   - `rc_encode` (`s1_arr_push_rc=12`, `s1_arr_get_checked=10`, `s1_int_drop=38`) and `rc_decode` (`s1_arr_get_checked=18`, `s1_int_drop=41`) suffer checked array ops and BigInt guards on 32-bit range-coder arithmetic.

### 3.3 RLE Family
1. **`zed-benchmarks/benchmarks/ump_codecs/rle_csv_structured`** (`zed/main.zed:48-154` vs `c/main.c:40-146`) — **345.21ms vs 1.94ms (177.94x)**, Parity: **PASS** (`n=4096 rows=4096 active=2730 rev=98578945`).
   - Worst slowdown in the entire compression audit: `build_rle_csv` (`zed:72-84`) + `rle_expand` (`zed:100-112`) + `repeat_byte` (`zed:87-97`) + `concat_bytes_balanced` (`zed:48-69`) create ~60K transient `Bytes` heap objects, followed by boxed `Row` structs (`s1_box_alloc=2` in `bytes_to_records` at `zed:127`) and unfused `.where` / `.foldl` (`zed:141,144`, `s1_arr_where=7`, `s1_arr_foldl=7`, `s1_box_pair_rc=14`).
2. **`zed-benchmarks/benchmarks/ump_codecs_ext/lz77_rle_pipeline`** (`zed/main.zed:59-140` vs `c/main.c:40-131`) — **66.83ms vs 1.20ms (55.69x)**, Parity: **PASS** (`n=4096 flag=1 wit=9004 sum=39809397`).
   - Identical `expand_run` (`zed:96-98`) + `concat_bytes_balanced` (`zed:59-81`) `Bytes` allocation storm, plus unfused `delta_decode` (`zed:116-128`, `s1_arr_push_rc`), `transform_deltas` (`zed:131-133`, `s1_arr_where_map_rc=7`), and 3-pass `summarize_stream` (`zed:136-140`, `s1_arr_find=7`, `s1_arr_any=7`, `s1_arr_foldl=7`, `s1_box_pair_rc=30`).
3. **`zed-benchmarks/benchmarks/ump_sm_rle_early_exit`** (`zed/main.zed:62-100` vs `c/main.c:61-115`) — **2.07ms vs 1.95ms (1.06x)**, Parity: **PASS** (`n=16384 pos=19661 sum=393380`).
   - Near-C parity proof point: flat `[int]` producer (`decode_rle`, `s1_arr_push_rc=4`) + unchecked consumer (`find_marker_pos`, `s1_arr_get_unchecked=2`, zero `Bytes` chunking, zero closure boxing).

### 3.4 ANS Family (FSE / tANS / rANS)
*(0 benchmarks in `ZedPL/zed-benchmarks`; audited via `ZedPL/zedc/benchmarks/c_vs_zed/`)*
1. **`zedc/benchmarks/c_vs_zed/comp_zstd_fse_ans`** (`comp_zstd_fse_ans.zed:327-440` vs `.c:386-510`) — **46.01ms vs 16.44ms (2.80x)**, Parity: **PASS** (`fse_bits=1272678 err=0 fnv64=2512d3368f1405f6`).
   - Pre-allocated fixed `[int]` tables avoid `s1_arr_push_rc` (`0` sites!), keeping slowdown to `2.80x`. Remaining overhead is purely `s1_arr_get_checked` (`40` in `fse_encode_dual`, `34` in `fse_decode_dual_verify`, `0` unchecked) and tagged-`Int` bitops (`s1_int_drop=93` / `103`).
2. **`zedc/benchmarks/c_vs_zed/zstd_fse_compress`** (`zstd_fse_compress.zed:201-370` vs `.c:144-390`) — **126.22ms vs 5.44ms (23.20x)**, Parity: **PASS** (`comp_bytes=3175 h_orig=37f75525 h_comp=4d402365`).
   - Unlike `comp_zstd_fse_ans`, `zstd_fse_compress` uses dynamic `.push` (`s1_arr_push_rc=60`: `20` in `lz77_compress`, `14` in `fse_encode`), `s1_arr_get_checked=164`, `s1_arr_unbox_tagged_rc=6` in `fse_decode`, and `509` `s1_int_drop` sites — **8.3x worse ratio** than pre-allocated `comp_zstd_fse_ans`.
3. **`zedc/benchmarks/c_vs_zed/image_dct8_quant_rans`** (`image_dct8_quant_rans.zed` vs `.c:287-330`) — **445.10ms vs 33.83ms (13.16x)**, Parity: **PASS** (`rans_words=25260 rans_bytes=50520 mismatches=0`).
   - `rans_encode` (`s1_arr_get_checked=6`, `s1_arr_set_checked_rc=6`, `s1_int_drop=29`, `s1_int_div_slow=1`) and `rans_decode` (`s1_arr_get_checked=12`, `s1_int_drop=30`) plus `encode_frame` (`139` `g_s1_bigint_active` guards, `127` `s1_int_drop`).

### 3.5 BWT Family (BWT + MTF + RLE / Huffman)
*(0 benchmarks in `ZedPL/zed-benchmarks`; audited via `ZedPL/zedc/benchmarks/c_vs_zed/`)*
1. **`zedc/benchmarks/c_vs_zed/comp_bwt_mtf_rle`** (`comp_bwt_mtf_rle.zed:99-155` vs `.c:163-350`) — **155.74ms vs 55.93ms (2.78x)**, Parity: **PASS** (`rle_tokens=81141 blocks_ok=24 roundtrip_ok=1`).
   - `d.set(p, b) else #outOfBounds -> @sentinel []` at lines 101, 111 (and across SA/MTF/RLE passes) emits **143** `s1_arr_set_checked_rc` + **143** `s1_rc_drop_tagged` + **151** `s1_arr_empty` sites.
2. **`zedc/benchmarks/c_vs_zed/text_bwt_mtf_rle`** (`text_bwt_mtf_rle.zed:29,239-327,524` vs `.c:165-370`) — **133.72ms vs 57.47ms (2.33x)**, Parity: **PASS** (`rle_tokens=175107 blocks_ok=32 roundtrip_ok=1`).
   - `local si(a, i, v) = a.set(i, v) else #outOfBounds -> []` at line 29 causes **167** `s1_arr_set_checked_rc` + **167** `s1_rc_drop_tagged` + **176** `s1_arr_empty` sites across `sa_double_step` (26), `bwt_decode` (24), and `sa_init_pass` (22).
3. **`zedc/benchmarks/c_vs_zed/bwt_huffman`** (`bwt_huffman.zed:11,91-200,371-425` vs `.c:73-365`) — **52.71ms vs 6.06ms (8.70x)**, Parity: **PASS** (`comp_bits=26815 comp_bytes=3354 mismatches=0`).
   - Uses guarded `if i >= 0 && i < a.len { a.set(i, v) } else { a }` (`zed:11`), eliminating `s1_rc_drop_tagged` completely (`0` sites!), but still pays `180` `s1_arr_get_checked`, `112` `s1_arr_set_checked_rc`, and `394` `s1_int_drop` on `[int]` suffix/MTF/Huffman arrays.

---

## 4. Prioritized Remediation Roadmap

1. **P0 — Unboxed Mutable `ByteBuf` (`u8[]`) with `RC=1` In-Place `push_u8` / `set_u8` / `read_u32_le`:** Eliminates the `concat_bytes_balanced` / `s1_bytes_single` tree-concat storm in `rle_csv_structured` (177.94x), `lz77_rle_pipeline` (55.69x), and `lz4_block_codec` (50.61x), and cuts byte-buffer memory footprint by **8x** across all 5 families.
2. **P1 — Unboxed Machine-Width `i64`/`u32`/`u8` Loop Specialization (Eliminate `g_s1_bigint_active` & `s1_int_drop`):** In loops where refinement types (`int[0..=255]`, `U32`, `HashIdx`, bit-buffer accumulators) prove 63-bit fixnum range, elide `g_s1_bigint_active`, `s1_int_*_slow`, and `s1_int_dup`/`s1_int_drop` (saving 146–509 RC call sites per benchmark).
3. **P2 — In-Place Unchecked Indexing & BCE Through Thin Helpers (`gi`/`si`/`hh_get`/`hh_set`):** Inline tiny index wrappers before BCE and hoist `rc == 1` uniqueness checks out of inner loops (converting 94.2% checked `s1_arr_get_checked` + `s1_arr_set_checked_rc` to raw indexed loads/stores).
4. **P3 — Eliminate `else #outOfBounds -> []` Tagged-Drop Codegen:** Rewrite `si` in `text_bwt_mtf_rle.zed:29` and `comp_bwt_mtf_rle.zed:101,111` (and lower `a.set(...) else #outOfBounds -> ...` in `s1`) without allocating `s1_arr_empty` or emitting `s1_rc_drop_tagged` on the hot path.
5. **P4 — Close `ZedPL/zed-benchmarks` Coverage & Parity Gaps:**
   - Port `comp_zstd_fse_ans` (ANS/FSE) and `comp_bwt_mtf_rle` (BWT+MTF+RLE) plus `comp_huffman_canonical` (standalone Huffman) into `ZedPL/zed-benchmarks`.
   - Fix `lz4_zstd_codec_shootout` (`lz4_proto_pipeline.zed:109-132` & `lz4_proto_c11.c:86-113`) to run real LZ4 match-finding (or update its doc comment to reflect literal-only framing).
   - Hoist `hpack_huff_lengths` (`hpack_huffman.zed:30-89`) to `.rodata` and eliminate the `RC=2` CoW alias on `meta.fc`/`meta.offs` at `hpack_huffman.zed:120-136`.
