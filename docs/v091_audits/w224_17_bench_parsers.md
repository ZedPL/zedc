# Wave 224-17 Audit: JSON, CSV, XML, TOML, and PEG Parser Benchmarks — String Slicing, Builder RC, and C Parity

- **Compiler Binary Audited:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Compiler Source Baseline (`ZedPL/zedc`):** `origin/main` (`27b40723`)
- **Benchmark Corpus Baseline (`ZedPL/zed-benchmarks`):** `origin/main` (`c026069`)
- **C Reference Toolchain:** `gcc -O3 -std=c11 -lm`
- **Scope:** All 11 JSON, CSV, and grammar/protocol parser benchmark suites in `ZedPL/zed-benchmarks` (12 `.zed` entry modules, plus `http_arena/zed/net/http1_parse.zed` as a secondary text-parser check), audited via side-by-side C-vs-Zed source inspection, `s1_v25 emit-obj` ELF64 relocation profiling (`readelf -rW`), per-function x86-64 disassembly (`objdump -dr`), and direct compiler-pass inspection in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

## 1. Executive Summary & Corpus Coverage

All 12 audited parser `.zed` modules compile cleanly under `s1_v25 emit-obj` (`rc=0`), and all 11 C reference implementations compile and execute cleanly under `gcc -O3 -std=c11 -lm` (`rc=0`). Side-by-side C-vs-Zed inspection and ELF64 relocation profiling reveal **three categories of actionable gaps**:

1. **Corpus Coverage Gap (XML, TOML, PEG):** `ZedPL/zed-benchmarks` (`c026069`) has **zero dedicated XML, TOML, or PEG/packrat parser benchmarks**. A repository-wide scan matches only a comment in `benchmarks/json_simd_shootout/zed/plot_svg.zed:3` (`strict-XML SVG`). (Within `ZedPL/zedc`, `benchmarks/c_vs_zed/earley_cfg/` and `benchmarks/c_vs_zed/parse_cyk_cfg/` cover CFG parsing, and `benchmarks/c_vs_zed/json_dom/` covers DOM JSON, leaving XML, TOML, and PEG uncovered across both repositories.)
2. **C-vs-Zed Workload & Semantic Parity Gaps:**
   - `benchmarks/json_parse_stream/zed/main.zed:357-431` fuses record synthesis into register-packed 56-bit chunks (`next_chunk`) with zero byte-buffer memory traffic and omits C's trailing EOF `MODE_NUM` flush (`benchmarks/json_parse_stream/c/main.c:320-325`).
   - `benchmarks/json_escape_scan/zed/main.zed:317-318` defaults to `N = 50000` vs. C's `N = 1000000` (`benchmarks/json_escape_scan/c/main.c:121`, a **20x default workload mismatch**).
3. **String Slicing, Builder RC, and Grammar-Codec Codegen Gaps:** Across the 12 parser modules (excluding `http_arena`), `s1_v25 emit-obj` emits **1,824 `s1_rc_drop`**, **1,671 `g_s1_bigint_active`**, **1,500 `s1_int_drop`**, **593 `s1_str_concat`**, **397 `s1_arr_push_rc`**, **88 `s1_box_pair_rc`**, **86 `s1_box_alloc`**, **77 `s1_str_from_codepoint`**, **70 `s1_map_set_rc`**, **16 `s1_bytes_from_words`**, and **4 hot-loop `s1_bytes_slice`** relocations.

### Per-Suite C-vs-Zed Parity & ELF64 Relocation Matrix (`s1_v25 emit-obj`)

| Suite (`ZedPL/zed-benchmarks`) | Domain | C Lines / Zed Lines | `.text` (B) | Total RT Relocs | `s1_rc_drop` | `s1_str_concat` | `s1_arr_push_rc` | `g_s1_bigint_active` | Primary Parity / RC Finding |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `json_parse_stream/zed/main.zed` | JSON | 374 / 500 | 35,673 | 614 | 136 | 78 | 0 | 87 | Register-fused synthesis (no byte buffer); missing EOF `MODE_NUM` flush |
| `json_escape_scan/zed/main.zed` | JSON | 213 / 321 | 41,127 | 652 | 91 | 46 | 68 | 103 | Default CLI `N=50000` vs C `1000000` (20x); 7-byte `[U56]` repack workaround |
| `json_simd_shootout/zed/json_simd.zed` | JSON | 434 / 467 | 60,068 | 1,060 | 187 | 80 | 20 | 139 | `match_query_key` emits 4 `s1_bytes_slice` + 8 `s1_rc_drop`; 18x `++` in `build_record` |
| `s0_json_router/zed/main.zed` | JSON/HTTP | 341 / 419 | 83,770 | 1,837 | 286 | 141 | 4 | 313 | 14+ heap strings/req + 65 `s1_box_pair_rc` + 42 `s1_map_set_rc` vs C stack buffers |
| `ump7_json_parse/zed/main.zed` | JSON | 166 / 309 | 18,031 | 411 | 56 | 17 | 7 | 57 | Cleanest parity; uses `[...].concat("")` (`s1_str_join`=17) over chained `++` |
| `ump_codecs_ext/json_escape_stream/zed/main.zed` | JSON/NDJSON | 209 / 249 | 23,333 | 774 | 219 | 66 | 24 | 134 | Per-byte `from_codepoint` + `seg ++ ch` (`O(L^2)`) + `concat_str_balanced` -> `split("\n")` |
| `codec_shootout/zed/main.zed` (+`w4_json_utf8.zed`) | JSON/UTF-8 | 419 / 140 | 123,401 | 2,840 | 299 | 68 | 190 | 515 | `escape_json` emits 68 `s1_arr_push_rc` from chained `.push()` (missed by `ir_opt_arr_uniq_push`) |
| `ump_codecs/rle_csv_structured/zed/main.zed` | CSV/RLE | 180 / 217 | 22,427 | 689 | 198 | 60 | 12 | 114 | 2x `O(N log N)` `concat_bytes_balanced`, `O(cnt^2)` `repeat_byte`, 14 `s1_bytes_from_words` |
| `codec_grammar_shootout/zed/text_codecs.zed` | JSON + CSV Grammar | 414 / 225 | 22,423 | 642 | 137 | 52 | 72 | 110 | `serializeText` worklist emits 3x `s1_arr_empty` + 72 `s1_arr_push_rc`; `HEAD` `parseText` eager-slices |
| `codec_grammar_shootout/zed/bin_codecs.zed` | Binary Grammar | 414 / 250 | 15,007 | 387 | 125 | 56 | 0 | 54 | `s1_codec_apply` + `s1_rc_drop` per frame; `s1_codec_apply` fail-closed in zero-C-shim ABI |
| `lang_suite/grammar_log_parse/grammar_log_parse.zed` | Binary Grammar | 91 / 92 | 10,065 | 225 | 47 | 2 | 0 | 44 | 4-entry `LEVEL_WEIGHT` map emits 28 `s1_map_set_rc` + `s1_const_cache_get` in hot loop |
| `grammar_binary_protocol_codec/zed/...` | Binary Grammar | 121 / 156 | 6,642 | 138 | 43 | 12 | 0 | 15 | Per-frame `s1_box_alloc` + `s1_serialize_bytes` + `s1_codec_apply` + 8 `s1_rc_drop` |
| *(Secondary)* `http_arena/zed/net/http1_parse.zed` (`main.zed`) | HTTP/1.1 | — | 422,844 | 8,544 | 1,362 | 123 | 718 | 1,449 | Zero-copy span offsets in `http1_parse.zed:239`; `s1_arr_push_rc` dominates header push |

### C Reference Baseline Verification (`gcc -O3 -std=c11 -lm`, default args)

All 11 C reference programs execute cleanly with deterministic outputs:
- `json_parse_stream`: `records=65536 bytes=5255752 valid=57344 invalid=8192 nums=286720 strs=483328 sum=301877606`
- `json_escape_scan`: `records=1000000 esc_needed=2153808 esc_seqs=1176793 tokens=7000000 out_bytes=31430506 ...`
- `json_simd_shootout`: `json_simd n=1024 r=25 bytes=103511 tokens=921625 amount=116162200 qty=248475 err=0 neg=10/10 ...`
- `s0_json_router`: `reqs=65536 matched=60646 missed=4890 param_sum=376812297 chk=197368cac04f3f`
- `ump7_json_parse`: `n=8192 objs=8192 arrs=8193 strs=49152 nums=40960 bools=8192 sum=34735584`
- `ump_codecs_ext/json_escape_stream`: `n=4096 lines=4096 scores=4096 chk=676030033`
- `ump_codecs/rle_csv_structured`: `n=4096 rows=4096 active=2730 rev=98578945`
- `codec_grammar_shootout`: `w1_json n=16384 valid=16384 sum=33470464 err_ok=1 hash=388696613` / `w2_csv n=16384 rev=276007...`
- `lang_suite/grammar_log_parse`: `443623`
- `grammar_binary_protocol_codec`: `frames=65536 valid=63422 bad=2114 trunc_err=1 hash=747687975`

---

## 2. Detailed C-vs-Zed Parity, String Slicing, and Builder RC Findings

### Finding 1 (Critical — C-vs-Zed Workload & Semantic Parity): `json_parse_stream` Bypasses Byte-Buffer Materialization and Drops EOF `MODE_NUM` Flush

- **Files:**
  - `benchmarks/json_parse_stream/c/main.c:315-355`
  - `benchmarks/json_parse_stream/zed/main.zed:357-431`
- **Observation:**
  1. **Memory-traffic asymmetry:** In C (`c/main.c:345-354`), each iteration writes the synthesized JSON record into `char buf[256]` (`synth_json_record`) and parses bytes sequentially from memory (`parse_record(buf, len, &st)`). In Zed (`zed/main.zed:357-429`), `parse_record` never allocates or writes a `Bytes`/`Utf8String` buffer at all: `next_chunk(step, idx, s1, s2)` packs up to 7 bytes into a 56-bit integer register `ck` (`clen = bitAnd(ck, 7)`, `w = shr(ck, 3)`), feeding bytes directly from registers (`0` memory loads, `0` slice operations). This breaks apples-to-apples parser benchmarking against C.
  2. **Missing EOF `MODE_NUM` flush:** C (`c/main.c:320-325`) checks `if (st->mode == MODE_NUM && st->num_has_dig)` after the byte loop to finalize top-level numbers terminated by EOF. Zed (`zed/main.zed:429-430`) passes `rec.ctl` straight to `pack_rec` without flushing `m_r == 3 && BIT_NHAS`, relying on the synthetic corpus always ending in `}` or syntax error.
  3. **Output-formatting RC bloat:** Despite zero allocations in `parse_record`, `zed$entry$run_bench` (`zed/main.zed:474-493`) and `zed_main` emit **78 `s1_str_concat`**, **13 `s1_str_from_codepoint`**, and **136 `s1_rc_drop`** due to the 17-part `++` chain and recursive digit-by-digit `fmt_nonneg`/`fmt_hex14`.
- **Recommended Fix:** Materialize each synthetic JSON record into a reusable `Bytes` or `[u8]` buffer in `json_parse_stream/zed/main.zed` (matching C's `char buf[256]` write-then-scan semantics), add the EOF `MODE_NUM` flush before `pack_rec`, and switch `run_bench` to `[...].concat("")` (matching `ump7_json_parse/zed/main.zed:285-301`).

---

### Finding 2 (High — C-vs-Zed CLI Default Parity & Repack Workaround): `json_escape_scan` 20x Default `N` Mismatch & `[U56]` Packing Overhead

- **Files:**
  - `benchmarks/json_escape_scan/c/main.c:121, 136-149`
  - `benchmarks/json_escape_scan/zed/main.zed:160-192, 203-236, 316-321`
- **Observation:**
  1. **20x CLI default mismatch:** C (`c/main.c:121`) defaults to `1000000LL` records when invoked without arguments, whereas Zed (`zed/main.zed:317-318`) defaults to `"50000"` (`parse_nonneg_int(raw_n, 50000)`). Running bare binaries without explicit `N` compares 1,000,000 records in C against 50,000 in Zed.
  2. **Manual 7-byte `[U56]` packing workaround:** C stores records as `Record pool[2048]` (`uint8_t data[256]`) and indexes `d[j]` directly (`c/main.c:138-149`). Zed (`zed/main.zed:160-192`) builds each record via chained `.push()` (`build_pool` emits **68 `s1_arr_push_rc` + 50 `g_s1_bigint_active` + 12 `s1_rc_drop`**) and then repacks 7 bytes per 56-bit word into `chunks: [U56]` + `spans: [SpanWord]` to avoid per-record `Bytes` slice headers and heap indirection.
- **Recommended Fix:** Align `json_escape_scan/zed/main.zed:317-318` default `N` to `1000000` (matching C), and once `Bytes` flat indexing + borrow-slice elimination (Finding 3) land, store the pool as one flat `Bytes` arena + `(offset, len)` spans without 56-bit repacking.

---

### Finding 3 (High — Failed Zero-Copy `Bytes.slice` Elimination): `json_simd_shootout` Emits Hot-Loop `s1_bytes_slice` + `s1_rc_drop`

- **Files:**
  - `benchmarks/json_simd_shootout/zed/json_simd.zed:105, 188-204, 328-354`
  - `benchmarks/json_simd_shootout/c/json_simd.c:210-215, 355-377`
  - `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178`
- **Observation:**
  1. **Hot-loop slice allocation vs. C `memcmp`:** C (`c/json_simd.c:210-215`) matches `"amount"` and `"qty"` with zero-allocation `memcmp(bs + lo, "amount", 6) == 0`. Zed (`zed/json_simd.zed:188-204`, `match_query_key`) calls `sl = bs.slice(k_lo, k_hi)` (lines 193, 201) expecting borrow-slice elision, but `s1_v25 emit-obj` emits **4 `s1_bytes_slice` + 8 `s1_rc_drop`** (2+4 fast path, 2+4 BigInt slow path) inside `match_query_key`.
  2. **Compiler root cause:** When `b_at(sl, 1)` (`json_simd.zed:105`) is inlined before `optimize_borrow_slice_checked_fn`, Low-ZIR loads the slice data pointer via `load_i64(sl, 16)`. In `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178`, `classify_uses` only permits `op == IR[#load_i64] && gi(f.imm, i, -1) == 0` (length header) and sets `esc' = true` for `imm == 16`, rejecting the borrow rewrite.
  3. **Payload builder RC bloat:** `build_record` (`zed/json_simd.zed:334-353`) chains 18 binary `++` operators (`18 s1_str_concat + 2 s1_str_from_codepoint + 26 s1_rc_drop` per record) vs. C's single pre-allocated buffer + `snprintf` (`c/json_simd.c:367-372`).
- **Recommended Fix:** Extend `classify_uses` in `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178` to track non-escaping `load_i64(cand, 16)` data-pointer loads whose derived pointers (`add(ptr, idx)`) feed only `load_u8`/`load_i64` reads, rewriting the base to `load_i64(parent, 16) + cl_lo`.

---

### Finding 4 (High — `struct ... grammar` Text Codec Worklist & Eager Field-Slice Boxing): `codec_grammar_shootout` (`w1_json`, `w2_csv`)

- **Files:**
  - `benchmarks/codec_grammar_shootout/zed/text_codecs.zed:13-16, 119-213`
  - `benchmarks/codec_grammar_shootout/c/codec_grammar_shootout.c:69-195`
  - `zed/selfhost/stage1_driver/lower_serialize_text.zed:421-452`
  - `zed/selfhost/stage1_driver/lower_grammar_codec_text.zed:31-79, 148-162`
  - `zed/prelude/rt_exports_s1_tail/s1_tail_box_any_abi.zed:464-465`
- **Observation:**
  1. **`s1_v25` worklist serializer in hot loops:** Although `text_codecs.zed` contains zero `.push()` calls, `objdump -dr` of `codec_grammar_text.o` shows that `zed$entry$run_w1_json` (248 relocs) and `zed$entry$run_w2_csv` (300 relocs) execute `s1_box_alloc -> 3x s1_arr_empty -> 32..40x s1_arr_push_rc -> 2x s1_arr_pop_checked -> 2x s1_rc_drop_tagged -> 4..8x s1_serialize_text -> 50..62x s1_rc_drop` **on every iteration**! This occurs because `s1_v25` routes `JsonEvent(...).serializeText` and `CsvRow(...).serializeText` through the generic `emit_ser_worklist` state machine (`lower_serialize_text.zed:444-447`).
  2. **Residual boxing & eager slicing in `zedc` `HEAD` (`27b40723`):** Even with the newer direct lowering in `zed/selfhost/stage1_driver/lower_grammar_codec_text.zed`:
     - `emit_text_grammar_serialize` (`lines 31-79`) still heap-boxes `#agg` values via `box_val_to_word_env` (line 32) and emits a linear chain of binary `s1_str_concat` calls (lines 48, 54, 71, 74) instead of computing total byte length once into a single buffer (vs. C's stack `snprintf(wire, sizeof(wire), ...)` at `c/codec_grammar_shootout.c:111-114, 170-174`).
     - `emit_text_grammar_parse` (`lines 148-162`) unconditionally materializes **every grammar field via `s1_bytes_slice`** (3 heap slices for `JsonEvent`, 4 for `CsvRow`), boxes them via `emit_alloc_words_rc` with `rc_fl = [true, ...]`, and drops all of them at loop end—whereas C (`c/codec_grammar_shootout.c:73-90, 143-151`) parses `id`/`val`/`qty`/`price` directly into `uint64_t` and borrows `(const char*, size_t)` spans for `tag`/`dept` with zero allocations. Because the field slices escape into `box_ptr`, `ir_opt_borrow_slice` cannot eliminate them.
  3. **Standalone zero-C-shim ABI gap:** `zed/prelude/rt_exports_s1_tail/s1_tail_box_any_abi.zed:464-465` stubs `s1_codec_apply` to `tba_fatal_codec_apply()` (abort exit 134), preventing `codec_grammar_shootout`, `grammar_log_parse`, and `grammar_binary_protocol_codec` from running under the pure-Zed zero-C-shim runtime until direct grammar lowering replaces `s1_codec_apply`.
- **Recommended Fix:**
  - Avoid `box_val_to_word_env` for `#agg` operands in `emit_text_grammar_serialize` and emit a single `s1_str_concat_n` (or stack/pre-sized buffer) call.
  - Add a grammar-field SROA / lazy-slice pass (or `#DecDigits` direct integer parsing fusion) so `parse_digits(ev.id)` and `row.dept.byte_len` / `row.dept == "eng"` operate directly on `(str_ptr, cs[k], ce[k])` without calling `s1_bytes_slice` or `emit_alloc_words_rc`.

---

### Finding 5 (High — Quadratic String/Bytes Builders & `concat -> split` Round-Trips vs. C Linear Buffers)

- **Files:**
  - `benchmarks/ump_codecs_ext/json_escape_stream/zed/main.zed:117-154` vs. `c/main.c:60-130`
  - `benchmarks/ump_codecs/rle_csv_structured/zed/main.zed:81-145` vs. `c/main.c:62-137`
  - `benchmarks/s0_json_router/zed/main.zed:327-397` vs. `c/main.c:237-334`
  - `zed/selfhost/stage1_driver/ir_opt_str_bytes_ext.zed:194-260`
  - `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16`
- **Observation:**
  1. **`ump_codecs_ext/json_escape_stream` (`219 s1_rc_drop`, `66 s1_str_concat`, `10 s1_str_from_codepoint`, `10 s1_str_split`):** `unescape_json_strings` (`zed/main.zed:117-143`) allocates a 1-byte `Utf8String` via `from_codepoint(b)` per input byte, concatenates `next_seg = seg ++ ch` (`O(L^2)` copying + `s1_rc_drop` per byte), pushes each line into `out: [Utf8String]`, joins all lines back into one string via `concat_str_balanced(chunks)` (line 142), and then `split_ndjson_lines` (`zed/main.zed:147`) immediately calls `s.split("\n")` to split them back into `[Utf8String]`. C (`c/main.c:60-130`) writes decoded bytes once into a single `malloc(raw->len + 1)` buffer.
  2. **`ump_codecs/rle_csv_structured` (`198 s1_rc_drop`, `60 s1_str_concat`, `14 s1_bytes_from_words`, `14 s1_box_pair_rc`):** C (`c/main.c:62-82`) computes `out_len` in one pass and fills a single `malloc(out_len)` buffer (`O(N)`). Zed (`zed/main.zed:81-112`) allocates a 10-byte `Bytes` + heap word buffer per row in `build_rle_csv`, runs `O(N log N)` `concat_bytes_balanced`, allocates 5 `Bytes` chunks per row in `rle_expand` via `repeat_byte` (`O(cnt^2)` `acc.concat(Bytes(b))` for `cnt > 4`), and runs a second `O(N log N)` `concat_bytes_balanced`. Additionally, `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16` only matches `s1_arr_from_words` / `s1_arr_from_words_rc`—omitting `s1_bytes_from_words`—so every small `Bytes(b, b, ...)` literal allocates a heap word buffer via `s1_heap_alloc` + `s1_rc_drop` (`6` in `repeat_byte`, `6` in `rle_expand`).
  3. **`s0_json_router` (`286 s1_rc_drop`, `141 s1_str_concat`, `65 s1_box_pair_rc`, `36 s1_box_alloc`):** C (`c/main.c:301-318`) reuses stack `char path_buf[64]` and `char body_buf[128]` with zero heap allocations across 65,536 requests. Zed's `build_request` (`zed/main.zed:327-362`, inlined into `run_router`) allocates up to 14 heap strings per request (`62 s1_str_concat + 92 s1_rc_drop` inside `zed$entry$run_router`) plus a heap-boxed 3-tuple.
- **Recommended Fix:**
  - Add `"s1_bytes_from_words"` to `is_from_words` in `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16` and lower small fixed-arity `Bytes(b0..bk)` ($k \le 8$) via stack/packed-word construction.
  - Extend `zed/selfhost/stage1_driver/ir_opt_str_bytes_ext.zed:194-260` with `s1_str_concat_n` multi-concat fusion and loop-carried unique-accumulator string/bytes-builder promotion (`seg' = seg ++ from_codepoint(b)` -> amortized `[u8]` buffer finalized once at loop exit).

---

### Finding 6 (Medium-High — Constant Map Materialization Inside Hot Parser Loops): `grammar_log_parse` and `s0_json_router`

- **Files:**
  - `benchmarks/lang_suite/grammar_log_parse/grammar_log_parse.zed:11, 29` vs. `grammar_log_parse.c:14, 61`
  - `benchmarks/s0_json_router/zed/main.zed:55-80, 355, 394` vs. `c/main.c:289, 327`
  - `zed/selfhost/stage1_driver/ir_opt_const_arr_rodata.zed:10`
- **Observation:**
  - In `grammar_log_parse`, `local LEVEL_WEIGHT = { 0 -> 1, 1 -> 2, 2 -> 5, 3 -> 13 };` (`grammar_log_parse.zed:11`) is a 4-entry dense constant integer lookup table (C uses `static const int64_t LEVEL_WEIGHT[4]` at `grammar_log_parse.c:14`). Yet `objdump -dr` shows `zed$entry$bench_grammar_log_parse` invokes **`s1_const_cache_get` + `s1_map_index_get`** on every frame, with **28 total `s1_map_set_rc`** relocations across `zed_main`, `bench_grammar_log_parse`, `score_frame`, and `const$LEVEL_WEIGHT`!
  - Similarly, `s0_json_router/zed/main.zed` (`ROUTE_CODE` and `TAG_TABLE`) emits **42 `s1_map_set_rc`** + `s1_const_cache_get` + `s1_map_index_get` inside `zed$entry$run_router`.
- **Recommended Fix:** Lower small dense constant integer/atom-keyed maps (`len <= 32`, contiguous keys `0..k-1` or closed `#atom` enums) directly to static `.rodata` arrays indexed by a single load instruction (eliminating `s1_const_cache_get`, `s1_map_index_get`, `s1_map_set_rc`, and associated `s1_rc_drop` calls).

---

### Finding 7 (Medium-High — Unmerged Multi-Push Byte Builders & Unfiltered Post-Call `g_s1_bigint_active` Guards)

- **Files:**
  - `benchmarks/codec_shootout/zed/w4_json_utf8.zed:105-124` (`escape_json`)
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_push.zed:40-55, 162-215`
  - `zed/backend/x64_full/lower.zed:246-252`
  - `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:36-47`
- **Observation:**
  - `escape_json` (`w4_json_utf8.zed:105-124`) chains up to 6 `.push(...)` calls per branch (`out.push(92).push(117).push(48).push(48)...`), missing single-step linear `.push` matching in `ir_opt_arr_uniq_push.zed:40-55` and emitting **68 `s1_arr_push_rc`** calls (2x unroll × 2x BigInt fast/slow clone).
  - Across all 12 parser modules, `zed/backend/x64_full/lower.zed:246-252` emits **1,671 `g_s1_bigint_active` PC32 guards** (plus **1,449** in `http_arena`), including immediately after pure string/array/RC calls (`s1_str_concat`, `s1_arr_push_rc`, `s1_str_from_codepoint`, `s1_bytes_slice`, `s1_rc_drop_tagged`). Meanwhile, `NON_BI_S1_EXTS` (`ir_opt_bigint_elim_rt_facts.zed:36-47`) omits `s1_str_from_codepoint`, `s1_str_split`, `s1_str_join`, `s1_main_args_get`, `s1_serialize_text`, and `s1_serialize_bytes`, preventing whole-workspace BigInt elimination on every parser benchmark.
- **Recommended Fix:** Coalesce consecutive `.push(v0)...push(vk)` chains on unique flat scalar arrays into one `ensure_cap(out, k)` + `k` stores in `ir_opt_arr_uniq_push.zed`, add the missing pure string/CLI externs to `NON_BI_S1_EXTS`, and skip post-call `g_s1_bigint_active` checks after non-BigInt runtime calls in `zed/backend/x64_full/lower.zed:247`.

---

## 3. XML, TOML, and PEG Parser Coverage Gap & Recommended Parity Benchmarks

Because `ZedPL/zed-benchmarks` (`c026069`) currently lacks XML, TOML, and PEG/packrat parser suites, three key parser stress patterns are untested in CI parity:

| Proposed Suite (`ZedPL/zed-benchmarks`) | Format | C Reference Pattern | Zed Slicing / Builder RC Stress Target |
| :--- | :--- | :--- | :--- |
| `benchmarks/xml_sax_dom_parse/` | XML | Zero-copy tag/attr spans `(const char*, size_t)` + linear entity-unescape buffer (`&amp;`, `&lt;`, `&quot;`, `&#x..;`) | Tests `Bytes.slice` borrow elision on tag/attribute names (Finding 3) + amortized string builder on entity decoding (Finding 5) |
| `benchmarks/toml_config_parse/` | TOML | Single-pass `[section.sub]` header + multiline/escaped string + array/inline-table scanner over stack/arena buffers | Tests `s1_str_concat_n` dotted-key assembly, `Bytes.slice` key lookups, and constant-map/table indexing (Findings 5 & 6) |
| `benchmarks/peg_packrat_parse/` | PEG / Packrat | Recursive-descent PEG with `(rule_id, pos)` memo table over arithmetic + JSON-subset grammar (backtracking + cut) | Tests recursive parser frame RC, memo-table `[int]`/`Map` pressure, and `struct ... grammar` vs. hand-written parity (Findings 4 & 7) |

---

## 4. Prioritized Action Plan

1. **P0 — Fix `ir_opt_borrow_slice` for `load_i64(cand, 16)` (`zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178`):** Eliminates all 4 hot-loop `s1_bytes_slice` + 8 `s1_rc_drop` calls in `json_simd_shootout` and unlocks zero-copy slicing for XML/TOML/JSON key matchers.
2. **P0 — Fix `struct ... grammar` text codec lowering (`zed/selfhost/stage1_driver/lower_grammar_codec_text.zed:31-79, 148-162`):** Remove `#agg` boxing + chained `s1_str_concat` in `serializeText`, and add lazy-slice / SROA field extraction for `parseText` so `codec_grammar_shootout` (`w1_json`, `w2_csv`) stops allocating 3–4 `s1_bytes_slice` + 1 struct box per row.
3. **P0 — Fix C-vs-Zed benchmark parity in `ZedPL/zed-benchmarks`:** Align `json_escape_scan/zed/main.zed:317-318` default `N` (`50000 -> 1000000`) and materialize the byte buffer + EOF `MODE_NUM` flush in `json_parse_stream/zed/main.zed:357-431`.
4. **P1 — String/Bytes builder & word-buffer optimization (`ir_opt_str_bytes_ext.zed`, `ir_opt_words_buf.zed:16`, `ir_opt_arr_uniq_push.zed`):** Add `s1_bytes_from_words` to `is_from_words`, add `s1_str_concat_n` fusion + loop-carried unique-accumulator builder promotion, and coalesce chained `.push()` sequences.
5. **P1 — Dense constant map `.rodata` lowering & `NON_BI_S1_EXTS` completion (`ir_opt_const_arr_rodata.zed`, `ir_opt_bigint_elim_rt_facts.zed:36-47`, `zed/backend/x64_full/lower.zed:246-252`):** Eliminates `s1_map_set_rc`/`s1_const_cache_get` in `grammar_log_parse` and `s0_json_router` and cuts 1,671 post-call `g_s1_bigint_active` guards.
6. **P2 — Add `xml_sax_dom_parse`, `toml_config_parse`, and `peg_packrat_parse` C-vs-Zed parity suites** to `ZedPL/zed-benchmarks`.
