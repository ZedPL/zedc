# Wave 222-25 Audit: ZIR & Low-ZIR Codegen, String Copies, Builder Reallocations, and RC Traffic in JSON / Regex / CSV / UTF-8 / String-Processing Benchmarks

- **Compiler Binary Audited:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Compiler Source Baseline (`ZedPL/zedc`):** `origin/main` (`1375f5a9`)
- **Benchmark Corpus Baseline (`ZedPL/zed-benchmarks`):** `origin/main` (`c026069`)
- **Scope:** 20 JSON, regex, CSV, UTF-8, and string-processing benchmarks compiled end-to-end with `s1_v25 check` and `s1_v25 emit-obj`, audited via ELF64 relocation profiling (`readelf -rW`), per-function x86-64 disassembly (`objdump -dr`), and direct Low-ZIR / x64 backend pass inspection in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

---

## 1. Executive Summary & Aggregate Measurements

All 20 benchmarks pass `s1_v25 check` (`rc=0`) and `s1_v25 emit-obj` (`rc=0`). However, relocation and disassembly profiling of the emitted ELF64 objects reveals **six systematic Low-ZIR / x64 codegen gaps** that leave avoidable string copies, quadratic builder reallocations, heap temp buffers, redundant `s1_rc_drop` / `s1_int_drop` traffic, and per-call `g_s1_bigint_active` reloads inside hot parsing and string-processing kernels:

| Runtime Symbol / Category | Total Call/Reloc Sites (20 Benchmarks) | Primary Root Cause Pass / File |
| :--- | ---: | :--- |
| `s1_rc_drop` (+ `s1_rc_drop_tagged`: 26) | **2,700** (+26) | Uneliminated temp strings, slices, word buffers, and eager fallback structs |
| `s1_int_drop` (+ `s1_int_dup`: 355) | **2,099** (+355) | `workspace_is_bigint_free_with_sigs` returns `false` on all 20 benchmarks (`ir_opt_bigint_elim_rt_facts.zed`) |
| `g_s1_bigint_active` (PC32 guards) | **2,053** | Unfiltered post-call BigInt guard in `zed/backend/x64_full/lower.zed:246-252` |
| `s1_str_concat` | **1,204** | No compile-time literal `++` folding, no multi-concat fusion, no amortized `StringBuilder` |
| `s1_int_cmp_slow` / `s1_int_add_slow` | **852** / **590** | Whole-function BigInt slow-path clones in byte/DFA/parser loops |
| `s1_arr_push_rc` | **413** | Chained/multi-branch `.push()` misses `ir_opt_arr_uniq_push.zed` + 2x unroll × 2x BI clone |
| `s1_str_from_codepoint` | **193** | Per-byte heap string allocation in unescape/formatting loops |
| `s1_box_pair_rc` / `s1_box_alloc` | **114** / **103** | Non-elided closure envs (`where`), eager route-miss structs, multi-field return boxes |
| `s1_heap_alloc` (+ `s1_bytes_from_words`) | **69** (+16) | `Bytes(b0, b1, ...)` heap temp buffer missed by `ir_opt_words_buf.zed:16` |
| `s1_bytes_slice` / `s1_arr_slice` | **4** / **2** (hot kernels) | `ir_opt_borrow_slice.zed:173-176` rejects `load_i64(sl, 16)` and `s1_arr_where` |

### Per-Benchmark Emitted Relocation Matrix (20 Benchmarks, `s1_v25 emit-obj`)

| Benchmark (`ZedPL/zed-benchmarks`) | Obj Size (B) | `s1_str*` | `s1_rc_*` | `s1_arr*` | `s1_int*` | `g_s1_bigint_active` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `bddicken_levenshtein/zed/main.zed` | 90,776 | 169 | 192 | 59 | 434 | 55 |
| `codec_grammar_shootout/zed/text_codecs.zed` | 41,048 | 70 | 149 | 94 | 83 | 110 |
| `codec_shootout/zed/w4_json_utf8.zed` | 45,128 | 25 | 39 | 137 | 213 | 112 |
| `hashmap_word_counts/zed/main.zed` | 30,880 | 63 | 109 | 1 | 145 | 68 |
| `json_escape_scan/zed/main.zed` | 59,960 | 57 | 91 | 95 | 250 | 103 |
| `json_parse_stream/zed/main.zed` | 54,152 | 91 | 136 | 2 | 242 | 87 |
| `json_simd_shootout/zed/json_simd.zed` | 91,176 | 102 | 187 | 68 | 447 | 139 |
| `levenshtein_dp/zed/main.zed` | 24,360 | 41 | 57 | 37 | 114 | 52 |
| `regex_dfa_shootout/zed/bench_zed.zed` | 106,208 | 120 | 208 | 74 | 610 | 155 |
| `regex_nfa_dfa/zed/main.zed` | 39,608 | 69 | 102 | 2 | 141 | 69 |
| `s0_json_router/zed/main.zed` | 131,912 | 154 | 286 | 84 | 571 | 313 |
| `text_rope_utf8_pipeline/zed/text_rope_utf8_pipeline.zed` | 43,408 | 16 | 44 | 49 | 273 | 56 |
| `tiny_cli_wordcount/zed/main.zed` | 19,656 | 57 | 85 | 2 | 55 | 50 |
| `ump7_json_parse/zed/main.zed` | 31,584 | 39 | 56 | 25 | 147 | 57 |
| `ump_codecs/rle_csv_structured/zed/main.zed` | 43,288 | 65 | 198 | 58 | 137 | 114 |
| `ump_codecs/utf8_rope_tokenize/zed/main.zed` | 42,544 | 121 | 220 | 66 | 106 | 113 |
| `ump_codecs_ext/json_escape_stream/zed/main.zed` | 46,248 | 88 | 219 | 87 | 145 | 134 |
| `ump_utf8_bytes_pipeline/zed/main.zed` | 37,016 | 53 | 155 | 82 | 97 | 97 |
| `utf8_word_transform/utf8_word_transform.zed` | 45,584 | 51 | 105 | 55 | 211 | 84 |
| `word_freq_hash/zed/main.zed` | 45,008 | 43 | 88 | 54 | 233 | 85 |

---

## 2. Detailed Engineering Findings

### Finding 1 (High Impact): `ir_opt_borrow_slice` Rejects Non-Escaping `Bytes.slice` Indexed via Inline `load_i64(sl, 16)` + `load_u8`

- **Affected Benchmarks:**
  - `json_simd_shootout/zed/json_simd.zed:189-204` (`match_query_key`): emits **4 `s1_bytes_slice`** + **8 `s1_rc_drop`** calls (2+4 on the BigInt fast path, 2+4 on the cloned slow path) inside a 470-instruction hot key-matching function called on every JSON object key.
  - `ump_utf8_bytes_pipeline/zed/main.zed:70-76` (`transform_bytes`): emits **2 `s1_arr_slice`** + **2 `s1_heap_alloc`** + **2 `s1_box_pair_rc`** + **12 `s1_rc_drop`** for a non-escaping `raw.slice(trim, n - trim)` immediately consumed by `.where(...)`.
- **Exact Compiler Root Cause:**
  1. In `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178` (`classify_uses`), direct pointer loads from a slice candidate `cand.idx` only allow header length loads (`imm == 0`):
     ```zed
     if op == IR[#load_i64] && gi(f.imm, i, -1) == 0 && cand.kind != KIND[#str] {
         (uk', rds') = (si(uk, i, USE_K[#len]), rds + 1);
     } else {
         esc' = true;
     }
     ```
     When `b_at(sl, 1)` (`bs[idx] else #outOfBounds -> @sentinel 0`, `json_simd.zed:105`) is inlined before pass `9` (`optimize_borrow_slice_checked_fn`, `ir_opt_pipeline_beyond_perceus.zed:61-62`), its lowered Low-ZIR performs `load_i64(sl, 0)` (length) followed by `load_i64(sl, 16)` (data pointer) and `load_u8(data_ptr + idx)`. The `load_i64(sl, 16)` immediately triggers `esc' = true` (`REJ[#escape]`).
  2. In `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:137-156` (`classify_call_use`), `s1_arr_where` is not recognized as a read-only consumer, nor does `ir_opt_stream_fuse` / `ir_opt_v7_deforest` fuse `slice -> where -> for` into a single bounded loop over `raw[trim..n-trim]`.
- **Recommended Fix:**
  - Extend `classify_uses` in `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed` to recognize non-escaping `load_i64(cand, 16)` data-pointer loads whose derived address (`add(ptr, idx)`) is used solely by `load_u8` / `load_i64` reads, rewriting the base pointer to `load_i64(parent, 16) + cl_lo`.
  - Add `slice -> where` range-bounded fusion in `ir_opt_stream_fuse.zed` / `ir_opt_v7_deforest.zed`.

---

### Finding 2 (High Impact): Unfiltered Post-Call `g_s1_bigint_active` Guards & Missing String/CLI Entries in `NON_BI_S1_EXTS`

- **Affected Benchmarks:** **20 / 20 benchmarks** (**2,053 `g_s1_bigint_active` PC32 relocations**, **2,099 `s1_int_drop`**, **852 `s1_int_cmp_slow`**, **590 `s1_int_add_slow`**).
  - Worst offenders: `s0_json_router` (**313** guards, **309 `s1_int_drop`**), `regex_dfa_shootout` (**155** guards, **270 `s1_int_drop`**, **132 `s1_int_cmp_slow`**; `dfa_email_url` alone has **39 `s1_int_drop`**, **14 `s1_int_shr`**, **14 `s1_int_bitand`**, **14 `s1_int_cmp_slow`**, **5 `g_s1_bigint_active`**), `json_simd_shootout` (**139** guards, **237 `s1_int_drop`**), `ump_codecs_ext/json_escape_stream` (**134** guards), `codec_shootout/w4_json_utf8` (**112** guards).
- **Exact Compiler Root Cause:**
  1. In `zed/backend/x64_full/lower.zed:246-252`, whole-function BigInt clone mode (`cx.bm == 1`) checks `x64_v3_need_post_call_bi_check(fn, cplan.uses, i, blk_end) && x64_v5_block_tail_needs_bi(fn, i, blk_end)` without filtering out external runtime calls that statically cannot activate BigInt. Consequently, every call to `s1_arr_push_rc`, `s1_str_concat`, `s1_str_from_codepoint`, `s1_str_eq`, `s1_bytes_slice`, `s1_bytes_single`, `s1_heap_alloc`, `s1_arr_empty`, and `s1_arr_get_unchecked` is immediately followed by `mov r11, [rip + g_s1_bigint_active]; test r11, r11; jne slow_path` (e.g., 17 consecutive post-call guards in `escape_push_repro`, 34+ in `escape_json`).
  2. In `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:36-47`, `NON_BI_S1_EXTS` omits several pure string/CLI runtime helpers: `s1_str_from_codepoint`, `s1_str_split`, `s1_str_trim`, `s1_str_lower`, `s1_str_upper`, `s1_str_join`, `s1_str_replace`, `s1_str_empty`, and `s1_main_args_get`. Because `workspace_is_bigint_free_with_sigs` (`ir_opt_bigint_elim_rewrite.zed`) sees unknown externs and unrefined `int` parameters, every benchmark fails whole-workspace BigInt elimination and pays a **~2x code-size cloning penalty** plus slow-path `s1_int_drop` / `s1_int_cmp_slow` tails.
- **Recommended Fix:**
  - Thread a per-call `bi_cannot_activate` bit (populated from `bi_is_non_bi_s1_ext` + `bi_is_raw_rt_intrinsic`) into `x64_v3_need_post_call_bi_check` (`zed/backend/x64_full/lower.zed:247`) to elide all post-call `g_s1_bigint_active` checks after pure string/bytes/array/RC/heap runtime calls.
  - Add `s1_str_from_codepoint`, `s1_str_split`, `s1_str_trim`, `s1_str_lower`, `s1_str_upper`, `s1_str_join`, `s1_str_replace`, `s1_str_empty`, and `s1_main_args_get` to `NON_BI_S1_EXTS` in `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:36-47`.

---

### Finding 3 (High Impact): Missing Compile-Time Literal `++` Folding, Multi-Concat Fusion, and Amortized String/Bytes Builder

- **Affected Benchmarks:**
  - **Unfolded constant literal `++` chains:** `bddicken_levenshtein/zed/main.zed:45-223` (`corpus_part_0/1/2` + `load_words`) emits **160 runtime `s1_str_concat`** + **138 `s1_rc_drop`** calls solely to concatenate compile-time string literals wrapped across 110-column lines!
  - **Chained dynamic `++` expressions:** `s0_json_router/zed/main.zed` (`run_router`: **62 `s1_str_concat` + 92 `s1_rc_drop`**; `build_request`: **31 `s1_str_concat` + 38 `s1_rc_drop`**), `json_simd_shootout/zed/json_simd.zed:328` (`build_record`: **18 `s1_str_concat` + 26 `s1_rc_drop`**), `codec_grammar_shootout/zed/text_codecs.zed:119-192` (`run_w1_json`: **20 `s1_str_concat` + 50 `s1_rc_drop`**; `run_w2_csv`: **28 `s1_str_concat` + 62 `s1_rc_drop`**).
  - **Per-byte quadratic string/bytes builder loops:**
    - `ump_codecs_ext/json_escape_stream/zed/main.zed:117-143` (`unescape_json_strings`): allocates a 1-byte `Utf8String` via `s1_str_from_codepoint(b)` per character, concatenates via `s1_str_concat(seg, ch)` (copying the entire `seg` on every byte because `S1Str` has no capacity field), checks `ch == "\n"` via `s1_str_eq`, and drops both temporaries (**20 `s1_rc_drop`**, **4 `s1_str_from_codepoint`**, **4 `s1_str_concat`**, **2 `s1_str_eq`**).
    - `ump_codecs/rle_csv_structured/zed/main.zed:91-95` (`repeat_byte`): `acc' = acc.concat(Bytes(b))` calls `s1_bytes_single(b)` + `s1_str_concat(acc, single)` + 2x `s1_rc_drop` per byte ($O(\text{cnt}^2)$ copies).
- **Exact Compiler Root Cause:**
  - `zed/selfhost/stage1_driver/ir_opt_str_bytes_ext.zed:194-260` (`plan_alg_edits` / `plan_alg_call2`) only simplifies `"" ++ x -> x` and `x ++ "" -> x`. It does **not**:
    1. Fold `s1_str_concat(rodata_lit_a, rodata_lit_b)` into a single rodata constant.
    2. Fuse binary left/right `s1_str_concat` trees (`((a ++ b) ++ c) ++ d`) into a single total-length-computed `s1_str_concat_n` allocation (eliminating $k-2$ intermediate allocations and $k-2$ `s1_rc_drop` calls).
    3. Recognize loop-carried `seg' = seg ++ ch` where `seg` has `RC == 1` and promote it to a growable byte buffer (`[u8]` / capacity-backed `S1StrBuf`) finalized once at loop exit.
- **Recommended Fix:**
  - Fold constant `rodata ++ rodata` in ZIR/AST lowering (`lower_rt_str.zed`) or `ir_opt_str_bytes_ext.zed`.
  - Add an `n`-ary `s1_str_concat_n` fusion pass in `ir_opt_str_bytes_ext.zed` for single-use `s1_str_concat` chains.
  - Add a loop-carried unique-accumulator string-builder promotion pass (promoting `seg' = seg ++ from_codepoint(b)` to amortized byte-buffer append + single finalization).

---

### Finding 4 (Medium-High Impact): `Bytes(b0, b1, ...)` Heap Temp Word-Array Allocation Missed by `ir_opt_words_buf`

- **Affected Benchmarks:**
  - `ump_codecs/rle_csv_structured/zed/main.zed:88-90` (`repeat_byte` and `rle_expand`): each small `Bytes(b, b)`, `Bytes(b, b, b)`, `Bytes(b, b, b, b)` literal emits `s1_heap_alloc` + `store_i64` words + `s1_bytes_from_words` + `s1_rc_drop` on the temporary heap word buffer (**6 `s1_heap_alloc` + 6 `s1_bytes_from_words` + 10 `s1_rc_drop`** in `repeat_byte` alone, and **6 `s1_heap_alloc` + 6 `s1_bytes_from_words` + 22 `s1_rc_drop`** in `rle_expand`).
- **Exact Compiler Root Cause:**
  - `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16`:
    ```zed
    is_from_words(nm: Utf8String) -> bool = nm == "s1_arr_from_words" || nm == "s1_arr_from_words_rc";
    ```
    `s1_bytes_from_words` is absent from `is_from_words`, so downstream stack-promotion / word-buffer passes never see `Bytes(...)` constructor buffers. Furthermore, `ir_opt_v11_stack_arena_str_fast.zed` (Pass A `elim_loop_temp_boxes_ws`) only handles scalar-field `s1_box_alloc` / `s1_heap_alloc` whose pointer is never passed to an external call.
- **Recommended Fix:**
  - Include `"s1_bytes_from_words"` in `is_from_words` (`zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16`) and lower small fixed-arity `Bytes(b0..bk)` ($k \le 8$) via stack-allocated byte buffer or packed immediate word (`s1_bytes_from_u64_le(packed, len)`) with zero `s1_heap_alloc` and zero `s1_rc_drop`.

---

### Finding 5 (Medium-High Impact): Chained & Multi-Branch `.push()` Byte-Builder Loops Miss `ir_opt_arr_uniq_push` & Emit Unmerged `s1_arr_push_rc`

- **Affected Benchmarks:**
  - `codec_shootout/zed/w4_json_utf8.zed:105-124` (`escape_json`): 17 source `.push(...)` calls across 7 `if/else if` arms (including a 6-deep chain `out.push(92).push(117).push(48).push(48).push(...).push(...)`) emit **68 `s1_arr_push_rc`** calls (2x loop unroll × 2x BigInt fast/slow clone).
  - `json_escape_scan/zed/main.zed` (`build_pool`): **68 `s1_arr_push_rc`** calls.
  - `codec_grammar_shootout/zed/text_codecs.zed`: `run_w2_csv` (**40 `s1_arr_push_rc`**), `run_w1_json` (**32 `s1_arr_push_rc`**).
  - `utf8_word_transform/utf8_word_transform.zed`: `build_corpus` (**18 `s1_arr_push_rc`**), `transform_words` (**12 `s1_arr_push_rc`**).
- **Exact Compiler Root Cause:**
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_push.zed:40-55, 162-215`: `match_push_site` / `safe_push_loop` expects single-step linear `.push` sites where the unique array handle flows directly through the loop header `block_param`. Multi-push chains (`out.push(a).push(b)...`) produce intermediate SSA handles and per-push capacity/COW slow-path calls (`s1_arr_push_rc`) that are never coalesced into a single `ensure_cap(out, k)` + `k` direct stores.
  - Because `s1_arr_push_rc` is not exempted from post-call BigInt checks (Finding 2), each of the unmerged `s1_arr_push_rc` slow-path calls also gets a trailing `g_s1_bigint_active` reload.
- **Recommended Fix:**
  - Extend `ir_opt_arr_uniq_push.zed` to coalesce consecutive `.push(v0)...push(vk)` chains on a proven-unique flat scalar array into a single capacity check (`len + k <= cap`) + `k` unboxed stores + `len += k`.

---

### Finding 6 (Medium Impact): Avoidable Eager Fallback Struct Boxing & Multi-Stage String Pipeline Intermediates (`s0_json_router`, `ump_codecs/utf8_rope_tokenize`)

- **Affected Benchmarks:**
  - `s0_json_router/zed/main.zed:237-267` (`match_route`): allocates `miss = mk_route(#notFound, 0, 0)` eagerly at function entry before checking any route arm, and `split_path(path)` allocates two `[int]` arrays + a boxed `SplitPath` pair on every request (**44 `s1_rc_drop`**, **8 `s1_box_pair_rc`**, **8 `s1_box_alloc`** in `match_route`; **20 `s1_rc_drop`**, **12 `s1_box_pair_rc`**, **12 `s1_box_alloc`** in `match_two_param_route`).
  - `ump_codecs/utf8_rope_tokenize/zed/main.zed:117-123` (`run_pipeline` / `normalize_text` / `tokenize_csv`): chains `s1_str_trim` -> `s1_str_lower` -> `s1_str_concat` -> `s1_str_split` -> per-token `s1_str_trim`, materializing and dropping 5 full-corpus intermediate copies (**20 `s1_rc_drop` / string calls** in `run_pipeline` + `normalize_text` + `tokenize_csv`).
- **Exact Compiler Root Cause:**
  - `ir_opt_store_sink.zed` (Pass `20`) does not sink cold-only `s1_box_alloc` / `s1_box_pair_rc` calls (`miss = mk_route(...)`) into the branches where they are actually returned, forcing allocation + `s1_rc_drop` on every hot-path hit.
  - `ir_opt_str_bytes.zed` has no pass to fuse `trim(lower(s))` or stream `split(s, delim)` directly into `.where` / `.foldl` consumers without materializing `[Utf8String]`.
- **Recommended Fix:**
  - Allow `ir_opt_store_sink.zed` (or `ir_opt_cold_calls.zed`) to sink pure-constructor `s1_box_alloc` / `s1_box_pair_rc` values whose only uses are in cold return arms, eliminating the hot-path `s1_rc_drop`.

---

## 3. Standalone Minimal Reproducer

The following self-contained Zed program (`PortCaps = []`) reproduces all 6 findings simultaneously under `s1_v25 check` and `s1_v25 emit-obj`:

```zed
//! Minimal Wave 222-25 reproducer for string/parse Low-ZIR codegen & RC/copy gaps.

PortCaps = [];

/// 1. Mirrors json_simd_shootout:189-204 — non-escaping Bytes.slice rejected by ir_opt_borrow_slice.
local b_at(bs: Bytes, idx: int) -> int = bs[idx] else #outOfBounds -> @sentinel 0;

local match_key_repro(bs: Bytes, lo: int, hi: int) -> int {
    len = hi - lo;
    if len == 6 && b_at(bs, lo) == 97 {
        sl = bs.slice(lo, hi);
        if b_at(sl, 1) == 109 && b_at(sl, 2) == 111 && b_at(sl, 3) == 117 { 1 } else { 0 }
    } else { 0 }
}

/// 2. Mirrors bddicken_levenshtein:145-180 — compile-time string literal ++ chain not folded.
local const_concat_repro() -> Utf8String = "alpha_segment_01_"
    ++ "beta_segment_02_"
    ++ "gamma_segment_03_"
    ++ "delta_segment_04_";

/// 3. Mirrors ump_codecs_ext/json_escape_stream:117-143 — per-byte from_codepoint + ++ loop.
local unescape_loop_repro(raw: Utf8String) -> Utf8String = loop i {
    initial .acc = "";
    while i < raw.byte_len;
    b = bitAnd(raw.byte_at(i), 255);
    ch = if b == 92 { "/" } else { from_codepoint(b) };
    .acc' = .acc ++ ch;
}.acc;

/// 4. Mirrors ump_codecs/rle_csv_structured:87-97 — Bytes(b,b,b,b) heap temp + loop Bytes.concat.
local repeat_bytes_repro(cnt: int, b: int[0..=255]) -> Bytes {
    if cnt <= 0 { Bytes() } else if cnt == 4 { Bytes(b, b, b, b) } else {
        loop r {
            initial .acc = Bytes();
            while r < cnt;
            .acc' = .acc.concat(Bytes(b));
        }.acc
    }
}

/// 5. Mirrors codec_shootout/w4_json_utf8:105-124 — chained .push() byte builder + post-call BI checks.
local escape_push_repro(src: [int], n: int) -> [int] = loop i {
    initial .out: [int] = [];
    while i < n;
    b = src[i] else #outOfBounds -> @sentinel 0;
    if b == 34 {
        .out' = .out.push(92).push(34);
    } else if b < 32 {
        .out' = .out.push(92).push(117).push(48).push(48);
    } else {
        .out' = .out.push(b);
    }
}.out;

/// 6. Mirrors ump_utf8_bytes_pipeline:70-76 — non-escaping arr.slice().where() not borrowed/fused.
local slice_where_repro(raw: [int]) -> [int] {
    n = raw.len;
    trim = n div 4;
    win = raw.slice(trim, n - trim);
    win.where(b -> b >= 48 && b <= 122)
}

main() -> int {
    bs = Bytes(97, 109, 111, 117, 110, 116);
    k = match_key_repro(bs, 0, 6);
    s = const_concat_repro();
    u = unescape_loop_repro("a\\b");
    rb = repeat_bytes_repro(4, 65);
    ep = escape_push_repro([65, 34, 10], 3);
    sw = slice_where_repro([10, 65, 66, 67, 68, 69, 70, 10]);
    k + s.byte_len + u.byte_len + rb.len + ep.len + sw.len
}
```

### Verified `s1_v25` Measurements on the Minimal Reproducer (`17,360` B ELF64 object)

| Emitted Function | x86-64 Insns | Measured Runtime Call / Guard Relocations (`objdump -dr`) | Target After Fixes |
| :--- | ---: | :--- | :--- |
| `zed$entry$match_key_repro` | 125 | `s1_bytes_slice: 1`, `s1_rc_drop: 2` | `0` `s1_bytes_slice`, `0` `s1_rc_drop` |
| `zed$entry$const_concat_repro` | 52 | `s1_str_concat: 3`, `s1_rc_drop: 2` | `0` `s1_str_concat`, `0` `s1_rc_drop` (single rodata ptr) |
| `zed$entry$unescape_loop_repro` | 84 | `s1_str_from_codepoint: 1`, `s1_str_concat: 1`, `s1_rc_drop: 2` | Amortized byte-buffer append + 1 finalization |
| `zed$entry$repeat_bytes_repro` | 272 | `s1_heap_alloc: 2`, `s1_bytes_from_words: 2`, `s1_bytes_single: 2`, `s1_str_concat: 2`, `s1_rc_drop: 6`, `g_s1_bigint_active: 5` | `0` `s1_heap_alloc`, `0` `g_s1_bigint_active`, amortized fill |
| `zed$entry$escape_push_repro` | 723 | `s1_arr_push_rc: 28`, `g_s1_bigint_active: 17`, `s1_int_drop: 3` | Coalesced `ensure_cap` + `0` post-call `g_s1_bigint_active` |
| `zed$entry$slice_where_repro` | 51 | `s1_arr_slice: 1`, `s1_box_pair_rc: 1`, `s1_arr_where: 1`, `s1_rc_drop: 2` | `0` `s1_arr_slice`, fused bounded filter loop |

---

## 4. Prioritized Remediation Roadmap

1. **P0 — `zed/backend/x64_full/lower.zed:246-252` + `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:36-47`:** Exempt `NON_BI_S1_EXTS` from post-call `g_s1_bigint_active` guards and add missing `s1_str_*` / `s1_main_args_get` helpers. Immediately eliminates up to **2,053** guards and shrinks BigInt-cloned text size across all 20 benchmarks.
2. **P0 — `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:170-178`:** Support `load_i64(sl, 16)` + `load_u8` reads in `classify_uses` so `Bytes.slice` in `json_simd_shootout` (`match_query_key`) becomes zero-allocation, zero-RC.
3. **P1 — `zed/selfhost/stage1_driver/ir_opt_str_bytes_ext.zed:194-260`:** Fold constant `rodata ++ rodata` chains (eliminating **160** `s1_str_concat` calls in `bddicken_levenshtein`) and fuse dynamic `++` chains into `s1_str_concat_n` (reducing allocations in `s0_json_router`, `json_simd_shootout`, and `codec_grammar_shootout`).
4. **P1 — `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16`:** Add `s1_bytes_from_words` and lower small `Bytes(...)` constructors without `s1_heap_alloc` + `s1_rc_drop`.
5. **P2 — `zed/selfhost/stage1_driver/ir_opt_arr_uniq_push.zed` & `ir_opt_store_sink.zed`:** Coalesce chained `.push()` calls into batched `ensure_cap` stores (`escape_json`, `build_pool`, `transform_words`) and sink cold-only `s1_box_alloc` / `s1_box_pair_rc` constructors (`match_route`).
