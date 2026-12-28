# Wave 224-16 Audit: Bioinformatics Benchmarks (FASTA, k-Nucleotide, Revcomp, Smith-Waterman, BWT-FM) — UTF-8/Byte-Slice RC & C Parity

- **Compiler Binary Audited:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Compiler Source Baseline (`ZedPL/zedc`):** `origin/main` (`27b40723`)
- **Benchmark Corpus Baseline (`ZedPL/zed-benchmarks`):** `origin/main` (`c026069`)
- **Scope:** 20 benchmarks compiled end-to-end with `s1_v25 check` and `s1_v25 emit-obj`, statically linked pure-RT (`ld.lld -static -nostdlib`, zero C shim), verified for bit-exact C99/C11 parity (`gcc -std=gnu11 -O3 -march=native -ffp-contract=off -pthread -lm`) and zero live RC leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, then audited via ELF64 relocation profiling (`readelf -rW`), per-function x86-64 disassembly (`objdump -dr`), and direct Low-ZIR / x64 backend pass inspection in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

## 1. Repository Layout & Corpus Coverage Finding

None of the five named bioinformatics families (`fasta`, `k_nucleotide`, `revcomp`, `smith_waterman`, `bwt_fm_index`) are currently mirrored in `ZedPL/zed-benchmarks` (`c026069`). Instead:

- **17 bioinformatics C-vs-Zed benchmarks** reside in `ZedPL/zedc/benchmarks/c_vs_zed/`:
  - Core shootout trio: `fasta/`, `k_nucleotide/`, `revcomp/`
  - Smith-Waterman family (7): `smith_waterman/`, `bio/smith_waterman_banded.*`, `bio_smith_waterman_banded_align/`, `bio_smith_waterman_banded_simd/`, `bio_smith_waterman_dp/`, `bio_myers_banded_sw_align/`, and hybrid `genome_smith_waterman_fm/`
  - BWT-FM index family (7): `bwt_fm_index/`, `bio/bwt_fm_index_search.*`, `bio_bwa_fm_align/`, `bio_bwt_fm_index_align/`, `bio_fm_index_bwt_count/`, `bio_sais_bwt_fm_search/`, `bio_sais_suffix_bwt/`
- **3 bio-adjacent sequence / UTF-8 byte-slice benchmarks** reside in `ZedPL/zed-benchmarks/benchmarks/` and are included for UTF-8/byte-slice RC cross-checking: `wavefront_dp_lcs/`, `ump_utf8_bytes_pipeline/`, and `utf8_word_transform/`.

All **20 / 20** benchmarks pass `s1_v25 check` (`rc=0`), `s1_v25 emit-obj` (`rc=0`), pure-RT static linking, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=0`, `0` live leaks), and **20 / 20 bit-exact C-vs-Zed stdout parity** (including 4-thread parity for `fasta`, `k_nucleotide`, and `revcomp`).

## 2. Executive Summary & Aggregate Measurements

Despite 100% functional and leak-free parity, live timing and ELF64 relocation profiling uncover **six concrete C-vs-Zed parity, RC/COW, and UTF-8/byte-slice codegen gaps**, including a **proven 24.67x COW regression** in `bio_bwa_fm_align` (`40.39x` slower than C):

| Runtime Symbol / Category | Total Reloc Sites (20 Benches) | Primary Root Cause Pass / File |
| :--- | ---: | :--- |
| `s1_int_drop` (+ `s1_int_dup`: 818) | **5,641** (+818) | Whole-workspace BigInt elim fails on 20/20 (`ir_opt_bigint_elim_rt_facts.zed:35-45`) |
| `g_s1_bigint_active` (PC32 guards) | **3,430** | Unfiltered post-call BigInt guard (`zed/backend/x64_full/lower.zed:246-252`) |
| `s1_rc_drop` | **2,642** | Temp strings, struct boxes, word buffers, and non-elided slices |
| `s1_int_*_slow` (`add`/`cmp`/`sub`/`mul`/`mod`) | **2,512** | Whole-function BigInt clones even on `i64` workers (`fasta`, `k_nucleotide`, `revcomp`) |
| `s1_int_bit*` / `s1_int_shr` (`and`/`shr`/`xor`/`or`) | **1,622** | Out-of-line bitwise calls in Myers/FNV/PRNG (`lower_builtins_ext.zed:336-355`) |
| `s1_arr_get_checked` (vs `unchecked`: 118) | **1,342** | Dominated `gi(a, i)` bounds guards still lower to checked runtime calls |
| `s1_str_concat` (+ `s1_str_from_codepoint`: 37) | **1,098** (+37) | Unfused `++` chains and per-nibble `u32_hex` loops (`ir_opt_str_bytes_ext.zed`) |
| `s1_arr_set_checked_rc` | **907** | RC-element array writes + `rc == 2` COW clones on struct-held buffers (`SwWork`) |
| `s1_heap_alloc` + `s1_arr_from_words_rc` | **406** + **406** | 1:1 heap word-buffer allocs for small constant/lookup arrays (`ir_opt_words_buf.zed:16`) |
| `s1_bytes_*` | **0** | All 17 bio benches use `[int]` (8 B/base) or raw `__rt_load_u8`; zero `Bytes` usage |

### Per-Benchmark C-vs-Zed Parity, Live Timing & Relocation Matrix (20 Benchmarks)

| Benchmark | Repo | Parity (RC=0) | C (ms) | Zed (ms) | Zed/C | Obj (B) | `s1_arr*` | `s1_rc*` | `s1_int*` | `bi_g` |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fasta` (1T / 4T) | `zedc` | EXACT | 144.0 | 178.5 | 1.24x | 30,576 | 0 | 28 | 146 | 48 |
| `k_nucleotide` (1T / 4T) | `zedc` | EXACT | 80.3 | 109.2 | 1.36x | 31,504 | 0 | 64 | 162 | 48 |
| `revcomp` (1T / 4T) | `zedc` | EXACT | 137.7 | 206.4 | 1.50x | 34,136 | 0 | 28 | 142 | 37 |
| `smith_waterman` | `zedc` | EXACT | 2.9 | 5.0 | 1.71x | 111,344 | 97 | 188 | 530 | 152 |
| `bio/smith_waterman_banded` | `zedc` | EXACT | 152.0 | 487.2 | 3.20x | 113,728 | 114 | 137 | 500 | 134 |
| `bio_smith_waterman_banded_align` | `zedc` | EXACT | 21.1 | 54.5 | 2.59x | 128,176 | 112 | 109 | 791 | 128 |
| `bio_smith_waterman_banded_simd` | `zedc` | EXACT | 109.4 | 407.2 | 3.72x | 111,264 | 120 | 113 | 435 | 100 |
| `bio_smith_waterman_dp` | `zedc` | EXACT | 39.5 | 109.6 | 2.78x | 84,480 | 84 | 150 | 398 | 124 |
| `bio_myers_banded_sw_align` | `zedc` | EXACT | 92.2 | 368.7 | 4.00x | 214,608 | 203 | 173 | 1,260 | 212 |
| `genome_smith_waterman_fm` | `zedc` | EXACT | 16.0 | 78.1 | 4.88x | 155,640 | 247 | 141 | 719 | 209 |
| `bwt_fm_index` | `zedc` | EXACT | 3.6 | 9.5 | 2.64x | 135,256 | 243 | 135 | 575 | 208 |
| `bio/bwt_fm_index_search` | `zedc` | EXACT | 60.5 | 370.0 | 6.11x | 157,192 | 312 | 179 | 653 | 262 |
| `bio_bwa_fm_align` | `zedc` | EXACT | 8.5 | 343.8 | **40.39x** | 154,616 | 252 | 204 | 679 | 233 |
| `bio_bwt_fm_index_align` | `zedc` | EXACT | 25.6 | 99.2 | 3.88x | 160,736 | 265 | 145 | 797 | 233 |
| `bio_fm_index_bwt_count` | `zedc` | EXACT | 112.9 | 246.0 | 2.18x | 141,552 | 212 | 201 | 641 | 343 |
| `bio_sais_bwt_fm_search` | `zedc` | EXACT | 31.3 | 118.1 | 3.78x | 165,592 | 258 | 156 | 875 | 419 |
| `bio_sais_suffix_bwt` | `zedc` | EXACT | 26.4 | 96.5 | 3.66x | 232,696 | 392 | 170 | 1,273 | 303 |
| `wavefront_dp_lcs` | `zed-benchmarks` | EXACT | 3.0 | 4.1 | 1.37x | 28,352 | 42 | 61 | 115 | 56 |
| `ump_utf8_bytes_pipeline` | `zed-benchmarks` | EXACT | 0.8 | 2.6 | 3.09x | 37,016 | 82 | 155 | 97 | 97 |
| `utf8_word_transform` | `zed-benchmarks` | EXACT | 1.9 | 1.7 | 0.86x | 45,584 | 55 | 105 | 211 | 84 |

## 3. Detailed Engineering Findings

### Finding 1 (Critical — 24.67x Proven Regression): Struct-Field RC Aliasing Triggers Per-Row Full-Array COW Clones (`rc == 2`)

- **Affected Benchmarks:**
  - `benchmarks/c_vs_zed/bio_bwa_fm_align/bio_bwa_fm_align.zed:263-303` (`sw_row`, **40.39x slower than C**): `sw_row` accepts a boxed `w: SwWork` (`hp`, `hc`, `fp`, `fc`, `tb`), extracts three mutable buffers into the loop (`initial .hc = w.hc; initial .fc = w.fc; initial .tb = w.tb;` at lines 271–273), and reads `w.hp` and `w.fp` at line 302 to construct the swapped return struct:
    ```zed
    r = loop d {
        initial .hc = w.hc;
        initial .fc = w.fc;
        initial .tb = w.tb;
        ...
        .tb' = si(.tb, roff + d, dir);
    };
    (SwWork(hp: r.hc, hc: w.hp, fp: r.fc, fc: w.fp, tb: r.tb), (r.bsc, r.bi, r.bd))
    ```
    Because `w` remains live across the loop to supply `w.hp` and `w.fp` at line 302, the parent struct box still holds references to `w.hc`, `w.fc`, and `w.tb` (`2,400` elements = `19.2 KB`). Consequently, `tb` enters every row with **`rc == 2`**, forcing `si(tb, roff + d, dir)` -> `s1_arr_set_checked_rc` to perform a full 19.2 KB copy-on-write clone on `d == 0` of **every single row of every alignment** (~96,000 clones / ~1.84 GB copied), contradicting the module header claim of *"zero-alloc Perceus `rc == 1` buffer reuse"* (line 6).
  - Controlled A/B verification: unpacking `SwWork` into 5 separate array parameters (`hp`, `hc0`, `fp`, `fc0`, `tb0`) before `sw_row` dropped wall time from **`706.8 ms` -> `28.6 ms` (24.67x speedup)** with bit-exact stdout parity.
  - Related struct-field aliasing sites: `benchmarks/c_vs_zed/bio/smith_waterman_banded.zed:636-645` (`sw_banded_dp` extracting `bufs.hc`, `bufs.fc`, `bufs.tb` from `bufs: DpBufs`; `3.20x` vs C) and `benchmarks/c_vs_zed/bio/bwt_fm_index_search.zed:349-354` (`search_kmer` extracting `work0.suf_lo`, `work0.suf_hi` from `work0: SearchWork`; `6.11x` vs C).
- **Exact Compiler Root Cause:**
  - `s1_v25` does not perform struct-field ownership splitting / eager field extraction prior to Perceus RC insertion. When a uniquely-owned struct (`rc == 1`) has some fields moved into a loop and sibling fields read after the loop, the struct box is not decomposed before the loop, pinning the mutated array fields at `rc == 2`.
- **Recommended Fix:**
  - Add a Low-ZIR struct-unpacking / field-SROA pass ahead of RC insertion so that when a non-escaping struct parameter or local has all uses as field loads (`s1_box_get` / `load_i64`), all fields are loaded once before loops and the struct container is dropped immediately (or recycled via reuse tokens), preserving `rc == 1` uniqueness on mutated buffer fields.

### Finding 2 (High Impact): Checked & RC-Element Array Calls (`1,342` `s1_arr_get_checked`, `907` `s1_arr_set_checked_rc`) Inside Hot DP & Suffix-Array Loops

- **Affected Benchmarks:**
  - `benchmarks/c_vs_zed/bio_sais_suffix_bwt/bio_sais_suffix_bwt.zed` (`3.66x` vs C): `sais` emits **36 `s1_arr_get_checked` + 24 `s1_arr_set_checked_rc`**, `induce_sort` emits **32 + 16**, and `sais_reduce_lms` emits **18 + 14**.
  - `benchmarks/c_vs_zed/bio/bwt_fm_index_search.zed` (`6.11x` vs C): `sa_doubling_step` emits **36 `s1_arr_get_checked` + 24 `s1_arr_set_checked_rc`**, `build_fm` emits **16 + 32**, `build_sa_init` emits **26 + 20**, and `search_kmer` emits **24 `s1_arr_get_checked`**.
  - `benchmarks/c_vs_zed/bwt_fm_index/bwt_fm_index.zed:34-36,100-160` (`2.64x` vs C): `init_sa_rank` emits **24 + 18**, `sa_counting_pass` emits **18 + 16**, and `build_occ_cp` emits **20 `s1_arr_set_checked_rc`**.
  - `benchmarks/c_vs_zed/bio/smith_waterman_banded.zed` (`3.20x` vs C): `dp_row` emits **10 `s1_arr_get_checked` + 16 `s1_arr_set_checked_rc`**; `benchmarks/c_vs_zed/smith_waterman/smith_waterman.zed:52-55` (`fill_dp_row`: **10 + 8**); `benchmarks/c_vs_zed/bio_smith_waterman_banded_simd/bio_smith_waterman_banded_simd.zed` (`3.72x` vs C; `dp_row_e`: **12 `s1_arr_set_checked_rc`**, `dp_row_mf`: **10 `s1_arr_get_checked` + 6 `s1_arr_set_checked_rc`**).
- **Exact Compiler Root Cause:**
  1. Every bioinformatics benchmark guards array accesses through wrapper helpers such as `gi(a, i) = if i >= 0 && i < a.len { a[i] } else { 0 }` and `si(a, i, v) = if i >= 0 && i < a.len { a.set(i, v) } else { a }` (`smith_waterman.zed:52-55`, `bwt_fm_index.zed:34-36`, `bio_bwa_fm_align.zed:30-32`). Even after inlining, the dominating `0 <= i < a.len` branch is not leveraged to strength-reduce `s1_arr_get_checked` to an inline unchecked load (`load_i64(load_i64(a, 16) + i*8)`).
  2. Because whole-workspace BigInt elimination fails (Finding 3), `[int]` elements are conservatively treated as RC-managed values, preventing `ir_opt_arr_uniq_ext.zed:215,325` and `ir_opt_arr_uniq_sink.zed:153` from lowering unique-array writes to raw non-RC `store_i64` instructions.
- **Recommended Fix:**
  - Teach dominating-guard range analysis (`ir_opt_v12_i64_range_narrow_helpers.zed:50-53`) to lower `s1_arr_get_checked(a, i)` dominated by `i >= 0 && i < s1_arr_len(a)` directly to inline `load_i64(data_ptr, i * 8)`.
  - Once BigInt elimination proves `[int]` elements are unboxed scalars, downgrade `s1_arr_set_checked_rc` to non-RC `s1_arr_set` / inline unique-fast-path `store_i64`.

### Finding 3 (High Impact): Whole-Function BigInt Cloning & Unfiltered `g_s1_bigint_active` Guards Persist Even on Explicit `i64` Workers (`fasta`, `k_nucleotide`, `revcomp`)

- **Affected Benchmarks:** **20 / 20 benchmarks** (**5,641 `s1_int_drop`**, **3,430 `g_s1_bigint_active`**, **818 `s1_int_dup`**, **2,512 `s1_int_*_slow`**).
  - Even in `benchmarks/c_vs_zed/fasta/fasta.zed:57-102` (`fasta_worker(sid: i64) -> i64`, `1.24x` vs C), `benchmarks/c_vs_zed/k_nucleotide/k_nucleotide.zed:44-80` (`knuc_worker(sid: i64) -> i64`, `1.36x` vs C), and `benchmarks/c_vs_zed/revcomp/revcomp.zed:61-87` (`revcomp_worker(sid: i64) -> i64`, `1.50x` vs C), disassembly shows BigInt cloning and slow-path tails inside the worker kernels themselves:
    - `zed$entry$fasta_worker` (`1,346` insts): **6 `s1_int_drop`**, **3 `s1_int_mul_slow`**, **2 `g_s1_bigint_active`**, **2 `s1_int_cmp_slow`**, **2 `s1_int_bitand`**, **2 `s1_int_shr`**.
    - `zed$entry$knuc_worker` (`939` insts): **7 `s1_int_drop`**, **3 `s1_int_cmp_slow`**, **3 `s1_int_add_slow`**, **1 `g_s1_bigint_active`**.
    - `zed$entry$revcomp_worker` (`1,072` insts): **3 `s1_int_drop`**, **2 `s1_int_mul_slow`**, **1 `g_s1_bigint_active`**.
  - `zed_main` in `fasta` (`42` `s1_int_drop`, `33` `g_s1_bigint_active`), `k_nucleotide` (`58`, `37`), and `revcomp` (`45`, `24`) is bloated to `2,578–3,711` instructions by whole-function cloning.
- **Exact Compiler Root Cause:**
  1. In `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rt_facts.zed:35-45`, `NON_BI_S1_EXTS` omits `s1_os_getenv`, `s1_main_args_get`, `s1_str_from_codepoint`, and `s1_int_to_dec`, causing whole-workspace BigInt elimination to return `false` for every CLI benchmark.
  2. In `zed/backend/x64_full/lower.zed:246-252`, post-call `g_s1_bigint_active` checks fire unconditionally in clone mode (`cx.bm == 1`) after every external call—including `s1_arr_get_checked`, `s1_arr_set_checked_rc`, `s1_str_concat`, `s1_rc_drop`, and `__rt_load_u64`/`__rt_load_u8`—without consulting `bi_is_non_bi_s1_ext` or `bi_is_raw_rt_intrinsic` (`ir_opt_bigint_elim_rt_facts.zed:52-56`).
  3. Unannotated local integer bindings inside `i64` functions (e.g., `chunk = 200000;` in `fasta.zed:58`, `mask36 = 68719476735;` in `k_nucleotide.zed:51`) default to arbitrary-precision `int` rather than inheriting bounded `i64` representation.
- **Recommended Fix:**
  - Add `s1_os_getenv`, `s1_main_args_get`, and `s1_str_from_codepoint` to `NON_BI_S1_EXTS` (`ir_opt_bigint_elim_rt_facts.zed:35-45`).
  - Gate `x64_v3_need_post_call_bi_check` (`zed/backend/x64_full/lower.zed:247`) on `!bi_is_non_bi_s1_ext(sym) && !bi_is_raw_rt_intrinsic(sym)` to eliminate redundant post-call `g_s1_bigint_active` guards.

### Finding 4 (High Impact): Bit-Parallel Bioinformatics Kernels Emit `1,622` Out-of-Line `s1_int_bit*` / `s1_int_shr` Calls

- **Affected Benchmarks:**
  - `benchmarks/c_vs_zed/bio_myers_banded_sw_align/bio_myers_banded_sw_align.zed:290-301` (`4.00x` vs C): `zed$entry$myers_semiglobal` alone balloons to **8,190 instructions / 580 relocations**, including **258 `s1_int_drop`**, **88 `s1_int_bitor`**, **72 `s1_int_bitand`**, **36 `s1_int_bitxor`**, and **30 `s1_int_shr`**; helper `zed$entry$myers_word` adds **32 `s1_int_drop`**, **15 `s1_int_bitor`**, **12 `s1_int_bitand`**, **6 `s1_int_bitxor`**, and **5 `s1_int_shr`**.
  - `benchmarks/c_vs_zed/bio_sais_suffix_bwt/bio_sais_suffix_bwt.zed` (`3.66x` vs C): `zed$entry$gen_genome` (`4,880` insts) emits **109 `s1_int_drop`**, **62 `s1_int_bitand`**, **42 `s1_int_bitxor`**, **31 `s1_int_shr`**, and **21 `s1_int_bitor`**.
  - `benchmarks/c_vs_zed/smith_waterman/smith_waterman.zed:58-84` (`run_traceback`: **33 `s1_int_bitand` + 19 `s1_int_shr`**; `fnv64_u32_pair`: **8 `s1_int_bitand` + 4 `s1_int_shr` + 2 `s1_int_bitxor`**).
- **Exact Compiler Root Cause:**
  - `zed/selfhost/stage1_driver/lower_builtins_ext.zed:336-355` lowers `bitAnd`/`bitOr`/`bitXor`/`shl`/`shr` on `int` to checked/BigInt-guarded operations, and `zed/selfhost/stage1_driver/ir_opt_v12_i64_range_narrow_helpers.zed:53,62-85` fails to narrow loop-carried split-32 bitvector registers (`U32_MASK = 4294967295`) across multi-word Myers DP and xorshift/FNV loops when any operand flows through a non-narrowed phi or `s1_arr_get_checked` result.
- **Recommended Fix:**
  - Propagate unsigned 32-bit range facts `[0, 2^32 - 1]` through `bitAnd(x, U32_MASK)` and `shr(x, k)` into loop phis in `ir_opt_v12_i64_range_narrow_helpers.zed` so Myers bit-parallel DP and FNV/xorshift kernels compile to native single-cycle `and`/`or`/`xor`/`shr` instructions with zero `s1_int_drop` traffic.

### Finding 5 (High Impact): UTF-8 / Byte-Slice RC Gaps, Raw `S1Str` Pointer Poking, and 8x Sequence-Memory Footprint vs C

- **Affected Benchmarks:**
  1. **Zero `Bytes` / `u8` sequence representation (`0` `s1_bytes_*` relocations across all 20 benchmarks):**
     - All 17 `zedc` bioinformatics benchmarks store DNA/protein sequences in `[int]` (**8 bytes/base**) instead of `Bytes` / `[u8]` (**1 byte/base**). In contrast, C counterparts use `int32_t` (4 B/base in `bio_bwa_fm_align.c:34-37`) or `uint8_t`/`int8_t` (1 B/base), giving Zed a **2x–8x larger memory footprint** and higher L1/L2 cache pressure across SA, BWT, and SW traceback tables.
  2. **Manual `S1Str` layout coupling & raw RC drops in `fasta`, `k_nucleotide`, `revcomp`:**
     - `benchmarks/c_vs_zed/fasta/fasta.zed:18-22,104-126`, `benchmarks/c_vs_zed/k_nucleotide/k_nucleotide.zed:18-22,82-104`, and `benchmarks/c_vs_zed/revcomp/revcomp.zed:18-22,89-111` bypass safe `Utf8String` / `Bytes` APIs in `parse_env_int`, calling `@foreign("c", "s1_os_getenv")`, reading `len = rt_load_u64(p)` and `b = rt_load_u8(p + 8 + i)` (hardcoding the internal `S1Str` byte offset `+8`), and manually calling `_ = rt_rc_drop(p)`. Any future change to `S1Str` header layout or SSO representation will silently corrupt environment parsing in all three benchmarks.
     - Additionally, `fasta.zed:162-188`, `k_nucleotide.zed:144-173`, and `revcomp.zed:147-173` use raw Linux `fork` (`__rt_syscall6(57, ...)`) + `mmap` (`__rt_syscall6(9, ...)`) + `wait4` (`__rt_syscall6(61, ...)`) rather than shared-memory threads (`pthread_create` in `fasta.c:116`, `k_nucleotide.c:89`, `revcomp.c:114`).
  3. **Non-elided byte-slice + `.where` closure allocation in `ZedPL/zed-benchmarks`:**
     - `benchmarks/ump_utf8_bytes_pipeline/zed/main.zed:70-76` (`transform_bytes`, **3.09x slower than C**) executes `raw.slice(trim, n - trim).where(b -> b is int[48..=122])` and emits **2 `s1_arr_slice` + 2 `s1_arr_where` + 2 `s1_box_pair_rc` + 2 `s1_heap_alloc` + 12 `s1_rc_drop`** (fast + BigInt slow clone).
- **Exact Compiler Root Cause:**
  - `zed/selfhost/stage1_driver/ir_opt_borrow_slice.zed:137-154,177-180` rejects `s1_arr_where` as a read-only slice consumer and treats `load_i64(cand, 16)` (data pointer load) as escaping (`esc' = true`), preventing zero-copy slice borrowing and `slice -> where -> for` loop fusion.
- **Recommended Fix:**
  - Extend `classify_call_use` and `classify_uses` in `ir_opt_borrow_slice.zed:130-195` to support `load_i64(cand, 16)` read-only data-pointer indexing and fuse `slice -> where -> for` into a single bounded loop.
  - Provide a zero-overhead `Bytes` / `[u8]` fast path for bioinformatics alphabets and migrate `parse_env_int` in `fasta`/`k_nucleotide`/`revcomp` off raw `p + 8 + i` pointer arithmetic onto safe `Utf8String.bytes()`.

### Finding 6 (Medium Impact): `406` Heap Word-Buffer Allocations (`s1_heap_alloc` + `s1_arr_from_words_rc`) & `1,098` Unfused `s1_str_concat` Calls

- **Affected Benchmarks:**
  - **1:1 `s1_heap_alloc` + `s1_arr_from_words_rc` pairs (406 total):** `bio_myers_banded_sw_align` (**32** pairs in `run_bench`), `smith_waterman` (**14** pairs in `run_benchmark`), `bio_sais_suffix_bwt` (**10** pairs in `build_fm_index`), `bio_bwa_fm_align` (**10** in `build_sa`, **6** in `build_fm`, **2** in `u32_hex`), `bio/bwt_fm_index_search` (**8** in `build_fm`, **6** in `build_sa_init`, **2** in `u32_hex`). Every call to `u32_hex` (`bio_bwa_fm_align.zed:59-66`, `bio/smith_waterman_banded.zed:76`, `bio/bwt_fm_index_search.zed:81`) heap-allocates a 16-element word buffer for `["0", ..., "f"]`, constructs an RC array via `s1_arr_from_words_rc`, and drops it at function exit.
  - **Unfused `s1_str_concat` chains (1,098 total):** Output formatting in `run_bench` / `zed_main` emits 40–82 `s1_str_concat` + 62–142 `s1_rc_drop` calls per benchmark (`bio_myers_banded_sw_align`: 82 `s1_str_concat` / 138 `s1_rc_drop`; `bio_bwa_fm_align`: 74 / 142; `smith_waterman`: 66 / 138; `bio/smith_waterman_banded`: 64 / 124; `bio/bwt_fm_index_search`: 64 / 136).
- **Exact Compiler Root Cause:**
  - Constant string-array literals inside functions (`hx = ["0", ..., "f"]`) are not promoted to immutable rodata by `ir_opt_const_arr_rodata_helpers.zed` when paired with dynamic indexing, and `zed/selfhost/stage1_driver/ir_opt_words_buf.zed:16` only matches `s1_arr_from_words` / `s1_arr_from_words_rc` (omitting `s1_bytes_from_words`).
  - `zed/selfhost/stage1_driver/ir_opt_str_bytes_ext.zed` lacks `n`-ary `s1_str_concat_n` fusion for string-interpolation chains.
- **Recommended Fix:**
  - Promote read-only literal arrays (`hx = ["0", ..., "f"]`) to static rodata, add `s1_bytes_from_words` to `ir_opt_words_buf.zed:16`, and fuse single-use `s1_str_concat` trees into a single `s1_str_concat_n` allocation.

## 4. Prioritized Remediation Roadmap

1. **P0 (24.67x immediate win on `bio_bwa_fm_align`):** Implement struct-field ownership splitting / eager field unpacking before Perceus RC insertion so struct-held scratch buffers (`SwWork`, `DpBufs`, `SearchWork`) preserve `rc == 1` across inner DP/search loops.
2. **P0 (2x–6x win across Smith-Waterman & BWT-FM):** Unblock whole-workspace BigInt elimination (`NON_BI_S1_EXTS` additions + post-call `g_s1_bigint_active` filtering in `zed/backend/x64_full/lower.zed:247`) and lower dominated `gi`/`si` array accesses to unchecked scalar loads/stores.
3. **P1 (3x–4x win on Myers bit-parallel DP & PRNG/FNV kernels):** Propagate 32-bit mask bounds through loop phis in `ir_opt_v12_i64_range_narrow_helpers.zed` to eliminate the 1,622 out-of-line `s1_int_bit*` / `s1_int_shr` calls.
4. **P1 (UTF-8 / byte-slice parity):** Extend `ir_opt_borrow_slice.zed` for `load_i64(cand, 16)` + `s1_arr_where`, mirror the 5 core bioinformatics families into `ZedPL/zed-benchmarks`, and replace raw `S1Str` offset `+8` loads in `fasta`/`k_nucleotide`/`revcomp` with safe `Utf8String.bytes()`.
