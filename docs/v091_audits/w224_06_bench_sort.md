# Wave w224_06 Audit: Quicksort, Mergesort, Radix Sort, and Heapsort Benchmarks (In-Place Perceus Reuse & C Parity)

- **Audit Scope:** `ZedPL/zed-benchmarks` (all 102 directories under `benchmarks/`) + cross-reference against `ZedPL/zedc` (`benchmarks/c_vs_zed/`, `zed/selfhost/stage1_driver/`, `zed/backend/x64_full/`, `zed/prelude/rt_exports_s1_abi/`).
- **Compiler Under Test:** `s1_v25` (`zed-stage1 0.9.0`, pure-Zed x86_64-linux-elf64, `sha256: f4f59a856d799182...`).
- **Base Commits:** `ZedPL/zedc` `origin/main` (`e66c5a81`), `ZedPL/zed-benchmarks` `HEAD` (`c026069c`).
- **Audit Method:** Static source-to-source parity inspection (`.zed` vs `.c`) combined with live `s1_v25 check` and `s1_v25 emit-obj` x86-64 disassembly (`objdump -dr`) of every hot sort, partition, radix, and binary-heap loop, plus controlled `s1_v25` micro-probes for Lomuto quicksort partition and Floyd max-heap sift-down.

---

## 1. Executive Coverage Matrix (`ZedPL/zed-benchmarks` vs `ZedPL/zedc`)

A full scan of all 102 directories in `ZedPL/zed-benchmarks/benchmarks/` shows that **only mergesort has dedicated benchmarks** in `ZedPL/zed-benchmarks`; standalone quicksort, radix sort, and heapsort benchmarks are currently **absent** from `ZedPL/zed-benchmarks` (though adjacent primitives and `zedc/benchmarks/c_vs_zed/` benchmarks exist and were audited in full):

| Algorithm Family | `ZedPL/zed-benchmarks` Coverage | `ZedPL/zedc/benchmarks/c_vs_zed/` Coverage | `s1_v25` Hoisted `RC==1` In-Place Reuse | Primary C-Parity Status |
| :--- | :--- | :--- | :---: | :--- |
| **Mergesort** | `dsa_shootout/zed/mergesort_dijkstra.zed:61-115` (`c/dsa_shootout.c:187-243`); `multicore_scaling_16c/zed/par_mergesort.zed:116-170` (`c/par_mergesort.c:43-79`) | `coreutils_sort_radix_merge/coreutils_sort_radix_merge.zed:373-464` (`.c:386-470`) | **Split:** FAIL in `dsa_shootout` (`.push` per pass); **PASS** in `par_mergesort` (preheader-hoisted `dst` + `&dst[lo]` ptr) | `dsa_shootout` has `O(log^2 N)` reallocs; `par_mergesort` has double `src` loads, BigInt `i+1`/`j+1` checks, and 1-loop branching |
| **Radix Sort** | **GAP (0 standalone benchmarks)** — only 4-level radix heap in `graph_dijkstra/zed/main.zed:92-420` and radix-2 FFT in `fft_radix2/` | `w96_radix_sort_u64/bench.zed:66-116` (`bench.c:46-76`); `coreutils_sort_radix_merge.zed:313-347`; `vulkan_compute_prefix_scan_radix_sort.zed:190-260` | **Partial:** `dst` & `offsets` hoisted in `w96_radix_sort_u64`, but read-only `src` header NOT hoisted; per-pass heap alloc of `counts`/`offsets` | `w96_radix_sort_u64` uses 4xN split-32 arrays + extra `O(N)` gather pass + 16 heap allocs vs C's 2xN `uint64_t` + 0 stack allocs |
| **Heapsort / Binary Heap** | **GAP (0 standalone heapsort)** — binary min-heap `heap_push`/`heap_pop` in `dsa_shootout/zed/mergesort_dijkstra.zed:174-227` and `multicore_scaling_16c/zed/par_dijkstra.zed:123-185` | `w96_dijkstra_binheap/bench.zed:143-180` (`bench.c`); plus `s1_v25` Floyd max-heap probe | **Split:** **PASS** in `w96_dijkstra_binheap` (top-level tuple `if`); **FAIL** in nested-`if` Floyd sift-down probe & `par_dijkstra` 4-write swap | `par_dijkstra` does 4 writes/level instead of hole-sifting; `w96_dijkstra_binheap` emits 20 insns of BigInt checks for `pos * 2 + 1` |
| **Quicksort / Partition** | **GAP (0 standalone quicksort)** — Lomuto partition in `bvh_raytrace/zed/bvh_build.zed:300-315`; `word_freq_hash/c/main.c:184` uses `qsort` while Zed (`word_freq_hash/zed/main.zed:367`) uses top-10 streaming insert | None standalone; audited via `s1_v25` Lomuto partition probe | **PASS (with redundant guards):** `tri_idx` / `a` hoisted to preheader in `bvh_build` and probe, but hoisted `uniq` flag re-tested 3x/iter | Double bounds check & double load on `a[i]` during swap; dead stack spill/reload round-trips |

---

## 2. Empirical `s1_v25` x86-64 Disassembly Summary

All listed benchmarks passed `s1_v25 check` and `s1_v25 emit-obj` cleanly (0 errors). Counts below are measured directly from `objdump -dr` on the emitted ELF64 `.o` files (note: `s1_v25` emits dual-path fast/bigint-slow code gated on `g_s1_bigint_active`, so static relocation counts reflect both paths):

| Benchmark & Function | Static x64 Insns | Inline `RC==1` Checks | Inline `0x4008` Flag Checks | `0x10(%reg)` `data_ptr` Loads | Static Cold/Slow Calls (`PLT32`) | Loop Preheader Hoisting Verdict |
| :--- | ---: | ---: | ---: | ---: | :--- | :--- |
| `dsa_shootout`: `merge_run` | 696 | 8 | 8 | 14 | `8x s1_arr_push_rc`, `8x s1_arr_get_checked` | **NOT hoisted** — per-element `src` + `dst` header/RC/cap checks |
| `dsa_shootout`: `heap_push` | 414 | 6 | 6 | 8 | `4x s1_arr_set_checked_rc`, `2x s1_arr_push_rc` | **NOT hoisted** — per-level `RC==1` + bounds checks |
| `dsa_shootout`: `heap_pop` | 641 | 4 | 4 | 6 | `4x s1_arr_set_checked_rc`, `2x s1_arr_pop_checked` | **NOT hoisted** — unconditional `h[r]` OOB load on every level |
| `par_mergesort`: `merge_run` | 1,201 | 2 | 2 | 4 | `4x s1_arr_set_checked_rc`, `16x s1_arr_get_checked` | **HOISTED** — 0 RC/flag/bounds checks on `dst` in hot loop; `%r13 = &dst[lo]` |
| `par_dijkstra`: `heap_push` | 1,051 | 8 | 8 | 8 | `12x s1_arr_set_checked_rc`, `4x s1_arr_push_rc` | **Degraded** — 2-write swap (`set_int(set_int(...))`) doubles stores |
| `par_dijkstra`: `heap_pop` | 1,615 | 8 | 8 | 8 | `12x s1_arr_set_checked_rc`, `20x s1_arr_get_checked` | **Degraded** — 4 writes/level + `4x s1_box_alloc` |
| `bvh_build`: `partition_tris` | 1,202 | 3 | 1 | 7 | `4x s1_arr_set_checked_rc`, `10x s1_arr_get_checked` | **HOISTED** — `tri_idx` `RC==1` + `&tri_idx[start]` ptr in preheader |
| `w96_radix_sort_u64`: `radix_4passes` | 965 | 4 | 4 | 6 | `8x s1_arr_set_checked_rc`, `8x s1_arr_empty` | **Partial** — `out` & `off` hoisted; read-only `src` NOT hoisted |
| `coreutils_sort_radix_merge`: `radix_sort_numeric` | 2,672 | 2 | 14 | 36 | `16x s1_arr_set_checked_rc`, `24x s1_arr_get_checked` | **Partial** — 14 flag checks & 36 `data_ptr` loads across 3 inner loops |
| `w96_dijkstra_binheap`: `heap_sift_down` | 910 | 8 | 8 | 8 | `8x s1_arr_set_checked_rc`, `8x s1_arr_empty` | **HOISTED** (`h_key`, `h_node` preheader), but 20-insn BigInt `pos*2+1` |
| Probe: `qsort_partition` (Lomuto) | 1,085 | 4 | 4 | 8 | `12x s1_arr_set_checked_rc`, `12x s1_arr_get_checked` | **HOISTED**, but `test %r15, %r15` repeated 3x/iter + double `a[i]` load |
| Probe: `hsort_sift_down` (nested `if`) | 530 | 4 | 4 | 8 | `4x s1_arr_set_checked_rc`, `8x s1_arr_get_checked` | **NOT hoisted** — nested-`if` `a'` blocks `ir_opt_arr_uniq` |

---

## 3. Detailed Concrete Findings (File + Line Numbers & IR/Assembly Root Causes)

### Finding F1 (Critical — Mergesort Allocation & Perceus Reuse): `dsa_shootout` Allocates `O(log^2 N)` Buffers via `.push` Instead of Ping-Pong Reuse

- **Benchmark Files:**
  - Zed: `benchmarks/dsa_shootout/zed/mergesort_dijkstra.zed:61-115` (`merge_run`, `merge_pass`, `mergesort`)
  - C11 baseline: `benchmarks/dsa_shootout/c/dsa_shootout.c:187-243` (`run_mergesort`)
- **Defect:**
  - C11 allocates exactly **2** buffers (`a`, `b`, `dsa_shootout.c:188-189`, `262,144 B` total at `N = 16,384`) and swaps pointers (`src`/`dst`, lines 223-225) with **zero allocations inside the sort loop**.
  - Pure-Zed `merge_pass` (`mergesort_dijkstra.zed:95`) initializes `initial .dst: [int] = [];` on **every pass** (`ceil(log2 N)` passes) and `merge_run` (lines 71, 74, 79, 83) appends via `dst.push(...)`. Each pass triggers `~log2 N` capacity-doubling reallocations (`O(log^2 N)` total reallocations + `O(N log N)` bytes churned instead of `2 * N * 8 B`).
- **Emitted `s1_v25` Assembly Proof (`zed$entry$merge_run`, `0xad0..0xbe2`):**
  - Because `dst` is mutated by `.push` inside a multi-branch loop rather than pre-sized `.set`, `zed/selfhost/stage1_driver/ir_opt_arr_uniq_push.zed` does not hoist `dst`'s uniqueness or capacity checks, and `ir_opt_arr_uniq.zed` does not hoist `src`.
  - Every single element executes: `src != NULL` + `src.len` + `src.flags & 0x4000` + `src.data_ptr` (`0xb00..0xb1d`), followed by `dst != NULL` + `dst.rc == 1` + `dst.flags & 0x4008 == 0x4000` + `dst.len < dst.cap` + `dst.data_ptr` + store + `dst.len += 1` (`0xb6c..0xbb7`), plus an 8-instruction BigInt overflow + magic-tag check (`0x5a45444249000000`, `0xbc4..0xbe2`) on `i + 1`.
- **Remediation:**
  1. Benchmark fix: Thread a pre-allocated ping-pong buffer `dst0 = for _i in 0..<n { 0 }` into `mergesort`/`merge_pass`/`merge_run` and write via `if k >= 0 && k < dst.len { dst.set(k, v) } else { dst }`, matching `dsa_shootout.c:188-226` and `par_mergesort.zed:148-158`.
  2. Split `merge_run` into C's 3-phase loop (`while i < mid && j < hi`, `while i < mid`, `while j < hi`) to eliminate per-element compound branch checks.

---

### Finding F2 (High — Mergesort Hot-Loop Parity): `par_mergesort` Achieves Hoisted `RC==1` Reuse, but Loses C Parity to Double `src` Loads, BigInt `i+1`/`j+1` Guards, and Dead Spills

- **Benchmark Files:**
  - Zed: `benchmarks/multicore_scaling_16c/zed/par_mergesort.zed:92-170` (`gen_chunk`, `merge_run`, `merge_pass`, `sort_chunk`)
  - C11 baseline: `benchmarks/multicore_scaling_16c/c/par_mergesort.c:43-79` (`sort_chunk`)
- **What Works Well (Verified in `s1_v25` Assembly `0xee8..0xfdf`):**
  - `ir_opt_arr_uniq.zed` (`optimize_arr_uniq_fn`) + loop versioning **successfully hoists** `dst` (`flags & 0x4008 == 0x4000`, `rc == 1`, `data_ptr`, `dst.len > hi - 1`) and `src` (`flags & 0x4000`, `len`, `data_ptr`) completely out of `merge_run`'s hot loop (`0xff0..0x1095`).
  - The output store at `0x104b` is a single raw instruction: `mov %r15, 0x0(%r13)` with strength-reduced pointer `%r13 = &dst[lo]` (`0xfd8..0xfdc`) and zero `RC==1` or `dst` bounds checks per element!
- **Four Concrete C-Parity Gaps in `par_mergesort.zed` + `s1_v25`:**
  1. **Redundant Double Load & Bounds Check (`par_mergesort.zed:122,124,128`):** Computing `take_left = ... get_i(src, i) <= get_i(src, j)` and then reloading `v = get_i(src, i)` (line 124) or `v = get_i(src, j)` (line 128) emits **two** `cmp %r8, %rdi; jbe` bounds checks and **two** loads of `src[i]` (`0x1013..0x101c` and `0x103e..0x1047`) per element. Caching `vi`/`vj` in locals (and splitting into 3 loops like `par_mergesort.c:57-62`) cuts `src` loads and bounds checks in half.
  2. **BigInt Overflow + Magic-Tag Guard on `i + 1` and `j + 1` (`0x104f..0x107a`):** Because `i` and `j` are unrefined `int` and not bounded by the loop exit condition `while k < hi`, `i' = i + 1` emits 8 instructions (`add $1; jo; movabs $0x5a45444249000000; xor; shr $0x18; je`) on every element, whereas `k' = k + 1` lowers to a single `lea 0x1(%r12), %r12` (`0x1085`). Splitting into `while i < mid && j < hi` lets `ir_opt_int_range_ws.zed` prove `i` and `j` non-overflowing too.
  3. **Codegen Dead Store-to-Load Round-Trips & Duplicate Pointer IV (`0x102d..0x1031`, `0x107d..0x1081`, `0x108a..0x108e`):** `s1_v25` emits back-to-back `mov %rax, -0x78(%rbp); mov -0x78(%rbp), %rax` and `mov %rbx, -0x78(%rbp); mov -0x78(%rbp), %rbx` inside the hot loop, plus maintains two identical output pointers `%r13` and `%r14` both stepped by `+8`.
  4. **Dynamic `.push` Growth in `gen_chunk` (`par_mergesort.zed:96-102`):** `src` and `dst` start as `[]` and grow via `.push` (`O(log N)` reallocs) instead of exact-size `for _i in 0..<clen { 0 }` (`par_mergesort.c:44-45` uses 2 exact `malloc` calls).

---

### Finding F3 (High — Radix Sort Reuse & Representation): Missing from `zed-benchmarks`; `zedc` Radix Sorts Miss Read-Only `src` Hoisting and Allocate Histograms on Heap Every Pass

- **Benchmark Files:**
  - `ZedPL/zed-benchmarks`: **Coverage gap** (0 standalone radix sort benchmarks; `benchmarks/graph_dijkstra/zed/main.zed:92-420` implements a 4-level 12-bit radix *heap* for Dijkstra, not radix sort).
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/w96_radix_sort_u64/bench.zed:66-116` vs `bench.c:46-76`; `benchmarks/c_vs_zed/coreutils_sort_radix_merge/coreutils_sort_radix_merge.zed:313-347` vs `.c:315-360`.
- **Four Concrete IR/Parity Findings:**
  1. **Read-Only `src` Header Not Hoisted in Ping-Pong Radix Scatter (`w96_radix_sort_u64/bench.zed:84-102`, `0x345d..0x347f`):** While `ir_opt_arr_uniq.zed` successfully hoists `out` (`dst`) and `off` (`offsets`) (`0x3385..0x341e`), the read-only input `src` (`%r13`, carried in the outer ping-pong loop `src' = nxt; dst' = src;`) is **not** hoisted out of the inner scatter loop. Every single element of all 8 passes (`2,097,152` iterations) re-executes `mov -0x8(%r13), %rdi; and $0x4000, %rdi; je; mov 0x0(%r13), %rdi; cmp %rdi, %r14; jae; mov 0x10(%r13), %rdi` (7 overhead instructions per element).
  2. **Per-Pass Heap Allocation of 256-Bucket `counts`/`offsets` (`w96_radix_sort_u64/bench.zed:68,75`, `coreutils_sort_radix_merge.zed:321,327`):** `build_offsets` allocates 2 fresh 256-element heap arrays via `fill_i(256, 0)` on every pass (**16 heap allocations** across 8 passes in `w96_radix_sort_u64`; **8 per batch** in `coreutils_sort_radix_merge`), whereas C (`w96_radix_sort_u64/bench.c:47-48`) uses stack-allocated `uint32_t counts[256]; offsets[256];` (**0 heap allocations**) zeroed in place. Threading two pre-allocated `counts`/`offsets` `[int]` buffers across passes and zeroing them in place (`RC==1`) eliminates all per-pass heap allocations.
  3. **Split-32 4xN Memory Footprint + Extra `O(N)` Gather Pass (`w96_radix_sort_u64/bench.zed:49-64,106-116`):** Because Zed `int` reserves the upper tag range for BigInts (`0x5A45444249000000`), full 64-bit unsigned keys cannot be stored unboxed in `[int]`. `bench.zed` allocates **4 × N** arrays (`khi`, `klo`, `packed_lo`, `scratch` = `8 MiB` vs C's `2 × N` `uint64_t` = `4 MiB`) and performs an extra random-gather `O(N)` repacking loop (`bench.zed:108-113`) between pass 4 and pass 5.
  4. **`@sentinel []` OOB Fallback Pollutes IR (`w96_radix_sort_u64/bench.zed:59-61,72,78,97-98,112`):** Writing `out.set(pos, v) else #outOfBounds -> @sentinel []` emits `8x s1_arr_empty` and `8x s1_rc_drop_tagged` cold paths in `radix_4passes`. Using `if pos >= 0 && pos < out.len { out.set(pos, v) } else { out }` matches `ir_opt_arr_uniq_sink.zed:1-4` and avoids `s1_arr_empty` synthesis.

---

### Finding F4 (High — Heapsort & Binary Heap Sifting): Nested-`if` Blocks `ir_opt_arr_uniq` Hoisting; `par_dijkstra` Doubles Writes; `w96_dijkstra_binheap` Emits 20-Insn BigInt `pos*2+1`

- **Benchmark Files:**
  - `ZedPL/zed-benchmarks`: `dsa_shootout/zed/mergesort_dijkstra.zed:174-227` (`c/dsa_shootout.c:258-299`); `multicore_scaling_16c/zed/par_dijkstra.zed:123-185` (`c/par_dijkstra.c:48-79`). **Coverage gap:** 0 standalone heapsort benchmarks.
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/w96_dijkstra_binheap/bench.zed:143-180` (`bench.c`).
- **Four Concrete IR/Parity Findings:**
  1. **Compiler Hoisting Gap — Conditional `a' = si(a, ...)` Inside Nested `if`/`else` Prevents `ir_opt_arr_uniq` Hoisting:**
     - Proven by contrasting `w96_dijkstra_binheap/bench.zed:160-180` (`heap_sift_down`) against our Floyd max-heap `hsort_sift_down` probe:
     - When `a'` is updated unconditionally at the top level of the loop via tuple assignment `(hk', hn', pos', active') = if ...` (`w96_dijkstra_binheap/bench.zed:168-177`), `ir_opt_arr_uniq.zed` **hoists** both `h_key` and `h_node` (`RC==1`, `flags`, `data_ptr`) to the preheader (`0x28e0..0x2966`).
     - When `a' = si(a, root, bv)` appears inside a nested `else` arm (leaving `a` implicitly carried in the `done' = true` arm, as in `dsa_shootout/zed/mergesort_dijkstra.zed:207-221` and `hsort_sift_down`), `ir_opt_arr_uniq.zed` **fails to hoist**, forcing per-level `a != NULL`, `flags & 0x4000`, `len`, `data_ptr`, and `RC==1` checks (`0x156e..0x158b`).
  2. **20-Instruction BigInt Guard on `left = pos * 2 + 1` (`w96_dijkstra_binheap/bench.zed:167`, `0x299d..0x29ec`):** Even though `h_key` and `h_node` are hoisted, `pos * 2 + 1` emits **two** separate BigInt overflow + magic-tag checks (`pos + pos` at `0x299d..0x29c1` and `+ 1` at `0x29c7..0x29ec`), whereas in `hsort_sift_down` (`0x154d`) the exact same expression fused into a single `lea 0x1(%r12,%r12,1), %rdi` because `root` had a tighter range fact.
  3. **Full 2-Write Swap vs Hole-Sifting (`par_dijkstra.zed:140-141,178-179`):** `par_dijkstra` writes both parent and child on every sift level (`set_int(set_int(ns, i, nsm), sm, ni)` and `set_int(set_int(ds, i, dsm), sm, di)` = **4 array writes per level**), whereas C (`dsa_shootout.c:271-275,292-296`) and `w96_dijkstra_binheap/bench.zed:154,175` use **hole-sifting** (copy child up, write `last` once after the loop = **2x fewer array writes**).
  4. **Unconditional Out-of-Bounds Right-Child Load (`dsa_shootout/zed/mergesort_dijkstra.zed:211-212`):** `rv = h[r] else #outOfBounds -> @sentinel lv;` always probes `h[r]` even when `r >= len` (forcing cold OOB handling on every leaf/last-element pop), instead of short-circuiting `r < len` before indexing like `dsa_shootout.c:288`.

---

### Finding F5 (Medium — Quicksort & Partitioning): Hoisted `RC==1` Works on Lomuto Partition, but Emits Redundant `uniq` Re-Tests and Double `a[i]` Loads

- **Benchmark Files:**
  - `ZedPL/zed-benchmarks`: `benchmarks/bvh_raytrace/zed/bvh_build.zed:300-315` (`partition_tris`); `benchmarks/word_freq_hash/c/main.c:184` (`qsort`) vs `benchmarks/word_freq_hash/zed/main.zed:367` (top-10 streaming insertion). **Coverage gap:** 0 standalone quicksort benchmarks.
  - Probe: `qsort_partition` (Lomuto partition with `si(si(a, i, aj), j, ai)`).
- **Emitted `s1_v25` Assembly Proof (`bvh_build`: `0x5234..0x52f9`; `qsort_partition` probe: `0x1cf..0x29a`):**
  - `ir_opt_arr_uniq.zed` **successfully hoists** `RC==1`, `flags`, `len`, and `data_ptr` to the preheader and strength-reduces `&a[j]` (`0x52f1` / `0x21c`).
  - **Remaining IR/Codegen Gaps:**
    1. **Redundant Hoisted `uniq` Flag Re-Tests (`0x239`, `0x25a`, `0x27d`):** In `qsort_partition`, `s1_v25` re-tests `test %r15, %r15; je slow` **3 times per iteration** (once before `a[j]`, once before `a[i]`, once before `a.set(i, aj)`) instead of branching once on `uniq != 0` in the loop-versioning preheader (as it already does in `par_mergesort/merge_run` at `0xf60..0xfcc`).
    2. **Double Bounds Check & Double Load of `a[i]` (`0x263..0x292`):** Swapping `a[i]` and `a[j]` checks `cmp %r13, %rbx; jbe` twice (`0x263`, `0x274`) and loads `(%r12,%r13,8)` twice (`0x26c`, `0x292`).
    3. **No Native `arr.swap(i, j)` Lowering Used in Benchmarks:** Note `zed/selfhost/stage1_driver/ir_opt_inplace_contract.zed:35` already recognizes `s1_arr_swap` as an in-place update, and `zed/backend/x64_full/x64_v11_inline_rc_farr.zed:71,82` rejects `s1_arr_set_checked_rc` (`INLINE_CALL_KIND[#rejected_elem_rc]`) at the x64 peephole layer — meaning any `.set` that fails `ir_opt_arr_uniq` hoisting falls all the way through to a full `call s1_arr_set_checked_rc` C-ABI boundary (`zed/prelude/rt_exports_s1_abi/s1_abi_arr_str_math.zed:288-320`).

---

### Finding F6 (Medium — `coreutils_sort_radix_merge`): `O(N log N)` Merge Copy-Back Parity

- **Benchmark Files:**
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/coreutils_sort_radix_merge/coreutils_sort_radix_merge.zed:452-458` vs `.c:462-464`.
- **Finding:** Both C and Zed copy `tmp[lo..hi)` back into `idx[lo..hi)` after every bottom-up merge pass (preserving parity between the two implementations), which is `O(N log N)` avoidable bandwidth compared to ping-pong swapping `idx` and `tmp` as in `par_mergesort.zed:155-156`.

---

## 4. Prioritized Action Plan (Compiler + Benchmark Suite)

| Priority | Target Repo | File(s) | Concrete Action | Expected Impact |
| :---: | :--- | :--- | :--- | :--- |
| **P0** | `zed-benchmarks` | `benchmarks/dsa_shootout/zed/mergesort_dijkstra.zed:61-115` | Replace per-pass `dst = []` + `.push` with pre-allocated ping-pong `[int]` buffers + `.set` + 3-loop merge split | Eliminates `O(log^2 N)` reallocs & enables `ir_opt_arr_uniq` preheader hoisting |
| **P0** | `zedc` | `zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed` | Extend `au_find_plan` to hoist loop-carried arrays updated in conditional `if`/`else` arms (e.g., Floyd sift-down) and hoist read-only ping-pong `src` arrays inside inner loops (e.g., `radix_4passes`) | Unlocks zero-RC-check inner loops for heapsort and radix sort scatter |
| **P1** | `zed-benchmarks` | `benchmarks/multicore_scaling_16c/zed/par_mergesort.zed:92-133` | Cache `vi`/`vj` before comparison, split into 3-phase merge loops, pre-size `gen_chunk` with `for _i in 0..<clen { 0 }` | Halves `src` loads/BCE checks & removes BigInt `i+1`/`j+1` checks |
| **P1** | `zed-benchmarks` | `benchmarks/multicore_scaling_16c/zed/par_dijkstra.zed:123-185` | Replace 4-write swap with hole-sifting; fix `dsa_shootout/zed/mergesort_dijkstra.zed:212` to guard `r < len` before `h[r]` | Halves heap array writes & eliminates leaf OOB traps |
| **P1** | `zedc` | `zed/selfhost/stage1_driver/ir_opt_int_range_ws.zed`, `zed/backend/x64_full/x64_spill_remat.zed` | Propagate bounded loop-var ranges to `pos * 2 + 1` in `heap_sift_down`; eliminate adjacent `mov reg, [rbp-x]; mov [rbp-x], reg` dead spill/reloads | Removes 20-insn BigInt guard in heap sift & dead STLF stalls in mergesort/quicksort |
| **P2** | `zed-benchmarks` | New benchmark directories (proposed): `benchmarks/sort_quicksort`, `benchmarks/sort_radix`, `benchmarks/sort_heapsort` | Add standalone C11 `-O3` vs Pure-Zed benchmarks (Core-0 PMU `1x -> 8x`, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, `@inPlace` verified) to close the 3 sorting coverage gaps | Establishes continuous regression tracking for all 4 sorting algorithms |
