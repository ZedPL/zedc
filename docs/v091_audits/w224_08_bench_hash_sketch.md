# Wave 224-08 Audit: Hash-Table, Robin Hood, Bloom Filter, HyperLogLog, and Count-Min Benchmarks (C Parity & RC/IR Overhead)

- **Audit ID**: `w224_08_bench_audit_hash_bloom_hll`
- **Target Repositories**:
  - `ZedPL/zed-benchmarks` (head `c026069c3933008c009d7cb5172301ff3b9f7583`)
  - `ZedPL/zedc` (head `e66c5a81214c2c67079b8cd8c747d0f20b8186ee`)
- **Compiler / Toolchain Under Audit**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64` object emitter) vs `gcc 12.2.0 -O3 -ffp-contract=off`
- **Scope**: 12 hash-table / Robin Hood / `Map` / `BiMap` / `Set` benchmarks in `ZedPL/zed-benchmarks` plus 3 probabilistic sketch/filter benchmarks (Blocked Bloom + Cuckoo, Bloom + Count-Min Sketch, HyperLogLog++) located in `ZedPL/zedc/benchmarks/c_vs_zed/` (audited alongside the `zed-benchmarks` coverage gap).

---

## 1. Executive Summary & Headline Findings

All **15/15** audited Zed benchmarks compiled cleanly to relocatable ELF64 objects with `s1_v25 build`, and all **15/15** C11 reference implementations compiled and executed cleanly (`rc=0`) under `gcc -O3 -ffp-contract=off`. However, static object-code relocation analysis (`objdump -dr`) and line-by-line C-vs-Zed parity inspection uncovered **six systemic findings**:

1. **Coverage Gap (`P1`) — Zero Bloom Filter, HyperLogLog, or Count-Min Sketch Benchmarks in `ZedPL/zed-benchmarks`**:
   - A full repository search of `ZedPL/zed-benchmarks` (`benchmarks/`, `manifest.json`, `BENCHMARK_REPORT.md`) confirms **0** standalone Bloom filter, HyperLogLog, or Count-Min Sketch benchmarks exist in `ZedPL/zed-benchmarks` (the only match for `hll` is an AVL-tree local variable `hll` at `benchmarks/b_tree_ordered_set/zed/main.zed:209`).
   - All three probabilistic sketch families currently reside exclusively in `ZedPL/zedc/benchmarks/c_vs_zed/`:
     - `benchmarks/c_vs_zed/bloom_cuckoo_filter/bloom_cuckoo_filter.{c,zed}`
     - `benchmarks/c_vs_zed/systems/bloom_cms.{c,zed}` (Blocked Bloom + 4-row Count-Min Sketch)
     - `benchmarks/c_vs_zed/systems/hll_sketch.{c,zed}` (14-bit HyperLogLog++ 4-shard merge)
2. **UMP Map/Set Deforestation Does Not Fire in Pure-Zed `s1_v25` (`P0`)**:
   - All 6 UMP `Map`/`Set` fusion benchmarks in `ZedPL/zed-benchmarks` (`ump_map_injective_fold`, `ump_map_point_query`, `ump_map_homomorphic_hist`, `ump_map_pipeline_m2c`, `ump7_map_fusion`, `ump_set_idempotent_reduce`) still materialize full heap maps via `s1_map_set_rc`, extract key/value arrays via `s1_map_to_keys_arr` / `s1_map_to_vals_arr`, re-probe with `s1_map_get`, and drop them via `s1_rc_drop`.
   - In `ump_map_injective_fold/zed/main.zed:85-87`, calling `build_score_map(n)` three separate times (written to trigger Law M1 per-consumer deforestation) causes `s1_v25` to construct **3 separate `N`-entry hash maps** (`s1_map_set_rc` x6 in `run_pipeline`).
3. **Double ABI Crossing & Double Hash-Probe on `Map(int, int)` Updates (`P0`)**:
   - `dsa_shootout/zed/hashmap_flatmap.zed:64-65,76-77` and `hashmap_word_counts/zed/main.zed:114-115` perform `m.get(key)` (`s1_map_get`) followed by `m.set(key, prev + delta)` (`s1_map_set_rc`), crossing the runtime ABI boundary twice, hashing `key` twice, and running two Robin-Hood probe loops per event. In `dsa_shootout/REPORT.md:17,47`, this drives a **7.13x instruction / 8.03x cycle slowdown** vs C11 `-O3`.
4. **Hot-Loop `BiMap.inv` Re-Inversion & Const-Cache Thrashing (`P0`)**:
   - Contrary to the docstring claim (`"with zero heap allocation"`) at `benchmarks/bimap_and_queries/zed/bimap_and_queries.zed:77`, `s1_v25` lowers `OP_BM.inv[c]` at line 85 inside `loop i` to live runtime calls to `s1_const_cache_get` (x8), `s1_box_pair_rc` (x52), **`s1_map_invert` (x2)**, `s1_map_index_get` (x8), `s1_rc_drop_tagged` (x4), and `s1_rc_drop` (x30) in `zed$entry$run_bimap_lookups`.
5. **Per-Operation Tuple Boxing + Bounds-Checked Array Helper Overhead in Open-Addressing & Sketch Loops (`P1`)**:
   - In `hash_graph_shootout/zed/main.zed:98-189`, `rh_insert` and `rh_delete` return 4-tuples `([int], [int], [int], int)`, emitting `s1_box_alloc` (x2 in `rh_insert`) plus 14 `s1_arr_set_checked_rc` and 6 `s1_arr_get_checked` call sites per function because `at_i`/`set_i` (lines 90, 93-95) are not lowered to unchecked in-place stores even when `idx` is masked by `cap - 1`.
   - In `bloom_cms.zed:150-164`, setting 6 bits in `bloom_insert` emits **12 `s1_arr_get_checked` + 12 `s1_arr_set_checked_rc`** calls, and 64-bit unsigned hashing via `struct U64 { hi, lo }` (`bloom_cms.zed:54,83-118`) emits **262** `s1_int_*_slow`/bitwise helper sites across the module (`u64_mul` alone has 7 `s1_int_mul_slow`, 9 `s1_int_add_slow`, 22 `s1_int_drop`).
   - In `hll_sketch.zed:154-174`, `build_shard` calls non-inlined `rho_from_hash` plus `s1_arr_get_checked` and `s1_arr_set_checked_rc` on every register update, and uses 64-bit `[int]` elements (8x C's `uint8_t` register footprint if byte-packed, matching C's `int` array in `hll_sketch.c`).
6. **C-vs-Zed Algorithmic Asymmetry & Saturation Risk in `word_freq_hash` (`P1`)**:
   - `benchmarks/word_freq_hash/c/main.c:61-160` processes raw `uint8_t` bytes with 64-bit FNV-1a, 40-byte `Entry` structs (`char key[16]`), `memcmp`/`memcpy`, dynamic `ht_grow`, and `qsort`.
   - `benchmarks/word_freq_hash/zed/main.zed:22-50,124-233` specializes to 8-byte `[U63]` chunks, 5-bit-per-char 45-bit `WordKey` packing (max 9 lowercase letters), a fixed non-resizing 16,384-slot `[EntryWord]` table (`(WordKey << 17) | count`) with **silent 17-bit count saturation at `131,071`** (line 217), a 2-multiply integer hash (line 201) instead of FNV-1a, dead-code `delims` array allocation (line 125), and streaming `O(U)` top-10 selection. While outputs match at `N <= 500,000`, any corpus with a word count `> 131,071` or `> 16,384` unique words diverges silently from C.

---

## 2. Quantitative `s1_v25` Object-Code & RC Overhead Matrix

All 15 benchmarks were compiled with `s1_v25 build <file.zed> -o <file.o>` and audited via `objdump -dr` relocation counts across every emitted function (counts include both fast-path and `g_s1_bigint_active` slow-path call sites).

| Benchmark | Repo | `.o` Size (B) | `s1_rc_drop` (+tagged) | `s1_int_dup` / `drop` | `s1_arr_set_rc` / `push_rc` | `s1_map_*` (`set`/`get`/`inv`/`keys`) | `s1_box_alloc` / `pair_rc` | `s1_int_*_slow` + bit ops | C Parity Status |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `hash_graph_shootout` | `zed-benchmarks` | 90,792 | 202 | 59 / 216 | 36 / 28 | 0 | 10 / 0 | 162 | Bit-exact algorithm |
| `dsa_shootout/hashmap_flatmap` | `zed-benchmarks` | 25,368 | 52 | 5 / 45 | 0 / 0 | 32 / 12 / 0 / 0 | 2 / 24 | 55 | Bit-exact (7.13x–8.03x slower vs C) |
| `hashmap_word_counts` | `zed-benchmarks` | 30,880 | 109 | 24 / 53 | 0 / 0 | 2 / 4 / 0 / 0 | 6 / 0 | 68 | Bit-exact algorithm |
| `word_freq_hash` | `zed-benchmarks` | 45,008 | 88 | 22 / 104 | 8 / 17 | 0 | 2 / 0 | 107 | **Asymmetric algo + 17-bit count cap** |
| `bimap_and_queries` | `zed-benchmarks` | 65,704 | 234 | 19 / 108 | 0 / 10 | 80 / 8 / **2** / 0 | 2 / 82 | 82 | Bit-exact (**hot-loop `s1_map_invert`**) |
| `par_mapreduce_hash` | `zed-benchmarks` | 26,944 | 74 | 19 / 51 | 4 / 8 | 0 | 6 / 0 | 33 | Bit-exact (direct-mapped 64-bucket) |
| `ump_map_injective_fold` | `zed-benchmarks` | 37,600 | 136 | 9 / 78 | 0 / 0 | 20 / 16 / 0 / 16 | 2 / 0 | 65 | Bit-exact (**Law M1 not fired in `s1_v25`**) |
| `ump_map_point_query` | `zed-benchmarks` | 23,464 | 73 | 7 / 49 | 0 / 0 | 8 / 32 / 0 / 0 | 4 / 0 | 45 | Bit-exact (**Law M2a not fired in `s1_v25`**) |
| `ump_map_homomorphic_hist` | `zed-benchmarks` | 26,872 | 90 | 6 / 46 | 0 / 0 | 10 / 10 / 0 / 10* | 4 / 0 | 48 | Bit-exact (**Law M2b not fired in `s1_v25`**) |
| `ump_map_pipeline_m2c` | `zed-benchmarks` | 35,656 | 143 | 12 / 71 | 0 / 0 | 16 / 16 / 0 / 16 | 4 / 8 | 62 | Bit-exact (**Law M2c not fired in `s1_v25`**) |
| `ump7_map_fusion` | `zed-benchmarks` | 44,488 | 73 | 7 / 143 | 0 / 0 | 28 / 40 / 0 / 20 | 8 / 0 | 111 | Bit-exact (**UMP7 laws not fired in `s1_v25`**) |
| `ump_set_idempotent_reduce` | `zed-benchmarks` | 26,160 | 122 | 5 / 26 | 0 / 0 | 10 / 17† / 0 / 17 | 3 / 17 | 31 | Bit-exact (**Law M3 not fired in `s1_v25`**) |
| `bloom_cuckoo_filter` | `zedc` | 99,824 | 218 | 24 / 200 | 18 / 0 | 0 | 14 / 0 | 167 | Bit-exact (missing from `zed-benchmarks`) |
| `bloom_cms` | `zedc` | 107,080 | 104 | 19 / 290 | 30 / 0 | 0 | 2 / 0 | 262 | Bit-exact (2x Bloom RAM; missing from `zed-benchmarks`) |
| `hll_sketch` | `zedc` | 44,392 | 52 | 11 / 78 | 7 / 3 | 0 | 1 / 0 | 89 | Bit-exact (missing from `zed-benchmarks`) |

*\* `ump_map_homomorphic_hist` emits `s1_map_to_vals_arr` (10 sites). † `ump_set_idempotent_reduce` emits `s1_map_contains` (17 sites).*

---

## 3. Detailed Per-Benchmark C Parity & RC/IR Audit

### 3.1 `hash_graph_shootout` (Robin-Hood Open-Addressing Hash Table)
- **Files**: `ZedPL/zed-benchmarks`: `benchmarks/hash_graph_shootout/c/main.c:38-194` vs `benchmarks/hash_graph_shootout/zed/main.zed:67-270`.
- **C Parity**: Bit-exact algorithm. Both implement power-of-two capacity (`cap >= 2*n`), `hash_slot` (`((key * 2654435761 & 0x7fffffff) / 16 ^ h) & mask`), Robin-Hood PSL stealing (`d > sd`), tombstone-free backward-shift deletion (`nd <= 0`), and `2*n` lookup with 56-bit rolling checksum (`rh_chk=40cd536cab5318` at `n=8192`).
- **RC & IR Overhead Findings**:
  1. **Per-call 4-tuple heap boxing (`zed/main.zed:98-103,143,147,165,187`)**: `rh_insert` and `rh_delete` return `([int], [int], [int], int)`. `s1_v25` does not scalarize or inline `rh_insert`/`rh_delete` into `run_robin_hood`, emitting `s1_box_alloc` (2 sites in `zed$entry$rh_insert`) on every insert/delete.
  2. **Unelided bounds + RC checks on masked indices (`zed/main.zed:90,93-95,115-132`)**: `at_i` and `set_i` emit 6 `s1_arr_get_checked` and 14 `s1_arr_set_checked_rc` sites inside `zed$entry$rh_insert`, even though `idx` is provably in `0..=mask` (`mask = cap - 1`).
  3. **Record field liveness / CoW hazard (`zed/main.zed:218-269`)**: `run_robin_hood` reads `ins.ks`, `ins.vs`, `ins.ds` at lines 236-238 while keeping `ins.inserted` live until the return tuple at line 269. Unless the lowering splits `ins` into scalar fields before the `del` loop, `ins` retains a reference to the 3 arrays (`RC=2`), triggering CoW array copies on the first `rh_delete`.
  4. **Unbounded `int` slow-path guards (`zed/main.zed:70,98,147,192`)**: Passing unbounded `int` instead of `U31`/`U56`/bounded ranges causes `s1_v25` to emit `g_s1_bigint_active` guards and 216 `s1_int_drop` / 59 `s1_int_dup` / 162 arithmetic-slow/bit helper sites across the module.

### 3.2 `dsa_shootout/hashmap_flatmap` & `hashmap_word_counts` (Built-in `Map(int, int)` vs C11 Open-Addressing)
- **Files**:
  - `ZedPL/zed-benchmarks`: `benchmarks/dsa_shootout/c/dsa_shootout.c:17-59` vs `benchmarks/dsa_shootout/zed/hashmap_flatmap.zed:5-97`
  - `ZedPL/zed-benchmarks`: `benchmarks/hashmap_word_counts/c/main.c:45-127` vs `benchmarks/hashmap_word_counts/zed/main.zed:102-120`
- **C Parity**: Bit-exact workload & FNV-1a checksum (`n=256`: `present=63 total=3126 chk=8d874440` for `dsa_shootout`; `unique=63 hits=193 total=1021 max=84 hist=12/41/10 chk=4d89978b` for `hashmap_word_counts`).
- **RC & IR Overhead Findings**:
  1. **Double runtime ABI crossing & double hash-probe (`hashmap_flatmap.zed:64-65,76-77`; `hashmap_word_counts/zed/main.zed:114-115`)**: Every update executes `s1_map_get` followed by `s1_map_set_rc`. There is no fused `Map.update_or_insert` / entry-API lowering in `s1_v25`, doubling hash computation, tag dispatch, and probe traversal vs C11 inlined `rh_get`/`rh_set` (`dsa_shootout/REPORT.md:17,47`: **7.13x instructions, 8.03x cycles**).
  2. **Runtime `Map` constant table (`hashmap_flatmap.zed:5-30`)**: Storing 24 integer constants in `local HM_C = { #defN -> 16384, ... }` emits a runtime initializer `hashmap__flatmap$const$HM_C` with 24 `s1_box_pair_rc` and 24 `s1_map_set_rc` calls plus `s1_const_cache_get`/`put`.
  3. **Tuple boxing on phase return (`hashmap_word_counts/zed/main.zed:102,120`; `hashmap_flatmap.zed:83,96`)**: `run_events`, `fold_histogram`, and `summarize_map` allocate boxed return tuples (`s1_box_alloc`).

### 3.3 `word_freq_hash` (Zipf Corpus Hash Counting & Top-K)
- **Files**: `ZedPL/zed-benchmarks`: `benchmarks/word_freq_hash/c/main.c:15-160` vs `benchmarks/word_freq_hash/zed/main.zed:10-310`.
- **C Parity Gaps**:
  1. **Algorithmic & data-layout divergence**: C uses byte-stream `uint8_t*`, 64-bit FNV-1a (`c/main.c:149-160`), 40-byte `Entry` structs with `char key[16]` + `memcmp`/`memcpy`, dynamic resizing `ht_grow` (`c/main.c:83-107`), and `qsort`. Zed packs 8 ASCII bytes into `[U63]` (`zed/main.zed:124-188`), encodes words into 45-bit `WordKey` (`zed/main.zed:23,266-283`), uses a fixed 16,384-slot `[EntryWord]` table with 2-multiply hash (`zed/main.zed:198-202`), and runs streaming `O(U)` top-10 selection.
  2. **Silent 17-bit saturation & fixed-table cap (`zed/main.zed:25-26,41-44,217-224`)**: `CNT_MASK = 131071` clamps any single word's count at `131,071` (line 217), and `TABLE_SIZE = 16384` has no resize path (loops terminate silently at `step < TABLE_SIZE`, line 211). At high `N` (`> ~3.5M` words where top Zipf frequency exceeds `131,071`), Zed silently produces wrong counts while C remains exact.
  3. **Dead allocation (`zed/main.zed:125`)**: `delims = [44, 46, 59, 58, 33, 63, 10, 32];` is allocated and never read (lines 139-141 hardcode the 8 branches).
- **RC & IR Overhead**: Despite bounded refinement types (`WordKey`, `EntryWord`, `SlotIdx`), `zed$entry$probe_insert` still emits `s1_arr_get_checked` (2), `s1_arr_set_checked_rc` (4), `s1_rc_drop_tagged` (4), `s1_rc_drop` (4), and `s1_int_drop` (12), while `scan_bytes` emits `s1_box_alloc` (2) and 41 `s1_int_drop`.

### 3.4 `bimap_and_queries` (Bijective Map & Collection Queries)
- **Files**: `ZedPL/zed-benchmarks`: `benchmarks/bimap_and_queries/c/bimap_and_queries.c` vs `benchmarks/bimap_and_queries/zed/bimap_and_queries.zed:55-90`.
- **C Parity**: Bit-exact (`--test` outputs `TEST_PASS n16=7019862 n64=7101811 n1000=8691886`).
- **Critical RC & IR Overhead (`zed/bimap_and_queries.zed:78-90`)**:
  - `OP_BM` (`OpKind <-> OpCode`, lines 56-65) is a compile-time constant 8-entry bijection, yet `s1_v25` fails to lower `OP_BM[op]` and `OP_BM.inv[c]` to static switch/LUT tables.
  - Inside `zed$entry$run_bimap_lookups`, every loop iteration invokes `s1_const_cache_get`, `s1_box_pair_rc`, **`s1_map_invert`** (allocating an inverted map on the heap per iteration!), `s1_map_index_get`, and `s1_rc_drop_tagged`/`s1_rc_drop` (52 `s1_box_pair_rc`, 64 `s1_map_set_rc`, 8 `s1_map_index_get`, 2 `s1_map_invert`, 30 `s1_rc_drop`).

### 3.5 `par_mapreduce_hash` (16-Shard Parallel Hash Aggregation)
- **Files**: `ZedPL/zed-benchmarks`: `benchmarks/multicore_scaling_16c/c/par_mapreduce_hash.c:48-96` vs `benchmarks/multicore_scaling_16c/zed/par_mapreduce_hash.zed:134-211`.
- **C Parity**: Bit-exact (`--test`: `shards=16 items_per_shard=512 total_cnt=8192 total_sum=1022887 max_bucket=2393 chk=bdf767ce1b872f`). Note that both C and Zed implement a direct-mapped 64-bucket histogram (`b = (rng >> 14) & 63`) rather than a collision-resolving hash table.
- **RC & IR Overhead**:
  - `run_shard` (`zed/par_mapreduce_hash.zed:141-171`) uses `bsum[b] else #outOfBounds` and `if b >= 0 && b < bsum.len { bsum.set(...) }`, emitting 4 `s1_arr_get_checked` and 4 `s1_arr_set_checked_rc` plus `s1_box_alloc` (2) and 19 `s1_int_drop`.
  - `run_mapreduce` (`lines 182-188`) builds 3 intermediate 16-element arrays (`c_arr`, `s_arr`, `m_arr`) and 3 operator closures (`s1_op_closure` x6, `s1_arr_reduce` x6, `s1_rc_drop` x54) instead of fusing the 16-shard reduction into a single loop (as C does at `c/par_mapreduce_hash.c:87-92`).

### 3.6 UMP Map & Set Fusion Suite (`ump_map_*`, `ump7_map_fusion`, `ump_set_idempotent_reduce`)
- **Files** (`ZedPL/zed-benchmarks`):
  - `benchmarks/ump_map_injective_fold/zed/main.zed:48-89` (Law M1)
  - `benchmarks/ump_map_point_query/zed/main.zed:56-81` (Law M2a)
  - `benchmarks/ump_map_homomorphic_hist/zed/main.zed:43-66` (Law M2b)
  - `benchmarks/ump_map_pipeline_m2c/zed/main.zed:50-91` (Law M2c)
  - `benchmarks/ump7_map_fusion/zed/main.zed:64-100` (Laws M1 + M2a + M2b)
  - `benchmarks/ump_set_idempotent_reduce/zed/main.zed:38-58` (Law M3)
- **C Parity**: Bit-exact checksums vs their respective C11 open-addressing hash-table baselines.
- **Critical IR Gap in `s1_v25`**:
  - While `BENCHMARK_REPORT.md:254-262` documents strong speedups when compiled with the full UMP deforestation pipeline, **`s1_v25` emits zero Map/Set deforestation across all 6 benchmarks**:
    - `ump_map_injective_fold`: `run_pipeline` emits `s1_map_set_rc` (6), `s1_map_to_keys_arr` (4), `s1_map_get` (4), `s1_rc_drop` (10).
    - `ump_map_point_query`: `run_pipeline` emits `s1_map_set_rc` (2), `s1_map_get` (8), `s1_rc_drop` (2).
    - `ump_map_homomorphic_hist`: `run_pipeline` emits `s1_map_get` (2), `s1_map_set_rc` (2), `s1_map_to_vals_arr` (2), `s1_rc_drop` (4).
    - `ump_map_pipeline_m2c`: `filter_and_scale_map` (lines 59-69) allocates a key array (`s1_map_to_keys_arr`), builds an intermediate `kept` map (`s1_map_set_rc`), and allocates a closure (`s1_box_pair_rc`) for `kept.map(...)` (`s1_map_map_vals_rc`).
    - `ump_set_idempotent_reduce`: `max_and_has_target` (lines 46-50) materializes `s.values` via `s1_map_to_keys_arr` (4), boxes the fold closure (`s1_box_pair_rc` x4), runs `s1_arr_foldl` (4), and calls `s1_map_contains` (4) twice on the same set `s`.

### 3.7 Bloom Filter, Cuckoo Filter, Count-Min Sketch, and HyperLogLog++ (`ZedPL/zedc/benchmarks/c_vs_zed/`)
- **Files**:
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/bloom_cuckoo_filter/bloom_cuckoo_filter.{c,zed}`
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/systems/bloom_cms.{c,zed}`
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/systems/hll_sketch.{c,zed}`
- **C Parity**: All three are algorithmically bit-exact vs their paired C11 references (`scale=1` C baselines verified cleanly).
- **RC, Memory & IR Overhead Findings**:
  1. **`bloom_cuckoo_filter.zed`**:
     - `bloom_insert` (lines 116-129), `bloom_lookup` (lines 132-145), and `cuckoo_kick` (lines 170-180) use bounds-checked `gi`/`si` wrappers (lines 59, 62), emitting **82 `s1_arr_get_checked`** and **18 `s1_arr_set_checked_rc`** calls across the module, plus **14 `s1_box_alloc`** (for 4-tuple returns from `cuckoo_kick` and batch helpers) and **200 `s1_int_drop`** / **167 slow-int/bit** sites.
  2. **`bloom_cms.zed` (Blocked Bloom + 4-Row Count-Min Sketch)**:
     - **2x Bloom memory footprint**: C stores 8 x `uint64_t` per 512-bit cache-line block (`32,768` words = 256 KiB, `bloom_cms.c:18-19`). Zed stores 16 x 32-bit-in-`int` words (`65,536` elements = 512 KiB, `bloom_cms.zed:9-11`), doubling L1/L2 cache pressure.
     - **Severe per-bit RC/bounds overhead**: `bloom_insert` (lines 150-164) unrolls 6 `bloom_set_bit` calls, emitting **12 `s1_arr_get_checked`**, **12 `s1_arr_set_checked_rc`**, and **32 `s1_int_drop`** per insert.
     - **Software 64-bit limb emulation**: `struct U64 { hi, lo }` (`bloom_cms.zed:54,83-134`) emulates 64-bit unsigned multiply with 4-limb 16-bit schoolbook arithmetic (`u64_mul`: 7 `s1_int_mul_slow`, 9 `s1_int_add_slow`, 22 `s1_int_drop`), inflating total module slow-int/bit calls to **262** and `s1_int_drop` to **290**.
  3. **`hll_sketch.zed` (14-bit HyperLogLog++ 4-Shard Merge)**:
     - `build_shard` (lines 154-174) and `merge_into` (lines 176-184) emit `s1_arr_get_checked` (20 total), `s1_arr_set_checked_rc` (7 total), and fail to inline `rho_from_hash` (called directly at every key in `zed$entry$build_shard`).
     - `clz32_pos` (lines 102-112) uses a 5-stage branch ladder (9 `s1_int_cmp_slow`, 4 `s1_int_shl`) rather than a native `lzcnt`/`bsr` intrinsic.
     - `checksum_sketch` (lines 210-224) emits 10 `s1_arr_get_checked`, 20 `s1_int_bitand`, 20 `s1_int_drop`, and 10 `s1_int_shr` due to 2-limb `U64Limb` FNV-1a emulation.

---

## 4. Prioritized Remediation Recommendations

1. **Port Bloom, Count-Min, and HyperLogLog++ Benchmarks to `ZedPL/zed-benchmarks` (`P1`)**:
   - Promote `bloom_cuckoo_filter`, `bloom_cms`, and `hll_sketch` from `ZedPL/zedc/benchmarks/c_vs_zed/` into `ZedPL/zed-benchmarks/benchmarks/` and `manifest.json` so probabilistic sketch/filter regressions are tracked in CI alongside hash-table suites.
2. **Add Fused `Map` Entry-Update (`s1_map_update_rc`) & Static `BiMap` LUT Lowering in `s1_v25` (`P0`)**:
   - Fuse `prev = m.get(k); m' = m.set(k, f(prev))` into a single probe (`s1_map_update_rc`) to cut `dsa_shootout/hashmap_flatmap` and `hashmap_word_counts` probe/ABI overhead in half.
   - Lower constant finite `BiMap` lookups and `.inv` (`OP_BM[op]`, `OP_BM.inv[c]`) to compile-time switch/table loads, eliminating hot-loop `s1_map_invert` and `s1_const_cache_get` in `bimap_and_queries`.
3. **Enable UMP Map/Set Deforestation (Laws M1/M2a/M2b/M2c/M3) in `s1_v25` (`P0`)**:
   - Port the UMP producer-consumer map/set fusion passes into pure-Zed `s1_v25` so `ump_map_*`, `ump7_map_fusion`, and `ump_set_idempotent_reduce` elide intermediate heap `Map`/`Set` allocations and `s1_map_to_keys_arr` copies.
4. **Scalarize Multi-Array Return Tuples & Elide Masked-Index Bounds/RC Checks (`P1`)**:
   - Inlining / SROA of `([int], [int], [int], int)` returns (`rh_insert`, `rh_delete`, `cuckoo_kick`) eliminates `s1_box_alloc` in open-addressing inner loops.
   - Range-proof elision for `bitAnd(x, cap - 1)` indices and native `u64` / `clz` intrinsics will eliminate `s1_arr_get_checked`, `s1_arr_set_checked_rc`, and 4-limb `u64_mul` overhead across `hash_graph_shootout`, `bloom_cuckoo_filter`, `bloom_cms`, and `hll_sketch`.
5. **Fix `word_freq_hash` Parity & Dead Code (`P1`)**:
   - Remove dead `delims` at `benchmarks/word_freq_hash/zed/main.zed:125`, document or remove the 17-bit `CNT_MASK = 131071` saturation cap (line 217), and align hash/table semantics with `c/main.c` for fair C-vs-Zed comparison.
