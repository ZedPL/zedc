# Wave 224-19 Audit: Multicore 1/2/4/8-Core Parallel Benchmarks in `ZedPL/zed-benchmarks` (Determinism & Atomic RC Contention)

- **Task ID:** `w224_19_bench_audit_par_1248_scaling`
- **Scope:** Full C-vs-Zed 1/2/4/8-core determinism (`Zed@1 == Zed@2 == Zed@4 == Zed@8 == C@1 == C@8`), pure-RT static ELF64 parity, Low-ZIR / x86-64 ELF64 codegen, and atomic RC contention audit across all **11** multicore/parallel benchmark pairs in `ZedPL/zed-benchmarks`:
  - `benchmarks/multicore_scaling_16c/` (`mandelbrot_tile`, `par_dijkstra`, `par_mapreduce_hash`, `par_mergesort`)
  - `benchmarks/scaling_1to16/` (`dbsp_inc_join`, `par_fold`, `par_fork`, `sharded_event_loop`, `wavefront_2d`)
  - `benchmarks/parallel_worksteal_reduce/` (`main`)
  - `benchmarks/parallel_shortcircuit_predicates/` (`parallel_shortcircuit_predicates`)
- **Toolchains & Commits:**
  - `ZedPL/zedc` `main` at `27b40723346261b844a3b870865f0032b2dc5e30`
  - `ZedPL/zed-benchmarks` `main` at `c026069c3933008c009d7cb5172301ff3b9f7583`
  - Zed compiler: `s1_v25` (`zed-stage1 0.9.0`, `emit-obj` + `ld.lld -static -nostdlib --build-id=none -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap` against auto-built `libzed_rt_pure_full.a` + `z20a_start.o`, `0 NEEDED`, `0 PT_INTERP`, `0` C-shim/libc symbols)
  - C compiler: `gcc -O3 -ffp-contract=off -std=c11` (`-fopenmp` / `-pthread` / `-lm`)
  - Host: Linux x86-64 (`nproc=2`, sequential pinned execution across `k in {1, 2, 4, 8}`, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ZED_RT_ASSERT_UNIQUE=1`)

---

## 1. Executive Summary

| ID | Severity | Finding | Layer | Primary Locations | Measured Evidence |
|---|---|---|---|---|---|
| **F1** | **CRITICAL** | `wavefront_2d` hits exponential $O(3^{\min(m,n)})$ `Z_TIMEOUT` at `>= 16x16` because `rec_dp` -> `abi_gen_wave_tiled` is not wired into `s1_v25` | Middle-end / `stage1_driver` | `zed-benchmarks/benchmarks/scaling_1to16/zed/wavefront_2d.zed:100-112`; `zedc/zed/selfhost/driver/middle_end/rec_dp_pass.zed:56-66` | `zed$entry$lev_rec` emits 3 direct recursive `call zed$entry$lev_rec` instructions (`0xcee`, `0xd61`, `0xdfc`). Matches C bit-for-bit at `4x4` and `8x8` (`k=1..8`), but times out (`rc=124`) at `16x16` (>5 s), `64x64`, and `256x256` (>60 s), while C completes `256x256` in `1.404 ms`. |
| **F2** | **HIGH** | `Zed@1 == Zed@8` determinism holds across all 11 benchmarks, but **0 of 11** spawn worker threads under `s1_v25` (sequential demotion of `><`, `&&&`/`\|\|\|`, and `for` comprehensions) | Lowering / Runtime | `zedc/zed/selfhost/stage1_driver/lower_surface.zed:440-453`; `lower_surface_ext.zed:203-215`; `zed/prelude/rt_exports_s1_tail/s1_tail_arr_fold_abi.zed:393-409` | **0** parallel runtime symbols (`s1_par_*`, `s1_spawn*`, `clone`, `pthread`) in all 11 linked ELF binaries; **32** `s1_op_closure` + **32** `s1_arr_reduce` sequential loops; `ZED_THREADS`/`ZED_RT_WORKERS` are never read. C scales on `mandelbrot_tile` (`5.966 ms -> 3.398 ms`, `1.76x`), while Zed stays flat (`13.180 ms -> 13.028 ms`, `1.01x`). |
| **F3** | **CRITICAL** | Atomic RC soundness gap blocking true multicore enablement: **0 `lock` instructions** vs **521** non-atomic inline RC stores, **768** non-atomic `s1_rc_drop` calls, and no-op `slab_small_lock` | Low-ZIR / x64 / Runtime | `zedc/zed/backend/x64_full/x64_v11_inline_rc_farr.zed:132-160`; `zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed:98-100,202-214`; `s1_abi_slab_aux.zed:100-109,434-445`; `s1_abi_slab_pool.zed:61-65`; `zed/selfhost/zir/share_promote.zed` | Every inline RC decrement (`mov %r*, -0x10(%r*)`) and runtime `slab_rc_dup_raw`/`slab_rc_drop_entry` uses non-atomic loads/stores; `slab_small_lock(_st) = 0` is a no-op; `zir/share_promote.zed` is not wired into `stage1_driver`. Enabling shared-heap multicore without wiring `share_promote` + atomic RC will cause data races and UAF/double-free. |
| **F4** | **MEDIUM** | Global BigInt cache-line contention hazard: **699** `g_s1_bigint_active` PC32 loads + 4 `lock xadd` instructions per BigInt allocation on one global cache line | Runtime (`s1_abi_bigint`) / x64 | `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed:179-183`; emitted `.o` objects | `par_dijkstra` (`119`), `sharded_event_loop` (`113`), `par_mergesort` (`86`), and `mandelbrot_tile` (`69`) emit dense PC-relative loads of `g_s1_bigint_active`. Any multicore BigInt allocation executes 4 `lock xadd` ops on contiguous global counters (`st`, `st+8`, `st+16`, `st+BI_ST_ACTIVE`), causing MESI RFO bouncing across cores. |
| **F5** | **MEDIUM** | Heavy closure/record boxing in `sharded_event_loop` (`98` `s1_box_alloc`, `192` inline RC stores) drives worst-case `Z/C = 2.987x` (`k=1`) to `5.763x` (`k=8`) | Lowering / RC | `zed-benchmarks/benchmarks/scaling_1to16/zed/sharded_event_loop.zed:188-235,273-325` | `sharded_event_loop` accounts for **69.5%** of all `s1_box_alloc` relocs (`98/141`) and **36.9%** of all inline RC stores (`192/521`) across the 11-benchmark suite. |
| **F6** | **LOW** | Unpadded C per-shard output arrays cause minor writeback false sharing in 6 C baselines (does not affect determinism) | C Benchmarks | `zed-benchmarks/benchmarks/scaling_1to16/c/par_fork.c:80-84`; `multicore_scaling_16c/c/{par_mergesort.c:90-94,par_mapreduce_hash.c:79-83,par_dijkstra.c:171}`; `scaling_1to16/c/{dbsp_inc_join.c:92-96,sharded_event_loop.c:216}` | `results[NUM_BRANCHES]` (`16 x 8 B`) and unpadded `outs[NUM_SHARDS]` structs (`24-40 B` each) share 64-byte cache lines across adjacent worker threads on shard completion. |

---

## 2. Live 1/2/4/8-Core Determinism & C-vs-Zed Parity Results

All 11 benchmarks were compiled with `s1_v25 emit-obj` + `ld.lld -static -nostdlib` against `libzed_rt_pure_full.a` (`18,385,122 B`, 78 members, 0 duplicates, 0 C-shim/libc symbols) and executed strictly sequentially across `k in {1, 2, 4, 8}` with `ZED_THREADS=$k ZED_RT_WORKERS=$k ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ZED_RT_ASSERT_UNIQUE=1` against `gcc -O3 -ffp-contract=off -std=c11` (`OMP_NUM_THREADS=$k C_THREADS=$k`).

| # | Benchmark | Suite | C Threading | Args | Status | `Z@1==Z@8` | `Z@k==C@k` | Leaks | SHA-256 (16 hex) | ELF (B) | C `k=1` (ms) | Z `k=1` (ms) | C `k=8` (ms) | Z `k=8` (ms) | `Z/C` `k=1` | `Z/C` `k=8` |
|---:|---|---|---|---|:---:|:---:|:---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `mandelbrot_tile` | `multicore_scaling_16c` | OpenMP | `256 256` | **PASS** | YES | YES | 0 | `5a722a79067ee561` | 2,045,304 | 5.966 | 13.180 | 3.398 | 13.028 | 2.209x | 3.834x |
| 2 | `par_dijkstra` | `multicore_scaling_16c` | pthreads | `--test` | **PASS** | YES | YES | 0 | `3e39b22328f91aa1` | 2,058,280 | 1.514 | 1.584 | 3.797 | 1.538 | 1.046x | 0.405x |
| 3 | `par_mapreduce_hash` | `multicore_scaling_16c` | OpenMP | `--test` | **PASS** | YES | YES | 0 | `af208d946dc4e451` | 2,036,824 | 2.293 | 0.928 | 3.702 | 0.896 | 0.405x | 0.242x |
| 4 | `par_mergesort` | `multicore_scaling_16c` | OpenMP | `--test` | **PASS** | YES | YES | 0 | `0156b8b8af06292c` | 2,044,896 | 2.218 | 2.013 | 3.095 | 2.000 | 0.908x | 0.646x |
| 5 | `parallel_shortcircuit_predicates` | `parallel_shortcircuit_predicates` | single-thread | `--test` | **PASS** | YES | YES | 0 | `92aa7d201df6202c` | 1,243,912 | 1.045 | 0.811 | 0.938 | 1.820 | 0.776x | 1.940x |
| 6 | `parallel_worksteal_reduce` | `parallel_worksteal_reduce` | single-thread | `50000` | **PASS** | YES | YES | 0 | `2445b5308f970d90` | 2,033,912 | 10.012 | 18.090 | 17.503 | 20.051 | 1.807x | 1.146x |
| 7 | `dbsp_inc_join` | `scaling_1to16` | OpenMP | `--test` | **PASS** | YES | YES | 0 | `08c0095208ffca58` | 1,279,728 | 2.582 | 2.476 | 3.038 | 1.001 | 0.959x | 0.330x |
| 8 | `par_fold` | `scaling_1to16` | OpenMP | `--test` | **PASS** | YES | YES | 0 | `fd9d770b48d5b004` | 2,032,328 | 2.363 | 1.367 | 2.545 | 1.192 | 0.579x | 0.468x |
| 9 | `par_fork` | `scaling_1to16` | OpenMP | `--test` | **PASS** | YES | YES | 0 | `185a7a448c0c8a2a` | 2,032,344 | 1.937 | 1.158 | 2.972 | 0.943 | 0.598x | 0.317x |
| 10 | `sharded_event_loop` | `scaling_1to16` | pthreads | `--test` | **PASS** | YES | YES | 0 | `22e6de1050aca29a` | 1,323,736 | 3.252 | 9.715 | 1.342 | 7.734 | 2.987x | 5.763x |
| 11 | `wavefront_2d` | `scaling_1to16` | OpenMP | `256 256` | **Z_TIMEOUT** | YES* | YES* | 0 | `9f8b2d80bda2` (C) | 1,272,424 | 1.404 | >60,000 | 4.144 | >60,000 | — | — |

\* `wavefront_2d` timed out (`rc=124`) at `256 256` (>60 s), `64 64` (`--test`, >5 s), and `16 16` (>5 s), but passed bit-identical `Zed@1 == Zed@2 == Zed@4 == Zed@8 == C@1 == C@8` at `4 4` (`m=4 n=4 dist1=2 dist2=3 sum=5`) and `8 8` (`m=8 n=8 dist1=4 dist2=4 sum=8`) with `leaks=0`.

### Determinism Analysis (Why All 11 Benchmarks Are Mathematically Deterministic)

1. **Zero floating-point non-associativity:** Even `mandelbrot_tile` uses exact Q16.16 signed fixed-point integer arithmetic (`benchmarks/multicore_scaling_16c/zed/mandelbrot_tile.zed:92-111`, matching `c/mandelbrot_tile.c:57-63`). Every reduction across all 11 benchmarks is exact integer addition (`+`), `min`, `max`, or deterministic shard-index-ordered folding (`0..NUM_SHARDS - 1`).
2. **Canonical shard merge order:** In `par_mergesort` (`c/par_mergesort.c:90-97`, `zed/par_mergesort.zed:184-192`), `par_dijkstra` (`c/par_dijkstra.c:177-183`, `zed/par_dijkstra.zed:261-267`), `par_mapreduce_hash` (`c/par_mapreduce_hash.c:79-86`, `zed/par_mapreduce_hash.zed:182-188`), `par_fork` (`c/par_fork.c:80-91`, `zed/par_fork.zed:127-136`), `dbsp_inc_join` (`c/dbsp_inc_join.c:92-99`, `zed/dbsp_inc_join.zed:201`), and `sharded_event_loop` (`c/sharded_event_loop.c:225-228`, `zed/sharded_event_loop.zed:368`), each shard computes an independent result into its own slot and final checksums are folded sequentially in shard index order `0..15`.
3. **Pure-RT ELF hygiene:** All 11 linked Zed binaries pass static audit (`0 NEEDED`, `0 PT_INTERP`, `0` unresolved symbols, `0` Perceus leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`). Note that `multicore_scaling_16c/run_sweep.sh:50` asserts `elf_sz < 1048576` (1 MiB) for stripped release binaries, whereas unstripped pure-RT static binaries linked against `libzed_rt_pure_full.a` measure `1.24–2.06 MiB` before `strip -s`.

---

## 3. Low-ZIR & Emitted x86-64 ELF64 Telemetry (`s1_v25`)

Every benchmark was checked via `s1_v25 check` and compiled to a relocatable x86-64 ELF64 object via `s1_v25 emit-obj`, then analyzed with `objdump -d -r`.

- **Columns:** `Fns`/`Blks`/`Insts` = Low-ZIR totals from `s1_v25 check`; `ObjB` = emitted `.o` bytes; `rc_drp` = `s1_rc_drop` PLT32 relocs; `int_drp` = `s1_int_drop` relocs; `bi_act` = `g_s1_bigint_active` PC32 relocs; `box` = `s1_box_alloc` relocs; `op_clo` = `s1_op_closure` relocs; `arr_red` = `s1_arr_reduce` relocs; `inl_rc` = inline non-atomic RC stores (`mov %r*, -0x10(%non_rbp)`); `lock` = `lock`-prefixed x86-64 atomic instructions.

| Benchmark | Fns | Blks | Insts | ObjB | `rc_drp` | `int_drp` | `bi_act` | `box` | `op_clo` | `arr_red` | `inl_rc` | `lock` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `mandelbrot_tile` | 9 | 122 | 668 | 39,912 | 64 | 145 | 69 | 4 | 4 | 4 | 32 | 0 |
| `par_mergesort` | 12 | 192 | 994 | 37,896 | 78 | 87 | 86 | 4 | 8 | 8 | 43 | 0 |
| `par_dijkstra` | 15 | 221 | 1,352 | 57,008 | 104 | 144 | 119 | 16 | 6 | 6 | 58 | 0 |
| `par_mapreduce_hash` | 10 | 167 | 882 | 26,944 | 74 | 51 | 63 | 6 | 6 | 6 | 41 | 0 |
| `par_fork` | 10 | 148 | 676 | 18,752 | 33 | 35 | 26 | 1 | 2 | 2 | 25 | 0 |
| `par_fold` | 8 | 92 | 484 | 19,096 | 40 | 30 | 44 | 0 | 4 | 4 | 20 | 0 |
| `wavefront_2d` | 7 | 84 | 515 | 17,152 | 27 | 29 | 35 | 2 | 0 | 0 | 20 | 0 |
| `sharded_event_loop` | 19 | 253 | 2,373 | 86,440 | 176 | 173 | 113 | 98 | 0 | 0 | 192 | 0 |
| `dbsp_inc_join` | 12 | 154 | 838 | 27,392 | 44 | 57 | 55 | 6 | 0 | 0 | 26 | 0 |
| `parallel_worksteal_reduce` | 9 | 76 | 414 | 20,144 | 52 | 40 | 43 | 0 | 2 | 2 | 26 | 0 |
| `parallel_shortcircuit_predicates` | 9 | 180 | 786 | 21,728 | 76 | 32 | 46 | 4 | 0 | 0 | 38 | 0 |
| **11-Benchmark Total** | **120** | **1,689** | **9,982** | **372,464** | **768** | **823** | **699** | **141** | **32** | **32** | **521** | **0** |

---

## 4. Detailed Findings & Exact Code Citations

### F1 (CRITICAL): `wavefront_2d` Exponential Regression (`rec_dp` Not Wired into `s1_v25`)

- **Benchmark source:** `zed-benchmarks/benchmarks/scaling_1to16/zed/wavefront_2d.zed:100-112` defines `lev_rec(a, b, i, j)` as naive 3-way recursion (`lev_rec(a, b, i - 1, j)`, `lev_rec(a, b, i, j - 1)`, `lev_rec(a, b, i - 1, j - 1)`), expecting the middle-end `rec_dp` pass (`zedc/zed/selfhost/driver/middle_end/rec_dp_pass.zed:56-66`, `zedc/zed/selfhost/driver/middle_end/runner.zed:283-292`) to rewrite it into a tiled 2D hyperplane wavefront (`abi_gen_wave_tiled`) matching `zed-benchmarks/benchmarks/scaling_1to16/c/wavefront_2d.c:66-85`.
- **IR / Disassembly proof:** `s1_v25` does not invoke `driver.middle_end.rec_dp_pass`. Inspecting `zed$entry$lev_rec` in `wavefront_2d_zed.o` shows three un-memoized recursive calls:
  - `0xcee`: `call zed$entry$lev_rec` (`R_X86_64_PLT32 zed$entry$lev_rec-0x4`)
  - `0xd61`: `call zed$entry$lev_rec` (`R_X86_64_PLT32 zed$entry$lev_rec-0x4`)
  - `0xdfc`: `call zed$entry$lev_rec` (`R_X86_64_PLT32 zed$entry$lev_rec-0x4`)
- **Impact:** Execution time grows as $O(3^{\min(m,n)})$ instead of $O(m \cdot n)$. `4x4` and `8x8` complete with bit-exact parity (`m=4 n=4 dist1=2 dist2=3 sum=5`; `m=8 n=8 dist1=4 dist2=4 sum=8`), while `16x16` exceeds 5 s and `256x256` exceeds 60 s (`Z_TIMEOUT`), blocking the `100%` 1/2/4/8-core parity gate (`10/11`).
- **Recommendation:** Wire `driver.middle_end.rec_dp_pass` into the `stage1_driver` optimization pipeline before x86-64 lowering (or provide an iterative tiled-wavefront fallback path in `wavefront_2d.zed` if Stage 1 is intentionally pre-`rec_dp`).

---

### F2 (HIGH): Sequential Demotion of `><` (`ParFold`), `&&&`/`|||` (`ParBool`), and Shard Comprehensions

- **Benchmark harnesses:** Both `zed-benchmarks/benchmarks/multicore_scaling_16c/run_sweep.sh:66-70` and `zed-benchmarks/benchmarks/scaling_1to16/run_sweep.sh:65-70` sweep `ZED_THREADS=k ZED_RT_WORKERS=k` for `k in {1, 2, 4, 8}` to validate multicore determinism and scaling.
- **Compiler & runtime citations:**
  - `zedc/zed/selfhost/stage1_driver/lower_surface.zed:440-453`: `step_par_bool_expr` lowers `a &&& b` and `a ||| b` (used in `par_fork.zed:134-143` and `parallel_shortcircuit_predicates.zed:130,153-154`) directly into sequential `#binRhs` frames.
  - `zedc/zed/selfhost/stage1_driver/lower_surface_ext.zed:203-215`: `step_bin_reduce` lowers `arr >< reducer` (used in `mandelbrot_tile.zed:151-152`, `par_mergesort.zed:189-192`, `par_dijkstra.zed:265-267`, `par_mapreduce_hash.zed:186-188`, `par_fork.zed:128`, `par_fold.zed:116-117`, and `parallel_worksteal_reduce/zed/main.zed:115`) to `s1_op_closure` + `s1_arr_reduce`.
  - `zedc/zed/prelude/rt_exports_s1_tail/s1_tail_arr_fold_abi.zed:393-409`: `s1_arr_reduce` iterates sequentially (`while i + 1 < len`) calling `taf_dup_el(el, erc)` and indirect `taf_clo2_bi(clo_ptr, acc, el)` on every element.
  - `ZED_THREADS` and `ZED_RT_WORKERS` have **0 references** across `zedc/zed/selfhost/`, `zedc/zed/prelude/`, and `zedc/zed/backend/`.
- **Observed scaling consequence:** On `mandelbrot_tile 256 256` (2 physical cores), C OpenMP scales from `5.966 ms` (`k=1`) to `3.398 ms` (`k=8`, `1.76x`), whereas Zed stays flat (`13.180 ms -> 13.028 ms`, `1.01x`), pushing `Z/C` from `2.209x` (`k=1`) to `3.834x` (`k=8`). On `sharded_event_loop --test`, C pthreads scale from `3.252 ms` (`k=1`) to `1.342 ms` (`k=8`, `2.42x`), while Zed stays flat (`9.715 ms -> 7.734 ms`), pushing `Z/C` from `2.987x` (`k=1`) to `5.763x` (`k=8`).

---

### F3 (CRITICAL): Non-Atomic Inline RC & Unsynchronized Slab Freelist (Atomic RC Contention & Soundness Audit)

When multicore work-stealing is enabled for `ParFork`/`ParFold`/comprehension fan-out, shared heap values crossing thread boundaries currently face an unguarded data-race hazard rather than atomic RC contention:

1. **Zero `lock` instructions in user codegen:** Across all 11 emitted x86-64 `.o` objects (`372,464 B`), `objdump -d` confirms **0 `lock`-prefixed instructions** vs **521** inline non-atomic RC stores emitted by `emit_inline_rc_drop_fast` (`zedc/zed/backend/x64_full/x64_v11_inline_rc_farr.zed:132-160`), which executes non-atomic load (`mov -0x10(%ptr), %tmp`), `sub $1, %tmp`, and store (`mov %tmp, -0x10(%ptr)`).
2. **Non-atomic runtime RC fast paths:**
   - `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed:202-214`: `slab_rc_drop_entry` (exported as `s1_rc_drop` at line 238, `768` call sites across the 11 benchmarks) performs non-atomic `rc = slab_load_u64(p - 16); slab_store_u64(p - 16, rc - 1)`.
   - `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_slab_aux.zed:100-109,434-445`: `slab_rc_dup_raw` and `slab_rc_drop_raw` similarly mutate `p - 16` non-atomically.
3. **No-op slab lock & non-atomic global slab counters:**
   - `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_slab_pool.zed:61-65`: `slab_small_lock(_st: int) -> int = 0;` and `slab_small_unlock(_st: int) -> int = 0;` are explicit single-threaded no-ops.
   - `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed:98-100`: `slab_alloc_finish` updates global slab statistics (`st`, `st+8`, `st+16`) with plain non-atomic load-add-store.
4. **Unwired ZIR share-promotion pass:** `zedc/zed/selfhost/zir/share_promote.zed` implements `collect_required_promote_sites` to identify values escaping into parallel regions (so thread-local objects keep non-atomic RC while shared objects promote to atomic RC), but `stage1_driver` has **0 imports or calls** to `zir.share_promote`.

**Recommendation:** Before enabling multi-threaded worker pools in `libzed_rt_pure_full.a`:
1. Wire `zir.share_promote` into `stage1_driver` so only values crossing `ParFork`/`ParFold` boundaries are promoted to atomic RC (preserving 0-lock fast-path RC for thread-local shard allocations like `par_mergesort` ping-pong buffers and `par_dijkstra` heaps).
2. Replace `slab_small_lock` no-ops with per-thread slab magazines (TLS freelists) rather than a single global spinlock, avoiding cross-core allocator contention at 4/8/16 cores.

---

### F4 (MEDIUM): Global `g_s1_bigint_active` Read Pressure & 4x `lock xadd` Contention

- **Location:** `zedc/zed/prelude/rt_exports_s1_abi/s1_abi_bigint.zed:179-183`
- **Mechanism:** Every BigInt allocation executes four atomic `lock xadd` updates on a single global state cache line:
  - `bi_atomic_add_u64(st, 1)` (line 179)
  - `bi_atomic_add_u64(st + 8, nb)` (line 180)
  - `bi_atomic_add_u64(st + 16, 1)` (line 181)
  - `bi_atomic_add_u64(st + BI_ST_ACTIVE, 1)` (line 183)
- **Measured exposure:** Across the 11 benchmarks, emitted x86-64 objects contain **699** PC-relative reads of `g_s1_bigint_active` (`par_dijkstra`: `119`, `sharded_event_loop`: `113`, `par_mergesort`: `86`, `mandelbrot_tile`: `69`, `par_mapreduce_hash`: `63`, `dbsp_inc_join`: `55`, `parallel_shortcircuit_predicates`: `46`, `par_fold`: `44`, `parallel_worksteal_reduce`: `43`, `wavefront_2d`: `35`, `par_fork`: `26`). Because all 11 benchmarks stay within 63-bit small integers, `g_s1_bigint_active` remains `0` and the cache line stays in Shared (S) state today; however, under any multicore workload that allocates BigInts concurrently, the 4 `lock xadd` writes on `st` will continuously invalidate `g_s1_bigint_active` across all cores.
- **Recommendation:** Place `g_s1_bigint_active` on its own read-mostly 64-byte cache line separate from the mutable `st` allocation counters, and make per-thread BigInt counters thread-local (aggregated only at `s1_verify_live_zero`).

---

### F5 (MEDIUM): Closure/Record Boxing Concentration in `sharded_event_loop`

- **Location:** `zed-benchmarks/benchmarks/scaling_1to16/zed/sharded_event_loop.zed:188-235,273-325`
- **Evidence:** `sharded_event_loop` emits **98** `s1_box_alloc` calls, **192** inline RC stores, **176** `s1_rc_drop` calls, and **173** `s1_int_drop` calls (`ObjB = 86,440 B`, `2,373` Low-ZIR instructions) — accounting for **69.5%** of all `s1_box_alloc` calls across the 11 benchmarks. Returning `(BoundedChan, int, int, bool)` tuples from `chan_pop` (`sharded_event_loop.zed:226`) and passing `BoundedChan` by value through `chan_push` (`line 215`) triggers repeated tuple/record boxing and RC churn, explaining why `sharded_event_loop` has the worst single-core ratio (`Z/C = 2.987x` at `k=1`, `5.763x` at `k=8`).

---

### F6 (LOW): Minor Unpadded Output Arrays in C Baselines

Six C baselines write per-shard results into contiguous unpadded stack arrays on shard completion:
- `benchmarks/scaling_1to16/c/par_fork.c:80-84` (`int64_t results[NUM_BRANCHES]`, 8-byte stride)
- `benchmarks/multicore_scaling_16c/c/par_mergesort.c:90-94` (`ChunkOut outs[NUM_CHUNKS]`)
- `benchmarks/multicore_scaling_16c/c/par_mapreduce_hash.c:79-83` (`HashShardOut outs[NUM_SHARDS]`)
- `benchmarks/multicore_scaling_16c/c/par_dijkstra.c:171` (`ShardOut *outs`)
- `benchmarks/scaling_1to16/c/dbsp_inc_join.c:92-96` (`JoinShardOut outs[NUM_SHARDS]`)
- `benchmarks/scaling_1to16/c/sharded_event_loop.c:216` (`ShardOut *outs`)

Because each worker writes its slot only once after completing the entire shard, this causes at most one final-store RFO per shard and zero non-determinism; padding each output struct with `_Alignas(64)` eliminates even that tail-store bounce at 8–16 cores.
