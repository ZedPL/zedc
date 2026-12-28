# Wave 224 Audit (w224_11): DP Benchmarks Audit (Knapsack, LCS, Edit Distance, Viterbi, Matrix-Chain) — 2D Packed-Array Reuse & C Parity

- **Task ID**: `w224_11_bench_audit_dp_knapsack_lcs`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`27b40723`)
- **Benchmark Corpus (`ZedPL/zed-benchmarks`)**: `HEAD` (`c026069`) — 7 DP benchmark suites (9 `.zed` entry points + 7 C11 baselines) covering LCS, Edit Distance (scalar, ring-2, anti-diagonal ring-3, banded, all-pairs, recursive, tiled 2D wavefront), DAG DP, Bellman-Ford, and Weighted Interval Scheduling; **3 of 5 requested DP families (Knapsack, Viterbi, Matrix-Chain) are absent from `ZedPL/zed-benchmarks`** and were additionally probed with standalone `s1_v25` diagnostic kernels.
- **Method**: Audited all C and Zed sources line-by-line for algorithmic and memory-layout parity, ran `s1_v25 check` and `s1_v25 emit-obj` on all 9 benchmark entry points plus 3 synthetic probes (Knapsack, Viterbi, Matrix-Chain), disassembled all 12 emitted ELF64 objects with `objdump -dr` to separate hot inner loops from cold overflow/fallback stubs, and cross-referenced every missed optimization directly against `zed/selfhost/stage1_driver/`.

---

## Executive Summary

| Gate / Category | Result | Key Findings |
|---|---|---|
| Requested 5-Family Coverage | **2 / 5 PRESENT, 3 ABSENT** | **Present**: LCS (`wavefront_dp_lcs`), Edit Distance (`levenshtein_dp`, `levenshtein_rec`, `levenshtein_wavefront`, `bddicken_levenshtein`, `graph_and_dp_suite`, `scaling_1to16/wavefront_2d`). **Absent (0 files in repo)**: Knapsack, Viterbi, Matrix-Chain Multiplication. |
| `s1_v25 check` & `emit-obj` | **9 / 9 PASS** | All 9 benchmark `.zed` entry points typecheck and emit ELF64 objects cleanly (`17.1 KB`–`137.5 KB`); all 3 diagnostic probes also pass (`7.3 KB`–`14.8 KB`). |
| Recursive-to-Wavefront DP | **P0 MISS (0 / 2 LOWERED)** | Both `levenshtein_rec/zed/main.zed:83` and `scaling_1to16/zed/wavefront_2d.zed:100` retain **6 recursive `call zed$entry$lev_rec`** sites (`O(3^(m+n))` blowup). `s1_v25` predates `ir_opt_rec_dp` (`0` symbols in binary), and `origin/main` (`ir_opt_rec_dp_emit.zed:1-5`) only emits sequential `Ring2`, not `abi_gen_wave_tiled` (`0` matches in `zedc/zed/`). |
| Packed-Array Read Hoisting | **P1 SYSTEMIC MISS** | `ir_opt_flat_arr_hoist.zed:97` (`arr_ro_lp`) aborts on **any** `IR[#store_i64]` in the loop. Because Pass `#13` (`ir_opt_arr_uniq`) lowers `cur.set(...)` to raw `store_i64` before Pass `#30` (`ir_opt_flat_arr_hoist`), read-only sequence arrays (`b[j]` in `levenshtein_dp` & `dp_ring2`, `r[w]`/`sb4[w]` in `bddicken_levenshtein`) remain `call s1_arr_get_unchecked` inside the `O(m*n)` inner loop. |
| Rolling-Row / Multi-Array Reuse | **P1 PARTIAL** | Single-buffer writes hoist to raw stores (`mov %reg,(%r14)`), but rolling-row reads (`prev[jp1]` in `wavefront_dp_lcs`, `prev[j1]` in `dp_ring2`, all 5 reads in `dp_antidiag`) still reload `meta` (`and $0x4000`), `len`, and `data` every cell. `graph_and_dp_suite::banded_row` allocates a fresh 17-elem array per row (`s1_arr_empty` + `s1_arr_push_rc`) instead of reusing 2 buffers like C. |
| 2D Indexed-Family Lowering | **P1 HASH-MAP FALLBACK** | `levenshtein_dp/variants/zed_family_2d.zed:88-93` (`d[i in 1..=m][j in 1..=n]`) lowers to nested hash maps (`s1_map_new:8`, `s1_map_index_get:36`, `s1_map_set_rc:16`, `s1_rc_drop:48`), whereas flat 1D `dp[i * n + j]` in the Matrix-Chain probe lowers to `raw_stores=1`, `calls=[]`. |
| Unwired Array/BCE Passes | **P1 (5 ORPHANED)** | `ir_opt_v12_flat_arr_ptr_hoist`, `ir_opt_v12_loop_cow_hoist`, `ir_opt_v11_dense_tensor_bce_licm`, `ir_opt_iv_nonneg_bce`, and `ir_opt_arr_uniq_reorder` have **0 pipeline call sites** in `ir_opt_pipeline.zed` / `ir_opt_pipeline_beyond_perceus.zed`. |
| BigInt Guards & C Parity | **P2 SYSTEMIC** | Every bounded-int DP inner loop emits `movabs $0x5a45444249000000` (`"ZEDBI"`) sentinel checks (1–4 per cell), redundant `if j1 < cur.len` branches, and 8-byte tagged `[int]` rows vs C's 4-byte `int32_t` / 1-byte `uint8_t`. `bddicken_levenshtein` diverges algorithmically (Zed 4×4 bit-packed tile vs C scalar 1×1). |

---

## 1. Five-Family Corpus Coverage & Compile Matrix

### 1.1 Requested DP Family Coverage in `ZedPL/zed-benchmarks`

| DP Family | Status in `zed-benchmarks` | Audited Benchmarks / Diagnostic Probes | 2D Packed-Array Reuse Pattern |
|---|---|---|---|
| **Knapsack (0/1 / Unbounded)** | **ABSENT** (`0` files) | Synthetic probe `knapsack_1d_rev` (`7,352` B) | 1D reverse-sweep `dp[w] = max(dp[w], dp[w-wt]+val)` in-place reuse |
| **LCS (Weighted 2D)** | **PRESENT** (1 suite) | `benchmarks/wavefront_dp_lcs/{c,zed}/main.{c,zed}` | 2 rolling rows (`prev`, `curr`) swapped per outer `i` |
| **Edit Distance (Levenshtein)** | **PRESENT** (6 suites, 8 `.zed` files) | `levenshtein_dp` (+ 2 variants), `levenshtein_rec`, `levenshtein_wavefront` (`ring2` + `antidiag`), `bddicken_levenshtein`, `graph_and_dp_suite` (`banded_edit` + DAG/BF/Intervals), `scaling_1to16/wavefront_2d` | Single-row in-place (`levenshtein_dp`, `bddicken`), ring-2 (`dp_ring2`), ring-3 anti-diag (`dp_antidiag`), banded (`graph_and_dp_suite`), 2D family (`zed_family_2d`), recursive (`lev_rec`) |
| **Viterbi (HMM Decoding)** | **ABSENT** (`0` files) | Synthetic probe `viterbi_dp` (`14,808` B) | 2 rolling score rows + flat 2D `bp[t * S + s]` backpointer writes |
| **Matrix-Chain Multiplication** | **ABSENT** (`0` files) | Synthetic probe `matrix_chain` (`12,080` B) | Triangular 2D flat `dp[i * n + j]` in-place writes + `O(n^3)` strided reads |

### 1.2 Full 9-Benchmark + 3-Probe `s1_v25` Compile, Emit & Hot-Loop Matrix

| # | Benchmark / Probe | Zed Source Path | `check` | `emit-obj` | Object Size | Hot Inner-Loop Disassembly Summary (Fast Path) |
|---|---|---|---|---|---|---|
| 1 | `wavefront_dp_lcs` | `benchmarks/wavefront_dp_lcs/zed/main.zed` | PASS | PASS | 28,352 B | **P1/P2**: `b[j]` & `dst.set` raw-hoisted (`0` calls), but `prev[jp1]` re-checks `meta&0x4000`+`len`+`data` every cell (`0x1480..0x14ac`), 1 BigInt check, `MAX_SCORE` clamp, redundant `jp1 < dst.len` |
| 2 | `levenshtein_dp` | `benchmarks/levenshtein_dp/zed/main.zed` | PASS | PASS | 24,360 B | **P1**: `cur[j1]`/`cur.set` hoisted (`%r14`), but `b[j]` calls **`s1_arr_get_unchecked`** + `g_s1_bigint_active` every cell (`0x116a`), 2 BigInt checks, `MAX_N` clamp, redundant `j1 < cur.len` |
| 3 | `levenshtein_dp` (`zed_family_2d`) | `benchmarks/levenshtein_dp/variants/zed_family_2d.zed` | PASS | PASS | 34,816 B | **P1**: `d[i][j]` lowers to **nested hash maps** (`s1_map_new:8`, `s1_map_index_get:36`, `s1_map_set_rc:16`, `s1_rc_drop:48`) |
| 4 | `levenshtein_dp` (`zed_rows_tailrec`) | `benchmarks/levenshtein_dp/variants/zed_rows_tailrec.zed` | PASS | PASS | 28,560 B | **P1**: `row_pass` (`0xf37..0x19ae`) retains checked/fallback array accesses (`s1_arr_get_checked:4`, `s1_arr_set_checked_rc:2`, `s1_rc_drop:2`) |
| 5 | `levenshtein_rec` | `benchmarks/levenshtein_rec/zed/main.zed` | PASS | PASS | 23,280 B | **P0**: `zed$entry$lev_rec` retains **6 recursive self-calls** (`O(3^(m+n))`); `ir_opt_rec_dp` absent in `s1_v25` |
| 6 | `levenshtein_wavefront` | `benchmarks/levenshtein_wavefront/zed/{main,dp_ring2,dp_antidiag}.zed` | PASS | PASS | 75,704 B | **P1**: `dp_ring2` calls **`s1_arr_get_unchecked`** on `b[j]` (`0x4d55`) & re-checks `prev[j1]` `meta`/`len`/`data` (`0x4d1d..0x4d4a`); `dp_antidiag` re-checks `meta`/`len`/`data` on all 5 reads (`0x1ddb..0x1eaa`) |
| 7 | `bddicken_levenshtein` | `benchmarks/bddicken_levenshtein/zed/main.zed` | PASS | PASS | 90,776 B | **P1/P2**: `step_4rows4` calls **`s1_arr_get_unchecked`** twice (`r[w]` at `0x5421`, `sb4[w]` at `0x5440`) + reloads `sb4->len` (`0x540e`); beats C only via manual 4×4 bit-packed tile (algorithmic parity divergence) |
| 8 | `graph_and_dp_suite` | `benchmarks/graph_and_dp_suite/zed/graph_and_dp_suite.zed` | PASS | PASS | 137,496 B | **P1**: `banded_row` allocates fresh 17-elem array per row (`s1_arr_empty`+`s1_arr_push_rc` vs C buffer swap); `run_dag_dp` calls non-inlined `relax_dag_edge` (6 sites); `run_bellman_ford` & `run_weighted_intervals` keep checked fallback bloat |
| 9 | `scaling_1to16/wavefront_2d` | `benchmarks/scaling_1to16/zed/wavefront_2d.zed` | PASS | PASS | 17,152 B | **P0**: `zed$entry$lev_rec` retains **6 recursive self-calls** (`--test` `64x64` hangs exponentially); `abi_gen_wave_tiled` does not exist in `zedc/zed/` |
| P1 | *Probe: Knapsack 0/1* | *(standalone diagnostic)* | PASS | PASS | 7,352 B | Inner `w` loop (`0x370..0x474`): `raw_stores=1`, `meta_0x4000=0`, `calls=[]`, **4 BigInt checks**; outer `i` loop (`0x2f7..0x485`) keeps `s1_arr_get_unchecked` on `weights[i]`, `values[i]` |
| P2 | *Probe: Viterbi HMM* | *(standalone diagnostic)* | PASS | PASS | 14,808 B | Inner `p` loop (`0x770..0x7cf`): `calls=[]`, 1 BigInt check; middle `s` loop (`0x616..0x883`) hoists only 1 of 2 mutated arrays (`meta_0x4000=1` remains on `bp`/`em_tbl`) |
| P3 | *Probe: Matrix-Chain* | *(standalone diagnostic)* | PASS | PASS | 12,080 B | Inner `k` loop (`0x590..0x6c4`): `calls=[]`, `meta_0x4000=0`, **4 BigInt checks**; middle `i` loop (`0x716..0x983`) lowers `d1.set(i*n+j, best)` to `raw_stores=1` |

---

## 2. Detailed Engineering Findings

### Finding P0-1: `ir_opt_rec_dp` Absent in `s1_v25` & Parallel `abi_gen_wave_tiled` Absent in `origin/main` (`levenshtein_rec`, `scaling_1to16/wavefront_2d`)

- **Severity**: **P0 (Exponential Complexity Blowup / Hard Runtime Hang)**
- **Affected Benchmarks**:
  - `benchmarks/levenshtein_rec/zed/main.zed:83-95` (`lev_rec`) vs `benchmarks/levenshtein_rec/c/main.c:57-74` (C two-row iterative DP).
  - `benchmarks/scaling_1to16/zed/wavefront_2d.zed:1-5,100-112` (`lev_rec`) vs `benchmarks/scaling_1to16/c/wavefront_2d.c:51-102` (C11 OpenMP 64×64 anti-diagonal tiled 2D wavefront).
- **Disassembly Evidence**:
  - `levenshtein_rec.o :: zed$entry$lev_rec` (`459` insns, `0xf7a..0x159f`): **6 direct recursive `call zed$entry$lev_rec`** instructions (`3` in the fast path, `3` in the BigInt path), plus `s1_arr_get_checked:4`, `s1_int_sub_slow:6`, `s1_int_drop:11`.
  - `scaling_wavefront_2d.o :: zed$entry$lev_rec` (`459` insns, `0xc6a..0x128f`): identical **6 direct recursive `call zed$entry$lev_rec`** instructions. Executing `wavefront_2d --test` (`64 x 64`) or default (`1024 x 1024`) requires `O(3^(m+n))` calls and cannot terminate.
- **Exact Root Causes in `zedc`**:
  1. **Stale `s1_v25` bootstrap**: `strings` inspection of `s1_v25` confirms `optimize_arr_uniq_fn` and `optimize_flat_arr_hoist_fn` are present, but `optimize_rec_dp` has **0 symbols** in `s1_v25`.
  2. **Pass-ordering mismatch in `origin/main`**: `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:406,472` schedules Pass `#37` (`optimize_rec_dp_fn`) right before workspace pass `-5` (`optimize_pgo_inline_workspace` in `ir_opt_pipeline_beyond_perceus.zed:61`), which runs **before** workspace pass `-7` (`optimize_bigint_elim_workspace_with_sigs` at `ir_opt_pipeline_beyond_perceus.zed:62`). Before `-7`, `int` arithmetic in `lev_rec` (`i - 1`, `j - 1`, `d_up + 1`) is still checked/BigInt-guarded, while `ir_opt_rec_dp.zed:52-60,89` rejects `ir_is_rt_op(op)` and any external call outside its allowlist (omitting `s1_int_add_slow`/`s1_int_sub_slow`/`s1_int_cmp_slow`).
  3. **Missing parallel tiled wavefront lowering**: `scaling_1to16/zed/wavefront_2d.zed:1-5` documents that `lev_rec` lowers to lock-free tiled 2D hyperplane wavefronts (`abi_gen_wave_tiled`) scaling across 1–16 cores to match `scaling_1to16/c/wavefront_2d.c:69-99`. However, `zed/selfhost/stage1_driver/ir_opt_rec_dp_emit.zed:1-5` only implements a single-threaded `Ring2` two-row loop, and `abi_gen_wave_tiled` has **0 occurrences** anywhere in `zedc/zed/`.
- **Recommended Action**: Re-bootstrap `s1_v25` from `origin/main` after moving or re-running Pass `#37` (`ir_opt_rec_dp`) after `-7` (`ir_opt_bigint_elim`), and either implement tiled parallel wavefront emission for `scaling_1to16/wavefront_2d` or update `wavefront_2d.zed` to use an explicit tiled wavefront matching `c/wavefront_2d.c`.

---

### Finding P1-1: `ir_opt_flat_arr_hoist` Aborts on Any `IR[#store_i64]`, Leaving `s1_arr_get_unchecked` Calls Inside `O(m*n)` DP Inner Loops

- **Severity**: **P1 (Primary Cause of 5.20× Slowdown vs C on `levenshtein_dp`)**
- **Affected Benchmarks**:
  - `benchmarks/levenshtein_dp/zed/main.zed:106-118` (`edit_rows`, line 113 `bj = b[j]`).
  - `benchmarks/levenshtein_wavefront/zed/dp_ring2.zed:21-35` (`lev_ring2`, line 28 `bj = b[j]`).
  - `benchmarks/bddicken_levenshtein/zed/main.zed:291-310,318-359` (`step_row4` lines 296-297, `step_4rows4` lines 326-327 `rw = r[w]; sw = sb4[w]`).
  - *Knapsack diagnostic probe* (`knapsack_1d_rev`, outer loop reads `weights[i]`, `values[i]`).
- **Disassembly Evidence**:
  - `levenshtein_dp.o :: zed$entry$edit_rows` (fast inner loop `0x1150..0x123e`):
    - `cur[j1]` (`0x1160: mov (%r14),%r15`) and `cur.set(j1, v)` (`0x1226: mov %rdi,(%r14)`) ARE raw-pointer hoisted by `ir_opt_arr_uniq`.
    - Immediately between them at `0x116a`, `b[j]` executes **`call s1_arr_get_unchecked`** followed by `0x1172: mov g_s1_bigint_active(%rip),%r11; test %r11,%r11; jne 0x1aa6` on **every single cell** (`4.8e7` calls at `N = 8,000`).
  - `levenshtein_wavefront.o :: dp__ring2$lev_ring2` (fast inner loop `0x4d10..0x4e36`):
    - `b[j]` executes **`0x4d55: call s1_arr_get_unchecked`** + `0x4d5d: mov g_s1_bigint_active(%rip),%r11` every cell.
  - `bddicken_levenshtein.o :: zed$entry$step_4rows4` (fast inner loop `0x53f0..0x57a4`):
    - `r[w]` executes **`0x5421: call s1_arr_get_unchecked`** and `sb4[w]` executes **`0x5440: call s1_arr_get_unchecked`**, plus `0x540e: mov (%rax),%rdi` reloads `sb4->len` every iteration.
- **Exact Root Cause in `zedc`**:
  - In `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed:62`, Pass `#13` (`ir_opt_arr_uniq`) runs **before** Pass `#30` (`ir_opt_flat_arr_hoist`).
  - Pass `#13` successfully converts the mutated DP row `cur.set(j1, v)` into an inline raw `IR[#store_i64]`.
  - When Pass `#30` (`ir_opt_flat_arr_hoist`) runs next, its read-only loop predicate `arr_ro_lp` (`zed/selfhost/stage1_driver/ir_opt_flat_arr_hoist.zed:79-115`) checks every instruction in the loop and **unconditionally aborts at line 97**:
    ```zed
    if o == IR[#store_i64] || o == IR[#store_f64] || o == IR[#call_indirect] || o == IR[#wipe] {
        ok' = false;
    }
    ```
  - Because `arr_ro_lp` does not distinguish a store to a provably disjoint `RC == 1` destination array (`cur` / `r`) from a mutation of the read-only input array (`b` / `sb4`), hoisting the DP output array **poisons** hoisting of all read-only input arrays in the exact same loop!
- **Recommended Action**: In `ir_opt_flat_arr_hoist.zed:97`, allow `IR[#store_i64]`/`IR[#store_f64]` whose base pointer is proven disjoint from `arr` (under Zed's value semantics, any uniquely-owned `RC == 1` `arr_uniq` destination buffer is strictly non-aliasing with any distinct loop-invariant read-only parameter array `arr`).

---

### Finding P1-2: Rolling-Row & Anti-Diagonal Read Buffers Fail Header Hoisting (`wavefront_dp_lcs`, `dp_ring2`, `dp_antidiag`, Viterbi)

- **Severity**: **P1 (Per-Cell Header/Tag/Bounds Reload Overhead)**
- **Affected Benchmarks**:
  - `benchmarks/wavefront_dp_lcs/zed/main.zed:160-173` (`wavefront_lcs`, line 166 `up = prev[jp1] else #outOfBounds -> @sentinel 0`).
  - `benchmarks/levenshtein_wavefront/zed/dp_ring2.zed:21-35` (`lev_ring2`, line 27 `up = prev[j1] else #outOfBounds -> @sentinel 0`).
  - `benchmarks/levenshtein_wavefront/zed/dp_antidiag.zed:28-44` (`lev_antidiag`, lines 35–39 `diag1[j]`, `diag1[jm1]`, `diag2[jm1]`, `a[im1]`, `b[jm1]`).
  - *Viterbi diagnostic probe* (`viterbi_dp`, middle `s` loop updating both `curr` and `bp`).
- **Disassembly Evidence**:
  - `wavefront_dp_lcs.o :: zed$entry$wavefront_lcs` (`0x1470..0x1592`): while `b[j]` (`%r13`) and `dst.set(jp1, cand)` (`%r15`) are raw-pointer hoisted with `0` calls, `prev[jp1]` executes 8 instructions of full header re-validation on **every cell** (`0x1480..0x14ac`):
    - `0x1480: mov -0x8(%r14),%r12` (`prev->meta`)
    - `0x1488: and $0x4000,%r12; je 0x19eb` (flat-array tag check)
    - `0x1495: mov (%r14),%r12; cmp %r12,%r9; jae 0x19eb` (`prev->len` reload + bounds check)
    - `0x14a1: mov 0x10(%r14),%r12; mov (%rax,%r12,1),%r12` (`prev->data` reload + load)
  - `levenshtein_wavefront.o :: dp__ring2$lev_ring2` (`0x4d1d..0x4d4a`): identical 8-instruction reload of `prev->meta`, `and $0x4000`, `prev->len`, and `prev->data` on every cell.
  - `levenshtein_wavefront.o :: dp__antidiag$lev_antidiag` (`0x1ddb..0x1eaa`): **all 5 reads** (`diag1[j]`, `diag1[jm1]`, `diag2[jm1]`, `a[im1]`, `b[jm1]`) re-check `meta & 0x4000`, `len`, and `data` inside the inner anti-diagonal loop (`0` read arrays hoisted).
  - *Viterbi probe* (`viterbi_dp`, `0x616..0x883`): when a single loop mutates two distinct packed arrays (`c.set(s, ...)` and `b.set(idx, ...)`), `ir_opt_arr_uniq` hoists only one (`meta_0x4000=1` remains in the loop).
- **Exact Root Cause in `zedc`**:
  - `ir_opt_arr_uniq` (`zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed:1-6` + `ir_opt_arr_uniq_helpers.zed:351` `au_find_plan`) builds a single `AuPlan` per loop for one mutated lineage, leaving other loop-invariant read arrays (`prev`, `diag1`, `diag2`, `a`, `b`) and secondary mutated arrays (`bp`) unhoisted when `ir_opt_flat_arr_hoist` rejects the loop due to `IR[#store_i64]` (Finding P1-1) or shifted indices (`j + 1`, `j - 1`, `d - j - 1`).
- **Recommended Action**: Extend `ir_opt_arr_uniq` to hoist multiple disjoint `RC == 1` mutated arrays per loop (needed for Viterbi `curr`+`bp` and DAG DP `best`+`ways`), and relax `ir_opt_flat_arr_hoist` (Finding P1-1) plus affine `j ± 1` bounds hoisting for read-only rolling rows.

---

### Finding P1-3: 2D Indexed-Family Syntax Lowers to Nested Hash Maps Instead of Packed 2D Arrays (`levenshtein_dp/variants/zed_family_2d.zed`)

- **Severity**: **P1 (Order-of-Magnitude Memory & Speed Penalty for Declarative 2D DP)**
- **Affected Benchmark**: `benchmarks/levenshtein_dp/variants/zed_family_2d.zed:87-108` (`edit_table`, lines 88–93 `d[i in 1..=m][j in 1..=n] = ... with d[0][j in 0..=n] = j, d[i in 1..=m][0] = i`).
- **Disassembly Evidence**:
  - `levenshtein_dp_family_2d.o :: zed$entry$edit_table` (`2,556` insns, `0x10c0..0x3e19`):
    - `s1_map_new`: **8** (in-loop) + **2** (out-loop)
    - `s1_map_index_get`: **36**
    - `s1_map_set_rc`: **16**
    - `s1_map_get`: **8**
    - `s1_rc_drop`: **48**, `s1_int_drop`: **46**
  - Every `d[i - 1][j]`, `d[i][j - 1]`, `d[i - 1][j - 1]` cell lookup performs two hash-map probes and RC operations instead of direct 2D flat-array indexing or rolling-row ring-2 reuse, AND materializes the full `O(m*n)` table as nested hash maps.
- **Contrast with Flat 2D Packed Array (Matrix-Chain Probe)**:
  - In `probe_matrix_chain.o :: zed$entry$matrix_chain`, indexing a flat 1D `[int]` array as `d1[i * n + k]`, `d1[(k + 1) * n + j]`, and `d1.set(i * n + j, best)` emits `calls=[]`, `meta_0x4000=0` in the inner `k` loop (`0x590..0x6c4`) and `raw_stores=1` in the middle `i` loop (`0x716..0x983`) — proving flat 2D packed-array reuse works cleanly when lowered to contiguous `[int]`.
- **Recommended Action**: Lower dense integer-range 2D indexed families `d[i in lo..=hi][j in lo2..=hi2]` to a contiguous flat packed `[int]` of size `(hi - lo + 1) * (hi2 - lo2 + 1)` (or rolling 2-row buffer when lag is bounded by `i - 1` and only final row/col are live) rather than nested `Map<int, Map<int, int>>`.

---

### Finding P1-4: Per-Row Heap Allocation & Helper-Call Barrier in `graph_and_dp_suite` vs C

- **Severity**: **P1 (C-vs-Zed Memory-Reuse Parity Violation)**
- **Affected Benchmark**: `benchmarks/graph_and_dp_suite/zed/graph_and_dp_suite.zed:62-202` vs `benchmarks/graph_and_dp_suite/c/graph_and_dp_suite.c:36-180`.
- **Concrete Parity & IR Findings**:
  1. **`run_banded_edit` / `banded_row` (`zed:163-202` vs `c:140-180`)**:
     - C (`c:141-142,171-173`) allocates `prev` and `curr` (`17 × 8 B = 136 B` each) **once** and swaps pointers (`tmp = prev; prev = curr; curr = tmp`) with **0** per-row heap allocations.
     - Zed (`zed:163-181`) writes `banded_row(prev, i, n)` with `initial .curr: [int] = []; ... curr' = curr.push(val);`, allocating a **brand-new `[int]` heap array** (`s1_arr_empty:1`, `s1_arr_push_rc:4`, `s1_arr_get_checked:8`, `s1_rc_drop:2`) and freeing `prev` on **every single row `i = 1..=n`** (`8,192` allocations/frees at `N = 8,192`)! This directly contradicts the README claim of rolling-row FIP in-place reuse on Kernel 4.
  2. **`run_dag_dp` (`zed:62-93` vs `c:36-68`)**:
     - Zed threads two mutated arrays `(best, ways)` through `relax_dag_edge` (`zed:62-70`, 3 calls per `u`). In `graph_and_dp_suite.o`, `zed$entry$relax_dag_edge` is **not inlined** (6 call sites in `zed$entry$run_dag_dp` at `0x1060..0x24a6`), forcing per-edge `s1_arr_get_checked:4` and `s1_arr_set_checked_rc:6` inside `relax_dag_edge` (`0x765..0xffd`) and preventing `ir_opt_arr_uniq` from hoisting either `best` or `ways`.
  3. **`run_bellman_ford` (`zed:96-130` vs `c:70-107`)**:
     - `zed$entry$run_bellman_ford` (`2,633` insns) inlines `relax_bf_edge` on the fast path (`indexed_mem8=7` in `0x2da0..0x339d`), but bloats to `2,633` instructions with 14 `s1_arr_set_checked_rc` and 16 `s1_arr_get_checked` cold/slow fallback calls across the duplicated BigInt half (`0x3b81..0x5633`).
- **Recommended Action**: Rewrite `graph_and_dp_suite.zed:163-202` to pre-allocate two 17-element rows `(prev, curr)` and update `curr.set(k, val)` in place with `(prev', curr') = (next_curr, prev)` matching C `1:1`; inline `relax_dag_edge` or enable multi-array `ir_opt_arr_uniq` for `(best, ways)`.

---

### Finding P1-5: Five Implemented Array/DP/BCE Optimization Passes Are Unwired in `ir_opt_pipeline.zed`

- **Severity**: **P1 (Systemic Pipeline Wiring Gap)**
- **Verified Call-Site Audit (`zed/selfhost/stage1_driver/`)**:
  The following 5 passes exist in `zed/selfhost/stage1_driver/` and directly target DP packed-array reuse, CoW check hoisting, and bounds-check elimination, yet have **0 production call sites** in `ir_opt_pipeline.zed` and `ir_opt_pipeline_beyond_perceus.zed`:
  1. `ir_opt_v12_flat_arr_ptr_hoist.zed` — `0` external callers across `stage1_driver/`.
  2. `ir_opt_v12_loop_cow_hoist.zed` — `0` external callers across `stage1_driver/`.
  3. `ir_opt_v11_dense_tensor_bce_licm.zed` — `0` external callers across `stage1_driver/`.
  4. `ir_opt_iv_nonneg_bce.zed` — `0` pipeline callers (imported only by `tests/perf_bce_ivsr_unroll4_slp_rtg_tests.zed:26`).
  5. `ir_opt_arr_uniq_reorder.zed` — `0` pipeline callers (imported only by `tests/audit_60e_d48_b260_c150_c152_rtg_tests.zed:28` and `tests/audit_w171_01_d48_b260_rtg_tests.zed:26`).
  - *(Note: `ir_opt_v12_i64_range_narrow.zed` IS wired internally via `ir_opt_flat_arr_hoist.zed:362`, and `ir_opt_arr_uniq_push`/`ir_opt_arr_uniq_sink` are wired via `ir_opt_arr_uniq.zed:16-17`.)*
- **Recommended Action**: Wire `ir_opt_arr_uniq_reorder`, `ir_opt_iv_nonneg_bce`, and `ir_opt_v12_loop_cow_hoist` into `bp_pipeline_seq()` (`ir_opt_pipeline_beyond_perceus.zed:61-64`) behind existing `IrFuncSummary` gates, or consolidate their logic into Pass `#13` (`ir_opt_arr_uniq`) and Pass `#30` (`ir_opt_flat_arr_hoist`).

---

### Finding P2-1: Unelided BigInt Sentinel Checks & Refinement-Type Clamps in Bounded-Int DP Inner Loops

- **Severity**: **P2 (20–35% Inner-Loop Instruction Bloat)**
- **Disassembly Evidence**:
  - Even when every cell and index is statically bounded (`Score = int[0..=500000]`, `Cost = int[0..=100000]`), `s1_v25` emits 5-instruction BigInt sentinel checks (`jo` + `movabs $0x5a45444249000000,%r11; xor; shr $0x18; je`) inside every hot DP loop:
    - `wavefront_dp_lcs.o` (`0x14e3..0x1504`): **1** BigInt check on `diag + match_gain` + extra `cmp $0x7a120; setl; movzbq; test; cmovne` (`min(..., MAX_SCORE)` from `main.zed:169`) + 10 stack-frame spills (`-0xd0(%rbp)..-0x108(%rbp)`).
    - `levenshtein_dp.o` (`0x119a..0x11b1`, `0x11e0..0x11f7`): **2** BigInt checks (`min(up, left) + 1` and `diag + cost`) + extra `cmp $0x186a0; cmovl` (`min(..., MAX_N)` from `main.zed:114`).
    - `levenshtein_wavefront.o :: dp__ring2` (`0x4d92..0x4da9`, `0x4dc9..0x4de0`): **2** BigInt checks per cell.
    - `levenshtein_wavefront.o :: dp__antidiag` (`0x1d8f..0x1da6`, `0x1db7..0x1dce`): **2** BigInt checks on `i = d - j` and `im1 = i - 1` (plus 2 more on `sub` and `ins_del`).
    - *Knapsack probe* (`0x370..0x474`): **4** BigInt checks per `w` step; *Matrix-Chain probe* (`0x590..0x6c4`): **4** BigInt checks per `k` step.
  - Because `ir_opt_v12_i64_range_narrow` (`ir_opt_flat_arr_hoist.zed:362`) does not propagate Zed refinement bounds (`int[0..=100000]`, `int[0..=500000]`) from typechecking into Low-ZIR, the backend cannot prove `diag + 5 < 2^39` and keeps emitting overflow + BigInt tag checks.
- **Recommended Action**: Lower refinement-type interval metadata (`int[lo..=hi]`) onto Low-ZIR `block_param` / `load_i64` nodes so `ir_opt_v12_i64_range_narrow` eliminates `jo` + `0x5a45444249000000` checks inside bounded DP loops.

---

### Finding P2-2: C-vs-Zed Memory-Width, Algorithmic & Redundant-Guard Parity Divergences

- **Severity**: **P2 (Benchmark Apples-to-Apples & Cache Footprint Parity)**
- **Concrete Divergences**:
  1. **Element width (2×–8× working-set gap)**:
     - `levenshtein_dp/c/main.c:39-41`, `levenshtein_rec/c/main.c:36-39`, and `scaling_1to16/c/wavefront_2d.c:117-124` store sequences in `uint8_t` (`1 B/elem`) and DP rows in `int32_t` (`4 B/elem`).
     - Zed stores `[Sym]` (`int[0..=3]`) and `[Cost]` (`int[0..=100000]`) in 8-byte tagged `i64` words inside `S1Arr` (`8×` larger sequence arrays, `2×` larger DP rows).
     - `wavefront_dp_lcs/c/main.c:72-73,122-123` uses `int64_t` for DP rows (matching Zed's 8 B) but `uint8_t` for `a`/`b` (`8×` smaller than Zed's `[Sym]`).
     - `levenshtein_wavefront/c/main.c:29-30,66-68` uses `int` (`4 B`) for both sequences and DP rows (`2×` smaller than Zed's `[int]`).
  2. **Algorithmic divergence in `bddicken_levenshtein`**:
     - `bddicken_levenshtein/c/main.c:174-212` implements a plain scalar 1×1 Wagner-Fischer loop over `int *row`.
     - `bddicken_levenshtein/zed/main.zed:235-360` manually bit-packs 4 ASCII bytes into `Pack4B` (`pack_bytes4`) and 4×14-bit DP cells into `Pack4C` (`init_row4`) and runs a hand-unrolled 4×4 register tile (`step_4rows4`, 16 cells/iteration). While this compensates for the two `s1_arr_get_unchecked` calls per tile (Finding P1-1) to achieve `0.896x` of C wall time, it is not an algorithmic 1:1 comparison with C's scalar loop.
  3. **Redundant user-level bounds guards surviving inside hoisted loops**:
     - `wavefront_dp_lcs/zed/main.zed:170` (`if jp1 < dst.len`) -> `0x1555..0x155f` (`mov -0xb0(%rbp),%rax; cmp %r9,%rax; jle`).
     - `levenshtein_dp/zed/main.zed:115` (`if j1 < cur.len`) -> `0x121d..0x1224` (`lea 0x1(%rbx),%rsi; cmp %rsi,%rax; jle`).
     - `levenshtein_wavefront/zed/dp_ring2.zed:32` (`if j1 < row.len`) -> `0x4def..0x4dfb`.
     - Wiring `ir_opt_iv_nonneg_bce` (Finding P1-5) and propagating `dst.len == cols + 1` / `cur.len == b.len + 1` eliminates these per-cell branches.

---

### Finding P2-3: Corpus Coverage Gap — Missing Knapsack, Viterbi, and Matrix-Chain DP Benchmarks

- **Severity**: **P2 (Benchmark Suite Completeness)**
- **Verification**: Exhaustive case-insensitive search across `ZedPL/zed-benchmarks` (`benchmarks/`, `manifest.json`, `README.md`, `BENCHMARK_REPORT.md`) found **0** implementations of Knapsack, Viterbi, or Matrix-Chain Multiplication.
- **Why Each Missing Family Exercises a Distinct 2D Packed-Array Reuse Pattern**:
  1. **0/1 Knapsack (`knapsack_dp`)**: Tests **reverse-sweep in-place 1D reuse** (`w = W..wt`, `dp[w] = max(dp[w], dp[w - wt] + val)`) where reads and writes hit the same array at two different offsets (`w` and `w - wt`). Our `s1_v25` probe confirmed `cur` hoists to `raw_stores=1`, `calls=[]`, but suffers **4 BigInt checks/cell** and `s1_arr_get_unchecked` on `weights[i]`/`values[i]` in the outer loop.
  2. **Viterbi HMM Decoding (`viterbi_dp`)**: Tests **coupled 2-buffer rolling scores (`prev`/`curr`) + flat 2D packed backpointer table (`bp[t * S + s]`)** — i.e., **two simultaneously mutated arrays** in the same loop. Our `s1_v25` probe revealed `ir_opt_arr_uniq` only hoists 1 of the 2 mutated arrays (`meta_0x4000=1` remains).
  3. **Matrix-Chain Multiplication (`matrix_chain_dp`)**: Tests **triangular 2D flat-array reuse (`dp[i * n + j]`)** with `O(n^3)` non-unit-stride column reads (`dp[(k + 1) * n + j]`). Our `s1_v25` probe confirmed the inner `k` loop hoists cleanly (`calls=[]`, `meta_0x4000=0`) and the middle `i` loop lowers `dp.set(i*n+j, best)` to `raw_stores=1`, with **4 BigInt checks/step** as the remaining gap vs C.

---

## 3. Prioritized Remediation Roadmap

| Priority | Target | Concrete Fix | Expected Impact |
|---|---|---|---|
| **P0** | `zedc` (`ir_opt_pipeline.zed:406,472`, `s1_v25` bootstrap) | Run Pass `#37` (`ir_opt_rec_dp`) after `-7` (`ir_opt_bigint_elim`) and re-bootstrap `s1_v25`; add tiled parallel wavefront emitter (or align `scaling_1to16/wavefront_2d.zed` with `c/wavefront_2d.c`). | Fixes exponential `O(3^(m+n))` hang on `levenshtein_rec` and `scaling_1to16/wavefront_2d`. |
| **P1** | `zedc` (`ir_opt_flat_arr_hoist.zed:97`) | Allow disjoint `RC == 1` `IR[#store_i64]` in `arr_ro_lp` so read-only input arrays (`b`, `sb4`, `weights`, `values`) hoist alongside mutated DP rows. | Eliminates `4.8e7` `s1_arr_get_unchecked` calls in `levenshtein_dp`, `dp_ring2`, and `bddicken_levenshtein`. |
| **P1** | `zedc` (`ir_opt_arr_uniq.zed`, `ir_opt_arr_uniq_helpers.zed`) | Support multi-array `AuPlan` hoisting per loop + affine `j ± 1` read hoisting for rolling rows (`prev`, `diag1`, `diag2`, `bp`, `best`/`ways`). | Eliminates per-cell `meta&0x4000`/`len`/`data` reloads in `wavefront_dp_lcs`, `dp_ring2`, `dp_antidiag`, and Viterbi. |
| **P1** | `zed-benchmarks` (`graph_and_dp_suite.zed:163-202`) | Replace per-row `curr = []` + `push` in `banded_row` with two pre-allocated 17-element rolling rows updated via `.set(k, val)`. | Restores `0` per-row allocations parity with `graph_and_dp_suite.c:140-180`. |
| **P1** | `zedc` (`ir_opt_pipeline_beyond_perceus.zed:61-64`) | Wire `ir_opt_iv_nonneg_bce`, `ir_opt_arr_uniq_reorder`, and `ir_opt_v12_loop_cow_hoist`; lower dense 2D indexed families (`zed_family_2d.zed`) to flat packed arrays. | Eliminates nested hash-map fallback (`36 s1_map_index_get`) and redundant `j1 < cur.len` branches. |
| **P2** | `zedc` (`ir_opt_v12_i64_range_narrow.zed`) & `zed-benchmarks` | Propagate refinement intervals (`int[lo..=hi]`) to elide `0x5a45444249000000` BigInt checks; add C+Zed parity benchmarks for `knapsack_dp`, `viterbi_dp`, and `matrix_chain_dp`. | Closes remaining 20–35% scalar instruction gap and completes 5/5 DP family coverage. |
