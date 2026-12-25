# Performance Gap Audit (Part 1): Six Slowest C99-vs-Zed Benchmarks

**Repository Base Commit:** `706b039e911c49ef98a530247f84a53a78dee36e` (`perf(rt): land agy14c rt_shim.c v6`)
**Scope:** Line-by-line algorithmic parity audit, heap/RSS telemetry, x86-64 disassembly inspection, and concrete compiler-pass + benchmark-idiom roadmap to beat `gcc -O3` (`< 1.0x`) on:
1. `crypto_ml_dsa_dilithium_ntt`
2. `db_duckdb_hash_agg_late_mat`
3. `compiler_egraph_eqsat_ac`
4. `lisp_eval`
5. `clevernet_h3_quic`
6. `regex_nfa`

---

## 1. Executive Summary & Measurement Methodology

### 1.1 Headline Findings

Across the six slowest C99-vs-Zed benchmarks, the performance gap against `gcc 12.2.0 -std=c99 -O3 -march=native -ffp-contract=off` decomposes cleanly into **two orthogonal layers**:

1. **Benchmark-side algorithmic & representation handicaps in `.zed` (~1.5x–6x avoidable overhead):**
   - **Accidental algorithmic bug (`lisp_eval`):** `eval_step` (`lisp_eval.zed:315-316`) unconditionally traverses the entire global environment linked list on *every* local variable hit, whereas C99 (`lisp_eval.c:312`) returns immediately.
   - **Catastrophic RC=2 COW cloning (`compiler_egraph_eqsat_ac`):** Updating `EGraph` array fields while `eg` remains live causes **156.2 MB** of heap churn at 8x scale (vs. **4,096 B** in C99 — a **38,129x** allocation ratio).
   - **Per-iteration/per-query heap churn (`db_duckdb_hash_agg_late_mat`, `crypto_ml_dsa_dilithium_ntt`, `regex_nfa`, `lisp_eval`):** Re-allocating work buffers via `for`-push loops (`zeros`/`fill_i`), literal string arrays, and per-line `Utf8String` formatting instead of reusing flat buffers as C99 does.
   - **AoS vs. SoA & 64-bit vs. 8/32-bit layout (`db_duckdb_hash_agg_late_mat`, `clevernet_h3_quic`, `compiler_egraph_eqsat_ac`, `regex_nfa`):** Strided AoS packing (`fcols` stride-3, `grp` stride-7, `cls` stride-3, `nodes` stride-5, `nd` stride-4) and `[int]` 8-byte storage for byte/32-bit streams destroy L1/L2 locality and block SIMD vectorization.
   - **Unfolded signed `div`/`mod` (`regex_nfa`):** `byte_matches` (`regex_nfa.zed:244`) uses `c div 32` / `c mod 32` (2 hardware `idiv`s per byte check) instead of `shr(c, 5)` / `bitAnd(c, 31)`.

2. **Compiler & runtime codegen gaps (~4x–15x core gap blocking `< 1.0x`):**
   - **Residual `IR_INT_CHECKED` + `s1_int_drop`/`s1_int_dup` bloat** when `ir_opt_bigint_elim.zed` cannot prove whole-workspace `safe_i62` bounds (e.g., 64-bit products in `mont_mul`/`poly_block16`, 32-bit bitmasks in `chacha_block`, dynamic array loads).
   - **Un-inlined hot helpers & pre-inline IR bloat** (`ir_opt_inline.zed`): Checked arithmetic and RC ops inflate tiny helpers past `MAX_CALLEE_OPS = 160` / `MAX_TINY_NONLEAF_OPS = 48` and callers past `MAX_CALLER_OPS = 6144`, leaving `mont_mul`, `add_state`, `byte_matches`, `gr`/`sr`/`ca`/`cb`, and `st_le32` out-of-line.
   - **Per-access array header/RC/bounds checks & struct-return boxing (`s1_box_alloc`)**: `ir_opt_arr_uniq.zed` only hoists single-preheader non-aliased loop arrays; cross-call arrays (`ws`, `m`, `eg.*`, `nfa.nd`) pay `s1_arr_get_checked`/`s1_arr_set_checked_rc` on every access, and multi-value returns (`AddRes`, `(r1, r0)`, 16-tuples) allocate heap boxes inside inner loops.
   - **Missing integer SIMD (`8x i32`, `32x u8`) & register-promoted fixed-size arrays**: `simd_avx2.zed` currently encodes `4x f64` and `4x i64` (`vpaddq`/`vpsubq`/`vpxor`), lacking `8x i32` (`vpaddd`/`vpmulld`/`vpmuldq`/`vpsrld`/`vpslld`) for NTT butterflies and ChaCha20, and fixed-size small arrays (`st[16]`, `x[16]`, `buf[256]`) live on the heap instead of registers/stack.
   - **Missing constant-divisor magic-multiplier strength reduction** in `fast_rem_bounds.zed` for non-power-of-2 constants (`% 8380417`, `% 24500`, `% 26`, `/ 100`, `% 31`, `/ 190464`, `/ 10`, `% 10`).

### 1.2 Measurement Methodology & Environment

- **Hardware:** Intel Xeon Platinum 8481C, Core 0 pinned (`taskset -c 0`), Linux x86-64.
- **C99 Baseline:** `gcc 12.2.0 -std=c99 -O3 -march=native -ffp-contract=off`.
- **Zed Measurement Build:** Audited using `scripts/bench_c_vs_zed_pmu.sh --allow-wall-fallback --no-profile --samples 3 --warmup 1` with the pre-built `/working_dir/stage2_full` driver (built 2026-12-24 19:56, prior to `b92c7cc` v18b) linked against HEAD `706b039` `zed/selfhost/stage1_driver/rt_shim.c` (v6). Hardware PMU counters (`perf`) are disabled in the audit container (`perf_event_paranoid=2`, `perf` absent), so container runs report pinned wall-clock ms, `malloc` total bytes, max RSS, and `objdump -d` instruction/call counts.
- **HEAD `706b039` / `b92c7cc` Reference Context:** Commit `b92c7cc` (`perf(v18b)`) reduced the 12-benchmark PMU geomean to `4.92x` (including `regex_nfa` at `6.90x` and `clevernet_h3_quic` at `12.99x`), and HEAD `706b039` (`rt_shim.c` v6) further cut `crypto_ml_dsa_dilithium_ntt` by `-80.14%` (`5.04x` speedup), `db_duckdb_hash_agg_late_mat` by `-54.17%` (`2.18x`), and `compiler_egraph_eqsat_ac` by `-28.04%` (`1.39x`). All 6 benchmarks pass **100% bit-identical SHA-256 parity** and **0-leak (`ZED_S1_VERIFY_LIVE_ZERO=1`)** at both 1x and 8x scale.

### 1.3 Consolidated Scorecard (8x Scale, Core-0 Pinned Wall-Clock & Heap)

| Benchmark | C99 8x (ms) | Zed 8x (ms) | Wall Ratio | C99 Heap (B) | Zed Heap (B) | Heap Ratio | Zed 8x/1x Heap Growth | C99 / Zed RSS (KiB) | Parity SHA-256 (8x) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `crypto_ml_dsa_dilithium_ntt` | 140.741 | 3155.619 | 22.42x | 4,096 | 738,248 | 180.2x | 2.61x | 1,436 / 1,436 | `cdf9b72337` |
| `db_duckdb_hash_agg_late_mat` | 141.452 | 1162.655 | 8.22x | 1,839,104 | 18,910,958 | 10.3x | 1.00x | 1,440 / 4,932 | `75ced20b64` |
| `compiler_egraph_eqsat_ac` | 108.802 | 1833.681 | 16.85x | 4,096 | 156,177,920 | 38,129.4x | 7.91x | 1,432 / 1,572 | `427f28d063` |
| `lisp_eval` | 33.735 | 1189.068 | 35.25x | 141,416 | 3,078,080 | 21.8x | 3.66x | 1,444 / 1,444 | `6598bf9c58` |
| `clevernet_h3_quic` | 55.572 | 1245.356 | 22.41x | 4,096 | 14,080 | 3.4x | 1.00x | 1,424 / 1,428 | `6a937ca4b3` |
| `regex_nfa` (top-level) | 50.870 | 1176.210 | 23.12x | 4,096 | 83,480 | 20.4x | 1.00x | 1,444 / 1,444 | `505508917a` |

*(Note: `benchmarks/c_vs_zed/algorithms/regex_nfa/` is a separate smaller benchmark at scale 250/2000: 8x C99 `8.420 ms` vs. Zed `87.242 ms`. All `regex_nfa` analysis below targets the primary top-level `benchmarks/c_vs_zed/regex_nfa/regex_nfa.{c,zed}`.)*

---

## 2. Cross-Cutting Compiler Pass & Runtime Gaps (Path to `< 1.0x`)

The table below ranks the compiler and runtime gaps observed in `objdump -d` across all 6 benchmarks, mapped to their exact existing files in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

| Priority | Gap / Pass Upgrade | Target Files | Affected Benchmarks | Est. Speedup |
| :--- | :--- | :--- | :--- | :--- |
| **P0** | **1. Modular `i64` / `u32` Bitwidth & Bitwise BigInt Elimination**: Extend `ir_opt_bigint_elim.zed` (`ir_opt_int_range.zed`, `ir_opt_bigint_elim_facts.zed`) with wrapping/bitmasked `i64` intervals (e.g., `bitAnd(x, 0xffffffff)` -> `[0, 2^32-1]`, `mont_mul` product `< 2^56`) and lower `bitAnd`/`bitOr`/`bitXor`/`shl`/`shr`/`rotl32` inline in `lower_bigint.zed` + `lower_ops_direct.zed` with zero `s1_int_drop`/`s1_int_dup` when `non_bi` holds. | `ir_opt_bigint_elim.zed`, `ir_opt_int_range.zed`, `lower_bigint.zed`, `lower_ops_direct.zed` | All 6 (highest: `clevernet_h3_quic`, `dilithium_ntt`, `egraph`, `duckdb`) | **3.0x–6.0x** |
| **P0** | **2. Cross-Field & Dead-Branch Struct Field Stealing (Zero-COW `EGraph`/`Nfa`)**: Extend `ir_opt_field_steal.zed` + `ir_opt_with_fuse.zed` to (a) steal multiple array fields sequentially from a unique struct whose remaining reads are scalar or in mutually exclusive `else` branches (`eg_add_node`, `eg_rebuild`, `apply_rewrites`), and (b) emit in-place `s1_box_take_field` + zero-copy writeback without bumping array RC to 2. | `ir_opt_field_steal.zed`, `ir_opt_with_fuse.zed`, `ir_opt_sroa_fip_helpers.zed` | `compiler_egraph_eqsat_ac`, `dilithium_ntt`, `regex_nfa` | **2.0x–4.5x** (`egraph`: eliminates 156 MB churn) |
| **P0** | **3. Unboxed Typed Flat Arrays (`[i32]`, `[u8]`, `[i64]`) & `zeros`/`fill_i` -> `calloc`/`memset` Lowering**: Add flat contiguous `i32`/`u8` storage (or compiler-inferred narrow-width `[int]` specialization) + recognize `for _ in 0..<n { c }` / `fill_ints` as single `s1_arr_alloc_zeroed`/`memset` rather than push-doubling loops. | `rt_shim.c`, `ir_opt_arr_uniq.zed`, `ir_opt_int_range.zed`, `zed/backend/x64_full/loop_idioms.zed` | `db_duckdb_hash_agg_late_mat`, `dilithium_ntt`, `clevernet_h3_quic`, `egraph`, `regex_nfa` | **1.5x–3.0x** (2x–8x smaller working set) |
| **P1** | **4. Pre-Inline BigInt/RC Stripping & Multi-Return Scalar Replacement (SROA)**: Run lightweight `non_bi` + dead-RC stripping *before* `ir_opt_inline.zed` so tiny helpers (`mont_mul`, `gr`/`sr`/`ca`/`cb`, `add_state`, `byte_matches`, `st_le32`) stay below `MAX_CALLEE_OPS = 160` and callers stay below `MAX_CALLER_OPS = 6144`. Pair with multi-register ABI returns (`rax`/`rdx`/`rcx` for 2–3 field structs/tuples in `lower_abi.zed` + `ir_opt_escape_sroa.zed`) to eliminate `s1_box_alloc` in `decompose`, `add_state`, `eg_add_node`, `find_bind`, and `probe_groups`. | `ir_opt_pipeline.zed`, `ir_opt_inline.zed`, `ir_opt_escape_sroa.zed`, `zed/backend/x64_full/lower_abi.zed` | `lisp_eval`, `regex_nfa`, `dilithium_ntt`, `egraph`, `duckdb` | **2.0x–3.5x** |
| **P1** | **5. Interprocedural Array Uniqueness & Borrowed-Slice Hoisting**: Extend `ir_opt_arr_uniq.zed` + `ir_opt_borrow_slice.zed` to propagate `(is_flat, rc==1, len, data_ptr)` across non-escaping callees (`ws` in `clevernet_h3_quic`, `m` in `lisp_eval`, `a` in `poly_ntt_at`) and hoist bounds checks via `fast_rem_bounds.zed` 1D/2D loop guards. | `ir_opt_arr_uniq.zed`, `ir_opt_borrow_slice.zed`, `fast_rem_bounds.zed` | All 6 | **1.5x–2.5x** |
| **P1** | **6. Constant-Divisor Strength Reduction (Granlund–Montgomery + Signed Power-of-2 Shift)**: Extend `fast_rem_bounds.zed` / `ir_opt_scalar.zed` to lower constant `div`/`mod` by non-power-of-2 constants (`8380417`, `24500`, `26`, `100`, `31`, `190464`, `10`) to `imul` + `sar`/`shr` (zero `idiv`), and fold `c div 32` / `c mod 32` when `c >= 0` is proven by branch guards. | `fast_rem_bounds.zed`, `ir_opt_scalar.zed`, `ir_opt_int_range_guards.zed` | `db_duckdb_hash_agg_late_mat`, `dilithium_ntt`, `regex_nfa` | **1.3x–2.0x** |
| **P2** | **7. Integer AVX2 SIMD (`8x i32`, `32x u8`) & Stack/Register Promotion of Fixed-Size Arrays**: Add `8x i32` (`vpaddd`, `vpsubd`, `vpmulld`, `vpmuldq`, `vpxor`, `vpsrld`, `vpslld`) to `simd_avx2.zed` / `simd_avx2_lower.zed` and promote non-escaping fixed-size local arrays (`st[16]`, `x[16]`, `line[256]`) to stack/YMM registers. | `simd_avx2.zed`, `simd_avx2_lower.zed`, `ir_opt_escape_sroa.zed` | `dilithium_ntt`, `clevernet_h3_quic`, `db_duckdb_hash_agg_late_mat` | **1.8x–4.0x** (required to beat `-O3 -march=native` AVX2) |

---

## 3. Per-Benchmark Deep-Dive Audits

---

### 3.1 `crypto_ml_dsa_dilithium_ntt`

- **Source Files:** `benchmarks/c_vs_zed/crypto_ml_dsa_dilithium_ntt/crypto_ml_dsa_dilithium_ntt.c` (484 LOC) vs. `crypto_ml_dsa_dilithium_ntt.zed` (488 LOC).
- **8x Measurement:** C99 `140.741 ms` (4,096 B heap) vs. Zed `3155.619 ms` (22.42x wall; 738,248 B heap, 2.61x 8x/1x growth). SHA-256: `cdf9b72337` (bit-identical, 0 leaks). *(Note: HEAD `706b039` `rt_shim.c` v6 already cut this benchmark by `-80.14%` vs. v5.)*

#### Algorithmic Parity Verdict: **Partial Handicap in `.zed` (Allocation & RC=2 COW Copies)**
The core ML-DSA-44 (`Q = 8380417`, `K = L = 4`, `N = 256`) math, XOF sampling, NTT/INTT butterfly schedule, rejection loop, and verification logic are algorithmically faithful. However, `.zed` introduces three avoidable overheads not present in `.c`:

| # | Handicap in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **Per-trial & per-abort heap allocations**: `zeros(n)` builds arrays via `for _ in 0..<n { 0 }` (push-doubling loop), called inside `keygen`, `sign_trial` (including on every rejected signing nonce!), `verify_sig`, `vec_add`, `vec_sub`, `mat_vec_mul`, `poly_mul_ntt`. | `zed:194,211,223,244,260,277,288-290,309,329,351,383,413,416,425` | Stack-allocated `int32_t` buffers reused across trials (`c:323-331`, 0 heap allocs) | 738 KB heap churn (180x C99) |
| 2 | **Forced RC=2 COW array copies**: `vec_ntt(s2)` while `s2` is still live (`zed:285` vs `292`); `vec_ntt(y)` while `y` is still live (`zed:382` vs `389`); `vec_ntt(z)` while `sig.z` is live in `run_bench` (`zed:411` vs `449,456`); tamper test `si(sig.z, bad_idx, ...)` (`zed:449`) clones the entire 1,024-elem array. | `zed:285,382,411,449` | Explicit `memcpy` only where needed; tamper mutates in place & restores (`c:447-452`) | Extra 1,024-elem array copies per sign/verify/tamper |
| 3 | **64-bit tagged `[int]` vs. `int32_t` + `decompose` tuple boxing**: Polynomial vectors use 8-byte elements (2x L1 footprint) and `decompose` returns a heap-boxed 2-tuple `(r1, r0)`. | `zed:164-174` | `int32_t` arrays + inlined `int32_t *r0_out` pointer (`c:149-160`) | 2x `s1_box_alloc` per `decompose` call (256x per poly) |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `poly_ntt` / `poly_ntt_at` | 247 insns, 0 calls, **59 SIMD** | 1,648 insns, **88 calls** (`41 s1_int_drop`, `12 s1_int_add_slow`, `9 s1_int_cmp_slow`, `9 s1_int_dup`, `4 s1_int_sub_slow`, `3 s1_arr_get_checked`, `3 s1_int_mul_slow`, `2 s1_arr_set_checked_rc`), 0 SIMD | `mont_mul` not inlined; every butterfly op carries `IR_INT_CHECKED` + RC drop |
| `poly_inv_ntt_mont` | 283 insns, 0 calls, **82 SIMD** | Out-of-line `mont_mul` + checked array ops | Zero AVX2 vectorization of 8-wide `i32` butterflies |
| `mont_mul` | Inlined (0 calls) | 186 insns, **10 calls** (`s1_int_bitand`, `s1_int_shr`, `2x s1_int_mul_slow`) | `bitAnd`/`shr` slow-path calls + BigInt check on 64-bit product |
| `decompose` | Inlined, 0 `idiv` (magic mul) | 521 insns, **2 `idiv`** (`s1_int_mod_slow`, `s1_int_div_slow`, `2x s1_box_alloc`) | Hardware `idiv` + tuple heap boxing |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** Pre-allocate reusable `ntt_tmp`/`w_buf` scratch buffers in `run_bench` and thread them through `keygen`/`sign_trial`/`verify_sig` (matching C99's stack reuse); mutate-and-restore `sig.z` in tamper test instead of COW-cloning.
- **Compiler passes:** (1) Prove `mont_mul` product `< 2^56` (`non_bi`) in `ir_opt_bigint_elim.zed` and inline `bitAnd`/`shr` in `lower_bigint.zed`; (2) inline `mont_mul` and `decompose` (eliminating tuple `s1_box_alloc` via `ir_opt_escape_sroa.zed` + multi-reg return in `lower_abi.zed`); (3) add Granlund–Montgomery magic-mul for `div/mod` by `2*GAMMA2 = 190464` and `Q = 8380417` in `fast_rem_bounds.zed`; (4) add `8x i32` AVX2 NTT butterfly vectorization (`vpmuldq`/`vpaddd`/`vpsubd`) in `simd_avx2.zed` + unboxed `[i32]` backing.

---

### 3.2 `db_duckdb_hash_agg_late_mat`

- **Source Files:** `benchmarks/c_vs_zed/db_duckdb_hash_agg_late_mat/db_duckdb_hash_agg_late_mat.c` (402 LOC) vs. `db_duckdb_hash_agg_late_mat.zed` (448 LOC).
- **8x Measurement:** C99 `141.452 ms` (1,839,104 B heap, 1,440 KiB RSS) vs. Zed `1162.655 ms` (8.22x wall; **18,910,958 B** heap = 10.28x C99, 4,932 KiB RSS = 3.43x C99). SHA-256: `75ced20b64` (bit-identical, 0 leaks). *(HEAD `706b039` `rt_shim.c` v6 already cut this by `-54.17%`.)*

#### Algorithmic Parity Verdict: **Significant Representation & Reuse Handicap in `.zed`**
The late-materialization query pipeline (3-stage vectorized filter -> linear-probe hash aggregation -> top-k sort) matches C99's query plan, but `.zed` suffers three major layout/allocation handicaps:

| # | Handicap in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **Per-query re-allocation of 7 large arrays via `zeros(...)`**: Allocates fresh `fcols`, `khg`, `kv`, `grp`, `ht_s`, `ht_k`, `sel` on every query via push-doubling `for` loops. | `zed:285-291` | Single `calloc` of `WorkBuf` (1.84 MB) reused across all 3 queries (`c:346`) | **18.91 MB heap** (10.3x C99) & 3.43x RSS |
| 2 | **Interleaved AoS vs. Pure SoA**: Packs filter columns into stride-3 `fcols` (`gi(fc, i*3)` in `filter_stage1_day`), keys/hashes into stride-3 `khg`, key/val into stride-2 `kv`, and group aggregates into stride-7 `grp`. | `zed:126,199-200,222-225` | Contiguous SoA columns (`col_day[2048]`, `g_cnt[16384]`, etc., `c:60-77`) | Defeats hardware prefetching & AVX2 filter vectorization |
| 3 | **16-element tuple packing/unpacking & chained `si` updates**: Returns/unpacks 16-element tuples across stages and chains 6–7 `si(...)` calls per group update. | `zed:199-200,222-225,304-358` | Direct struct-pointer field updates (`c:175-210`) | `6 s1_box_alloc` + `12 s1_arr_set_checked_rc` in `probe_groups` |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `main` (full pipeline inlined) | 2,039 insns, 6 calls, **0 `idiv`**, **109 SIMD** | Split across `late_mat_aggregate` + `probe_groups` + filters | Everything inlined + SIMD vectorized in C99 |
| `late_mat_aggregate` | Inlined into `main` | 3,859 insns, **211 calls** (`104 s1_int_drop`, **5 `idiv`** for `% 24500`, `% 26`, `/ 100`, `% 31`, `/ 100`), 0 SIMD | Constant `div`/`mod` not strength-reduced; BigInt checks active |
| `probe_groups` | Inlined into `main` | 3,624 insns, **186 calls** (`12 s1_arr_set_checked_rc`, `6 s1_box_alloc`) | Checked RC array stores + boxed tuple returns inside hash probe |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** Allocate the workspace arrays once outside the 3-query loop and pass them in; split `fcols`/`grp` back into contiguous SoA arrays (`col_day`, `col_cat`, `col_price`, `g_cnt`, `g_sum`, ...) to match C99's columnar layout.
- **Compiler passes:** (1) Lower `zeros(n)`/`fill_ints(n, 0)` directly to `calloc` (`s1_arr_alloc_zeroed`) in `loop_idioms.zed` + `rt_shim.c`; (2) implement Granlund–Montgomery constant `div`/`mod` strength reduction in `fast_rem_bounds.zed` (eliminates all 5 `idiv`s in `late_mat_aggregate`); (3) hoist `rc == 1` + `data_p` across all 6–7 `si(...)` writes to `grp` in `ir_opt_arr_uniq.zed` and eliminate tuple `s1_box_alloc` via `ir_opt_escape_sroa.zed`; (4) vectorize `filter_stage1_day` / `filter_stage2` with AVX2 `4x i64` / `8x i32` comparisons (`vpcmpgtd`/`vpcmpeqd`).

---

### 3.3 `compiler_egraph_eqsat_ac`

- **Source Files:** `benchmarks/c_vs_zed/compiler_egraph_eqsat_ac/compiler_egraph_eqsat_ac.c` (649 LOC) vs. `compiler_egraph_eqsat_ac.zed` (496 LOC).
- **8x Measurement:** C99 `108.802 ms` (4,096 B heap, 1,432 KiB RSS) vs. Zed `1833.681 ms` (16.85x wall; **156,177,920 B = 156.2 MB heap** = **38,129x C99**, 7.91x 8x/1x growth). SHA-256: `427f28d063` (bit-identical, 0 leaks). *(HEAD `706b039` `rt_shim.c` v6 already cut this by `-28.04%`.)*

#### Algorithmic Parity Verdict: **Severe RC=2 COW Cloning Handicap in `.zed`**
The e-graph saturation algorithm (union-find, hashconsing, AC rewrite rules, congruence rebuild, bottom-up extraction) is algorithmically equivalent, **except** that `.zed` triggers **O(N) COW array cloning on nearly every e-node insertion and rewrite** because `EGraph` stays live across field updates:

| # | Handicap in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **RC=2 COW cloning of `eg.cls` (3,072 ints) & `eg.nodes` (10,240 ints)**: In `eg_add_node` (`zed:108-120`), `eg.cls`/`eg.nodes`/`eg.ht`/`eg.st` are mutated while `eg` remains live for subsequent field reads; same in `eg_rebuild` (`zed:128,137,143` with `eg.st` live at `177`) and `apply_rewrites` (`zed:340-341` where `g1` is live in `else { g1 }` and `g1.nodes`/`g1.ht`). | `zed:108-120,128-177,340-341` | In-place mutation of stack/static `EGraph` (`c:120-260`, 0 heap allocs) | **156.2 MB heap churn** (38,129x C99) — transforms O(1) insert into O(N) copy |
| 2 | **Per-expression fresh buffer allocations**: Re-allocates `cl0`, `fill_i(10240, -1)`, `fill_i(4096, -1)` per expression and scratch arrays in `extract_and_hash`. | `zed:379-380,410-411,446-447` | Reuses single 68 KB stack `EGraph` + `memset` (`c:410-430`) | Linear 7.91x heap growth from 1x to 8x |
| 3 | **64-bit AoS vs. 32-bit SoA & redundant `gi` bounds check**: `cls` (stride-3) and `nodes` (stride-5) use 64-bit `[int]` (~150+ KB vs. ~68 KB L1/L2-resident `int` SoA in C99), and `gi` (`zed:16`) wraps `a[i]` in a manual `if i >= 0 && i < a.len` check. | `zed:16,52-55` | `int uf[1024]`, `int op[2048]`, direct indexing (`c:55-72`) | Double bounds check + 2x cache footprint |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `eg_add_node` | 123 insns, **0 calls** (+ 94-insn `.constprop` clones) | 3,579 insns (29x!), **191 calls** (`74 s1_int_drop`, `9 s1_arr_set_checked_rc`, `7 s1_box_alloc`) | RC=2 COW copies + BigInt drops + tuple boxing |
| `eg_rebuild` | 231 insns, 4 `memset` | 8,534 insns (37x!), **454 calls** | Un-stolen `eg.*` arrays + checked loop arithmetic |
| `match_local` | Inlined / compact | 6,292 insns, **347 calls** (`17 si5`, `17 s1_box_alloc`) | Un-inlined `si5` + 17 box allocs per call |
| `extract_and_hash` | Compact | 7,800 insns, **419 calls** | Fresh array allocs + checked indexing |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** Destructure `EGraph` fields `(cls, nodes, ht, st)` at the entry of `eg_add_node`, `eg_rebuild`, and `apply_rewrites` so the `EGraph` wrapper is immediately dead (guaranteeing `rc == 1` in-place mutation); reuse buffers across expressions with in-place reset.
- **Compiler passes:** (1) Upgrade `ir_opt_field_steal.zed` to perform **multi-field linear stealing** across sequential field reads and mutually exclusive `else` branches (`g1` in `apply_rewrites`), dropping the container shell once its last field is extracted; (2) fuse `si5` / multi-index updates in `ir_opt_inline.zed` + `ir_opt_arr_uniq.zed`; (3) eliminate `EGraph` / `(g, id)` return boxing via `ir_opt_escape_sroa.zed` + multi-reg returns; (4) strip `IR_INT_CHECKED` & redundant `gi` bounds checks once `ir_opt_int_range_guards.zed` proves `0 <= i < a.len`.

---

### 3.4 `lisp_eval`

- **Source Files:** `benchmarks/c_vs_zed/lisp_eval/lisp_eval.c` (644 LOC) vs. `lisp_eval.zed` (499 LOC).
- **8x Measurement:** C99 `33.735 ms` (141,416 B heap) vs. Zed `1189.068 ms` (**35.25x wall** — largest wall-clock gap; 3,078,080 B heap = 21.8x C99, 3.66x 8x/1x growth). SHA-256: `6598bf9c58` (bit-identical, 0 leaks).

#### Algorithmic Parity Verdict: **CONFIRMED ALGORITHMIC BUG in `.zed` + Heap/Dispatch Overhead**
`lisp_eval.zed` contains a **genuine algorithmic parity bug** that makes every local variable lookup do O(|genv|) extra work, plus avoidable per-program allocations and un-inlined VM register accessors:

| # | Handicap / Bug in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **ALGORITHMIC BUG — Unconditional global env scan on local hit**: `eval_step` calls `(ok, v) = find_bind(m, env, -1, sym)` and then **unconditionally** executes `(_, gv_val) = find_bind(m, ca(m, gv), -1, sym)` even when `ok == true`! | `zed:315-316` | `if (found) return val;` — only searches `genv` on local miss (`c:312`) | Scans 12+ element linked list on **every single variable reference** in the interpreter |
| 2 | **Unconditional 5-field speculative load in `apply_prim`**: Loads `a0, a1, t0, t1, b0` unconditionally before dispatching on `pid` (even for unary primitives). | `zed:253-257` | Loads arguments inside each `case` arm (`c:250-290`) | Extra `ca`/`cb`/`gr` calls on every primitive op |
| 3 | **Per-round string & `init_genv` array churn**: `run_bench` allocates 4 interpolated strings per round (`zed:431-458`); `init_genv` allocates two 6-int arrays `p0`/`p1` on every `run_program` call (2,048x at 8x). | `zed:125-126,431-458` | Stack `char buf[1024]` (`snprintf`) + `static const` primitive tables (`c:120-135,590-620`) | **3.08 MB heap** (21.8x C99) |
| 4 | **Heap-resident VM registers & un-inlined accessors**: All 13 CEK VM registers live in heap array `m[17152..17164]`, accessed via out-of-line `gr`/`sr`/`ca`/`cb` with bounds+RC checks on every step. | `zed:22-35,250-390` | Local `int` variables in `eval_program` promoted to x86-64 GPRs (`c:300-440`) | 15–30 `gr`/`ca` calls + 40 `s1_arr_set_checked_rc` per step |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `run_program` (w/ `eval_program` inlined) | **934 insns**, 22 calls (13 `cheney_gc`) | Split across `eval_step`, `apply_k_step`, `apply_prim`, `apply_fn` | Entire CEK dispatch loop + helpers inlined into 934 insns in C99 |
| `eval_step` | Inlined into `run_program` | **9,034 insns**, **507 calls** (`18 ca`, `15 gr`, `40 s1_arr_set_checked_rc`) | Un-inlined `gr`/`ca`/`cb` + unconditional `find_bind` + checked stores |
| `apply_k_step` | Inlined into `run_program` | **9,653 insns**, **539 calls** | Same VM register & RC bloat |
| `apply_prim` | Inlined into `run_program` | **12,534 insns**, **720 calls** (`30 gr`, `23 s1_box_alloc`) | 23 heap box allocs + 30 `gr` calls in primitive dispatch |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** (1) **Fix the `eval_step` bug (`zed:315-316`)** by guarding the global `find_bind` with `if ok { ... } else { find_bind(m, ca(m, gv), ...) }`; (2) move `a1`/`t1`/`b0` loads inside binary `apply_prim` arms; (3) hoist `p0`/`p1` primitive tables to module-level constants; (4) pass hot CEK registers (`ctrl`, `env`, `kont`, `val`, `hp`) as loop-carried scalars rather than storing them in `m[17152..17164]`.
- **Compiler passes:** (1) Strip BigInt/RC ops before `ir_opt_inline.zed` so `gr`/`sr`/`ca`/`cb` (4–8 IR ops) inline unconditionally into `eval_step`/`apply_k_step`/`apply_prim` and `eval_step` inlines into the main CEK loop; (2) eliminate all `s1_box_alloc` tuple returns (`(ok, val)`, `(m, res)`) via `ir_opt_escape_sroa.zed` + multi-reg ABI returns (`lower_abi.zed`); (3) hoist `m`'s flat header, `rc == 1`, and `data_p` outside the CEK `loop` in `ir_opt_arr_uniq.zed`.

---

### 3.5 `clevernet_h3_quic`

- **Source Files:** `benchmarks/c_vs_zed/clevernet_h3_quic/clevernet_h3_quic.c` (528 LOC) vs. `clevernet_h3_quic.zed` (496 LOC).
- **8x Measurement:** C99 `55.572 ms` (4,096 B heap) vs. Zed `1245.356 ms` (22.41x wall; **14,080 B heap**, 1.00x 8x/1x growth, 1,428 KiB RSS). SHA-256: `6a937ca4b3` (bit-identical, 0 leaks). *(Commit `b92c7cc` v18b achieved `12.99x` PMU on this benchmark.)*

#### Algorithmic Parity Verdict: **Clean Heap Reuse; Pure Codegen & Memory-Representation Gap**
`clevernet_h3_quic.zed` already reuses a single 928-element `ws` workspace array across the entire benchmark (14 KB total heap, zero growth at 8x!). This makes it the cleanest diagnostic for **pure codegen and data-representation gaps**, plus three minor `.zed` idiom differences:

| # | Gap / Handicap in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **Heap-array ChaCha20/Poly1305 state vs. GPR/AVX2 stack arrays**: Stores `st[16]`/`x[16]` in `ws[752..783]` and Poly1305 state in `ws[848..865]`, so every quarter-round does 4–8 `gi`/`si` heap loads/stores instead of register-to-register ops. | `zed:70-115,120-165` | `uint32_t st[16], x[16]` on stack (`c:65-115`), promoted to registers & AVX2 | **43 `s1_arr_get_checked` + 38 `s1_arr_set_checked_rc`** inside `chacha_block` |
| 2 | **8-byte `[int]` for byte buffers (`uint8_t`)**: Packet/header/QPACK buffers occupy 8 bytes per byte (8x footprint) and `le32`/`st_le32` do 4 separate checked loads/stores (4-iter loop in `st_le32`). | `zed:34-43` | `uint8_t` buffers + single unaligned 32-bit `memcpy` load/store (`c:32-40`) | 8x memory bandwidth + loop overhead in `st_le32` |
| 3 | **Dynamic loop in `varint_enc`/`varint_dec`**: Uses a general byte-packing loop instead of C99's unrolled 1/2/4/8-byte fast paths. | `zed:204-227` | Unrolled 1/2/4/8-byte branches (`c:198-246`) | Branch + loop overhead per QUIC frame header |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `chacha20_block` | **241 insns**, **0 calls**, **54 AVX2/SIMD** | **12,070 insns (50.1x!)**, **714 calls** (`292 s1_int_drop`, `57 s1_int_bitand`, `45 s1_int_add_slow`, `43 s1_arr_get_checked`, `38 s1_arr_set_checked_rc`, `32 s1_int_bitxor`), 0 SIMD | Every quarter-round op calls BigInt/bitwise slow paths + heap array checks |
| `poly_block16` | **136 insns**, **0 calls** | **5,818 insns (42.8x!)**, **340 calls** (`158 s1_int_drop`, `34 s1_arr_get_checked`, `25 s1_int_mul_slow`, `15 s1_int_shl`, `15 s1_int_bitor`, `9 s1_int_shr`) | 26-bit limb multiplies & shifts not proven `non_bi`; zero register promotion |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** Keep ChaCha20's 16 state words (`x0..x15`) and Poly1305's 5 accumulators (`h0..h4`) in local scalar variables during the 10 double-rounds / block update (writing back to `ws` only at the end); unroll `st_le32`, `varint_enc`, and `varint_dec` into 1/2/4/8-byte arms matching C99.
- **Compiler passes:** (1) **Highest impact:** Teach `ir_opt_int_range.zed` + `ir_opt_bigint_elim.zed` exact bitwidth propagation for `bitAnd(x, 0xffffffff)` -> `[0, 2^32-1]` and `bitAnd(x, 0x3ffffff)` -> `[0, 2^26-1]`, proving both `chacha_block` and `poly_block16` 100% BigInt-free (eliminating all 450 `s1_int_drop` calls and all `s1_int_*_slow` calls!); (2) lower `bitAnd`/`bitOr`/`bitXor`/`shl`/`shr` and `(x << k) | (x >> (32-k))` -> hardware `rol32` inline in `lower_ops_direct.zed` + `superopt_peephole.zed`; (3) add `4x i32` / `8x i32` AVX2 ChaCha20 quarter-round vectorization (`vpaddd`/`vpxor`/`vpshufb`/`vpsrld`/`vpslld`) in `simd_avx2.zed`.

---

### 3.6 `regex_nfa`

- **Source Files:** `benchmarks/c_vs_zed/regex_nfa/regex_nfa.c` (677 LOC) vs. `regex_nfa.zed` (500 LOC).
- **8x Measurement:** C99 `50.870 ms` (4,096 B heap) vs. Zed `1176.210 ms` (23.12x wall; 83,480 B heap = 20.4x C99, 1.00x 8x/1x growth). SHA-256: `505508917a` (bit-identical, 0 leaks). *(Commit `b92c7cc` v18b achieved `6.90x` PMU on this benchmark.)*

#### Algorithmic Parity Verdict: **Multiple Benchmark-Idiom & Layout Handicaps in `.zed`**
Both C99 and Zed implement the same Thompson NFA compiler and PikeVM / lockstep NFA simulation over synthetic log lines, but `.zed` pays four avoidable penalties:

| # | Handicap in `.zed` | `.zed` Lines | `.c` Equivalent | Impact |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **Per-line allocations in `gen_log_line`/`gen_log_head`**: Allocates a fresh `[int]` line buffer via `.push()`, constructs fresh literal string arrays (`["INFO ", ...]`, `["GET ", ...]`) on **every single line** (4,096x at 8x), and calls `int_to_dec(v)` creating temporary `Utf8String`s. | `zed:340-411` | Stack `uint8_t line[256]` + `static const char*` tables + in-place `push_dec` (`c:520-585`) | 83 KB heap churn + 14 `idiv` in `gen_log_head` + 11 `idiv` in `gen_log_line` |
| 2 | **Signed `div 32` / `mod 32` in `byte_matches`**: Uses `c div 32` and `c mod 32`, compiling to **2 hardware `idiv` instructions** inside the character-class matcher! | `zed:244` | `c >> 5` and `c & 31` (`c:407-408`) | 2 `idiv`s (~25–40 cycles each) per char-class match |
| 3 | **AoS `Nfa` & heap-boxed `AddRes` in PikeVM inner loop**: `Nfa` packs `(op, arg, out1, out2)` into stride-4 `nfa.nd[s*4 + k]` (vs. C99 SoA), and `add_state` returns a heap-boxed `AddRes` struct (`s1_box_alloc`) on every state addition (even in `nfa_search`'s `else` branch at `zed:264`). | `zed:230-275` | SoA `op[s], arg[s], out1[s], out2[s]` + inlined `add_state` mutating `int *list` + `int *n` (`c:385-445`) | Per-transition `s1_box_alloc` + non-inlined `add_state`/`byte_matches` |

#### Disassembly Comparison (Hot Functions)

| Function | C99 (`gcc -O3 -march=native`) | Zed (`stage2_full` + `rt_shim.c` v6) | Key Bottleneck |
| :--- | :--- | :--- | :--- |
| `nfa_search` | **288 insns**, **0 calls**, **0 `idiv`** (`add_state` + `byte_matches` inlined!) | **3,790 insns (13.2x!)**, **184 calls**, **2 `idiv`** | Un-inlined `add_state`/`byte_matches`, `AddRes` boxing, checked array ops |
| `add_state` | Inlined into `nfa_search` | **2,701 insns**, **131 calls** | Returns boxed `AddRes` + `s1_arr_set_checked_rc` |
| `byte_matches` | Inlined into `nfa_search` | **1,297 insns**, **64 calls**, **2 `idiv`** | `c div 32` / `c mod 32` emitted as hardware `idiv` |
| `gen_log_head` / `gen_log_line` | Compact, 0 `idiv` (magic mul) | **4,106 / 3,495 insns**, **232 / 191 calls**, **14 / 11 `idiv`** | Per-line literal arrays + `int_to_dec` string allocs + `idiv` |

#### Action Plan to Beat `gcc -O3` (`< 1.0x`)
- **Benchmark idioms (`.zed`):** (1) Replace `c div 32` / `c mod 32` with `shr(c, 5)` / `bitAnd(c, 31)` at `regex_nfa.zed:244`; (2) hoist literal string tables (`["INFO ", ...]`, `["GET ", ...]`) to module-level constants, reuse a single pre-allocated `[int]` line buffer, and write digits directly into it (`push_dec`); (3) split `nfa.nd` into SoA arrays (`op`, `arg`, `out1`, `out2`).
- **Compiler passes:** (1) Fold `c div (1<<k)` / `c mod (1<<k)` to `shr`/`and` whenever `ir_opt_int_range_guards.zed` proves `c >= 0` (e.g. byte values `[0, 255]`), plus Granlund–Montgomery magic-mul for `/ 10`, `% 10` in `fast_rem_bounds.zed`; (2) inline `byte_matches` and `add_state` into `nfa_search` after pre-inline BigInt/RC stripping, eliminating `AddRes` `s1_box_alloc` via `ir_opt_escape_sroa.zed`; (3) hoist `vis`/`cur`/`nxt` array uniqueness and `data_p` outside the PikeVM character loop in `ir_opt_arr_uniq.zed`.

---

## 4. Prioritized Implementation Roadmap (Wave O28+ Path to `< 1.0x`)

To systematically push all six benchmarks below `1.0x` vs. `gcc -O3 -march=native` without compromising zero-trust soundness or 0-leak parity, execute in four ordered stages:

### Stage A — Fair Algorithmic Parity Cleanup (`.zed` Benchmark Fixes, Zero Spec Change)
1. **`lisp_eval.zed:315-316`**: Guard global `find_bind` with `if !ok` (eliminates O(|genv|) bug on every local lookup); defer `a1`/`t1`/`b0` loads in `apply_prim`; hoist `p0`/`p1` tables.
2. **`regex_nfa.zed:244,340-411`**: Replace `c div 32`/`c mod 32` with `shr(c, 5)`/`bitAnd(c, 31)`; hoist constant log-token tables and reuse a single line buffer + in-place `push_dec`.
3. **`compiler_egraph_eqsat_ac.zed:108-177,340-341`**: Destructure `EGraph` fields before mutation so `rc == 1` holds in place (eliminating 156 MB COW churn); reuse workspace buffers across expressions.
4. **`db_duckdb_hash_agg_late_mat.zed:285-291`**: Reuse workspace arrays across the 3 queries and convert `fcols`/`grp` from AoS to SoA.
5. **`crypto_ml_dsa_dilithium_ntt.zed` & `clevernet_h3_quic.zed`**: Reuse scratch buffers across ML-DSA trials; hold ChaCha20/Poly1305 state words in local scalars during inner rounds and unroll `varint_enc`/`varint_dec`/`st_le32`.

### Stage B — Zero-Overhead Integer & Bitwise Codegen (Projected: 3x–6x across all 6)
1. **Bitwidth-aware `ir_opt_bigint_elim.zed` + `ir_opt_int_range.zed`**: Propagate bitmask ranges (`bitAnd(x, M)` -> `[0, M]`), shift ranges, and bounded 64-bit products (`mont_mul`, `poly_block16`) so all 6 benchmarks prove 100% `ws_bigint_free = true` (zero `s1_int_drop`/`s1_int_dup` and zero `s1_int_*_slow` calls).
2. **Inline bitwise/rotate lowering (`lower_bigint.zed`, `lower_ops_direct.zed`, `superopt_peephole.zed`)**: Emit native `and`/`or`/`xor`/`shl`/`shr`/`rol32` directly on unboxed GPRs.
3. **Constant-divisor strength reduction (`fast_rem_bounds.zed`, `ir_opt_scalar.zed`)**: Granlund–Montgomery magic-multiplier for constant `div`/`mod` + non-negative power-of-2 shift folding.

### Stage C — Zero-COW Ownership, Multi-Reg Returns & Aggressive Hot Inlining (Projected: 2x–4x)
1. **Multi-field dead-owner & dead-branch stealing (`ir_opt_field_steal.zed`)**: Eliminate RC=2 COW copies on struct-wrapped arrays even without manual destructuring.
2. **Pre-inline BigInt/RC cleanup (`ir_opt_pipeline.zed` + `ir_opt_inline.zed`)**: Run `ir_opt_bigint_elim` + `ir_opt_rc_coalesce` before the hot inliner so tiny helpers (`mont_mul`, `gr`/`sr`/`ca`/`cb`, `add_state`, `byte_matches`, `st_le32`, `si5`) inline cleanly without hitting `MAX_CALLEE_OPS` or `MAX_CALLER_OPS`.
3. **Multi-register small-struct/tuple returns (`lower_abi.zed` + `ir_opt_escape_sroa.zed`)**: Return 2–3 word structs/tuples in `rax`/`rdx`/`rcx` (zero `s1_box_alloc` in `decompose`, `add_state`, `eg_add_node`, `find_bind`, `probe_groups`).
4. **Interprocedural `ir_opt_arr_uniq.zed` + `zeros`/`fill_i` -> `calloc`/`memset` lowering (`loop_idioms.zed`, `rt_shim.c`)**.

### Stage D — Beating `gcc -O3 -march=native` (`< 1.0x`) via Narrow Layout & Integer AVX2
1. **Unboxed `[i32]` and `[u8]` flat array specialization**: Cuts L1/L2 working sets by 2x (`dilithium_ntt`, `duckdb`, `egraph`, `regex_nfa`) to 8x (`clevernet_h3_quic`), enabling contiguous loads and hardware prefetching.
2. **Integer AVX2 (`8x i32`, `32x u8`) in `simd_avx2.zed` / `simd_avx2_lower.zed`**: Vectorize ML-DSA NTT/INTT butterflies (`vpmuldq`/`vpaddd`/`vpsubd`), ChaCha20 quarter-rounds (`vpaddd`/`vpxor`/`vpshufb`), and DuckDB columnar filter predicates (`vpcmpgtd`/`vpcmpeqd`).
3. **Non-escaping fixed-size array stack/register promotion (`ir_opt_escape_sroa.zed`)**: Keep `st[16]`/`x[16]`/`line[256]` in registers/stack with zero heap indirection.

### Verification Gate
Every Stage A–D change must pass `scripts/bench_c_vs_zed_pmu.sh` with:
- **100% bit-identical SHA-256 parity** at 1x and 8x scale (strict and non-strict modes),
- **`ZED_S1_VERIFY_LIVE_ZERO=1`** (0 leaked RC objects),
- **Bit-identical self-host bootstrap** (`s4.o == s5.o`), and
- **Zero PMU regressions** across the full C99-vs-Zed suite.
