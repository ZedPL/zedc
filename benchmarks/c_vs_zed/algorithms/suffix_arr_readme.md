# Suffix Array Construction (Prefix Doubling) & Kasai LCP Benchmark (`suffix_arr`)

Deterministic, bit-for-bit parity-verified C99 (`-O3 -march=native -ffp-contract=off`) vs.
Pure-Zed (`PortCaps = []`, `emit-obj` + `rt_shim.c`) algorithmic benchmark implementing:

1. **Deterministic DNA Corpus Generation (`O(N)`)**
   - Generates an `N`-byte DNA sequence over ASCII `{A=65, C=67, G=71, T=84}` using a 31-bit
     LCG (`seed = 13371337`, `a = 1103515245`, `c = 12345`, `m = 2^31 - 1`).
   - Injects 16-byte tandem/near-tandem repeats every 64 bytes (`25%` of blocks) with a `1/16`
     single-nucleotide polymorphism (SNP) mutation rate so prefix doubling exercises multiple
     doubling rounds and Kasai LCP produces non-trivial common prefixes.
2. **Prefix-Doubling Suffix Array Construction (`O(N log N)`)**
   - Initial single-character counting sort over the 256-byte alphabet with 1-based equivalence
     class ranks (`0` reserved for past-end-of-string).
   - Iteratively doubles prefix length `k = 1, 2, 4, ... < N` until `classes == N`:
     - `O(N)` second-key ordering (`build_second_key`) directly from `sa`.
     - Stable `O(N + classes)` first-key counting sort (`counting_sort_rank`) reusing a single
       preallocated `cnt` buffer.
     - `O(N)` equivalence-class recomputation (`recompute_ranks`) with ping-pong `rk` / `tmp_rk`
       buffers for Perceus `RC=1` in-place mutation (`0` allocations inside the doubling loop).
3. **Kasai's LCP Array (`O(N)`) & Tightness Certificate (`O(N)`)**
   - Builds the 0-based inverse suffix array `rank[sa[i]] = i` and computes `lcp[r] = LCP(sa[r-1],
     sa[r])` in linear time, tracking `max_lcp` and `lcp_sum`.
   - Verifies in `O(N)` that `sa` is a bijection on `[0, N)` and that every adjacent pair
     satisfies strict lexicographical order at offset `lcp[i]` (`verified=1`).
4. **Binary-Search Pattern Count Queries (`O(Q * M log N)`)**
   - Executes `Q = N / 16` deterministic queries covering exact hits (`kind in {0, 2}`),
     mid-base mutated misses (`kind == 1`), and short 3–5 base multi-hit motifs (`kind == 3`),
     computing `upper_bound - lower_bound` over `sa`.
5. **Exact 64-bit FNV-1a Checksums**
   - Computes standard 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x100000001b3`)
     over `sa`, `lcp`, per-query match counts (`qry_fnv`), and a combined master digest
     (`all_fnv`).

## CLI & `1x` / `8x` Input Parameters

Both binaries accept an optional positive integer `argv[1]` (default `1`):
- Values `< 256` act as a scale multiplier (`N = 4096 * scale`), matching `bench_c_vs_zed_pmu.sh`
  defaults (`SCALE_1X=1`, `SCALE_8X=8`).
- Values `>= 256` are treated directly as the corpus byte length `N`.

| Scale | CLI Arg | Corpus `N` (bytes) | Queries `Q` | `max_lcp` | `lcp_sum` | `total_matches` | `hit_queries` | `verified` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `1x` | `1` (or `4096`) | 4,096 | 256 | 19 | 23,771 | 2,574 | 211 | 1 |
| `8x` | `8` (or `32768`) | 32,768 | 2,048 | 21 | 235,402 | 145,641 | 1,792 | 1 |

## Build & Verification Commands

```sh
# C99 reference
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/algorithms/suffix_arr.c -o /tmp/suffix_arr_c

# Pure-Zed native AOT (emit-obj + rt_shim.c + argv entry shim)
zedc emit-obj benchmarks/c_vs_zed/algorithms/suffix_arr.zed /tmp/suffix_arr_zed.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
gcc -O2 /tmp/suffix_arr_zed.o /tmp/rt_shim.o /tmp/main_shim.c -o /tmp/suffix_arr_zed

# Strict zero-leak parity check (1x and 8x)
for s in 1 8; do
    /tmp/suffix_arr_c "$s" > "/tmp/c_${s}x.out"
    ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/suffix_arr_zed "$s" > "/tmp/zed_${s}x.out"
    diff -u "/tmp/c_${s}x.out" "/tmp/zed_${s}x.out"
    sha256sum "/tmp/c_${s}x.out" "/tmp/zed_${s}x.out"
done
```

## Exact Checksum & SHA-256 Parity Log

### `1x` (`N = 4,096`, `Q = 256`)

```text
bench=suffix_arr scale=1 n=4096 queries=256 max_lcp=19 lcp_sum=23771 total_matches=2574 hit_queries=211 verified=1
result sa_fnv=df5976bf518c1bab lcp_fnv=4ddf084d4270d3da qry_fnv=6353279fbf98696d all_fnv=bb68679664081aa4
```

- **C99 stdout SHA-256:** `ca8291ea18be01b08c9e72fe31883335042f1aafe5fea0916535ca32784a6d0c`
- **Pure-Zed stdout SHA-256:** `ca8291ea18be01b08c9e72fe31883335042f1aafe5fea0916535ca32784a6d0c`
- **RC Leaks / Traps (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`):** `0` leaks, `0` traps (exit `0`)

### `8x` (`N = 32,768`, `Q = 2,048`)

```text
bench=suffix_arr scale=8 n=32768 queries=2048 max_lcp=21 lcp_sum=235402 total_matches=145641 hit_queries=1792 verified=1
result sa_fnv=ac913fcbeabc94c7 lcp_fnv=cec5eed16633bd55 qry_fnv=d1d2dba2cc700d6a all_fnv=e06dfb25aa2cb87d
```

- **C99 stdout SHA-256:** `4f98b3b49536106cc10404d8878c20afcb1d3a4b98bb447dd62ea9b05282dc7c`
- **Pure-Zed stdout SHA-256:** `4f98b3b49536106cc10404d8878c20afcb1d3a4b98bb447dd62ea9b05282dc7c`
- **RC Leaks / Traps (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`):** `0` leaks, `0` traps (exit `0`)

### Core-0 Harness Metrics (`scripts/bench_c_vs_zed_pmu.sh`, median of 5 samples)

| Scale | Impl | Parity / Leak | Heap Bytes | Peak RSS (KiB) | Wall (ms) |
|---|---|---|---:|---:|---:|
| `1x` | C99 (`gcc -O3`) | `sha256:ca8291ea18` | 135,172 | 1,412 | 0.968 |
| `1x` | Pure-Zed (`emit-obj`) | PASS + 0-leak | 593,056 | 1,412 | 3.021 |
| `8x` | C99 (`gcc -O3`) | `sha256:4f98b3b495` | 1,052,676 | 1,420 | 4.317 |
| `8x` | Pure-Zed (`emit-obj`) | PASS + 0-leak | 4,721,875 | 2,060 | 21.375 |

Heap `1x -> 8x` scaling: **7.79x** (C99) vs. **7.96x** (Pure-Zed), confirming `O(N)` heap
footprint with Perceus `RC=1` in-place buffer reuse across all doubling rounds.
