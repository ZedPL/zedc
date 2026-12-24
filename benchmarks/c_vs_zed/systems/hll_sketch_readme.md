# `hll_sketch`: 14-Bit HyperLogLog++ Cardinality Estimator & Multi-Shard Streaming Merge

## Overview

`hll_sketch` benchmarks a 14-bit precision ($p = 14$, $m = 2^{14} = 16{,}384$ registers) HyperLogLog++ cardinality estimator and multi-shard streaming max-register merge in C99 (`hll_sketch.c`) and 100% pure idiomatic Zed (`hll_sketch.zed`, `PortCaps = []`).

## Algorithm & Workload

1. **Deterministic 4-Shard Key Stream**:
   - Total keys $N$ (CLI argument `argv[1]`, default `32768`) are partitioned across `N_SHARDS = 4` independent streaming shards (`N / 4` per shard, remainder on shard `0`).
   - Each shard runs a deterministic LCG (`s' = (1103515245 * s + 12345) & 0x7fffffff`) generating three traffic classes:
     - **Shared hot keys** (`1/8` of events, 4,096-key cross-shard pool) so multi-shard merging deduplicates across shards.
     - **Local repeated keys** (`1/8` of events, 1,024-key per-shard pool) for intra-shard duplicates.
     - **Unique stream keys** (`6/8` of events) scaling distinct cardinality linearly with $N$.
2. **64-Bit Cross-Lane Avalanche Hashing**:
   - Each key is hashed to a 64-bit digest `(h1, h2)` via two 32-bit cross-mixed lanes using `< 2^31` odd multipliers (`0x045d9f3b`, `0x27d4eb2d`, `0x5bd1e995`, `0x165667b1`) and bit rotations so all intermediate products stay strictly below $2^{63} - 1$ (zero signed 64-bit overflow).
3. **Register Indexing & 50-Bit Leading-Zero Counting**:
   - Top $p = 14$ bits (`h1 >> 18`) select register index `idx` in `0..16383`.
   - Remaining $64 - p = 50$ bits (`(h1 & 0x3ffff, h2)`) are scanned via branchless 5-step binary-search `clz32_pos` to compute $\rho = \operatorname{clz}_{50}(w) + 1 \in [1, 51]$.
   - Each shard updates `regs[idx] = max(regs[idx], rho)`.
4. **Multi-Shard Max-Register Merge**:
   - Each shard is independently estimated, then shards `1..3` are merged into shard `0` via element-wise `merged[i] = max(merged[i], shard[i])` across all 16,384 registers.
5. **Harmonic Mean + Linear-Counting Small-Range Correction**:
   - Precomputes exact binary64 powers `inv_pow2[k] = 2^{-k}` for $k \in [0, 51]$.
   - Computes raw harmonic mean estimate $E_{\text{raw}} = \alpha_m m^2 / \sum_{i=0}^{m-1} 2^{-M[i]}$ with $\alpha_m = 0.7213 / (1 + 1.079 / 16384)$.
   - When $E_{\text{raw}} \le 2.5 m$ (`40,960`) and empty-register count $V > 0$, applies Linear Counting $E = m \ln(m / V)$ using a deterministic range-reduced 16-term `atanh` series `ln_pos` (IEEE-754 bit-exact with `-ffp-contract=off`).
   - Exercises **Linear Counting** at `1x` (`zero_regs = 2666`, $E \approx 29{,}748.855$) and **Harmonic Mean** at `8x` (`zero_regs = 0`, $E \approx 205{,}532.895$).
6. **Bit-Exact 64-Bit FNV-1a Checksum**:
   - Hashes all 16,384 merged registers, all 4 per-shard milli-estimates (`est_e3`), merged `est_e3`, `raw_e3`, `zero_regs`, and `max_reg` using exact 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x00000100000001b3`), implemented in pure Zed via overflow-free `(hi, lo)` 32-bit limbs.

## Input Parameters

| Scale | CLI Argument (`n_keys`) | Shards | Precision ($p$) | Registers ($m$) | Active Estimator Regime |
|-------|-------------------------|--------|-----------------|-----------------|-------------------------|
| `1x`  | `32768`                 | `4`    | `14`            | `16384`         | Linear Counting (`V = 2666`) |
| `8x`  | `262144`                | `4`    | `14`            | `16384`         | Harmonic Mean (`V = 0`) |

## Parity & Verification Log

Compiled C99 with `gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror` and Pure-Zed with the 3-stage Wave O3 pure-Zed compiler (`emit-obj`) linked with `zed/selfhost/stage1_driver/rt_shim.c` (`gcc -O2 -Wall -Wextra -fno-strict-aliasing -c`) + CLI entry shim, executed under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (0 RC leaks, 0 traps):

### `1x` (`n_keys = 32768`)

```text
bench=hll_sketch n_keys=32768 shards=4 precision=14 registers=16384
result merged_est_e3=29748855 raw_est_e3=31829773 zero_regs=2666 max_reg=20 checksum=8ec4d37a65fe47a5
```

- **64-bit FNV-1a checksum (C99 == Pure-Zed)**: `8ec4d37a65fe47a5`
- **Stdout SHA-256 (C99 == Pure-Zed)**: `33076b86423ab3f2eb7eab4173cc07345fd332bbf6041940e119512173fa9392`

### `8x` (`n_keys = 262144`)

```text
bench=hll_sketch n_keys=262144 shards=4 precision=14 registers=16384
result merged_est_e3=205532895 raw_est_e3=205532895 zero_regs=0 max_reg=20 checksum=4c85748e85a76c83
```

- **64-bit FNV-1a checksum (C99 == Pure-Zed)**: `4c85748e85a76c83`
- **Stdout SHA-256 (C99 == Pure-Zed)**: `cdf5a4d3897b53f7be2084f93186c23f5a6192b1832a6292b3cbfc7562e8e40f`
