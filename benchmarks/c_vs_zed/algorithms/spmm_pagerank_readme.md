# CSR Sparse Matrix-Matrix Multiply (SpMM) & Power-Iteration PageRank (`spmm_pagerank`)

Deterministic C99 (`-std=c99 -O3 -march=native -ffp-contract=off`) vs. 100% pure-Zed (`PortCaps = []`) benchmark comparing irregular sparse graph assembly, damped PageRank SpMV, and blocked CSR × dense-block SpMM with bit-exact IEEE-754 64-bit FNV-1a verification.

## Algorithm Overview

1. **Deterministic Hybrid Watts-Strogatz / RMAT CSR Construction (`build_rmat_ws_csr`)**
   - Generates a directed graph on $N = 2048 \times \text{scale}$ nodes where each source node $u \in [0, N)$ has deterministic variable out-degree $\text{deg}(u) = 4 + (u \bmod 9)$ (average out-degree $8$, zero dangling nodes).
   - Starts from a bidirectional Watts-Strogatz ring lattice around $u$ and rewires each edge with probability $25\%$ using a 32-bit LCG (`s * 1664525 + 1013904223 mod 2^32`, seed `2463534242`) and $\lfloor \log_2 N \rfloor$-step RMAT recursive bit sampling ($75\%$ bit `0` / $25\%$ bit `1`) to produce a heavy-tailed power-law in-degree hub distribution (self-loops redirected to $(u + 1) \bmod N$).
   - Transposes the directed edge list into column-stochastic Compressed Sparse Row format $A^T$ (`row_ptr[N+1]`, `col_idx[E]`, `val[E]`) via an $O(N + E)$ counting-sort scatter with edge weights $1 / \text{deg}(u)$.

2. **20-Step Damped PageRank SpMV (`run_pagerank`)**
   - Initializes $r^{(0)}[i] = 1 / N$ and runs $20$ power-iteration steps with damping factor $d = 0.85$:
     $$r^{(t+1)}[v] = \frac{1 - d}{N} + d \sum_{k = \text{row\_ptr}[v]}^{\text{row\_ptr}[v+1]-1} \text{val}[k] \cdot r^{(t)}[\text{col\_idx}[k]]$$
   - Because every node has $\text{deg}(u) \ge 4$, probability mass is conserved ($\sum_i r^{(20)}[i] = 1.0$, reported as `rank_sum_e6=1000000`).

3. **CSR × Dense-Block ($K = 8$) SpMM (`run_csr_spmm_k8`)**
   - Materializes a deterministic $N \times 8$ row-major dense matrix $X$:
     $$X[i, c] = r^{(20)}[i] \cdot (c + 1) + \big(((7i + 13c) \bmod 17) - 8\big) \cdot 0.0625$$
   - Computes $Y = A^T X \in \mathbb{R}^{N \times 8}$ using 8-way scalar column blocking per CSR row (`a0..a7`) to read each CSR nonzero once across all 8 columns.

4. **Bit-Exact IEEE-754 64-Bit FNV-1a Checksum (`vec_bits_fnv64`)**
   - Hashes every `f64` element of `rank[0..N]` and `Y[0..N*8]` by its exact IEEE-754 64-bit representation (normalizing `-0.0` to `0`) with 64-bit FNV-1a (`offset = 0xcbf29ce484222325`, `prime = 0x00000100000001b3`).
   - The pure-Zed implementation computes exact modulo-$2^{64}$ FNV-1a multiplication in split 32-bit `(hi, lo)` limbs without signed 64-bit overflow under `ZED_RT_STRICT=1`.

## Input Parameters (`1x` & `8x` Scales)

CLI argument: `<scale>` (positive integer; defaults to `1`).

| Scale | CLI Arg | Nodes ($N$) | Edges ($E$) | PageRank Steps | SpMM $K$ | Dense $X, Y$ Elements |
|---|---:|---:|---:|---:|---:|---:|
| `1x` | `1` | `2,048` | `16,374` | `20` | `8` | `16,384` |
| `8x` | `8` | `16,384` | `131,062` | `20` | `8` | `131,072` |

## Build & Verification Commands

```sh
# C99 reference (zero -lm required)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/algorithms/spmm_pagerank.c -o /tmp/spmm_c

# Pure-Zed native AOT (emit-obj + rt_shim.c + main shim)
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
zedc emit-obj benchmarks/c_vs_zed/algorithms/spmm_pagerank.zed /tmp/spmm_zed.o
gcc -O2 /tmp/spmm_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/spmm_zed

# Bit-exact parity + Perceus zero-leak & strict runtime checks
/tmp/spmm_c 1 > /tmp/c_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/spmm_zed 1 > /tmp/z_1x.out
diff -u /tmp/c_1x.out /tmp/z_1x.out && sha256sum /tmp/c_1x.out /tmp/z_1x.out

/tmp/spmm_c 8 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/spmm_zed 8 > /tmp/z_8x.out
diff -u /tmp/c_8x.out /tmp/z_8x.out && sha256sum /tmp/c_8x.out /tmp/z_8x.out
```

## Checksum & SHA-256 Parity Log

Verified bit-identical across C99 (`gcc 12.2.0 -std=c99 -O3 -march=native -ffp-contract=off`) and Pure-Zed (`zed-stage1 0.1.0`, `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`, 0 RC leaks, 0 traps):

### `1x` Scale (`scale=1`)
```text
bench=spmm_pagerank scale=1 nodes=2048 edges=16374 pr_steps=20 spmm_k=8
result rank_fnv64=ebe2a2372b07036a spmm_fnv64=7e3417232da1188b rank_sum_e6=1000000
```
- **C99 stdout SHA-256:** `47d834d868a5e75bc098188ff6e7a4a0f5fc279ddca5859c4ec6f9feb346e260`
- **Zed stdout SHA-256:** `47d834d868a5e75bc098188ff6e7a4a0f5fc279ddca5859c4ec6f9feb346e260`

### `8x` Scale (`scale=8`)
```text
bench=spmm_pagerank scale=8 nodes=16384 edges=131062 pr_steps=20 spmm_k=8
result rank_fnv64=ee43dfaf39431d82 spmm_fnv64=1722d6e3e1089f42 rank_sum_e6=1000000
```
- **C99 stdout SHA-256:** `9cbb9974585403da50e6a8fcc37b8d5bd8022fd7145cb9dafbbc8e57ed28cc2e`
- **Zed stdout SHA-256:** `9cbb9974585403da50e6a8fcc37b8d5bd8022fd7145cb9dafbbc8e57ed28cc2e`
