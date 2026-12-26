# `linalg_matrix_chain_dp50`

Optimal Matrix-Chain Parenthesization (`O(n^3)` DP chunked at `MAX_RUN = 50`) + Parenthesized Chain Execution benchmark comparing strict C99 (`-O3 -ffp-contract=off -march=native`) against idiomatic Pure Zed (`PortCaps = []`).

## Algorithm & Workload
- **Chain size**: `N_MATS = 64` rectangular integer matrices (`65` dimensions drawn deterministically via LCG from `{6, 8, 12, 16, 24, 32, 40, 48}`), entries in `[0, 10006]` modulo prime `MOD_P = 10007`.
- **Chunked-50 Planner**:
  1. Partitions the 64-matrix chain into contiguous windows of length `<= MAX_RUN = 50` (chunk 0: 50 matrices, chunk 1: 14 matrices).
  2. Runs exact `O(w^3)` matrix-chain DP per chunk (cost = exact scalar FLOPs `2 * r * k * c`, strict `<` tie-breaking) and compiles the optimal split tree into an iterative post-order execution plan.
  3. Executes each chunk's parenthesized matrix multiplications modulo `MOD_P = 10007` using transposed-B contiguous inner dot products on a flat pre-allocated value stack.
  4. Runs an inter-chunk `O(C^3)` DP over the reduced chunk result matrices and executes the final parenthesized contraction.
- **Verification**:
  - Confirms `exec_flops == dp_flops` on every trial and measures FLOP savings against naive left-to-right multiplication (`~3.6x` reduction).
  - Cross-checks the parenthesized result matrix against direct left-to-right multiplication modulo `MOD_P` every 20 trials (`verify_err = 0`).
  - Accumulates a split-32 64-bit FNV-1a digest (`fnv64`) over all result matrix entries, FLOP totals, and sums.

## Workload Scales
Pass positional `<scale>` or `--scale <scale>` (`1..16`, default `1`; `trials = scale * 80`):
- `1x`: `80` trials of 64-matrix chains
- `4x`: `320` trials of 64-matrix chains

## Build & Run
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
    linalg_matrix_chain_dp50.c -o bench_c -lm

# Pure Zed (stage2_o3 compiler)
zedc fmt --check linalg_matrix_chain_dp50.zed
zedc check --deny-warnings --dot-assign linalg_matrix_chain_dp50.zed
zedc emit-obj linalg_matrix_chain_dp50.zed bench_zed.o
gcc -no-pie bench_zed.o rt_shim.o main_shim.o -o bench_zed -lpthread -ldl -lm

# Verify bit-exact parity & strict zero-leak execution
./bench_c 1 > c_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./bench_zed 1 > zed_1x.out
diff -u c_1x.out zed_1x.out
```

## Expected Deterministic Output
- **`1x` (`scale=1`, `trials=80`)**:
  ```text
  linalg_matrix_chain_dp50 scale=1 n_mats=64 max_run=50 trials=80 naive_flops=119563376 dp_flops=33185088 exec_flops=33185088 mat_sum=214103039 verify_err=0 fnv64=2c12292d1a80e140
  ```
- **`4x` (`scale=4`, `trials=320`)**:
  ```text
  linalg_matrix_chain_dp50 scale=4 n_mats=64 max_run=50 trials=320 naive_flops=511873856 dp_flops=140979168 exec_flops=140979168 mat_sum=861599782 verify_err=0 fnv64=5eaedf7a14342b8d
  ```
