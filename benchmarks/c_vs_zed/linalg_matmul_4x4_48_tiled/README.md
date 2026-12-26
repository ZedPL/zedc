# `linalg_matmul_4x4_48_tiled`: AxionProofs 4x4 48-Mul Recursive Tiled GEMM (Exact Integer & Ring)

Deterministic C99 vs Pure-Zed (`PortCaps = []`) benchmark implementing the exact **AxionProofs WR1 `<4x4x4 : 48>`** bilinear matrix multiplication scheme (`168` pure-$\mathbb{Z}$ residual ops + `38` change-of-basis ops) tiled recursively over `64x64` and `128x128` matrices in two exact algebraic domains, verified element-by-element against naive $O(n^3)$ GEMM.

## Algorithm & Domains

1. **Exact AxionProofs WR1 `<4x4x4 : 48>` Bilinear Core**
   - Packed SLP schedules (`L_16cob`, `R_16cob`, `P_16cob`, `L_16alt`, `R_16alt`, `P_16alt`) evaluated in L1-resident tiles (`SLP_TILE_LEN = 64` `int64` elements) with cache-friendly `4x4` block packing (`split_blocks_i64` / `merge_blocks_i64`).
   - Cache-friendly tiled leaf GEMM (packed transposed `B` + `4x4` micro-panel accumulation).
   - Attribution: Exact rational certificate `cert_4x4_48_square16_168ops.json` by Kias Henry (`AxionProofs/fast-matmul-4x4-48`, MIT License) as packaged in `zed/lib/tensor/fast_matmul_4x4_48_wr1*.zed`.
2. **Exact Signed Integer Ring ($\mathbb{Z}$, 64-bit signed integers)**
   - Pre-scales inputs $A, B \in [-15, 15]^{n \times n}$ by $2^d$ ($d = 2$ recursion levels $\Rightarrow$ factor `4`), so every CoB halving is an exact integer division by `2` with zero remainder (`rem_bad == 0`).
   - Runs the pure-$\mathbb{Z}$ bilinear core and `P_cob` with zero divisions, then divides $C$ by $2^{2d} = 16$ with exact zero-remainder verification.
   - Verified element-by-element against naive $O(n^3)$ integer GEMM (`z_mismatches=0`).
3. **Exact Prime Modular Ring ($\mathbb{Z}/p\mathbb{Z}$, $p = 998244353$)**
   - Executes all WR1 CoB and residual ops directly in $\mathbb{Z}/p\mathbb{Z}$ using branch-minimal modular add/sub and exact halving by $2^{-1} \bmod p$ (`(a & 1) == 0 ? a >> 1 : (a + p) >> 1`).
   - Verified element-by-element against naive $O(n^3)$ modular GEMM (`ring_mismatches=0`).

## Input Sizes & Workload Scales

| Matrix Size | Cutoff | Recursion Levels | Fast Leaves / Mul | Standard Leaves / Mul | Batch (`1x`) | Batch (`4x`) |
| --- | --- | --- | --- | --- | --- | --- |
| `64x64` | `4` | 2 (`64 -> 16 -> 4`) | `2,304` ($48^2$) | `4,096` ($64^2$) | `4` pairs ($\mathbb{Z}$ + $\mathbb{Z}/p\mathbb{Z}$) | `16` pairs |
| `128x128` | `8` | 2 (`128 -> 32 -> 8`) | `2,304` ($48^2$) | `4,096` ($64^2$) | `2` pairs ($\mathbb{Z}$ + $\mathbb{Z}/p\mathbb{Z}$) | `8` pairs |

CLI accepts positional or `--scale` arguments (`1`, `1x`, `4`, `4x`, `--scale 1`, `--scale 4`).

## Expected Bit-Exact Checksums

Both C99 (`gcc -std=c99 -O3 -ffp-contract=off -march=native -lm`) and Pure Zed (`PortCaps = []`) emit identical single-line output (`diff -u c_out zed_out` is empty):

- **`1x` (`scale=1`)**:
  ```text
  linalg_matmul_4x4_48_tiled scale=1 n64=64 cut64=4 b64=4 n128=128 cut128=8 b128=2 mod=998244353 leaves=27648 std_leaves=49152 z_mismatches=0 ring_mismatches=0 ok=1 checksum=4de63a3445c48254
  ```
- **`4x` (`scale=4`)**:
  ```text
  linalg_matmul_4x4_48_tiled scale=4 n64=64 cut64=4 b64=16 n128=128 cut128=8 b128=8 mod=998244353 leaves=110592 std_leaves=196608 z_mismatches=0 ring_mismatches=0 ok=1 checksum=898cbffcd6db3fc8
  ```

## Build & Verify

```sh
# 1. C99 reference
gcc -std=c99 -Wall -Wextra -Werror -O3 -ffp-contract=off -march=native \
  benchmarks/c_vs_zed/linalg_matmul_4x4_48_tiled/linalg_matmul_4x4_48_tiled.c \
  -o /tmp/bench_c -lm

# 2. Pure-Zed format, check, compile, and link
/tmp/zedc fmt --check benchmarks/c_vs_zed/linalg_matmul_4x4_48_tiled/linalg_matmul_4x4_48_tiled.zed
/tmp/zedc check benchmarks/c_vs_zed/linalg_matmul_4x4_48_tiled/linalg_matmul_4x4_48_tiled.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/linalg_matmul_4x4_48_tiled/linalg_matmul_4x4_48_tiled.zed /tmp/bench_zed.o
gcc -O2 -no-pie /tmp/bench_zed.o /tmp/rt_shim.o /tmp/main_shim.o -lm -lpthread -o /tmp/bench_zed

# 3. Bit-exact parity + Perceus strict zero-leak verification (1x and 4x)
diff -u <(/tmp/bench_c 1x) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 1x)
diff -u <(/tmp/bench_c 4x) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 4x)
```
