# Dense Cholesky ($LL^T$) + Householder QR Factorization & Solve (`b_cholesky_qr`)

Deterministic, bit-identical C99 (`-O3 -march=native -ffp-contract=off`) vs. Pure-Zed (`PortCaps = []`) dense linear algebra benchmark comparing Cholesky factorization, Householder QR factorization, triangular solves, residual/orthogonality verification, and IEEE-754 64-bit FNV-1a bit-pattern checksums.

## Algorithm Overview

For matrix dimension $N$:

1. **Deterministic SPD Diagonally-Dominant System Generation ($A \in \mathbb{R}^{N \times N}$, $b \in \mathbb{R}^N$)**
   - Symmetric off-diagonals ($i \ne j$): with $\text{lo} = \min(i, j)$ and $\text{hi} = \max(i, j)$,
     $$A_{ij} = \big(((\text{lo} \cdot 17 + \text{hi} \cdot 31 + 7) \bmod 23) - 11\big) \cdot 0.02 \in [-0.22, 0.22].$$
   - Strictly diagonally dominant diagonal ($i = j$):
     $$A_{ii} = 0.25 N + 2.0 + 0.125 (i \bmod 7),$$
     guaranteeing $A = A^T \succ 0$ (SPD) for all $N \ge 1$.
   - Right-hand side:
     $$b_i = \big(((i \cdot 13 + 5) \bmod 29) - 14\big) \cdot 0.25.$$

2. **Cholesky Factorization ($A = L L^T$) & Triangular Solve**
   - Lower-triangular Cholesky decomposition ($\frac{1}{3} N^3$ FLOPs) using a deterministic 60-iteration Newton-Raphson `newton_sqrt` (zero `-lm` dependency, bit-identical IEEE-754 rounding between C99 and Pure-Zed).
   - Forward substitution $L y = b$ followed by backward substitution $L^T x_{\text{chol}} = y$.

3. **Householder QR Factorization ($A = Q R$) & Linear Solve**
   - In-place Householder reflections $H_k = I - \beta_k v_k v_k^T$ ($k = 0 \dots N-2$) applied to $R \leftarrow H_k R$, $Q^T b \leftarrow H_k (Q^T b)$, and explicit orthogonal factor accumulation $Q \leftarrow Q H_k$ ($\frac{10}{3} N^3$ FLOPs).
   - Upper-triangular back-substitution $R x_{\text{qr}} = Q^T b$.

4. **Residual, Consistency & Orthogonality Verification**
   - $\|A x_{\text{chol}} - b\|_2 < 10^{-10}$
   - $\|A x_{\text{qr}} - b\|_2 < 10^{-10}$
   - $\|x_{\text{chol}} - x_{\text{qr}}\|_2 < 10^{-10}$
   - $\|Q^T Q - I\|_F < 10^{-10}$

5. **Bit-Exact IEEE-754 64-bit FNV-1a Checksums**
   - Hashes the exact IEEE-754 64-bit little-endian bit patterns (normalizing $-0.0 \to +0.0$) of $L$, $x_{\text{chol}}$, $(Q, R)$, $x_{\text{qr}}$, and the combined sequence $(L, x_{\text{chol}}, Q, R, x_{\text{qr}})$.

## `1x` and `8x` Input Parameters

Because dense Cholesky + Householder QR + $Q^T Q$ orthogonality check is $O(N^3)$ FLOPs and $O(N^2)$ memory, doubling $N$ yields $2^3 = 8\times$ arithmetic work and $2^2 = 4\times$ memory:

| Scale | CLI Argument | Matrix Dimension $N$ | Matrix Entries $N^2$ | Relative FLOPs |
|---|---:|---:|---:|---:|
| `1x` | `1` (default) | `48` | `2,304` | `1.0x` |
| `8x` | `8` | `96` | `9,216` | `8.0x` |

Direct dimension arguments (`N >= 16`, e.g., `48` or `96`) are also accepted.

## Build & Verification Commands

```sh
# C99 reference (zero -lm needed)
gcc -std=c99 -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/algorithms/cholesky_qr.c -o /tmp/cholesky_qr_c

# Pure-Zed native AOT
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c \
    zed/selfhost/stage1_driver/rt_shim.c -o /tmp/rt_shim.o
zedc emit-obj benchmarks/c_vs_zed/algorithms/cholesky_qr.zed /tmp/cholesky_qr.o
gcc -O2 -no-pie /tmp/cholesky_qr.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/cholesky_qr_zed

# Strict zero-leak + zero-trap execution & bit-exact parity
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/cholesky_qr_zed 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/cholesky_qr_zed 8
```

## Checksum & SHA-256 Parity Log

Verified with `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (0 RC leaks, 0 traps, 0 warnings):

### `1x` Scale (`arg=1`, `N=48`)

- **Residuals:** `chol_res=8.405e-15`, `qr_res=1.108e-14`, `sol_diff=9.495e-16`, `ortho_err=9.527e-15` (`ok=1`)
- **Stdout (bit-identical C99 & Pure-Zed):**
  ```text
  bench=cholesky_qr scale=1 n=48 ok=1
  result chol_l_fnv64=42e2578c0d1c9861 chol_x_fnv64=8b055e58351616e7 qr_fnv64=d0fb4b0b1bf68e1d qr_x_fnv64=e804d14298f64fe3 all_fnv64=58d7335f648e4e05
  ```
- **Stdout SHA-256 (C99 == Pure-Zed):**
  `283a92715bc4d06afa3e085559c280dae046356981932b69c94f51bb2ee0196b`

### `8x` Scale (`arg=8`, `N=96`)

- **Residuals:** `chol_res=1.391e-14`, `qr_res=2.770e-14`, `sol_diff=1.109e-15`, `ortho_err=3.079e-14` (`ok=1`)
- **Stdout (bit-identical C99 & Pure-Zed):**
  ```text
  bench=cholesky_qr scale=8 n=96 ok=1
  result chol_l_fnv64=2a81b438d8e8b1a6 chol_x_fnv64=a69a366d771f9057 qr_fnv64=cd59b8287d245584 qr_x_fnv64=281e63edd61c6506 all_fnv64=e69a91cc44636706
  ```
- **Stdout SHA-256 (C99 == Pure-Zed):**
  `3e31954b3281490c194f6fd8168734bb044275867a62ad9fe935aafbdd6045b2`
