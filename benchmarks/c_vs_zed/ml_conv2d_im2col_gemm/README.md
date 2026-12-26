# `ml_conv2d_im2col_gemm` — 2D Convolution via im2col Lowering + Blocked GEMM (C99 vs Pure Zed)

Deterministic CNN 2D convolution benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% bit-exact IEEE-754 output, direct sliding-window Conv2D accuracy verification, and FNV-1a checksum parity.

## Architecture & Pipeline

- **Input Feature Map**: `32 x 32 x 16` (`C_IN = 16`, `H_IN = 32`, `W_IN = 32`, NCHW layout, `16,384` `f64` values).
- **Convolution Layer**: `32` filters (`C_OUT = 32`) of size `3 x 3` (`KH = 3`, `KW = 3`), `PAD = 1`, `STRIDE = 1`, producing a `32 x 32 x 32` output feature map (`N_POS = 1,024` spatial positions per channel, `32,768` `f64` values).
- **Parameters (`4,640` `f64` weights)**:
  - Filter matrix `w_conv`: `[C_OUT, K_DIM] = [32, 144]` (`4,608` weights, where `K_DIM = C_IN * KH * KW = 144`).
  - Channel bias vector `bias`: `[32]`.
- **Per-Iteration Pipeline** (executed for `40 * scale` iterations):
  1. **im2col Lowering**: Unfolds `[16, 32, 32]` with zero-padding (`pad=1`) into `col [144, 1024]` (`147,456` `f64` elements).
  2. **Blocked GEMM (`BM=8`, `BN=32`, `BK=16`)**: Computes `Y [32, 1024] = W_conv [32, 144] @ col [144, 1024] + bias` (`4,718,592` MACs / `9.44M` FLOPs per iteration) in identical tile and reduction order with non-contracting IEEE-754 `f64` arithmetic.
  3. **Direct Conv2D Spot-Check**: On iteration 0, compares `Y` against a direct sliding-window 2D convolution across 112 sampled `(oc, oh, ow)` positions (`oc in {0,5,10,15,20,25,30}`, `oh, ow in {0,7,19,31}`), verifying `max_err < 1e-11` (`ok=1`).
  4. **ReLU + Residual Channel-Fold RMSNorm Feedback**: Applies ReLU, records active count and max activation, folds the 32 output channels back into 16 input channels (`0.5 * x[c] + 0.25 * (y[c] - y[c+16])`), and applies deterministic Newton-Raphson RMS normalization (`eps = 1e-5`) to feed the next iteration.
  5. **Streaming Checksum**: Mixes per-iteration max activation bits and active ReLU counts plus final `Y` and `X` IEEE-754 bit patterns into a split 64-bit FNV-1a accumulator.

## Scales & CLI

Optional positional or `--scale` integer argument (`1`, `1x`, `4`, `4x`, `--scale 1`, `--scale 4`; default `1`):
- **`1x` (`scale=1`)**: `40` Conv2D iterations (`188.74M` MACs / `377.49M` FLOPs)
- **`4x` (`scale=4`)**: `160` Conv2D iterations (`754.97M` MACs / `1.51B` FLOPs)

## Expected Bit-Exact Checksums

Both C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) and Pure Zed (`PortCaps = []`) emit identical single-line output (`diff -u c_out zed_out` is empty):

- **`1x` (`scale=1`)**:
  ```text
  ml_conv2d_im2col_gemm scale=1 iters=40 in=32x32x16 filters=32x3x3 col=144x1024 tile=8x32x16 params=4640 active=665443 max_e6=5443607 out_l2_e6=112150076 out_l2_bits=405c099ad7a5bb6c ok=1 checksum=6d3701d8b96e43d2
  ```
- **`4x` (`scale=4`)**:
  ```text
  ml_conv2d_im2col_gemm scale=4 iters=160 in=32x32x16 filters=32x3x3 col=144x1024 tile=8x32x16 params=4640 active=2669642 max_e6=8389169 out_l2_e6=112841327 out_l2_bits=405c35d84f443c18 ok=1 checksum=e2ef2b436a9d8976
  ```

## Build & Verify

```sh
# 1. C99 reference
gcc -std=c99 -Wall -Wextra -Werror -O3 -ffp-contract=off \
  benchmarks/c_vs_zed/ml_conv2d_im2col_gemm/ml_conv2d_im2col_gemm.c \
  -o /tmp/bench_c -lm

# 2. Pure-Zed format, check, compile, and link
/tmp/zedc fmt --check benchmarks/c_vs_zed/ml_conv2d_im2col_gemm/ml_conv2d_im2col_gemm.zed
/tmp/zedc check benchmarks/c_vs_zed/ml_conv2d_im2col_gemm/ml_conv2d_im2col_gemm.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/ml_conv2d_im2col_gemm/ml_conv2d_im2col_gemm.zed /tmp/bench_zed.o
gcc -O2 -no-pie /tmp/bench_zed.o /tmp/rt_shim.o /tmp/main_shim.o -lpthread -ldl -lm -o /tmp/bench_zed

# 3. Bit-exact parity + Perceus strict zero-leak verification (1x and 4x)
diff -u <(/tmp/bench_c 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 1)
diff -u <(/tmp/bench_c 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 4)
```
