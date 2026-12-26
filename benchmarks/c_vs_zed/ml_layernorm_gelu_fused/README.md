# `ml_layernorm_gelu_fused` — Fused LayerNorm + Polynomial Tanh-GELU + Residual Projection + Post-RMSNorm Transformer Block (C99 vs Pure Zed)

Deterministic Transformer FFN block over `512x256` activations (`131,072` `f64` elements) comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% IEEE-754 bit-exact output parity and zero memory leaks under strict RC verification.

## Algorithm & Architecture
- **Activation & weight geometry**: `SEQ_LEN = 512`, `D_MODEL = 256` (`131,072` `f64` activations), bottleneck hidden projection `HIDDEN_DIM = 128`, initialized deterministically via a 31-bit LCG (`INIT_SEED = 8402026`, zero external inputs).
- **Fused Pre-LayerNorm** (per token): Exact two-pass mean and centered variance (`LN_EPS = 1e-5`) with layer-modulated affine scale `ln_gamma * (1 + 0.015625 * (layer & 7))` and bias `ln_beta`, streaming directly into a reusable 256-element L1-hot scratch buffer.
- **Fused Up-Projection + Exact Polynomial Tanh-GELU**: Projects `256 -> 128` (`W_up`, `b_up`) and evaluates Hendrycks-Gimpel tanh-approximation GELU:
  $$\mathrm{GELU}(z) = 0.5 \cdot z \cdot \left(1 + \tanh\left(\sqrt{\frac{2}{\pi}}\left(z + 0.044715\,z^3\right)\right)\right)$$
  using an exact Padé `[7/6]` rational polynomial on `v = u / 16` followed by 4 angle-doubling steps `t = 2t / (1 + t^2)` (max absolute error `3.33e-16` vs `libm` `tanh` on `[-25, 25]`, zero `libm` `tanh`/`exp` dependency).
- **Fused Residual Down-Projection + Post-RMSNorm**: Projects `128 -> 256` (`W_down`, `b_down`), adds the residual `x[t]`, accumulates sum-of-squares in the same pass, and writes back RMS-normalized activations (`RMS_EPS = 1e-6`, `rms_gamma * (1 - 0.0078125 * (layer & 7))`).
- **Verification**: Mixes per-layer `x` L2 norm, GELU hidden L2 norm, and all `131,072` final IEEE-754 `f64` bit patterns into an overflow-free split-32 64-bit FNV-1a checksum (`chk=`), alongside exact IEEE-754 hex bit-casts `l2_bits` and `gelu_bits`.

## Workload Scales & Expected Checksums

| Scale | CLI Arg | Shape | Hidden | Layers | `l2_bits` | `gelu_bits` | Expected Checksum (`chk=`) |
| --- | --- | --- | ---: | ---: | --- | --- | --- |
| `1x` (default) | `1` | `512x256` | 128 | 1 | `40ffe6c1a72281b3` | `40b6afd2d99b0ca0` | `9ad65ea085dc4416` |
| `4x` | `4` | `512x256` | 128 | 4 | `411ffd76bf814854` | `40d997f2db88a318` | `97965f762fadb35a` |
| `8x` | `8` | `512x256` | 128 | 8 | `412fb06c6587cb12` | `40ed2088b448a598` | `6b5842e41ba851c0` |

## Build & Verify
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/ml_layernorm_gelu_fused/ml_layernorm_gelu_fused.c -o /tmp/ml_ln_gelu_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/ml_layernorm_gelu_fused/ml_layernorm_gelu_fused.zed
/tmp/zedc check benchmarks/c_vs_zed/ml_layernorm_gelu_fused/ml_layernorm_gelu_fused.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/ml_layernorm_gelu_fused/ml_layernorm_gelu_fused.zed /tmp/ml_ln_gelu_zed.o
gcc -no-pie /tmp/ml_ln_gelu_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/ml_ln_gelu_zed -lpthread -ldl

# Bit-exact parity & strict zero-leak verification
/tmp/ml_ln_gelu_c 1 > /tmp/c_1x.out
/tmp/ml_ln_gelu_zed 1 > /tmp/zed_1x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/ml_ln_gelu_zed 1 > /tmp/zed_strict_1x.out
diff -u /tmp/c_1x.out /tmp/zed_1x.out
diff -u /tmp/c_1x.out /tmp/zed_strict_1x.out

/tmp/ml_ln_gelu_c 8 > /tmp/c_8x.out
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/ml_ln_gelu_zed 8 > /tmp/zed_strict_8x.out
diff -u /tmp/c_8x.out /tmp/zed_strict_8x.out
```

## Measured Performance (x86_64 Linux, median of 7 runs)

| Scale | Layers | C99 (`-O3 -ffp-contract=off`) | Pure Zed (`stage2_o3`) | Ratio (Zed / C99) |
| --- | ---: | ---: | ---: | ---: |
| `1x` | 1 | 17.85 ms | 45.32 ms | 2.54x |
| `4x` | 4 | 83.09 ms | 248.94 ms | 3.00x |
| `8x` | 8 | 199.93 ms | 521.42 ms | 2.61x |
