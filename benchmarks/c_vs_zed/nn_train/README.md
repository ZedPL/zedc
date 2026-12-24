# C vs Pure-Zed Neural Network Training & Inference Suite (Track 3)

Deterministic `f64` neural network training and inference benchmark pairs comparing `-O3` C99
(`gcc -O3 -std=c99 -Wall -Wextra -Werror`) against pure Zed compiled natively via the
self-hosted `stage2_full emit-obj` backend and zero-`-lm` `rt_shim.c` with
`ZED_S1_VERIFY_LIVE_ZERO=1` leak verification.

## Workloads

1. **Tiled GEMM (`gemm.c` / `gemm.zed`)**
   - Cache-blocked `C = A * B` (`TILE = 16`) over `64x64`, `128x128`, and `256x256` `f64`
     matrices initialized via a shared deterministic LCG.
   - Verifies exact `sum`, weighted index checksum (`wsum`), and `trace` across all three sizes.

2. **Conv1D + MLP Backpropagation & Optimizers (`mlp_backprop.c` / `mlp_backprop.zed`)**
   - Architecture: `Conv1D(2->4, k=3, s=2) -> ReLU -> Linear(20->16) -> LayerNorm(16)`
     `-> GELU -> Linear(16->4) -> Softmax + CrossEntropyLoss` (`464` trainable parameters).
   - Trains on a deterministic 4-class 1D waveform dataset (`48` train / `16` test) for `25`
     epochs with **Adam** (`beta1=0.9, beta2=0.999`, bias-corrected) and `25` epochs with
     **SGD + Momentum** (`mu=0.9`), using full manual backpropagation.
   - Verifies initial loss, epoch-1 gradient checksum, final losses, final parameter checksums,
     and train/test inference accuracy (`48/48` train, `16/16` test).

3. **Multi-Head Causal Self-Attention (`attention.c` / `attention.zed`)**
   - Config: `T = 24`, `D = 32`, `H = 4`, `Dh = 8`, `REPS = 5`.
   - Full forward pass (`Q, K, V` projections, scaled dot-product scores, causal mask,
     numerically stable row-wise softmax, context aggregation, `Wo` output projection, MSE loss)
     and full analytical backward pass (`dWo, dCtx, dV, dP, dS, dQ, dK, dWq, dWk, dWv, dX`).
   - Verifies loss, output checksum, and all five gradient tensor checksums (`dX, dWq, dWk, dWv, dWo`).

## Running

```bash
chmod +x benchmarks/c_vs_zed/nn_train/run_bench.sh
benchmarks/c_vs_zed/nn_train/run_bench.sh /tmp/s2/stage2_full
```

All C benchmarks compile with `-O3 -std=c99 -Wall -Wextra -Werror` and all pure-Zed benchmarks
pass `stage2_full check`, `stage2_full fmt --check`, `ZED_S1_VERIFY_LIVE_ZERO=1`, and
`< 1e-10` numerical parity against C99.
