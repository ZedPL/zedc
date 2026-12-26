# `ml_microgpt_adam_train` — microGPT Transformer Training Loop (C99 vs Pure Zed)

Deterministic end-to-end microGPT decoder-only transformer training benchmark comparing strict C99 (`-O3 -ffp-contract=off -march=native`) against idiomatic Pure Zed (`PortCaps = []`) with 100% bit-exact IEEE-754 loss, weight, and optimizer-moment checksum parity.

## Model & Workload
- **Architecture**: 1-layer decoder-only microGPT (`V = 32`, `T = 16`, `D = 32`, `H = 4`, `head_dim = 8`, SwiGLU `M = 64`)
  - Token (`wte`) + positional (`wpe`) embeddings
  - Pre-RMSNorm (`rms1`) + multi-head causal self-attention (`wq`, `wk`, `wv`, `wo`) + residual
  - Pre-RMSNorm (`rms2`) + SwiGLU MLP (`w_gate`, `w_up`, `w_down`) + residual
  - Final RMSNorm (`rmsf`) + LM head (`lm_head`) + next-token cross-entropy loss
- **Parameters**: `12,896` `f64` weights in a single flat parameter buffer (plus matching `grads`, `m_buf`, `v_buf` buffers)
- **Training**: Full reverse-mode backpropagation + AdamW decoupled weight decay (`lr = 0.005`, `beta1 = 0.9`, `beta2 = 0.999`, `eps = 1e-8`, `wd = 0.01`) on deterministic synthetic LCG token batches (`BATCH = 8`, `seed = 133742`)
- **Scales** (optional CLI integer `scale`, default `1`):
  - `1x` (`scale = 1`): `20` AdamW steps (`160` sequences, `2,560` tokens)
  - `4x` (`scale = 4`): `80` AdamW steps (`640` sequences, `10,240` tokens)

## Build & Run
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -march=native -Wall -Wextra -Werror \
  ml_microgpt_adam_train.c -o c_bench -lm
./c_bench 1
./c_bench 4

# Pure Zed
/tmp/zedc fmt --check ml_microgpt_adam_train.zed
/tmp/zedc check ml_microgpt_adam_train.zed
/tmp/zedc emit-obj ml_microgpt_adam_train.zed zed_bench.o
gcc -no-pie zed_bench.o /tmp/rt_shim.o /tmp/main_shim.o -o zed_bench -lpthread -ldl -lm
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./zed_bench 1
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./zed_bench 4
```

## Expected Deterministic Output & Checksums

### `1x` Scale (`scale=1`, 20 steps)
```text
ml_microgpt_adam_train scale=1 steps=20 batch=8 params=12896 first_loss_e6=3496584 final_loss_e6=2240266 param_l2_e6=13415566 first_loss_bits=400bf900c5f401c0 final_loss_bits=4001ec10d6348e1a checksum=337887b533436c8f
```

### `4x` Scale (`scale=4`, 80 steps)
```text
ml_microgpt_adam_train scale=4 steps=80 batch=8 params=12896 first_loss_e6=3496584 final_loss_e6=1627500 param_l2_e6=15121124 first_loss_bits=400bf900c5f401c0 final_loss_bits=3ffa0a3d1e0585fa checksum=81782b0854525464
```
