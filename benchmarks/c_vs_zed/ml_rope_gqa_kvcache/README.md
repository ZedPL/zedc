# `ml_rope_gqa_kvcache` — Llama-Style RoPE + GQA KV-Cache Autoregressive Decode (C99 vs Pure Zed)

Deterministic Llama-style autoregressive token decode benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with **100% bit-exact IEEE-754 output and checksum parity** and **zero heap leaks** under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`.

## Model & Workload
- **Architecture**: 2-layer Llama-style decoder-only transformer
  - `N_LAYERS = 2`, `D_MODEL = 256`, `N_Q_HEADS = 8`, `N_KV_HEADS = 2` (`GQA_GROUP = 4`, `HEAD_DIM = 32`, `KV_DIM = 64`)
  - `FFN_DIM = 512` (SwiGLU gated MLP with `SiLU(x) = x / (1 + exp(-x))`)
  - `CTX_LEN = 256` autoregressive decode steps, `VOCAB_SIZE = 128`
  - Precomputed RoPE (`theta = 10000`) `cos`/`sin` tables across all 256 decode positions (`4,096` entries each)
- **Per-step Decode Loop (`pos = 0..255`)**:
  1. Token embedding lookup and residual blend into hidden state `x`
  2. For each of the 2 transformer layers:
     - Pre-attention RMSNorm (`eps = 1e-6`)
     - `Wq` (`256x256`), `Wk` (`64x256`), `Wv` (`64x256`) projections
     - Rotary Positional Embedding (RoPE) rotation on `Q` (8 heads) and `K` (2 heads) at position `pos`
     - Incremental KV-cache append at `[layer, pos, 0..KV_DIM)`
     - Grouped-Query Causal Attention (4 Q-heads per KV-head) over `0..pos` with numerically stable causal softmax (`max`-shifted `exp` + normalization)
     - Output projection `Wo` (`256x256`) + residual add
     - Pre-FFN RMSNorm + SwiGLU FFN (`W_gate`, `W_up`, `W_down`) + residual add
  3. Final RMSNorm + `lm_head` (`128x256`) + greedy vocab argmax token selection
- **Determinism & Parity**:
  - Fixed LCG seed (`INIT_SEED = 135792468`, `INIT_TOK = 11`), zero external inputs
  - Identical non-contracting IEEE-754 `f64` arithmetic and pure-arithmetic range-reduced `fast_exp` / `fast_sincos`
  - Exact IEEE-754 bit-level FNV-1a 64-bit checksum across every decoded token, every top logit's raw `f64` bits, the final hidden state `x`, and the entire 2-layer `k_cache` and `v_cache`

## Build & Run
```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
  ml_rope_gqa_kvcache.c -o c_bench -lm
./c_bench > c_out

# Pure Zed
/tmp/zedc fmt --check ml_rope_gqa_kvcache.zed
/tmp/zedc check ml_rope_gqa_kvcache.zed
/tmp/zedc emit-obj ml_rope_gqa_kvcache.zed zed_bench.o
gcc -no-pie zed_bench.o /tmp/rt_shim.o /tmp/main_shim.o -o zed_bench -lpthread -ldl -lm
./zed_bench > zed_out
diff -u c_out zed_out

# Strict zero-leak verification
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./zed_bench
```

## Expected Deterministic Output
```text
ml_rope_gqa_kvcache layers=2 qh=8 kvh=2 hd=32 d=256 ffn=512 ctx=256 vocab=128 tok_sum=18627 last_tok=119 top_logit_bits=4075347dd1313cdc checksum=b7472fdb53d8c9d8
```

## Measured Performance (5 runs after 1 warmup)
| Implementation | Median (ms) | Min (ms) | Max (ms) | Ratio vs C99 |
| --- | ---: | ---: | ---: | ---: |
| C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) | 382.13 | 285.42 | 455.43 | 1.000x |
| Pure Zed (`stage2 emit-obj`, `PortCaps = []`) | 625.84 | 493.42 | 678.84 | 1.638x |
