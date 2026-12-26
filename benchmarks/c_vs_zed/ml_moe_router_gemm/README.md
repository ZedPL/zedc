# `ml_moe_router_gemm` — Sparse Mixture-of-Experts Top-2 Router + Expert SwiGLU FFN GEMM (C99 vs Pure Zed)

Deterministic sparse Mixture-of-Experts (MoE) transformer layer benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic Pure Zed (`PortCaps = []`) with 100% bit-exact IEEE-754 output, auxiliary load-balancing loss, and FNV-1a checksum parity.

## Architecture & Pipeline

- **Dimensions**: `128` tokens (`N_TOKENS = 128`), `64` hidden dimension (`D_MODEL = 64`), `8` experts (`N_EXPERTS = 8`), `top_k = 2` deterministic gating (`N_SLOTS = 256` active expert slots/layer), `D_FF = 128` SwiGLU intermediate width.
- **Parameters (`197,184` `f64` weights)**:
  - Pre-RMSNorm scale `rms_w` (`64`)
  - Router projection `w_router` (`64 x 8 = 512`)
  - Per-expert SwiGLU FFN weights `w_gate`, `w_up`, `w_down` (`8 x 128 x 64 = 65,536` each)
- **Layer Pipeline** (executed for `4 * scale` sequential layers, feeding the residual output back as the next layer input):
  1. **Pre-RMSNorm**: Per-token RMS normalization (`eps = 1e-5`) using deterministic Newton-Raphson `fast_sqrt`.
  2. **Router GEMM**: `X_norm [128 x 64] @ W_router [64 x 8] -> logits [128 x 8]`.
  3. **Top-2 Deterministic Gating + Switch Load-Balancing Aux Loss**: Strict `>` selection guarantees deterministic lowest-index tie-breaking; computes normalized Mixtral-style top-2 softmax weights and full-8 softmax auxiliary load-balancing loss $E \sum_e f_e P_e$.
  4. **Grouped Token Dispatch**: Counts tokens per expert, builds prefix-sum `offsets[0..8]`, and packs contiguous per-expert token batches (`disp_tok`, `disp_wt`, `disp_x`).
  5. **Per-Expert Batched SwiGLU FFN GEMM**: For each expert's contiguous batch, computes `gate_pre` and `up_pre`, applies deterministic `silu(g) * u` via `fast_exp`, and projects through `w_down`.
  6. **Weighted Combine + Residual**: Scatters weighted expert outputs back into the residual token stream `y[t, d] = x[t, d] + sum_k w_{t,k} * out_{t,k,d}`.

## Scales & CLI

Optional positional or `--scale` integer argument (`1`, `1x`, `4`, `4x`, `--scale 1`, `--scale 4`; default `1`):
- **`1x` (`scale=1`)**: `4` MoE layers (`1,024` routed expert slots)
- **`4x` (`scale=4`)**: `16` MoE layers (`4,096` routed expert slots)

## Expected Bit-Exact Checksums

Both C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) and Pure Zed (`PortCaps = []`) emit identical single-line output (`diff -u c_out zed_out` is empty):

- **`1x` (`scale=1`)**:
  ```text
  ml_moe_router_gemm scale=1 layers=4 tokens=128 dim=64 experts=8 top_k=2 d_ff=128 params=197184 routed=1024 max_exp=149 aux_e6=4081588 out_l2_e6=74918285 out_l2_bits=4052bac52e8b01a0 ok=1 checksum=e99797f9a1898aaf
  ```
- **`4x` (`scale=4`)**:
  ```text
  ml_moe_router_gemm scale=4 layers=16 tokens=128 dim=64 experts=8 top_k=2 d_ff=128 params=197184 routed=4096 max_exp=686 aux_e6=16554423 out_l2_e6=224781606 out_l2_bits=406c1902e9cee6e0 ok=1 checksum=bd2844d573f2d987
  ```

## Build & Verify

```sh
# 1. C99 reference
gcc -std=c99 -Wall -Wextra -Werror -O3 -ffp-contract=off \
  benchmarks/c_vs_zed/ml_moe_router_gemm/ml_moe_router_gemm.c \
  -o /tmp/bench_c -lm

# 2. Pure-Zed format, check, compile, and link
/tmp/zedc fmt --check benchmarks/c_vs_zed/ml_moe_router_gemm/ml_moe_router_gemm.zed
/tmp/zedc check benchmarks/c_vs_zed/ml_moe_router_gemm/ml_moe_router_gemm.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/ml_moe_router_gemm/ml_moe_router_gemm.zed /tmp/bench_zed.o
gcc -O2 -no-pie /tmp/bench_zed.o /tmp/rt_shim.o /tmp/main_shim.o -lpthread -ldl -lm -o /tmp/bench_zed

# 3. Bit-exact parity + Perceus strict zero-leak verification (1x and 4x)
diff -u <(/tmp/bench_c 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 1)
diff -u <(/tmp/bench_c 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_zed 4)
```
