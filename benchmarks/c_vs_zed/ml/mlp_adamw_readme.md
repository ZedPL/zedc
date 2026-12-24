# 3-Layer MLP Training (Forward + Backprop + AdamW) & Inference (`mlp_adamw`)

Deterministic, bit-identical C99 (`-O3 -march=native -ffp-contract=off`) vs. Pure-Zed (`PortCaps = []`) neural network training and inference benchmark covering batched dense GEMM forward passes, full manual backpropagation, decoupled AdamW optimization using hardware `sqrtsd`, and held-out test-set inference with IEEE-754 64-bit FNV-1a digests.

## Architecture & Mathematical Formulation

1. **3-Layer Multi-Layer Perceptron (`32 -> 64 -> 64 -> 8`, 6,792 `f64` parameters)**
   - **Layer 1**: `Linear(32 -> 64)` (`W1`: $64 \times 32 = 2{,}048$, `b1`: $64$) + `LeakyReLU(0.0625)`
   - **Layer 2**: `Linear(64 -> 64)` (`W2`: $64 \times 64 = 4{,}096$, `b2`: $64$) + `LeakyReLU(0.0625)`
   - **Layer 3**: `Linear(64 -> 8)` (`W3`: $8 \times 64 = 512$, `b3`: $8$) producing 8 class logits
   - LeakyReLU slope $\alpha = 0.0625 = 2^{-4}$ is exact in binary IEEE-754 `f64`.
   - Deterministic LCG parameter initialization (`seed0 = 987654321`) scaled per layer (`W1` in $[-0.25, 0.25]$, `W2`/`W3` in $[-0.175, 0.175]$, biases $0.0$).

2. **Synthetic Deterministic Dataset (`64` samples, 8 classes, $\mathbb{R}^{32}$)**
   - Balanced 8-class bimodal mixture (`N_TOTAL = 64`: `N_TRAIN = 48` = 6 samples/class, `N_TEST = 16` = 2 samples/class).
   - Each class splits into 2 opposite-sign primary sub-clusters paired with secondary alternating and sub-cluster anchor feature bands plus deterministic LCG noise (`seed0 = 4242421`, $[-0.45, +0.45]$).
   - Mini-batch size `BATCH = 8` (`N_BATCHES = 6` mini-batches/epoch), with a deterministic per-epoch bijective shuffle $s = (k \cdot 17 + \text{ep} \cdot 11) \bmod 48$ ($\gcd(17, 48) = 1$).

3. **Loss Function: Multi-Class Huber Loss ($\delta = 1.0$)**
   - Against one-hot targets $t_c = \mathbb{1}[c = y]$:
     $$r_c = z_c - t_c, \quad \ell(r) = \begin{cases} \tfrac{1}{2} r^2 & |r| \le 1 \\ |r| - \tfrac{1}{2} & |r| > 1 \end{cases}, \quad \frac{\partial \ell}{\partial r} = \operatorname{clip}(r, -1, 1).$$
   - Averaged by exact IEEE-754 dyadic factor $\frac{1}{B \cdot D_{\text{out}}} = \frac{1}{64} = 2^{-6}$.

4. **Full Backpropagation & Decoupled AdamW Optimizer**
   - Batched GEMM gradients: `dB` and `dW = dZ^T A` (hoisting the 8 mini-batch gradient scalars outside the inner feature loop) plus fused input-gradient & LeakyReLU derivative propagation `dZ_prev = (dZ_next * W) .* LeakyReLU'(Z_prev)`.
   - Decoupled AdamW ($\eta = 0.004$, $\beta_1 = 0.9$, $\beta_2 = 0.999$, $\epsilon = 10^{-8}$, weight decay $\lambda = 0.02$ applied strictly to weight matrices `W1, W2, W3` and not biases `b1, b2, b3`):
     $$m_i \leftarrow \beta_1 m_i + (1-\beta_1) g_i, \qquad v_i \leftarrow \beta_2 v_i + (1-\beta_2) g_i^2,$$
     $$\theta_i \leftarrow \theta_i (1 - \eta \lambda_i) - \eta \frac{m_i / (1 - \beta_1^t)}{\sqrt{v_i / (1 - \beta_2^t)} + \epsilon}.$$
   - Both C99 (`<math.h> sqrt` with `-ffp-contract=off`) and Pure-Zed (`sqrt` -> inline `IR_FSQRT`) compile directly to x86-64 hardware `sqrtsd` (verified: 2 `sqrtsd` instructions in both binaries — AdamW denominator and parameter $L_2$ norm), guaranteeing **0-ULP bit-exact** parity.

5. **Pure-Zed Zero-Allocation Hot-Loop Engineering**
   - All parameter, gradient, AdamW moment (`p, g, m, v`), and mini-batch scratch buffers (`xb, yb, z1, a1, z2, a2, z3, dz3, dz2, dz1`) are allocated once before training and updated in-place via `.set(...)` under unique `rc == 1` ownership (0 heap allocations in the training loop, 0 COW copies, 0 RC leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`).

## Scaling & CLI Parameters

Both binaries accept a single positive integer `argv[1] = N` (epochs, defaulting to `4`):

| Scale | CLI Argument | Epochs ($N$) | Mini-Batch AdamW Steps | Relative Training Work |
| --- | --- | ---: | ---: | ---: |
| `1x` | *(default)* or `4` | `4` | `24` | `1.0x` |
| `8x` | `32` | `32` | `192` | `8.0x` |

## Digest Definition

Every run prints fixed-point (`* 1e9`, rounded to nearest integer) losses, train/test accuracy, parameter $L_2$/$L_1$ norms, and three 64-bit FNV-1a (`0xcbf29ce484222325` / `0x00000100000001b3`) bit-exact IEEE-754 digests:
- `param_fnv64`: all `6,792` trained `f64` parameters (`p[0..6791]`)
- `logits_fnv64`: all `128` held-out test-set output logits (`16 x 8`)
- `all_fnv64`: folds `param_fnv64`, `logits_fnv64`, IEEE-754 words of `init_loss`, `final_train_loss`, `test_loss`, `p_l2`, `p_l1`, and `train_acc` / `test_acc`.

## Build & Verification Commands

```bash
# C99 reference (0 warnings)
gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/ml/mlp_adamw.c -o /tmp/mlp_adamw_c -lm

# Pure-Zed format check, typecheck, and native build (0 warnings)
/tmp/stage2_full fmt --check benchmarks/c_vs_zed/ml/mlp_adamw.zed
/tmp/stage2_full check benchmarks/c_vs_zed/ml/mlp_adamw.zed
/tmp/stage2_full build -o /tmp/t.o benchmarks/c_vs_zed/ml/mlp_adamw.zed
gcc -O2 -no-pie /tmp/t.o /tmp/rt_shim_v11.o /tmp/main_shim_p6.o -lm -lpthread -o /tmp/mlp_adamw_zed

# Strict zero-leak / zero-trap execution & bit-exact SHA-256 parity
diff -u <(/tmp/mlp_adamw_c 2>/dev/null) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mlp_adamw_zed)
diff -u <(/tmp/mlp_adamw_c 4 2>/dev/null) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mlp_adamw_zed 4)
diff -u <(/tmp/mlp_adamw_c 32 2>/dev/null) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/mlp_adamw_zed 32)
```

## Exact Parity & Performance Log (C99 vs Pure-Zed)

### `1x` Scale (default / `N = 4` epochs, `24` AdamW steps)

```text
bench=mlp_adamw epochs=4 steps=24 arch=32-64-64-8 params=6792 train=48 test=16 batch=8
metrics init_loss_e9=63303986 final_train_loss_e9=20670512 test_loss_e9=28860023 train_acc=48/48 test_acc=13/16
digest p_l2_e9=9830868217 p_l1_e9=681175525446 param_fnv64=5df77fe0f48abb42 logits_fnv64=4d75e3997094cafa all_fnv64=7004441032f96d50
```

- **Stdout SHA-256 (C99 == Pure-Zed)**: `75ab452f0086e83dde8f8a87e0798d2311d2e7ddbe79d24ec9f00916356a53cd`

### `8x` Scale (`N = 32` epochs, `192` AdamW steps)

```text
bench=mlp_adamw epochs=32 steps=192 arch=32-64-64-8 params=6792 train=48 test=16 batch=8
metrics init_loss_e9=63303986 final_train_loss_e9=35169 test_loss_e9=15975533 train_acc=48/48 test_acc=16/16
digest p_l2_e9=10460730528 p_l1_e9=717634031853 param_fnv64=b4d41a4ef4fb847f logits_fnv64=af6da933a9a87bc2 all_fnv64=f3b1e16069c0f072
```

- **Stdout SHA-256 (C99 == Pure-Zed)**: `aec626298736367373357d0ab2734650f96630ed8c51a250fc77cb34966e66b3`

### Summary Table

| Scale | Epochs | Steps | Train Loss | Test Loss | Train Acc | Test Acc | C99 Median (9 runs) | Pure-Zed Median (9 runs) | Ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1x` | `4` | `24` | `0.020671` | `0.028860` | `48/48` | `13/16` (`81.3%`) | `3.56 ms` | `19.85 ms` | `5.58x` |
| `8x` | `32` | `192` | `0.000035` | `0.015976` | `48/48` | `16/16` (`100.0%`) | `15.32 ms` | `119.64 ms` | `7.81x` |

- **Pure-Zed code metrics**: `486` LOC (`<= 500`), max line width `109` cols (`<= 110`), max function `62` LOC (`<= 80`), `PortCaps = []`, `fmt --check` clean.
- **Strict runtime verification**: `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` passed at default, `1x` (`4`), and `8x` (`32`) with **0 RC leaks** and **0 traps**.
