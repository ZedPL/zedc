# 32-State HMM Log-Space Viterbi + Forward-Backward DP (`b_viterbi_hmm`)

## Overview
This benchmark compares a C99 reference (`viterbi_hmm.c`) against a 100% pure idiomatic Zed implementation (`viterbi_hmm.zed`, `PortCaps = []`) on three coupled Hidden Markov Model dynamic programming passes in log-probability space:

1. **Viterbi Decoding (Forward Max-Sum + Backpointer Trace)**:
   - Computes $\delta_t(j) = \log B_{j, o_t} + \max_{0 \le i < N} (\delta_{t-1}(i) + \log A_{i, j})$ with strict `>` deterministic tie-breaking and stores backpointers $\psi_t(j)$.
   - Backtracks from $t = T - 1$ to $0$ to recover the MAP state sequence $\hat{q}_{0..T-1}$ and total Viterbi log-probability.
2. **Forward Log-Likelihood DP ($\alpha$)**:
   - Computes $\alpha_t(j) = \log B_{j, o_t} + \operatorname{logsumexp}_{0 \le i < N} (\alpha_{t-1}(i) + \log A_{i, j})$ and total sequence log-likelihood $\log P(O \mid \lambda) = \operatorname{logsumexp}_i \alpha_{T-1}(i)$.
3. **Backward Log-Likelihood DP ($\beta$) + Posterior Decoding**:
   - Sweeps $t = T - 2$ down to $0$ computing $\beta_t(i) = \operatorname{logsumexp}_{0 \le j < N} (\log A_{i, j} + \log B_{j, o_{t+1}} + \beta_{t+1}(j))$, verifies backward log-likelihood consistency with the Forward pass, and decodes the marginal posterior argmax state $\arg\max_i (\alpha_t(i) + \beta_t(i) - \log P(O \mid \lambda))$ at every step.

Both implementations use identical deterministic IEEE-754 `f64` series implementations (`det_exp_neg` on $d \le 0$ with a 64-entry exact $2^{-k}$ table and `det_log` via range reduction into $[1, 2)$ + 11-term odd-power series), eliminating `-lm` ULP divergence and guaranteeing **bit-exact** IEEE-754 parity.

## Input Parameters & Scaling
- **Hidden states**: `N = 32`
- **Observation alphabet**: `M = 64`
- **Deterministic parameter generator**: 32-bit LCG (`seed0 = 135792468`) producing normalized log-initial (`log_pi`), structured ring-dominant log-transition (`log_a`), and peaked emission (`log_b`) tables.
- **Deterministic observation sequence**: 32-bit LCG (`seed0 = 987654321`) simulating a noisy state walk of length `T`.
- **CLI scaling**:
  - `1x` scale: `./viterbi_hmm 1` (or `./viterbi_hmm 512`) -> **`T = 512`**
  - `8x` scale: `./viterbi_hmm 8` (or `./viterbi_hmm 4096`) -> **`T = 4096`**
  - Complexity: $O(T \cdot N^2)$ linear in $T$.

## Checksum Definition
A 64-bit FNV-1a checksum (`fnv64`, offset basis `0xcbf29ce484222325`, prime `0x00000100000001b3`) folds:
1. Every decoded Viterbi state `path[t]` and posterior-argmax state `post_state[t]` for $t = 0 \dots T-1$.
2. The exact IEEE-754 64-bit representations (`lo`, `hi` 32-bit words) of `vit_ll`, `fwd_ll`, and `bwd_ll`.

## Build & Verification Commands
```bash
# C99 reference (zero -lm required)
gcc -O3 -march=native -ffp-contract=off -Wall -Wextra -Werror \
    benchmarks/c_vs_zed/nn_train/viterbi_hmm.c -o /tmp/b_viterbi_hmm/viterbi_hmm_c

# Pure-Zed native binary
s2_zedc check benchmarks/c_vs_zed/nn_train/viterbi_hmm.zed
s2_zedc fmt --check benchmarks/c_vs_zed/nn_train/viterbi_hmm.zed
s2_zedc emit-obj benchmarks/c_vs_zed/nn_train/viterbi_hmm.zed /tmp/b_viterbi_hmm/viterbi_hmm_z.o
gcc -O2 -Wall -Wextra -fno-strict-aliasing -c \
    zed/selfhost/stage1_driver/rt_shim.c -o /tmp/b_viterbi_hmm/rt_shim.o
gcc -no-pie /tmp/b_viterbi_hmm/viterbi_hmm_z.o /tmp/b_viterbi_hmm/rt_shim.o \
    /tmp/b_viterbi_hmm/main_shim.c -lpthread -o /tmp/b_viterbi_hmm/viterbi_hmm_z
```

## Exact Parity Log (C99 vs Pure-Zed)

| Scale | `T` | `transitions` | `post_agree` | `vit_ll_e6` | `fwd_ll_e6` | `bwd_ll_e6` | 64-bit FNV-1a (`fnv64`) | Stdout SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `1x` | `512` | `109` | `426` | `-2154518627` | `-1902039002` | `-1902039002` | `255281094dc7abcf` | `f5862fe94e63389f0ac2a47932eec424de9709141169760d0e4f7949e48835c3` |
| `8x` | `4096` | `910` | `3474` | `-17121061689` | `-15187429816` | `-15187429816` | `e4d5a46927c568e4` | `ce93752a318d60be4ee96ae98050d179b9d86f86c214b22b5df66bac0f4ac70b` |

- **Strict runtime verification**: Passed under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` at both `1x` and `8x` with **0 RC leaks** and **0 traps**.
- **Linear scaling**: C99 `23.64 ms -> 182.12 ms` (`7.70x`); Pure-Zed `228.08 ms -> 1829.64 ms` (`8.02x`).
