# O(n^3) Hungarian / Jonker-Volgenant Optimal Linear Assignment (`graph_hungarian_assign`)

Deterministic $160 \times 160$ Kuhn-Munkres / Hungarian (Jonker-Volgenant shortest-augmenting-path) minimum-cost bipartite assignment benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against idiomatic pure Zed (`PortCaps = []`, `stage2_o3` native AOT) with 100% bit-exact deterministic output parity and strict Perceus zero-leak verification.

## Workload Architecture

Deterministic workload (fixed LCG schedule `seed0 = (246813579 + idx * 2654435761) & 0x7fffffff`, zero external inputs) parameterized by integer CLI `scale` (default `1`, `32` instances of $160 \times 160$ cost matrices per scale unit):

- **Four Cycling Cost-Matrix Families (`idx & 3`)**:
  - **Family 0 — Dense Uniform Random**: $C[i, j] \in [1, 100000]$ exercising general dense slack scans and dual potential updates.
  - **Family 1 — 2D Manhattan Geometric Assignment**: $160$ agents and $160$ tasks on a $1000 \times 1000$ grid with $C[i, j] = |x_i - x'_j| + |y_i - y'_j| + \text{jitter}$, inducing long clustered augmenting trees.
  - **Family 2 — Degenerate Tie-Heavy Low-Rank + Noise**: $C[i, j] = a_i + b_j + (\text{seed} \bmod 23)$, stress-testing zero-slack ties and dual degeneracy.
  - **Family 3 — Skewed Corridor + Heavy-Tail Quadratic**: Narrow low-cost diagonal band ($|i - j| \le 6$) surrounded by quadratic heavy-tail costs, stress-testing large dual potential swings.
- **Phase 1 — $O(n^3)$ Shortest-Augmenting-Path Solver**: Maintains 1-indexed dual potentials `u[0..N]`, `v[0..N]`, column matching `p[0..N]`, predecessor links `way[0..N]`, minimum reduced costs `minv[0..N]`, and visited flags `used[0..N]`. Reuses pre-allocated workspace buffers across all instances for in-place Perceus unique-array updates.
- **Phase 2 — Exact LP Duality & Complementary Slackness Certificate**: Verifies on every instance that:
  1. `p[1..N]` and `match_row[1..N]` form a valid bijection on $\{1, \dots, N\}$.
  2. Dual feasibility holds for all $N^2 = 25{,}600$ entries: $u[i] + v[j] \le C[i, j]$.
  3. Complementary slackness holds for all $N = 160$ matched edges: $u[i] + v[\text{match\_row}[i]] = C[i, \text{match\_row}[i]]$.
  4. Strong duality holds: $\sum_i C[i, \text{match\_row}[i]] = \sum_i (u[i] + v[i]) = -v[0]$.
- **Phase 3 — Deterministic Checksum**: Folds per-instance `opt_cost`, `dual_steps`, `aug_edges`, `ok`, and all `match_row[i]`, `u[i]`, and `v[i]` ($1 \le i \le 160$) into a split-32 64-bit FNV-1a digest.

## Input Sizes & Exact Expected Output

| Scale | Instances | Dimension | Total Optimal Cost | Dual Steps | Aug Edges | Opt Check | Expected `fnv64` |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: | :--- |
| `1x` (default) | 32 | `160x160` | 8,167,974 | 137,500 | 15,614 | `32/32` | `46188ee1197d3b92` |
| `4x` | 128 | `160x160` | 32,847,097 | 561,595 | 64,134 | `128/128` | `b9f6f6ef788e1916` |

Exact stdout lines:

```text
graph_hungarian_assign scale=1 instances=32 n=160 total_cost=8167974 dual_steps=137500 aug_edges=15614 opt_check=32/32 fnv64=46188ee1197d3b92
graph_hungarian_assign scale=4 instances=128 n=160 total_cost=32847097 dual_steps=561595 aug_edges=64134 opt_check=128/128 fnv64=b9f6f6ef788e1916
```

## Measured Performance (7-Run Median)

| Scale | C99 (`gcc -O3 -ffp-contract=off -lm`) | Pure Zed (`stage2_o3` AOT) | Zed / C99 Ratio |
| :--- | ---: | ---: | ---: |
| `1x` | 67.95 ms | 211.04 ms | 3.11x |
| `4x` | 293.62 ms | 843.53 ms | 2.87x |

## Build & Verify

```bash
# Strict C99 reference
gcc -std=c99 -O3 -ffp-contract=off -Wall -Wextra -Werror \
    graph_hungarian_assign.c -o /tmp/hungarian_c -lm

# Pure Zed (stage2_o3)
/tmp/zedc fmt --check graph_hungarian_assign.zed
/tmp/zedc check graph_hungarian_assign.zed
/tmp/zedc emit-obj graph_hungarian_assign.zed /tmp/hungarian_zed.o
gcc -no-pie /tmp/hungarian_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/hungarian_zed -lm

# Bit-exact parity + strict zero-leak verification (1x and 4x)
for s in 1 4; do
  /tmp/hungarian_c "$s" > /tmp/c_out.txt
  /tmp/hungarian_zed "$s" > /tmp/zed_out.txt
  diff -u /tmp/c_out.txt /tmp/zed_out.txt
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/hungarian_zed "$s" > /tmp/zed_strict.txt
  diff -u /tmp/c_out.txt /tmp/zed_strict.txt
done
```
