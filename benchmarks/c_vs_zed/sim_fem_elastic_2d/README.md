# `sim_fem_elastic_2d` — 2D Linear Elastic FEM Stiffness Assembly + Jacobi PCG Solve

Deterministic 2D triangular-mesh linear elastic Finite Element Method (FEM) benchmark comparing strict C99 (`gcc -std=c99 -O3 -ffp-contract=off -lm`) against pure Zed (`PortCaps = []`) with **100% bit-exact IEEE-754 `f64` displacement checksum parity** and **strict zero-leak (`0` live allocations)** execution.

## Workload Overview

- **Benchmark Problem (Cook's Membrane, Plane-Stress Elasticity)**:
  - Trapezoidal tapered cantilever panel: left edge `x = 0, y ∈ [0, 44]` (clamped/prescribed Dirichlet), right edge `x = 48, y ∈ [44, 60]` (distributed traction), bottom edge `(0, 0) → (48, 44)`, top edge `(0, 44) → (48, 60)`, unit thickness `t = 1.0`.
  - Graded `32 × 24` structured grid (`xi_g = 0.85·xi + 0.15·xi²` concentrating resolution near the clamped root) split into **`1536` Constant Strain Triangle (CST)** elements with alternating cross-diagonals (`825` nodes, `1650` DOFs).
- **Dynamic CSR Sparsity Graph Construction**:
  - Builds per-node adjacency lists directly from triangle connectivity, sorts each row, expands into `2 × 2` DOF blocks, and produces `row_ptr`, `col_idx`, and `diag_pos` (`22180` CSR non-zeros).
- **Multi-Case Stiffness Assembly, Symmetric Dirichlet BCs, & PCG Solve (`4 × scale` load cases)**:
  - **Heterogeneous Constitutive Law**: Spatially graded Young's modulus `E(x, y)` and case-varying Poisson ratio `ν ∈ {0.28, 0.30, 0.32, 0.34}` with plane-stress elasticity matrix `D`.
  - **Element Assembly**: Evaluates exact `6 × 6` CST element stiffness `K_e = t·A·BᵀDB` and scatter-adds into CSR `val` via binary search (`csr_find`), plus consistent body force and right-edge traction nodal loads.
  - **Symmetric Dirichlet Enforcement**: Left edge (`ix == 0`, `50` DOFs) clamped homogeneously on even cases and lifted with prescribed non-zero settlement/tilt on odd cases (`rhs[r] -= K[r, col]·u_dir[col]`, zeroing coupled rows/cols and setting diagonal `1.0`) to preserve SPD structure.
  - **Jacobi-Preconditioned Conjugate Gradient (PCG)**: Solves `K u = f` to relative residual `||r||² ≤ 10⁻²⁰ ||f||²` (`max_iters = 1000`).
  - **Post-Processing & Checksum**: Computes strain energy `½ uᵀf`, top-right tip vertical displacement `u_y`, max nodal displacement, max plane-stress von Mises stress, true residual norm `||Ku - f||₂`, and chains every IEEE-754 `f64` bit pattern of `u[0..1649]` across all load cases into a 64-bit FNV-1a checksum.

## Input Scales & Expected Checksums

| Scale | CLI Flag | Nodes | Tris | DOFs | CSR NNZ | Cases | PCG Iters | Max Residual (`×10⁻¹²`) | Expected `fnv64` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `1x` | `--scale 1` | `825` | `1536` | `1650` | `22180` | `4` | `1795` | `970` | `7aff5c5567e78164` |
| `4x` | `--scale 4` | `825` | `1536` | `1650` | `22180` | `16` | `7180` | `970` | `8b2c3e3116124d55` |

Exact expected output lines:

```text
sim_fem_elastic_2d scale=1 nodes=825 tris=1536 dofs=1650 nnz=22180 cases=4
result iters=1795 energy_e6=9136328 tip_uy_e6=56603 max_disp_e6=546867 max_vm_e4=109042 res_e12=970 fnv64=7aff5c5567e78164
```

```text
sim_fem_elastic_2d scale=4 nodes=825 tris=1536 dofs=1650 nnz=22180 cases=16
result iters=7180 energy_e6=36545314 tip_uy_e6=226414 max_disp_e6=546867 max_vm_e4=109042 res_e12=970 fnv64=8b2c3e3116124d55
```

## Build & Verify

```bash
# C99 reference
gcc -std=c99 -O3 -ffp-contract=off \
  benchmarks/c_vs_zed/sim_fem_elastic_2d/sim_fem_elastic_2d.c \
  -o /tmp/bench_fem_c -lm

# Pure Zed
/tmp/zedc fmt --check benchmarks/c_vs_zed/sim_fem_elastic_2d/sim_fem_elastic_2d.zed
/tmp/zedc check benchmarks/c_vs_zed/sim_fem_elastic_2d/sim_fem_elastic_2d.zed
/tmp/zedc emit-obj benchmarks/c_vs_zed/sim_fem_elastic_2d/sim_fem_elastic_2d.zed /tmp/bench_fem_zed.o
gcc -O3 /tmp/bench_fem_zed.o /tmp/rt_shim.o /tmp/main_shim.o -o /tmp/bench_fem_zed -lm -lpthread

# Bit-exact parity & strict zero-leak verification
diff -u <(/tmp/bench_fem_c --scale 1) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_fem_zed --scale 1)
diff -u <(/tmp/bench_fem_c --scale 4) <(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 /tmp/bench_fem_zed --scale 4)
```
