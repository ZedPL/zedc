# Experimental Packed/Unboxed/In-Place Numeric Kernel Prototypes & RTG Harness (`w136_opt_p1_tests`)

This directory contains **experimental** pure-Zed packed / unboxed / strictly linear `rc == 1`
in-place hot-loop kernel prototypes for the Wave 136 Phase-1 scientific & numeric benchmark audit:

- `fft_lu` (`opt_fft_lu_kernels.zed`): interleaved complex radix-2 FFT with precomputed stage
  twiddles + 4x-unrolled hoisted-inverse-pivot LU elimination.
- `cholesky_qr` (`opt_cholesky_qr_kernels.zed`): hardware `sqrt` + precomputed `inv_diag` 4x-unrolled
  Cholesky `LL^T` + row-major rank-1 Householder QR (`qr_apply_r_opt` with reusable scratch `w`).
- `gemm` (`opt_gemm_kernels.zed`): L1-packed `N x 4` B-panel + `1x4` x `k+=4` register-blocked
  exact-order DGEMM micro-kernel.
- `spmm_pagerank` (`opt_spmm_pagerank_kernels.zed`): direct-indexed 4x-unrolled CSR PageRank SpMV
  (ping-pong `rc == 1` buffers) + direct-indexed register-blocked `K=8` CSR SpMM.
- `nbody` (`opt_nbody_kernels.zed`) & `barnes_hut_3d` (`opt_barnes_hut_3d_kernels.zed`): packed AoS4 Newton's-3rd-law symmetric
  `j > i` direct N-body integrator (zero per-step allocations) + split-compact `com_mass` /
  precomputed `size2_over_theta2` 3D Barnes-Hut octree traversal.

## Scope & Benchmark Independence

- **Experimental harness (not a C-vs-Zed PMU pair):** There are intentionally no paired `.c`
  sources here, and `scripts/bench_c_vs_zed_pmu.sh` does **not** run this directory as a C-vs-Zed
  benchmark pair. Shipping C-vs-Zed benchmark programs under `benchmarks/c_vs_zed/` remain
  untouched to preserve strict disjoint ownership.
- **CI execution:** `w136_opt_p1_rtg_tests.zed` is automatically discovered and executed in CI via
  `scripts/check_all_test_suites.sh` (`benchmarks-rtg` suite, `ZED_S1_VERIFY_LIVE_ZERO=1
  ZED_RT_STRICT=1`, `0` leaks).
