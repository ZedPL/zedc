# Experimental `@dense` Kernel Prototypes & Differential RTG Harness (`w136_opt_p2_tests`)

This directory contains **experimental** pure-Zed `@dense` / bit-packed / in-place (`rc == 1`)
hot-loop kernel prototypes (`zstd`, `lz4`, `bwt`/`mtf`, `blake3`, `sha3`, `chacha_poly`, and
`sat_cdcl`) together with their differential Red-Then-Green (RTG) test suites.

## Scope & Benchmark Independence

- **Experimental harness (not a C-vs-Zed PMU pair):** There are intentionally no paired `.c`
  sources here, and `scripts/bench_c_vs_zed_pmu.sh` does **not** run this directory as a C-vs-Zed
  benchmark pair. Shipping C-vs-Zed benchmark programs under `benchmarks/c_vs_zed/algorithms/` and
  `benchmarks/c_vs_zed/<bench>/` remain unaffected until individual kernels are promoted with
  paired C/Zed SHA-256 parity and PMU validation.
- **CI execution:** All `*_rtg_tests.zed` files in this directory are automatically discovered and
  executed in CI via `scripts/check_all_test_suites.sh` (`benchmarks-rtg` suite, included in
  `--run-rtg --strict` and `--check-only`).
