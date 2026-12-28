# Wave 225-06: `libzed` Platform vs `libzed-framework` Split & `zedc` Push-Down Blueprint

**Audit Scope & Verified Commits (2026-12-28):**
- `ZedPL/zedc`: `a24afd5891e6c06c882574b8bd670762c19ec104` (`17,967` `.zed` files scanned; `33` `zed/selfhost/` subsystems audited)
- `ZedPL/libzed`: `f09f8371a377c02b121458dc9e7680d80a72ca10` (`45` packages under `src/`, `819` `src/**/*.zed` files / `219,768` LOC, plus `65` `tests/**/*.zed` files = `884` `.zed` files total)
- `ZedPL/zed-benchmarks`: `c026069c3933008c009d7cb5172301ff3b9f7583` (`306` `.zed` files scanned; `21` files importing `libzed.*`)
- `ZedPL/genie`: `d8e4a264884353ded4125b9845ec8e35955d5521` (`159` `.zed` files scanned; `1` `.zed` file importing `libzed.*`)
- **Automated Verifier:** `scripts/verify_libzed_framework_split.zed` (100% pure Zed, `PortCaps = []`, compiled & executed natively via `s1_v25` with zero leaks)

---

## 1. Executive Summary & Layering Invariants

`ZedPL/libzed` has grown to **45 packages (`819` `src/` files, `219,768` LOC)** spanning both foundational standard-library primitives and heavy domain frameworks (`zedqlite`, `ml`/`ml_ext`/`ml_unified`, `dataframe`, `charting`/`bench_charts`, `smt`/`fuzz_smt`/`tla_model`, robotics/MCU toolkits, and web application servers). Splitting into a strict 3-tier dependency DAG keeps the core standard library lean, fast to bootstrap, and free of domain-framework bloat while preserving clean downstream ergonomics:

1. **Tier 0 — Embedded Compiler Prelude & Zero-Dep Runtime (`ZedPL/zedc`):** `zed/prelude/` + `zed/selfhost/rt/` core ABI (`Word`, Perceus RC heap, ports, FFI isolation). Zero dependencies on `libzed` or `libzed-framework`.
2. **Tier 1 — Platform Standard Library (`ZedPL/libzed`):** **16 whole packages + 2 split-out cores** (`388` `src/` files, `93,207` LOC, `42.4%` of current `src/` LOC), including the **core reusable linear algebra package (`src/linalg/`)** isolated cleanly out of `src/tensor/`.
3. **Tier 2 — Domain Frameworks & Vertical Engines (`ZedPL/libzed-framework`):** **27 whole packages + 2 split-out framework halves** (`431` `src/` files, `126,561` LOC, `57.6%` of current `src/` LOC). Depends strictly downward on `ZedPL/libzed` via `dependencies = "libzed=../libzed";`.

**Hard Architectural Invariant (Verified Across All `2,908` `src/` Import Edges):**
- `Platform -> Platform`: `1,187` edges
- `Framework -> Platform`: `237` edges
- `Framework -> Framework`: `1,484` edges
- **`Platform -> Framework`: `0` upward edges** (after relocating the 2 TLA model-check files from `src/sys/` to `libzed-framework/src/tla_model/` and splitting `src/tensor/` and `src/integration_tests/`).

---

## 2. Complete 45-Package Classification Table (`ZedPL/libzed/src/`)

Every single one of the `45` packages under `ZedPL/libzed/src/` is classified below with exact file counts, LOC, traced cross-package dependencies (`prod` vs `test/bench`), capability grants from `zed.manifest`, target repository, and migration action.

| # | Package (`src/<pkg>`) | Files | LOC | Prod Cross-Pkg Deps | Test/Bench Extra Deps | Manifest Grants | Target Repository | Migration Action & Rationale |
|---:|---|---:|---:|---|---|---|---|---|
| 1 | `core` | 15 | 3,442 | *(none)* | `sys` (`pmu`) | *(pure)* | **Platform (`libzed`)** | Retain. Foundational brands, `IntArena`, `BitSet`, `UnionFind`, `UndoLog`, BLAKE3, `StringInterner`. |
| 2 | `collections` | 12 | 3,605 | *(none)* | `sys` (`pmu`, `signal_deadline`) | *(pure)* | **Platform (`libzed`)** | Retain. Open-addressed Robin Hood maps, keyed backlink arenas; push down `rt/pam_join` & `rt/pvec` here. |
| 3 | `math` | 9 | 2,131 | *(none)* | `algo` (`parity_driver`) | *(pure)* | **Platform (`libzed`)** | Retain. Exact number theory, `Rat`, `IntInterval`, `Congruence`, shape/stride/VJP; lift `f64_to_bits`/`bits_to_f64` here. |
| 4 | `random` | 5 | 1,289 | `core`, `crypto`, `sys` | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. Value-threaded PRNG (`SplitMix64`/`Xoshiro256++`), NIST SP 800-90B monitor, ChaCha20 CSPRNG. |
| 5 | `algo` | 26 | 5,281 | `core`, `math`, `text` | `sys` (`pmu`) | *(pure)* | **Platform (`libzed`)** | Retain. CSR `DiGraph`, Tarjan SCC, Bourdoncle WTO, fixpoint, e-graph, incremental DAG, PEG, diff/patch. |
| 6 | `graph` | 34 | 5,896 | `algo`, `collections`, `core`, `math`, `sys` | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. General-purpose shortest paths, MST, max-flow, matching, centrality, community kernels. |
| 7 | `geom` | 5 | 1,594 | *(none)* | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. Bounded BVH/R-Tree spatial index and GJK/convex-hull computational geometry. |
| 8 | `text` | 8 | 2,405 | `codec`, `core` | *(none)* | `text.log`: `stdio, clock, log` | **Platform (`libzed`)** | Retain. RFC 3629 UTF-8, `Span`, `LineIndex`, `SourceMap`, `DiagBag`, structured `LogRecord`. |
| 9 | `parsing` | 5 | 1,565 | *(none)* | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. Linear-time regex AST, character classes, Thompson NFA, and bounded DFA matcher. |
| 10 | `sys` | 124 | 26,568 | `algo`, `codec`, `core`, `text`, ~~`tla_model`~~ | *(none)* | `fs`, `proc/env`, `pmu` | **Platform (`libzed`)** | Retain `122` files. **Relocate 2 files** (`qsbr_epoch_tla.zed`, `tests/qsbr_tests.zed`) to `libzed-framework/src/tla_model/` to sever the sole upward edge. |
| 11 | `crypto` | 10 | 3,017 | *(none)* | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. Constant-time ChaCha20-Poly1305, HKDF-BLAKE3, X25519/Ed25519, TLS 1.3 key schedule/record FSM. |
| 12 | `codec` | 63 | 15,454 | *(none)* | `collections`, `proto`, `sys`, `text`, `vfs` | *(pure)* | **Platform (`libzed`)** | Retain. `BinWriter`/`BinReader`, Hex/Base64, CSV, CRC-32, DEFLATE/GZIP/BZIP2/XZ, TAR/ZIP/RAR. |
| 13 | `compress` | 6 | 1,925 | *(none)* | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. LZ4 frame, Zstd block/tables, and XXH32 ring codecs. |
| 14 | `net` | 25 | 7,146 | `codec`, `sys`, `text` | *(none)* | `dns_live`, `socket*`: `net` | **Platform (`libzed`)** | Retain. Capability-safe sockets, DNS, URL, WebSocket, HTTP/2 HPACK, and QUIC v1 frame codecs. |
| 15 | `proto` | 10 | 2,538 | `codec`, `text` | `sys` (`fs.paths`) | *(pure)* | **Platform (`libzed`)** | Retain. RFC 8259 JSON, JSON-RPC 2.0 (LSP/MCP framing), and Protobuf wire codecs. |
| 16 | `vfs` | 23 | 6,677 | `codec` | *(none)* | *(pure)* | **Platform (`libzed`)** | Retain. Container-agnostic VFS, archive views, tiered LRU cache, and `PerceusResource` accounting. |
| 17 | `tensor` | 29 | 8,316 | *(internal)* | `sys` (`pmu`) | *(pure)* | **SPLIT (`libzed` + `libzed-framework`)** | **Isolate 10 core linear algebra files (`3,338` LOC)** into `libzed/src/linalg/`; **move 19 ML/AD/quant/DLPack files (`4,978` LOC)** into `libzed-framework/src/tensor/`. |
| 18 | `integration_tests` | 15 | 2,745 | *(test suite)* | 23 pkgs (Platform + Framework) | *(pure)* | **SPLIT (`libzed` + `libzed-framework`)** | Move full-stack 15-file suite to `libzed-framework/src/integration_tests/`; keep minimal Platform-only smoke suite in `libzed/src/integration_tests/`. |
| 19 | `zedqlite` | 36 | 13,282 | *(none)* | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Embedded SQL relational engine (SQL parser, planner, B-tree/MVCC, joins, subqueries, txns). |
| 20 | `db` | 4 | 1,026 | *(none)* | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Persistent MVCC B+-Tree and LSM-tree + WAL storage engine framework. |
| 21 | `ml` | 29 | 9,759 | `codec`, `math`, `ml_unified`, `sys`, `text` | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. GGUF v3, quantized LLM inference, `torch_nn`/`torch_tensor`, `jax`, `sklearn_core`, `xgboost_hist`. |
| 22 | `ml_ext` | 15 | 4,627 | `tensor` (`linalg` + `quant`) | `ml`, `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Extended GGUF/Llama tokenizer, ODE AD kernels, optimizers; rewrite `tensor.{core,contract}` imports to `libzed.linalg.*`. |
| 23 | `ml_unified` | 23 | 6,164 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Unified classical ML estimators (linear/trees/forest/GMM/KNN/XGBoost/NN pipelines). |
| 24 | `dataframe` | 26 | 8,373 | `codec`, `collections`, `core`, `math`, `ml_ext`, `text` | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Typed columnar `DataFrame`, groupby, joins, Arrow/Parquet/CSV/JSON wire codecs. |
| 25 | `charting` | 31 | 9,778 | `math`, `sys` | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Charting v2 `Scene2D`, editorial themes, statistical plots, overlap audit, SVG renderer. |
| 26 | `bench_charts` | 8 | 2,673 | `charting`, `dataframe`, `math` | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Automated benchmark and PMU scaling chart generators built atop `charting` + `dataframe`. |
| 27 | `net_server` | 8 | 2,482 | `text` | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Hardened HTTP/1.1 connection FSM, router, and static file serving framework. |
| 28 | `http_arena_server` | 12 | 2,781 | `net_server`, `sys` | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Arena-backed HTTP endpoint router, middleware, and web application server framework. |
| 29 | `smt` | 32 | 9,723 | `core`, `math` | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. CDCL SAT/SMT solver, theories, LRAT/Alethe proof certificates. |
| 30 | `fuzz_smt` | 22 | 7,170 | `codec`, `core`, `smt` | *(none)* | `zed_fuzz_cli`: `stdio` | **Framework (`libzed-framework`)** | Move. Concolic/SMT fuzzer, taint inference, AST/program generator, shrinking, differential oracle. |
| 31 | `tla_model` | 7 | 2,260 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. TLA+ state-space model checker; absorbs `qsbr_epoch_tla.zed` + `qsbr_tests.zed` from `sys`. |
| 32 | `cert_oracle` | 7 | 1,887 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Independent formal proof and certificate replay oracle. |
| 33 | `copper` | 23 | 5,890 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Robotics control & flight-log DAG framework (Joseph-form EKF, sensor fusion). |
| 34 | `arduino` | 17 | 4,783 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Microcontroller HAL primitives (debounce, PWM/servo, NeoPixel, pin FSMs). |
| 35 | `mcu_emit` | 13 | 3,290 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. AVR8, ARM Thumb, RISC-V RV32 instruction encoders and Intel HEX/UF2 firmware codecs. |
| 36 | `embedded_synth` | 7 | 2,043 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Fixed-point Q30 CORDIC synthesis, embedded filters, and bounded control synthesis. |
| 37 | `audio` | 6 | 1,997 | *(none)* | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Lossless FLAC and WAV/RIFF audio codec framework. |
| 38 | `dsp` | 4 | 1,202 | *(none)* | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Split-radix FFT, FIR/biquad filters, and STFT digital signal processing kernels. |
| 39 | `sim` | 8 | 2,399 | *(none)* | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Discrete-event simulation engine, fault injection, network/VFS test doubles, shrinking. |
| 40 | `cluster` | 9 | 1,705 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Distributed consensus, membership, and cluster coordination protocols. |
| 41 | `gpu_sym` | 9 | 2,301 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Symbolic GPU kernel modeling and layout/warp verification toolkit. |
| 42 | `cache_abi` | 7 | 1,608 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Cache-line ABI layout and false-sharing analyzer. |
| 43 | `backlink` | 12 | 3,847 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. Knowledge-graph backlink indexing and bidirectional reference engine. |
| 44 | `compiler_ext` | 7 | 2,154 | *(none)* | `sys` (`pmu`) | *(pure)* | **Framework (`libzed-framework`)** | Move. External compiler plugin and analysis pass extension kit. |
| 45 | `meta` | 13 | 2,970 | `core` | *(none)* | *(pure)* | **Framework (`libzed-framework`)** | Move. Metaprogramming AST inspection and static analyzer API toolkit. |

**Layer Totals (`src/`):**
- **Platform (`ZedPL/libzed`)**: `16` whole packages + `linalg` core (`10` files from `tensor`) - `2` relocated `sys` TLA files = **`388` files, `93,207` LOC (`42.4%`)**.
- **Framework (`ZedPL/libzed-framework`)**: `27` whole packages + `tensor` ML/AD/quant half (`19` files) + `integration_tests` (`15` files) + `2` relocated `sys` TLA files = **`431` files, `126,561` LOC (`57.6%`)**.
- **Top-Level `tests/` (`65` files):** `40` Platform-only test files remain in `ZedPL/libzed/tests/`; `25` Framework test files (`arduino_hal_test`, `audio_codec_test`, `copper_dag_test`, `db_mvcc_test`, `dsp_fft_test`, `ml_*`, `libzed_df_graph_audit_test`, `audit_libzed_final4_*`, `deep_audit_test`, `full_audit_regression_test`, `sec_oom_dos_test`, etc.) move to `ZedPL/libzed-framework/tests/`.

---

## 3. Core Linear Algebra Isolation Blueprint (`src/tensor/` Split)

`src/tensor/` (`29` files, `8,316` LOC) currently conflates two cleanly separable layers: (A) general-purpose dense N-D array & dense linear algebra routines with **zero** AD/ML/quantization dependencies, and (B) ML/DL automatic differentiation, GGUF block quantization, low-bit floating-point (`f16`/`bf16`/`FP8`/`FP4`), and DLPack v1.0 wire codecs.

### 3.1 Platform Core: `ZedPL/libzed/src/linalg/` (`10` files, `3,338` LOC)

| Source File (`libzed/src/tensor/...`) | LOC | Target Path (`libzed/src/linalg/...`) | Internal Deps | Exported Core Routines |
|---|---:|---|---|---|
| `core.zed` | 451 | `src/linalg/core.zed` | *(none)* | Dense `Tensor` container, shape/stride descriptors, zero-copy views, `get_f64`/`set_f64`/`get_int`, `tensor_from_data`, `contiguous_strides`, `all_finite_f64` |
| `ops.zed` | 422 | `src/linalg/ops.zed` | `linalg.core` | Elementwise arithmetic (`tensor_add`, `tensor_sub`, `tensor_scale`), numerically stable reductions (`tensor_sum`, `tensor_sum_axis`, `tensor_mean`) |
| `contract.zed` | 226 | `src/linalg/contract.zed` | `linalg.core`, `linalg.ops` | Contractions (`tensor_dot`, `tensor_gemv`, `matmul`, `batched_matmul`, `outer`, `tensor_einsum`) |
| `linalg.zed` | 500 | `src/linalg/linalg.zed` | `linalg.core` | LU with partial pivoting (`lu_det`, `lu_inv`), Cholesky SPD (`cholesky_solve`), triangular solves (`solve_upper_triangular`), matrix norms (`norm_inf`) |
| `qr.zed` | 156 | `src/linalg/qr.zed` | `linalg.core`, `linalg.linalg` | Householder QR factorization (`qr_householder`) and least-squares/exact QR linear solver |
| `eigen.zed` | 457 | `src/linalg/eigen.zed` | `linalg.core`, `linalg.linalg` | Symmetric Jacobi eigendecomposition (`eigh_jacobi`, `EigResult`) and one-sided Jacobi SVD (`SvdResult`) |
| `core_ops_test.zed` | 293 | `src/linalg/core_ops_test.zed` | `linalg.{core,ops,contract}` | Core tensor & contraction unit/property tests |
| `linalg_test.zed` | 272 | `src/linalg/linalg_test.zed` | `linalg.{core,ops,contract,linalg,qr,eigen}` | LU/Cholesky/QR/Eigen/SVD unit & negative-control tests |
| `tests/core_ops_extra_tests.zed` | 337 | `src/linalg/tests/core_ops_extra_tests.zed` | `linalg.{core,ops,contract}` | Edge-case & branch-coverage tests |
| `tests/linalg_qr_eigen_extra_tests.zed` | 224 | `src/linalg/tests/linalg_qr_eigen_extra_tests.zed` | `linalg.{core,ops,contract,linalg,qr,eigen}` | Numerical stability & error-path tests |

**DAG Guarantee:** None of these `10` files imports `ad`, `decomp_ad`, `float_lowbit`, `quant`, `quant_k`, `low_bit_quant`, `low_bit_wire`, `dlpack_v1`, `ml*`, or any Framework package. Layering atop `zed/prelude/linalg.zed` (which stays in Tier 0), `libzed.linalg` serves scientific computing, robotics (`copper`), DSP, graph spectral kernels, and ML uniformly.

### 3.2 Framework ML/AD/Quantization Tensor: `ZedPL/libzed-framework/src/tensor/` (`19` files, `4,978` LOC)

Moves to `ZedPL/libzed-framework/src/tensor/` and imports `libzed.linalg.{core, ops, contract, linalg, qr, eigen}` strictly downward:
- **Production (`8` files, `2,563` LOC):** `ad.zed` (164L), `decomp_ad.zed` (498L), `float_lowbit.zed` (344L), `quant.zed` (315L), `quant_k.zed` (225L), `low_bit_quant.zed` (350L), `low_bit_wire.zed` (184L), `dlpack_v1.zed` (483L).
- **Tests, Parity & PMU (`11` files, `2,415` LOC):** `ad_quant_test.zed`, `bench_pmu.zed`, `decomp_ad_bench.zed`, `decomp_ad_test.zed`, `parity_driver.zed`, `tests.zed`, `tests/bench_pmu_tests.zed`, `tests/decomp_ad_bench_tests.zed`, `tests/lowbit_dlpack_extra_tests.zed`, `tests/quant_float_tests.zed`, `tests/tensor_ast_cov_tests.zed`.
- **Downstream Import Rewrites Inside `libzed-framework`:**
  - `src/ml_ext/{gguf,gguf_bits,llama,llama_tok,ode_ad_kernels,ode_ad_test,ode_scan,bench_pmu,ml_ext_test,parity_driver}.zed`: rewrite `src.tensor.core.*` -> `libzed.linalg.core.*` and `src.tensor.contract.*` -> `libzed.linalg.contract.*`; keep `src.tensor.quant.*` and `src.tensor.quant_k.*` inside `libzed-framework`.
  - `src/integration_tests/{ds_pipeline_test,e2e_charting_v2_test,parity_driver,robotics_mcu_test,systems_verify_test}.zed`: rewrite `src.tensor.{core,ops}.*` -> `libzed.linalg.{core,ops}.*`.
- **Deduplication Synergy:** `zed/selfhost/num/{float16,bfloat16}.zed` provides exact IEEE-754 `f16`/`bf16` conversion tables; pushing those down to `libzed/src/math/` allows `libzed-framework/src/tensor/float_lowbit.zed` to delegate `f16`/`bf16` directly to Platform `libzed.math`.

---

## 4. Zero-Upward-Edge Dependency-DAG Proof & Edge-Severing Checklist

Scanning all `819` `.zed` files under `ZedPL/libzed/src/` extracted **`2,908` intra-`src/` import edges**.

### 4.1 Exact Edge Matrix (Post-Split)

| Source Layer -> Target Layer | Edge Count | Status |
|---|---:|---|
| `Platform -> Platform` | `1,187` | Allowed (intra-`libzed`) |
| `Framework -> Platform` | `237` | Allowed (downward `libzed-framework -> libzed`) |
| `Framework -> Framework` | `1,484` | Allowed (intra-`libzed-framework`) |
| **`Platform -> Framework`** | **`0`** | **HARD INVARIANT VERIFIED (0 upward edges)** |

### 4.2 Mandatory Edge-Severing Actions (Pre-Split)

1. **Sever the ONLY `Platform -> Framework` upward edge (`sys -> tla_model`, 2 files):**
   - `src/sys/qsbr_epoch_tla.zed:7` (`import src.tla_model.checker.{...}`) -> relocate to `libzed-framework/src/tla_model/qsbr_epoch_tla.zed`.
   - `src/sys/tests/qsbr_tests.zed:44` (`import src.tla_model.checker.{CheckReport}`) -> split TLA model-check assertions into `libzed-framework/src/tla_model/tests/qsbr_tla_tests.zed`, keeping pure runtime QSBR unit tests in `libzed/src/sys/tests/qsbr_tests.zed`.
2. **Eliminate cross-domain Framework coupling (`dataframe -> ml_ext`, 3 edges):**
   - `src/dataframe/wire_arrow.zed:55`, `src/dataframe/wire_common.zed:17`, and `src/dataframe/wire_parquet.zed:56` import `src.ml_ext.gguf_bits.{bits_to_f64, f64_to_bits}` solely for IEEE-754 bit reinterpretation.
   - Lift `f64_to_bits` / `bits_to_f64` into `libzed/src/math/num.zed` (Platform) so both `dataframe` and `ml_ext` import it downward from `libzed.math.num`, completely removing the `dataframe -> ml_ext` edge.
3. **Eliminate the 11 package-level cycles inside `libzed`:**
   - Every remaining package cycle in `libzed` (`algo <-> core <-> sys`, `sys <-> codec <-> collections`, `codec <-> proto <-> text`, `codec <-> vfs`, `algo <-> math`) is caused exclusively by `*_bench_pmu.zed` importing `src.sys.pmu` or `parity_driver.zed` / `*_audit_parity.zed` importing sibling packages.
   - **Production-only Platform graph (`16` Platform packages + `linalg`) has ZERO cycles** once `src/sys/qsbr_epoch_tla.zed` is relocated (`core`, `math`, `linalg`, `crypto`, `compress`, `parsing`, `geom`, `codec`, `collections` at bottom -> `text`, `proto`, `vfs`, `algo` -> `sys`, `net`, `random`, `graph`).
   - Move cross-package `parity_driver.zed` and `bench_pmu.zed` harnesses into `tests/` (or a dedicated `bench/` root) so `src/` stays strictly acyclic even when tests are included.

### 4.3 `zed.manifest` Capability-Grant Split

- **`ZedPL/libzed/zed.manifest` (Platform):**
  - Retains least-privilege grants: `src.sys.fs: fs; src.sys.proc: proc, env; src.text.log: stdio, clock, log; src.sys.pmu: pmu; src.net.dns_live: net; src.net.socket: net; src.net.socket_rt: net; src.net.socket_unix: net;`
  - Removes `src.fuzz_smt.zed_fuzz_cli: stdio;`.
- **`ZedPL/libzed-framework/zed.manifest` (Framework):**
  - Declares `dependencies = "libzed=../libzed";`
  - Holds only Framework grants: `src.fuzz_smt.zed_fuzz_cli: stdio;` (all other 28 Framework packages are `PortCaps = []` pure).

---

## 5. `ZedPL/zedc/zed/selfhost/` Reusable Module Push-Down Audit

All `33` subdirectories under `ZedPL/zedc/zed/selfhost/` (plus `21` subtrees under `zed/selfhost/rt/`) were audited to classify every reusable module into: **(A) Already mirrored in `libzed` (rebind & delete duplicate)**, **(B) Push down to Platform `libzed`**, **(C) Push down to Framework `libzed-framework`**, or **(D) Retain in `zedc` (compiler/TCB/runtime-only)**.

### 5.1 Reusable `zed/selfhost/` Subsystems (Push-Down & Rebind Candidates)

| `zed/selfhost/` Subsystem | Prod Files | Prod LOC | Reusable Subsystems Identified | Target Destination | Compiler-Only Core Retained in `zedc` |
|---|---:|---:|---|---|---|
| `selfhost/ds/` | 24 | 7,689 | `arena`, `bit_ops`, `bitset`, `dense_map`, `dom`, `dom_frontier`, `dom_lt` (Lengauer-Tarjan), `graph`, `id` | **Platform `libzed/src/{core,algo}/`** (rebind existing + push down `dom_lt`, `dense_map`, `bit_ops`) | Thin compiler index aliases (~50 LOC) |
| `selfhost/hash/` | 11 | 3,280 | `blake3`, `blake3_compress`, `det`, `digest`, `domain`, `fx`, `fast_map`, `hasher` | **Platform `libzed/src/{core/hash,collections}/`** (rebind BLAKE3 + push down `fx`, `fast_map`) | Compiler hash domain tags (~40 LOC) |
| `selfhost/intern/` | 15 | 4,870 | `interner`, `rolling`, `spelling`, `spelling/avl`, `sym_map`, `sym_set`, `unicode_case`, `unicode_case_table` | **Platform `libzed/src/{core/intern,text}/`** (rebind interner + push down `unicode_case*`, `spelling/avl`) | Reserved keyword table (~65 LOC) |
| `selfhost/num/` | 39 | 12,867 | `arith`, `arith_crt`, `bfloat16`, `f128`, `float`, `float16`, `float32`, `convert_cast` | **Platform `libzed/src/math/`** (rebind `arith_crt` + push down soft-float `f16`/`bf16`/`f32`/`f128`) | Compiler constant-fold hooks (~150 LOC) |
| `selfhost/span/` | 6 | 2,044 | `line_index`, `source`, `source_file`, `types`, `utf8` | **Platform `libzed/src/text/`** (rebind directly to `libzed.text.text`) | Thin compiler `FileId` alias (~30 LOC) |
| `selfhost/diag/` | 34 | 10,316 | `bag.zed`, diagnostic renderers, non-overlapping fix-plan engine | **Platform `libzed/src/text/diag.zed`** (rebind bag/renderer) | Compiler error catalog `diag_catalog_part*.zed` |
| `selfhost/benchkit/` | 5 | 1,231 | `alloc`, `measure`, `scaling`, `throughput`, `facade` | **Platform `libzed/src/sys/pmu/`** (consolidate with `src/sys/pmu.zed`) | None (100% reusable!) |
| `selfhost/domains/` | 139 | 45,432 | Generic numerical/relational domains (`bound`, `congruence`, `interval`, `utvpi`, `acyclic_lin`, `core_float_arith`, `granger`) | **Platform `libzed/src/algo/fixpoint/`** (core intervals/congruence/UTVPI) + **Framework `libzed-framework/src/smt/`** (heavy polyhedral/acyclic-linear solvers) | Zed refinement-type narrowing & unit affine rules |
| `selfhost/libzed_rebind/` | 8 | 1,610 | Active 8-domain compiler rebind bridge (`codec_vfs`, `core_math_algo`, `text_sys_proto`, `facade`, `wire_*`) | **Retain in `zedc`** as the active Tier-0 -> Tier-1 bridge; never import `libzed-framework` | 100% retained in `zedc` |

### 5.2 Reusable `zed/selfhost/rt/` Subtrees (Runtime Push-Down Audit)

Core runtime ABI files in `zed/selfhost/rt/` (`abi_*`, `ffi_arena_rt`, `ffi_isolate_handle`, `port_io_retained`, `port_mock_cap`, Perceus RC heap, `Word` layout) **MUST remain in `zedc` with zero `libzed` dependency** (preserving Tier-0 TCB isolation). However, **14 self-contained algorithmic subtrees** currently living under `zed/selfhost/rt/` are general-purpose library modules that should be deduplicated or pushed down:

| `zed/selfhost/rt/` Subtree | Files | Target Destination | Rationale |
|---|---:|---|---|
| `rt/codec_archive/` | 49 | **Platform `libzed/src/codec/`** | Deduplicate against `libzed/src/codec/{tar,zip,rar,archive}*`. |
| `rt/codec_text_bin/` | 40 | **Platform `libzed/src/codec/`** | Deduplicate against `libzed/src/codec/base.zed` & `proto`. |
| `rt/vfs/` | 26 | **Platform `libzed/src/vfs/`** | Deduplicate against `libzed/src/vfs/*`. |
| `rt/pam_join/` | 36 | **Platform `libzed/src/collections/`** | Weight-balanced persistent ordered trees (PAM join-based algorithms). |
| `rt/pvec/` | 15 | **Platform `libzed/src/collections/`** | Persistent RRB-tree vectors (`PVec`). |
| `rt/patch_seq/` | 34 | **Platform `libzed/src/text/`** | Piece-table / rope sequence patch engine. |
| `rt/unicode_norm_data/` | 5 | **Platform `libzed/src/text/`** | Unicode NFC/NFD/NFKC/NFKD normalization tables. |
| `rt/par_cancel_dag/` | 21 | **Platform `libzed/src/sys/parallel/`** | Structured concurrency & cancellation DAG combinators. |
| `rt/wavefront_full/` | 26 | **Platform `libzed/src/sys/parallel/`** | Parallel wavefront scheduling kernels. |
| `rt/memo/` | 10 | **Platform `libzed/src/algo/incremental/`** | Adapton early-cutoff memoization table. |
| `rt/user_grammar_full/` | 26 | **Platform `libzed/src/algo/peg/`** | General packrat/PEG user-grammar runtime. |
| `rt/persist_store/` | 45 | **Framework `libzed-framework/src/db/`** | Persistent KV/transactional store; consolidate with `libzed-framework/src/db/`. |
| `rt/reactive_dbsp_full/` | 38 | **Framework `libzed-framework/src/db/`** (or `src/dbsp/`) | Full DBSP Z-set incremental view maintenance engine. |
| `rt/vopr_sim/` | 7 | **Framework `libzed-framework/src/sim/`** | Deterministic simulation testing (VOPR); consolidate with `libzed-framework/src/sim/`. |

### 5.3 Compiler-Only `zed/selfhost/` Subsystems (Retained in `zedc`, Zero Push-Down)

The remaining `23` `zed/selfhost/` directories are strictly compiler/toolchain/TCB semantics and remain in `ZedPL/zedc`: `bins` (69), `check` (2,017), `cli` (18), `codegen` (845), `driver` (638), `kernel` (230), `lexer` (1), `link` (1), `lsp` (23), `opt` (1,072), `parser` (2), `resolve` (165), `stage` (377), `stage1_driver` (1,317), `syntax` (384), `tests` (19), `tooling` (7), `types` (210), `verify` (856), `zedc` (221), `zedc_full` (290), `zedsh` (4), and `zir` (972).

---

## 6. Exact Downstream Import Update List (`zed-benchmarks`, `genie`, `zedc`)

### 6.1 `ZedPL/zed-benchmarks` (`21` `.zed` files + `4` build/manifest files)

Every single `.zed` file in `ZedPL/zed-benchmarks` that imports `libzed.*` was traced. All `21` files import either `libzed.zedqlite.*` (`1` file) or `libzed.charting.*` (`20` files) and must add `libzed_framework` while keeping `libzed.math.num.*` and `libzed.sys.pmu.*` pointed at Platform `libzed`:

1. **`benchmarks/zedqlite_vs_sqlite/zed/main.zed`** (lines `7, 8, 9, 31, 48`):
   - `import libzed.zedqlite.{value,value_fmt,zedqlite,zedqlite_store,zedqlite_txn}.*` -> `import libzed_framework.zedqlite.*`
2. **`scripts/charting/*.zed`** (`20` files):
   - `scripts/charting/audit_test.zed` (L4), `core_detail.zed` (L4-5), `core_overview.zed` (L4-6), `core_summary.zed` (L4-5), `http_protocols.zed` (L4-5), `http_throughput.zed` (L4-5), `json.zed` (L3), `ml_charts.zed` (L4-5), `multicore_charts.zed` (L4-5), `parity_driver.zed` (L5), `pmu_bench.zed` (L4-7), `primitives.zed` (L6-11), `style.zed` (L5-9), `ump_chart_pmu.zed` (L5-7), `ump_chart_test.zed` (L3), `ump_compare_charts.zed` (L5-7), `ump_compare_model.zed` (L4), `ump_compare_pmu.zed` (L8), `ump_compare_test.zed` (L4-5), `ump_suite.zed` (L5-7):
   - Rewrite `import libzed.charting.*` -> `import libzed_framework.charting.*`.
   - **Unchanged (stay on Platform `libzed`):** `import libzed.math.num.{int_to_f64}` (`17` files) and `import libzed.sys.pmu.{ScalingInput, bench_eval_scaling, bench_verdict_passed}` (`ump_compare_pmu.zed:10`).
3. **Build & Manifest Files in `ZedPL/zed-benchmarks` (`4` files):**
   - `Makefile:2`: add `ZED_LIBZED_FRAMEWORK_DIR ?= $(abspath ../libzed-framework)` alongside `ZED_LIBZED_DIR`.
   - `scripts/zed.manifest`: add `libzed_framework=../libzed-framework;` to `dependencies` (keep `libzed.src.sys.pmu*` & `libzed.src.sys.fs.paths` grants unchanged).
   - `benchmarks/zedqlite_vs_sqlite/zed/zed.manifest:5`: update `dependencies = "libzed_framework=../../../../libzed-framework; libzed=../../../../libzed;";`.
   - `benchmarks/zedqlite_vs_sqlite/run_benchmark.py:260-445`: add `--libzed-framework-root` / `resolve_libzed_framework_root()` alongside `resolve_libzed_root()` and emit both entries in generated manifests.

### 6.2 `ZedPL/genie` (`0` Breaking Changes — 100% Platform-Only!)

- `genie/zed.manifest:9`: `dependencies = "libzed=../libzed";` — **UNCHANGED**.
- `genie/src/core/str_ops.zed:6`: `import libzed.text.text.ascii.{...}` — **UNCHANGED** (`text` stays in Platform `libzed`).
- Planned `genie/ARCHITECTURE.md` dependencies (`core.{ds,intern,hash}`, `text.text`, `algo.incremental`, `sys.parallel`, `codec.base`, `proto.json_rpc`) are **100% Platform `libzed` packages** — `genie` never needs to depend on `ZedPL/libzed-framework`.

### 6.3 `ZedPL/zedc` (`0` Breaking Changes — 100% Platform-Only!)

- `zed/selfhost/libzed_rebind/*.zed` and `zed/selfhost/driver/workspace_loader*.zed` depend strictly on Platform `libzed` packages (`core`, `math`, `algo`, `text`, `sys`, `proto`, `codec`, `vfs`) — **0** imports of any Framework package.

---

## 7. Automated Verification & Phased Execution Runbook

### 7.1 Pure-Zed Automated DAG & Zero-Upward-Edge Checker

`scripts/verify_libzed_framework_split.zed` (100% pure Zed, `PortCaps = []`, zero Python) mechanically verifies:
1. All `45` packages in `ZedPL/libzed/src/` are uniquely classified (`16` Platform + `2` Split + `27` Framework = `45`).
2. Every traced cross-package production edge (`Platform -> Platform`, `Framework -> Platform`, `Framework -> Framework`) has **zero upward edges (`Platform -> Framework == 0`)**.
3. Kahn's topological sort confirms **zero cycles** in the post-split Platform production DAG (`17` nodes: `16` Platform packages + `linalg`) and the full `46`-node post-split package graph (`17` Platform + `29` Framework).
4. **Fail-closed negative controls** prove the checker rejects: (a) a synthetic `sys -> tla_model` upward edge, (b) a synthetic `linalg -> tensor_ad` upward edge, and (c) a synthetic `core -> sys -> core` production cycle.

### 7.2 Phased Migration Sequence

1. **Phase 1 (Prep in `ZedPL/libzed`):** Lift `f64_to_bits`/`bits_to_f64` to `src/math/num.zed`, split `src/tensor/` into `src/linalg/` (`10` files) and `src/tensor/` (`19` files), relocate `src/sys/qsbr_epoch_tla.zed` + TLA tests into `src/tla_model/`, and re-verify `s1_v25 check` + full test suite.
2. **Phase 2 (Bootstrap `ZedPL/libzed-framework`):** Create `ZedPL/libzed-framework` with `zed.manifest` declaring `dependencies = "libzed=../libzed";`, move the `27` Framework packages + `src/tensor/` (`19` files) + `src/integration_tests/` (`15` files) + `25` Framework `tests/` files, and run `scripts/verify_libzed_framework_split.zed` as a mandatory CI gate.
3. **Phase 3 (Downstream Cutover):** Apply the `21` `.zed` + `4` build/manifest updates in `ZedPL/zed-benchmarks` (`ZedPL/genie` and `ZedPL/zedc` require zero import rewrites).
4. **Phase 4 (`zedc` Push-Down & Rebind):** Push down `selfhost/benchkit`, `selfhost/num/{float16,bfloat16,f128}`, `selfhost/ds/dom_lt`, `selfhost/intern/unicode_case*`, and the `11` Platform `selfhost/rt/` algorithmic subtrees into `ZedPL/libzed` (and `3` Framework `rt/` subtrees into `ZedPL/libzed-framework`), rebinding via `zed/selfhost/libzed_rebind/` while preserving `stage2 == stage3` parity.
