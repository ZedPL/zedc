# w227_01 — Zero-Python Packaging & 16-Channel Distribution Migration Manifest

- **Shard**: `w227_01_py_to_zed_packaging_channels`
- **Branch**: `w227-01-py-to-zed-packaging-channels`
- **Ownership Scope**:
  - `zed/selfhost/tooling/py_migrated/packaging/*.zed` (29 pure-Zed modules: 5 shared core modules + 21 migrated script/test modules + 2 thin CLI drivers + 1 master self-test runner `run_all_tests.zed`)
  - `docs/v091_audits/w227_01_py_to_zed_packaging_channels_manifest.md` (this manifest)
- **Disjoint Safety**: Zero legacy `.py` files deleted or modified; zero `.github/workflows/*` files modified in this shard (atomic cutover happens after all 8 shards land).

## 1. Shared Core Modules (`zed/selfhost/tooling/py_migrated/packaging/`)

| Module | `PortCaps` | Purpose | `s1_v25 check` |
| --- | --- | --- | --- |
| `pkg_str.zed` | `PortCaps = []` | Pure string/byte/JSON/token helpers, `CheckResult`, `SuiteReport` | `rc=0` (25 fns) |
| `pkg_constants.zed` | `PortCaps = []` | Canonical v0.9.1 org, 4-bin, 16-channel, 6-target, JIT, and doc constants | `rc=0` (23 fns) |
| `pkg_path_brand.zed` | `PortCaps = []` | Brand hygiene, machine-path leak, `bin/lib`, C-shim, and Rust/Python auditors | `rc=0` (62 fns) |
| `pkg_binary_audit.zed` | `PortCaps = []` | 4-bin Unix/Windows, libdir, macOS JIT, ZABI v1, and ELF/Mach-O/PE/WASM magic | `rc=0` (57 fns) |
| `pkg_os_io.zed` | Thin I/O bridge | Isolated `readFile` + pure Stage 1 `s1_os_getenv`/`s1_os_mkdir`/`s1_system` | `rc=0` (30 fns) |
| `run_all_tests.zed` | `PortCaps = []` | Master self-test entrypoint exercising all 21 suites + RED->GREEN controls | `rc=0` (234 fns, `main=true`) |

## 2. Exact 21-File Python -> Pure-Zed Mapping & CLI Invocations

| # | Original Legacy `.py` File | Pure-Zed Replacement Module(s) (`zed/selfhost/tooling/py_migrated/packaging/`) | `PortCaps` | CLI / Verification Invocation | `s1_v25 check` |
| --- | --- | --- | --- | --- | --- |
| 1 | `scripts/check_v091_distribution_channels.py` | `check_v091_distribution_channels.zed` + `check_v091_distribution_channels_cli.zed` | `[]` (logic) / CLI | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/check_v091_distribution_channels_cli.zed` (`--repo-root`, `--version`, `--json`, `--out-json`, `--skip-live-dryruns`, `--strict-readiness`) | `rc=0` |
| 2 | `scripts/test_61q_installers_4bins_lib_layout.py` | `test_61q_installers_4bins_lib_layout.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_61q_installers_4bins_lib_layout.zed` | `rc=0` |
| 3 | `scripts/test_62k_distribution_channels.py` | `test_62k_distribution_channels.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_62k_distribution_channels.zed` | `rc=0` |
| 4 | `scripts/test_63b_4bins_zabi_installers_e2e.py` | `test_63b_4bins_zabi_installers_e2e.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_63b_4bins_zabi_installers_e2e.zed` | `rc=0` |
| 5 | `scripts/verify_all_16_packaging_channels.py` | `verify_all_16_packaging_channels.zed` + `verify_all_16_packaging_channels_cli.zed` | `[]` (logic) / CLI | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/verify_all_16_packaging_channels_cli.zed` (`--repo-root`, `--version`, `--json`, `--self-test`) | `rc=0` |
| 6 | `tests/packaging/test_60l_4bins_and_pure_zabi_plugins.py` | `test_60l_4bins_and_pure_zabi_plugins.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60l_4bins_and_pure_zabi_plugins.zed` | `rc=0` |
| 7 | `tests/packaging/test_60n_arch_omarchy_repo_add.py` | `test_60n_arch_omarchy_repo_add.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60n_arch_omarchy_repo_add.zed` | `rc=0` |
| 8 | `tests/packaging/test_60p_bench_multicore_harness_zero_shim.py` | `test_60p_bench_multicore_harness_zero_shim.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60p_bench_multicore_harness_zero_shim.zed` | `rc=0` |
| 9 | `tests/packaging/test_60q_stage_z20g_gate5_and_post_delete_scripts.py` | `test_60q_stage_z20g_gate5_and_post_delete_scripts.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60q_stage_z20g_gate5_and_post_delete_scripts.zed` | `rc=0` |
| 10 | `tests/packaging/test_60r_evergreen_docs_and_mcp_sync.py` | `test_60r_evergreen_docs_and_mcp_sync.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60r_evergreen_docs_and_mcp_sync.zed` | `rc=0` |
| 11 | `tests/packaging/test_60u_codemod_v091_dryrun_coverage.py` | `test_60u_codemod_v091_dryrun_coverage.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60u_codemod_v091_dryrun_coverage.zed` | `rc=0` |
| 12 | `tests/packaging/test_60v_all_installers_libdirs_and_macos_jit.py` | `test_60v_all_installers_libdirs_and_macos_jit.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60v_all_installers_libdirs_and_macos_jit.zed` | `rc=0` |
| 13 | `tests/packaging/test_60x_playground_wasm_and_api_docs_site.py` | `test_60x_playground_wasm_and_api_docs_site.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_60x_playground_wasm_and_api_docs_site.zed` | `rc=0` |
| 14 | `tests/packaging/test_w173_12_installers_layout_and_jit.py` | `test_w173_12_installers_layout_and_jit.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_12_installers_layout_and_jit.zed` | `rc=0` |
| 15 | `tests/packaging/test_w173_14_pkg_manifests_consistency.py` | `test_w173_14_pkg_manifests_consistency.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_14_pkg_manifests_consistency.zed` | `rc=0` |
| 16 | `tests/packaging/test_w173_15_vscode_npm_grammar_ready.py` | `test_w173_15_vscode_npm_grammar_ready.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_15_vscode_npm_grammar_ready.zed` | `rc=0` |
| 17 | `tests/packaging/test_w173_16_evergreen_docs_gate.py` | `test_w173_16_evergreen_docs_gate.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_16_evergreen_docs_gate.zed` | `rc=0` |
| 18 | `tests/packaging/test_w173_18_docs_cleanliness.py` | `test_w173_18_docs_cleanliness.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_18_docs_cleanliness.zed` | `rc=0` |
| 19 | `tests/packaging/test_w173_19_ci_workflow_matrix.py` | `test_w173_19_ci_workflow_matrix.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_19_ci_workflow_matrix.zed` | `rc=0` |
| 20 | `tests/packaging/test_w173_20_playground_site_integrity.py` | `test_w173_20_playground_site_integrity.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_w173_20_playground_site_integrity.zed` | `rc=0` |
| 21 | `tests/packaging/test_zero_c_shim_cross_targets.py` | `test_zero_c_shim_cross_targets.zed` | `[]` | `s1_v25 check zed/selfhost/tooling/py_migrated/packaging/test_zero_c_shim_cross_targets.zed` | `rc=0` |

## 3. Master Self-Test & Native ELF64 Object Verification Log

```text
s1_v25 check zed/selfhost/tooling/py_migrated/packaging/*.zed -> PASS=29 FAIL=0 (all rc=0)
s1_v25 check zed/selfhost/tooling/py_migrated/packaging/run_all_tests.zed
  -> ok: functions=234 structs=10 consts=21 blocks=1865 insts=10879 cryptosafe=0 main=true
s1_v25 build zed/selfhost/tooling/py_migrated/packaging/run_all_tests.zed -o run_all_tests.o
  -> ok: target=x86_64-unknown-linux-gnu opt=release bytes=1527688 (ELF 64-bit LSB relocatable)
Hygiene audit (<=500 LOC/file, <=110 cols/line, <=80 LOC/fn, PortCaps=[], 0 .py added/modified,
  0 legacy org tokens, 0 local machine-path leaks) -> violations=0
```
