# Wave 227-03: Zero-Python Migration Manifest (Bootstrap, Stage Z20, Lean & Self-Fuzz Gates)

- **Shard**: `w227_03_py_to_zed_boot_z20_fuzz_gates`
- **Target Directory**: `zed/selfhost/tooling/py_migrated/boot_gates/`
- **Legacy Python Files Migrated**: 37 / 37 (legacy `.py` files left untouched in this shard for atomic final cutover)
- **New Pure-Zed Files Added**: 43 `.zed` modules (4 shared foundation modules + 37 dedicated 1-to-1 gate/test modules + `run_all_tests.zed` + `boot_gates_driver.zed`)
- **Pure-Zed Self-Test Entry**: `zed/selfhost/tooling/py_migrated/boot_gates/run_all_tests.zed` (`PortCaps = []`)
- **CLI Driver Entry**: `zed/selfhost/tooling/py_migrated/boot_gates/boot_gates_driver.zed` (isolated `s1_*` OS/FS/process bridge via `boot_os_bridge.zed`, zero libc, zero C shims, zero Python)
- **Verification**: `s1_v25 check` passed with `rc=0` on all 43/43 `.zed` files; 100% style compliant (`<=500` lines, `<=110` cols, `<=80` lines/fn, `PortCaps = []` on all 41 pure modules); `0` `.py` files added/modified; `0` brand or machine-path leaks.

## Shared Pure-Zed Foundation & Entrypoint Modules

| Module | `PortCaps` | Role | `s1_v25 check` |
| --- | --- | --- | --- |
| `zed/selfhost/tooling/py_migrated/boot_gates/boot_common.zed` | `[]` | String/slice/trim/split, Zed comment/string stripper, style/non-circularity auditor, forbidden zero-C-shim token/path checks, CLI parser, JSON report renderer | PASS (`rc=0`) |
| `zed/selfhost/tooling/py_migrated/boot_gates/elf_audit_core.zed` | `[]` | ELF64 header validator (x86-64/ARM64/RV64), `nm` & `readelf` parsers, static zero-C-shim binary verifier, Valgrind Memcheck stderr parser, RC reloc delta, linker map provenance | PASS (`rc=0`) |
| `zed/selfhost/tooling/py_migrated/boot_gates/cross_fmt_core.zed` | `[]` | Mach-O 64-bit (`libSystem.B.dylib`), Windows PE32+ x64/ARM64 + checksum + KERNEL32 Q396 bridge, WASI Preview 1 WASM32 + Q426 export validator | PASS (`rc=0`) |
| `zed/selfhost/tooling/py_migrated/boot_gates/boot_os_bridge.zed` | isolated `s1_*` | Thin OS/FS/process/clock/stdio boundary strictly via pure-Zed `s1_*` runtime exports (zero libc/POSIX) | PASS (`rc=0`) |
| `zed/selfhost/tooling/py_migrated/boot_gates/run_all_tests.zed` | `[]` | Dedicated pure-Zed self-test entry exercising all 3 foundation cores + all 37 migrated gate modules (positive + RED->GREEN negative controls) | PASS (`rc=0`) |
| `zed/selfhost/tooling/py_migrated/boot_gates/boot_gates_driver.zed` | isolated `s1_*` | Unified CLI dispatcher (`boot_gates_driver [--self-test \| <gate_name>]`) | PASS (`rc=0`) |

## 37-to-37 Legacy Python to Pure-Zed Mapping

| # | Original Python Script | Pure-Zed Replacement Module (`zed/selfhost/tooling/py_migrated/boot_gates/...`) | Pure-Zed CLI Invocation | `s1_v25 check` |
| --- | --- | --- | --- | --- |
| 1 | `scripts/build_zero_c_shim_cutover.py` | `build_zero_c_shim_cutover.zed` | `boot_gates_driver build_zero_c_shim_cutover` | PASS (`rc=0`) |
| 2 | `scripts/build_zero_c_shim_standalone_zed.py` | `build_zero_c_shim_standalone_zed.zed` | `boot_gates_driver build_zero_c_shim_standalone_zed` | PASS (`rc=0`) |
| 3 | `scripts/cutover_delete_c_shims_dryrun.py` | `cutover_delete_c_shims_dryrun.zed` | `boot_gates_driver cutover_delete_c_shims_dryrun` | PASS (`rc=0`) |
| 4 | `scripts/run_boot_v27_zero_c_shim_release_pipeline.py` | `run_boot_v27_release_pipeline.zed` | `boot_gates_driver run_boot_v27_release_pipeline` | PASS (`rc=0`) |
| 5 | `scripts/run_colab_self_fuzz.py` | `run_colab_self_fuzz.zed` | `boot_gates_driver run_colab_self_fuzz` | PASS (`rc=0`) |
| 6 | `scripts/stage_z20d_zero_c_shim_cutover_gate.py` | `stage_z20d_cutover_gate.zed` | `boot_gates_driver stage_z20d_cutover_gate` | PASS (`rc=0`) |
| 7 | `scripts/stage_z20g_zero_c_shim_final_gate.py` | `stage_z20g_final_gate.zed` | `boot_gates_driver stage_z20g_final_gate` | PASS (`rc=0`) |
| 8 | `scripts/test_61y_z20d_s1v25_entry_alias_archive.py` | `test_61y_z20d_entry_alias.zed` | `boot_gates_driver test_61y_z20d_entry_alias` | PASS (`rc=0`) |
| 9 | `scripts/test_62h_boot_v27_pipeline.py` | `test_62h_boot_v27_pipeline.zed` | `boot_gates_driver test_62h_boot_v27_pipeline` | PASS (`rc=0`) |
| 10 | `scripts/test_63l_zero_c_shim_zedc_valgrind_e2e.py` | `test_63l_zedc_valgrind_e2e.zed` | `boot_gates_driver test_63l_zedc_valgrind_e2e` | PASS (`rc=0`) |
| 11 | `scripts/test_63p_z20d_100pct_and_export_c_emit_obj.py` | `test_63p_z20d_100pct_export_c.zed` | `boot_gates_driver test_63p_z20d_100pct_export_c` | PASS (`rc=0`) |
| 12 | `scripts/test_s1_zero_shim_driver_hw.py` | `test_s1_zero_shim_driver_hw.zed` | `boot_gates_driver test_s1_zero_shim_driver_hw` | PASS (`rc=0`) |
| 13 | `scripts/test_stage_z20e_release_zero_c_shim.py` | `test_stage_z20e_release.zed` | `boot_gates_driver test_stage_z20e_release` | PASS (`rc=0`) |
| 14 | `scripts/test_w192_59_concolic_fuzzer_gen.py` | `test_w192_59_concolic_fuzzer_gen.zed` | `boot_gates_driver test_w192_59_concolic_fuzzer_gen` | PASS (`rc=0`) |
| 15 | `scripts/test_zedc_zero_c_shim_build_e2e.py` | `test_zedc_zero_c_shim_build_e2e.zed` | `boot_gates_driver test_zedc_zero_c_shim_build_e2e` | PASS (`rc=0`) |
| 16 | `scripts/test_zero_c_shim_arm64_rv64_elf.py` | `test_zero_c_shim_arm64_rv64_elf.zed` | `boot_gates_driver test_zero_c_shim_arm64_rv64_elf` | PASS (`rc=0`) |
| 17 | `scripts/test_zero_c_shim_coll_io_prog_hw.py` | `test_zero_c_shim_coll_io_prog_hw.zed` | `boot_gates_driver test_zero_c_shim_coll_io_prog_hw` | PASS (`rc=0`) |
| 18 | `scripts/test_zero_c_shim_collections_hw.py` | `test_zero_c_shim_collections_hw.zed` | `boot_gates_driver test_zero_c_shim_collections_hw` | PASS (`rc=0`) |
| 19 | `scripts/test_zero_c_shim_combined_z6_z7_z9_hw.py` | `test_zero_c_shim_combined_z6_z7_z9_hw.zed` | `boot_gates_driver test_zero_c_shim_combined_z6_z7_z9_hw` | PASS (`rc=0`) |
| 20 | `scripts/test_zero_c_shim_compiler_closure_hw.py` | `test_zero_c_shim_compiler_closure_hw.zed` | `boot_gates_driver test_zero_c_shim_compiler_closure_hw` | PASS (`rc=0`) |
| 21 | `scripts/test_zero_c_shim_e2e_cutover.py` | `test_zero_c_shim_e2e_cutover.zed` | `boot_gates_driver test_zero_c_shim_e2e_cutover` | PASS (`rc=0`) |
| 22 | `scripts/test_zero_c_shim_ecs_v091_hw.py` | `test_zero_c_shim_ecs_v091_hw.zed` | `boot_gates_driver test_zero_c_shim_ecs_v091_hw` | PASS (`rc=0`) |
| 23 | `scripts/test_zero_c_shim_macos_macho_proof.py` | `test_zero_c_shim_macos_macho_proof.zed` | `boot_gates_driver test_zero_c_shim_macos_macho_proof` | PASS (`rc=0`) |
| 24 | `scripts/test_zero_c_shim_num_os_hw.py` | `test_zero_c_shim_num_os_hw.zed` | `boot_gates_driver test_zero_c_shim_num_os_hw` | PASS (`rc=0`) |
| 25 | `scripts/test_zero_c_shim_real_zed_prog_hw.py` | `test_zero_c_shim_real_zed_prog_hw.zed` | `boot_gates_driver test_zero_c_shim_real_zed_prog_hw` | PASS (`rc=0`) |
| 26 | `scripts/test_zero_c_shim_s1_full_app_hw.py` | `test_zero_c_shim_s1_full_app_hw.zed` | `boot_gates_driver test_zero_c_shim_s1_full_app_hw` | PASS (`rc=0`) |
| 27 | `scripts/test_zero_c_shim_s1_num_prog_hw.py` | `test_zero_c_shim_s1_num_prog_hw.zed` | `boot_gates_driver test_zero_c_shim_s1_num_prog_hw` | PASS (`rc=0`) |
| 28 | `scripts/test_zero_c_shim_s1_tail_hw.py` | `test_zero_c_shim_s1_tail_hw.zed` | `boot_gates_driver test_zero_c_shim_s1_tail_hw` | PASS (`rc=0`) |
| 29 | `scripts/test_zero_c_shim_unified_archive_hw.py` | `test_zero_c_shim_unified_archive_hw.zed` | `boot_gates_driver test_zero_c_shim_unified_archive_hw` | PASS (`rc=0`) |
| 30 | `scripts/test_zero_c_shim_wasi_wasm_proof.py` | `test_zero_c_shim_wasi_wasm_proof.zed` | `boot_gates_driver test_zero_c_shim_wasi_wasm_proof` | PASS (`rc=0`) |
| 31 | `scripts/test_zero_c_shim_windows_pe_proof.py` | `test_zero_c_shim_windows_pe_proof.zed` | `boot_gates_driver test_zero_c_shim_windows_pe_proof` | PASS (`rc=0`) |
| 32 | `scripts/tests/test_60y_pre_release_gates_and_lean_green.py` | `test_60y_pre_release_lean_green.zed` | `boot_gates_driver test_60y_pre_release_lean_green` | PASS (`rc=0`) |
| 33 | `scripts/tests/test_agy59e_post_c_shim_delete_readiness.py` | `test_agy59e_post_c_shim_readiness.zed` | `boot_gates_driver test_agy59e_post_c_shim_readiness` | PASS (`rc=0`) |
| 34 | `scripts/tests/test_agy59l_workflows_zero_c_shim_ci.py` | `test_agy59l_workflows_zero_c_shim_ci.zed` | `boot_gates_driver test_agy59l_workflows_zero_c_shim_ci` | PASS (`rc=0`) |
| 35 | `scripts/tests/test_self_fuzz_d411_d419.py` | `test_self_fuzz_d411_d419.zed` | `boot_gates_driver test_self_fuzz_d411_d419` | PASS (`rc=0`) |
| 36 | `scripts/verify_zero_c_shim_linux_x64.py` | `verify_zero_c_shim_linux_x64.zed` | `boot_gates_driver verify_zero_c_shim_linux_x64` | PASS (`rc=0`) |
| 37 | `scripts/verify_zero_c_shim_live_link.py` | `verify_zero_c_shim_live_link.zed` | `boot_gates_driver verify_zero_c_shim_live_link` | PASS (`rc=0`) |
