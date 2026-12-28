# Wave 227 Shard 3 (`w227_07_py_to_zed_tests_shard3`) — Pure-Zed Migration Manifest

**Status:** PASS (`s1_v25 check` rc=0 on 14/14 `.zed` files; `s1_v25 emit-obj` rc=0 on 5/5 entrypoints)
**Scope:** Disjoint migration of 4 Python test/audit scripts into 100% pure Zed under
`zed/selfhost/tooling/py_migrated/tests_s3/`. Legacy `.py` files and `.github/workflows/*` are
intentionally untouched in this parallel shard pending atomic final cutover.

## 1. Original `.py` -> Pure-Zed Replacement Mapping

| # | Original Python Script | Pure-Zed Entrypoint | Pure Logic Submodules (`PortCaps = []`) | CLI Invocation |
|---|---|---|---|---|
| 1 | `scripts/build_pure_zed_rt_obj.py` | `zed/selfhost/tooling/py_migrated/tests_s3/build_pure_zed_rt_obj.zed` | `rt_obj_audit_core.zed`, `s3_str_util.zed` | `build_pure_zed_rt_obj [--compiler PATH] [--self-test]` |
| 2 | `scripts/rea_c_vs_zed_disasm_audit.py` | `zed/selfhost/tooling/py_migrated/tests_s3/rea_c_vs_zed_disasm_audit.zed` | `rea_disasm_types.zed`, `rea_disasm_cli.zed`, `rea_disasm_classify.zed`, `rea_disasm_report.zed`, `s3_str_util.zed` | `rea_c_vs_zed_disasm_audit [--zedc PATH] [--out-dir DIR] [--isa x86_64\|aarch64\|riscv64\|wasm32] [--scale 1x\|8x] [--top N] [--self-test]` |
| 3 | `scripts/test_63j_zedbi_tag_pack_no_recursion_gate5.py` | `zed/selfhost/tooling/py_migrated/tests_s3/test_63j_zedbi_tag_pack_no_recursion_gate5.zed` | `test_63j_zedbi_tag_pack_core.zed`, `s3_str_util.zed` | `test_63j_zedbi_tag_pack_no_recursion_gate5 [--compiler PATH] [--self-test]` |
| 4 | `scripts/tests/test_w170_ci_test_discovery_b11_t11.py` | `zed/selfhost/tooling/py_migrated/tests_s3/test_w170_ci_test_discovery_b11_t11.zed` | `w170_ci_discovery_core.zed`, `s3_str_util.zed` | `test_w170_ci_test_discovery_b11_t11 [--self-test]` |

### Shared Infrastructure & Self-Test Suite
- `zed/selfhost/tooling/py_migrated/tests_s3/s3_str_util.zed` (`PortCaps = []`): Pure UTF-8 string,
  base-10/hex integer parsing, JSON escaping, and POSIX shell-quoting helpers.
- `zed/selfhost/tooling/py_migrated/tests_s3/s3_os_io.zed`: Isolated OS/FS/process/CLI boundary using
  pure-Zed `s1_*` runtime exports (`s1_os_getenv`, `s1_os_mkdir`, `s1_unlink`, `s1_chmod`,
  `s1_system`, `s1_getpid`, `s1_stdout_write`, `s1_stderr_write`, `readFile`, `writeFile`,
  `fileExists`, `os_getcwd`, `write_binary_file`).
- `zed/selfhost/tooling/py_migrated/tests_s3/run_all_tests.zed` (`PortCaps = []`): Pure-Zed RTG
  self-test suite exercising all migrated validators, parsers, classifiers, formatters, and
  RED->GREEN negative controls (`main() -> int`).

## 2. Preserved Assertions & Negative Controls

1. **`build_pure_zed_rt_obj.zed` + `rt_obj_audit_core.zed`**:
   - Preserves all 10 `REQUIRED_CORE_ABI_SYMS`, 6 `CORE_ABI_SIM_OR_NON_C_SYMS`, 9
     `REQUIRED_START_RT_SYMS`, 7 `FORBIDDEN_SYMBOL_SUBSTRS`, and 10 `FORBIDDEN_EXACT_SYMS`.
   - Preserves ELF64/REL/X86-64 header checks, static zero-C-shim checks (`readelf -d/-l`, `ldd`,
     `nm`, `objdump -d` for `<_start>:`, `<zed_main>:`, `syscall`, `$0xe7`), strong override size
     checks (`s1_init_argv`, `s1_int_pow`), packed-integer ELF `.o` decoding with MSB sentinel `1`,
     live `env -i` `rc=0` & `rc=42` execution, and 443-symbol C-runtime coverage + 3-probe closure.
2. **`rea_c_vs_zed_disasm_audit.zed` + `rea_disasm_{types,cli,classify,report}.zed`**:
   - Preserves all 19 CLI flags + `--self-test` and fail-closed `ensure_outside_repo` guard.
   - Preserves Waste Taxonomy Histogram (`rc_calls`, `rc_int_dup_drop`, `bigint_calls`,
     `bigint_aux_calls`, `bigint_guard_loads`, `bounds_checks`, `alloc_calls`, `stack_spills`,
     `avx2_ymm`, `sse_xmm_packed`, `scalar_sd_ss`, `div_count`, `imul_count`, `fp_div_count`),
     all 4 ISAs (`x86_64`, `aarch64`, `riscv64`, `wasm32`), `perf stat` CSV & `.text`/WASM `Code`
     byte parsers, offending-function selection, focused `[WASTE:` excerpting, all 8 diagnostic
     rules, worst-to-best ranking, and Markdown + schema-v1 JSON report rendering.
3. **`test_63j_zedbi_tag_pack_no_recursion_gate5.zed` + `test_63j_zedbi_tag_pack_core.zed`**:
   - Preserves Stage Z20g Gate 5 ZEDBI-tag packing boundary program (`shl(5, 60)` +
     `0x0A45444249000000`), direct in-process pure-Zed verification, `> 1000` archive symbol floor,
     `ld.lld -static -nostdlib` linking, `env -i ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` native
     check, and `valgrind --tool=memcheck --track-origins=yes --error-exitcode=99` gate.
4. **`test_w170_ci_test_discovery_b11_t11.zed` + `w170_ci_discovery_core.zed`**:
   - Preserves all 8 Wave 170 RTG tests: `bash -n`, D44 `run_gate()` errexit check + empirical
     negative/positive bash harness, B11/T11 dynamic `scripts/tests/test_*.py` glob & `SKIP_COUNT`,
     `ci.yml` 6-job / zero `continue-on-error: true` / 4-glob audit, Zero-C-Shim 4-bin/12-plugin
     dry-run positive & negative `bin/` out-dir control, Lean 4 `--with-lean` ordering, 1/2/4/8-core
     multicore `--list` (`conf_errors=0`), and `check_v091_pre_release_gates.sh --self-test`.

## 3. Verification Summary

- Hygiene gates: `TOTAL_FILES=14`, `OVER_500=0`, `OVER_110=0`, `FN_OVER_80=0`,
  `MISSING_PORTCAPS=0`, `PY_FILES_MODIFIED=0`, `PATH_OR_BRAND_LEAKS=0`.
- `s1_v25 check`: `rc=0` on all 14 `.zed` files.
- `s1_v25 emit-obj`: `rc=0` on all 5 executable entrypoints (`build_pure_zed_rt_obj.o`,
  `rea_c_vs_zed_disasm_audit.o`, `test_63j_zedbi_tag_pack_no_recursion_gate5.o`,
  `test_w170_ci_test_discovery_b11_t11.o`, `run_all_tests.o`).
