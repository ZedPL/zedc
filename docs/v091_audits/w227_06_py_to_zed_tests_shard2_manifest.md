# Wave 227 Shard 06 (`w227_06_py_to_zed_tests_shard2`) — Python-to-Pure-Zed Migration Manifest

**Scope:** Zero-Python Repository Purge — Test/Gate Scripts Shard 2 of 4 (`ZedPL/zedc`).
**Disjoint Ownership:** `zed/selfhost/tooling/py_migrated/tests_s2/*.zed` and this manifest only.
Legacy `.py` files and `.github/workflows/*` are intentionally untouched in this parallel shard
until the final atomic cutover commit.

## 1. Original `.py` -> Pure-Zed `.zed` Replacement Mapping

| # | Original Python Script | Pure-Zed Logic/Audit Module(s) (`PortCaps = []`) | Pure-Zed CLI Driver Entrypoint | CLI Invocation (`s1_v25`) |
|---|---|---|---|---|
| 1 | `scripts/pure_zed_rt_link_helper.py` | `zed/selfhost/tooling/py_migrated/tests_s2/rt_link_helper_core.zed` | `zed/selfhost/tooling/py_migrated/tests_s2/rt_link_helper_driver.zed` | `zedc build zed/selfhost/tooling/py_migrated/tests_s2/rt_link_helper_driver.zed -o rt_link_helper && ./rt_link_helper <build-rt\|link> [flags]` |
| 2 | `scripts/build_and_test_unified_libzed_rt_pure.py` | `zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_audit.zed`, `zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_probes.zed` | `zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_driver.zed` | `zedc build zed/selfhost/tooling/py_migrated/tests_s2/unified_rt_pure_driver.zed -o unified_rt_pure && ./unified_rt_pure [--compiler <bin>] [--v21-compiler <bin>] [--cc <cc>] [--out-archive <p>] [--out-start <p>]` |
| 3 | `scripts/test_63e_audit_critical_closure_gate.py` | `zed/selfhost/tooling/py_migrated/tests_s2/audit_63e_probes.zed`, `zed/selfhost/tooling/py_migrated/tests_s2/audit_63e_core.zed` | `zed/selfhost/tooling/py_migrated/tests_s2/audit_63e_driver.zed` | `zedc build zed/selfhost/tooling/py_migrated/tests_s2/audit_63e_driver.zed -o audit_63e_gate && ./audit_63e_gate [--compiler <bin>] [--jobs <n>] [--strict-zero-open]` |
| 4 | `scripts/test_w213_07_user_zabi_dylib_e2e.py` | `zed/selfhost/tooling/py_migrated/tests_s2/w213_07_zabi_core.zed`, `zed/selfhost/tooling/py_migrated/tests_s2/w213_07_zabi_probes.zed` | `zed/selfhost/tooling/py_migrated/tests_s2/w213_07_zabi_driver.zed` | `zedc build zed/selfhost/tooling/py_migrated/tests_s2/w213_07_zabi_driver.zed -o w213_07_zabi_e2e && ./w213_07_zabi_e2e [--compiler <bin>] [--ld <ld.lld>] [--rt-archive <a.a>] [--start-obj <s.o>]` |

### Shared Infrastructure & Self-Test Suite
- **Thin I/O Boundary (`s1_gap_*` primitives):** `zed/selfhost/tooling/py_migrated/tests_s2/s2_os_io.zed`
  Uses only Zed's pure-Zed `s1_gap_*` OS/FS/process/CLI symbols (`s1_os_getenv`, `s1_getcwd`, `s1_os_mkdir`, `s1_os_path_exists`, `s1_io_read_file`, `s1_fs_write_file_atomic`, `s1_chmod`, `s1_unlink`, `s1_system`, `s1_getpid`, `s1_stdout_write`, `s1_stderr_write`, `s1_stat_size`).
- **Pure-Zed Self-Test Entry (`PortCaps = []`):** `zed/selfhost/tooling/py_migrated/tests_s2/run_all_tests.zed`
  Exercises all 4 migrated validator/audit suites including positive GREEN checks and RED->GREEN negative controls (forbidden C compiler linkers, missing mmap wrappers, circular ABI patterns, duplicate archive globals, forbidden libc symbols, agy63e regression/strict-zero-open exit codes, ZABI v1 128-byte manifest corruption, leaked hidden `.so` symbols, missing RELRO/NX-stack, poisoned C-tool hit logs, and intentional Perceus RC leak fail-closed checks).

## 2. Verification Summary

- **Compiler Check (`s1_v25 check`):** `13/13` `.zed` files PASS (`rc=0`).
- **Codegen (`s1_v25 emit-obj`):** `run_all_tests.zed` emits valid x86-64 ELF64 object (`rc=0`).
- **Style & Purity Gates:** Every `.zed` file satisfies `<= 500` lines, `<= 110` chars/line, `<= 80` lines/function, and `PortCaps = [];` on all 8 pure logic/analysis/validator/test submodules.
- **Repo Hygiene:** `0` `.py` files added/modified, `0` deprecated-org-name occurrences (strict `ZedPL`/`zedpl` only), `0` machine-path leaks.
- **Patch Roundtrip:** Forward (`git apply --check`) and reverse (`git apply -R --check`) verified cleanly on a detached worktree against `origin/main`.
