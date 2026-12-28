# `w227_04_py_to_zed_bench_valgrind_parity` — Pure-Zed Migration Manifest

**Shard:** `w227_04_py_to_zed_bench_valgrind_parity` (Zero-Python Repository Purge)
**Owned Paths:**
- `zed/selfhost/tooling/py_migrated/bench_gates/` (17 pure-Zed `.zed` modules & RTG tests)
- `docs/v091_audits/w227_04_py_to_zed_bench_valgrind_parity_manifest.md` (this manifest)

**Cutover Safety:** Legacy `.py` files and `.github/workflows/*` are intentionally untouched in this shard so sibling shards and active CI gates continue passing until the single atomic final cutover commit.

---

## 1. Original `.py` -> Pure-Zed `.zed` Replacement Mapping (13 Assigned Files)

| # | Legacy Python Script | Pure-Zed Replacement Module(s) | CLI Invocation (Post-Cutover) | Verification |
|---|---|---|---|---|
| 1 | `scripts/run_v091_full_933_benchmarks_1248_gate.py` | `zed/selfhost/tooling/py_migrated/bench_gates/run_v091_full_933_benchmarks_1248_gate.zed` (driver) + `full_933_gate_core.zed` (`PortCaps = []`) + `full_933_gate_report.zed` (`PortCaps = []`) + `bench_common.zed` + `valgrind_log_parse.zed` + `os_driver_io.zed` | `zed-933-gate --suite all --cores 1,2,4,8 --runs 3 --out-json <json> --out-md <md>` (built via `s1_v25 build .../run_v091_full_933_benchmarks_1248_gate.zed -o <obj>.o`) | `s1_v25 check` PASS (`rc=0`), `s1_v25 build` PASS (`296824B` ELF64 `.o`) |
| 2 | `scripts/run_v091_valgrind_benchmarks_gate.py` | `zed/selfhost/tooling/py_migrated/bench_gates/run_v091_valgrind_benchmarks_gate.zed` (driver) + `valgrind_gate_core.zed` (`PortCaps = []`) + `valgrind_log_parse.zed` (`PortCaps = []`) + `os_driver_io.zed` | `zed-vg-gate --mode pure --subset smoke\|full --report-json <json> --report-md <md>` (`--mode legacy` rejected with `rc=2`) | `s1_v25 check` PASS (`rc=0`), `s1_v25 build` PASS (`231064B` ELF64 `.o`) |
| 3 | `scripts/test_62i_full_933_bench_gate.py` | `zed/selfhost/tooling/py_migrated/bench_gates/test_62i_full_933_bench_gate.zed` (`PortCaps = []`, invoked by `run_all_tests.zed`) | `s1_v25 check .../test_62i_full_933_bench_gate.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), RED->GREEN status precedence + ELF/nm/ABI tests |
| 4 | `scripts/test_62x_valgrind_gate.py` | `zed/selfhost/tooling/py_migrated/bench_gates/test_62x_valgrind_gate.zed` (`PortCaps = []`, invoked by `run_all_tests.zed`) | `s1_v25 check .../test_62x_valgrind_gate.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), 26-bench battery + `--mode legacy` rejection + `rc=99` neg control |
| 5 | `scripts/test_62z_pure_rt_bigint_cow_valgrind.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`verify_62z_case_rules`, `verify_strict_and_valgrind_run`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), forbids `.slice(`, checks leak-trap `rc=86` |
| 6 | `scripts/test_63i_pure_rt_slab_pool_json_dom_perf.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`required_63i_pool_exports`, `verify_63i_rc_relocs`, `verify_63i_perf_and_controls`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), 8 pool exports, RC reloc ceilings, `<60`/`<5000` syscalls, `>=2.0x`, `rc=86`/`rc=134` |
| 7 | `scripts/test_63k_s1_arr_slice_bigint_pure_rt_valgrind.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`verify_63k_slice_undef_and_leak`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), verifies `s1_arr_slice` undef + leak-trap `rc=86` |
| 8 | `scripts/test_64h_live_sockets_loopback_valgrind.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`expected_25_net_syms`, `count_missing_symbols`, `verify_strict_and_valgrind_run`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), 25 `s1_net_*` C-ABI symbols + balanced `--valgrind-slab` |
| 9 | `scripts/test_64i_dns_resolver_valgrind.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`required_64i_dns_syms`, `forbidden_64i_libc_dns_syms`, `audit_64i_dns_archive_syms`, `encode_dns_name_wire`, `decode_dns_qname_safe`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), 5 `@export_c` DNS syms, 0 libc DNS syms, RFC-1035 wire codec + cycle detection |
| 10 | `scripts/test_66k_valgrind_slab_client_req_neg_controls.py` | `zed/selfhost/tooling/py_migrated/bench_gates/pure_rt_valgrind_suites_core.zed` (`verify_66k_control_0`, `verify_66k_controls_1_to_4`) + `test_pure_rt_valgrind_suites.zed` (`PortCaps = []`) | `s1_v25 check .../test_pure_rt_valgrind_suites.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), Control 0 zero-overhead + Controls 1..4 (`rc=99` leak/UAF/OOB/uninit) |
| 11 | `scripts/test_verify_v091_c_vs_zed_multicore.py` | `zed/selfhost/tooling/py_migrated/bench_gates/test_verify_v091_c_vs_zed_multicore.zed` (`PortCaps = []`, invoked by `run_all_tests.zed`) | `s1_v25 check .../test_verify_v091_c_vs_zed_multicore.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), `--rt-shim` & shim-conflict rejection + `PASS`/`SLOW`/`FAIL` + 6 parallel classes |
| 12 | `scripts/tests/test_verify_v091_c_vs_zed_multicore.py` | `zed/selfhost/tooling/py_migrated/bench_gates/test_verify_v091_c_vs_zed_multicore.zed` (`PortCaps = []`, unified with #11) | `s1_v25 check .../test_verify_v091_c_vs_zed_multicore.zed` / `zed-bench-gates-selftest` | `s1_v25 check` PASS (`rc=0`), `.conf` policy + `is_parallel_observation` + empty-stdout rejection |
| 13 | `scripts/verify_v091_c_vs_zed_multicore.py` | `zed/selfhost/tooling/py_migrated/bench_gates/verify_v091_c_vs_zed_multicore.zed` (driver) + `multicore_verify_core.zed` (`PortCaps = []`) + `os_driver_io.zed` | `zed-mc-verify --cores 1,2,4,8 --runs 3 --zero-c-shim --json-out <json>` (`--rt-shim` rejected with `rc=2`) | `s1_v25 check` PASS (`rc=0`), `s1_v25 build` PASS (`209344B` ELF64 `.o`) |

### Master Self-Test Entrypoint
- **File:** `zed/selfhost/tooling/py_migrated/bench_gates/run_all_tests.zed` (`PortCaps = []`, `main() -> int`)
- **Coverage:** Executes `run_62i_tests() + run_62x_tests() + run_multicore_tests() + run_pure_rt_vg_and_zedqlite_tests()`, returning `0` on 100% pass (all positive + RED->GREEN negative controls).
- **Verification:** `s1_v25 check` PASS (`functions=149 structs=25 consts=55 blocks=3126 insts=14551 cryptosafe=0 main=true`), `s1_v25 build` PASS (`561464B` ELF64 `.o`).

---

## 2. Pure-Zed Replacement Note & Patch Plan for `ZedPL/zed-benchmarks/benchmarks/zedqlite_vs_sqlite/run_benchmark.py`

Because `ZedPL/zed-benchmarks` is a sibling repository outside `ZedPL/zedc`, this shard delivers the complete pure-Zed (`PortCaps = []`) validation/parsing/reporting core in `zedc` (`zed/selfhost/tooling/py_migrated/bench_gates/zedqlite_vs_sqlite_parity_core.zed`, verified by `test_pure_rt_valgrind_suites.zed`) together with the exact cross-repo cutover patch plan:

### Pure-Zed Core Already Implemented & Verified in `zedc`
`zed/selfhost/tooling/py_migrated/bench_gates/zedqlite_vs_sqlite_parity_core.zed` (`PortCaps = []`, 251L):
1. **CLI Parser (`parse_zedqlite_cli_args`):** Preserves 100% of `run_benchmark.py` flags: `--n`, `--warmup`, `--samples`, `--compiler`, `--libzed-root`, `--zed-impl-root`, `--rt-archive`, `--start-obj`, `--valgrind`, `--valgrind-n`, `--build-dir`, `--json-out`, `--md-out`.
2. **Workload Line Parser (`parse_zedqlite_workload_line`, `parse_zedqlite_workloads`):** Parses `WORKLOAD <name> ops=<int> ms=<float> ops_per_sec=<float> checksum=<int>` lines in fixed-point milli-units (zero float nondeterminism).
3. **Differential Correctness & Two-Way `.sqlite` Interop Gate (`validate_zedqlite_interop_parity`):** Enforces C-vs-Zed correctness SHA-256 parity, `sqlite3 PRAGMA integrity_check == "ok"`, C-reads-Zed == Zed-reads-Zed SHA-256, and C-reads-C == Zed-reads-C SHA-256.
4. **5-Case Valgrind Gate (`validate_zedqlite_vg_case`):** Enforces `rc == 0`, `vgcore == 0`, `0` Valgrind errors, `0` definitely/indirectly/possibly lost bytes across all 5 cases (`correctness`, `interop_write`, `interop_read_zed`, `interop_read_c`, `bench`).
5. **Markdown Row Renderer (`render_zedqlite_markdown_row`):** Emits the exact Markdown table row format (`| workload | ops | C ms | Zed ms | ratio | checksum (MATCH) |`).

### Cross-Repo Cutover Patch Plan (`ZedPL/zed-benchmarks`)
1. Copy `zedqlite_vs_sqlite_parity_core.zed`, `bench_common.zed`, `valgrind_log_parse.zed`, and `os_driver_io.zed` (or import directly from `zedc` module path) into `benchmarks/zedqlite_vs_sqlite/runner/`.
2. Add a thin ~120-line pure-Zed driver `benchmarks/zedqlite_vs_sqlite/run_benchmark.zed` (`main(m: MainArgs) -> int`) using `os_driver_io` (`os_run_shell`, `os_read_text`, `os_write_text`, `os_path_exists`) to:
   - Compile the C SQLite3 harness (`cc -O3 -DNDEBUG ... -lsqlite3`) and pure-Zed `zedqlite` binary (`s1_v25 emit-obj` + `ld.lld -static --nostdlib` against `libzed_rt_pure_full.a` and `z20a_start.o`, or `--valgrind-slab` archive when `--valgrind` is set).
   - Run correctness, two-way `.sqlite` interop (verifying via `sqlite3 <db> "PRAGMA integrity_check;"`), and warmup+sample timing loops (`--warmup`, `--samples`).
   - Optionally run all 5 Valgrind cases (`--error-exitcode=99 --leak-check=full`) and validate every case with `validate_zedqlite_vg_case`.
   - Write `--json-out` and `--md-out` reports via `os_write_text`.
3. Update `ZedPL/zed-benchmarks` CI workflow and `README.md` to invoke the compiled pure-Zed `run_benchmark` binary instead of `python3 run_benchmark.py`, then `git rm benchmarks/zedqlite_vs_sqlite/run_benchmark.py`.

---

## 3. Verification Summary

- **Files Created:** 17 `.zed` files in `zed/selfhost/tooling/py_migrated/bench_gates/` + 1 manifest in `docs/v091_audits/`.
- **Zero-Python Hygiene:** `0` `.py` files added or modified; strict `zedpl`/`ZedPL` naming (0 legacy org refs); `0` machine-path leaks.
- **Size & Purity Gates:** All 17 `.zed` files satisfy `<= 500` lines (max `400L`), `<= 110` chars/line (max `110C`), `<= 80` lines/function (max `79L`); all 13 pure logic/validator/report/test modules declare `PortCaps = [];`.
- **Compiler Checks:** `17/17` `.zed` files pass `s1_v25 check` (`rc=0`); `4/4` `main=true` entrypoints compile cleanly to x86_64 ELF64 `.o` objects via `s1_v25 build`.
