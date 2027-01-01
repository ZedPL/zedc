# Verification, Formal Proofs, Valgrind Slab Checking, and Fuzzing (`ZedPL`)

This wiki guide outlines the 100% pure-Zed (`0` `.py` files) verification stack enforced on `ZedPL`: Zero-Python CI gating, evergreen docs checking, opt-in `--valgrind-slab` Memcheck slab instrumentation, live socket/DNS/store/dylib E2E gates, Kintex-7 OpenXC7 hardware equivalence, bootstrapped self-fuzzing, and C-parity gates. For deep Kintex-7 synthesis and verification internals, see [`FPGA_KINTEX7_AND_VERIFICATION.md`](../v091_features/FPGA_KINTEX7_AND_VERIFICATION.md).

## Verification Layers at a Glance

```mermaid
%%{init: {'flowchart': {'wrappingWidth': 280, 'padding': 16, 'nodeSpacing': 28, 'rankSpacing': 36}}}%%
flowchart LR
    L0["`**Zero-Python & Evergreen Docs**
    check&#95;zero&#95;python.zed & verify&#95;evergreen&#95;docs.zed`"]
    L1["`**Pure-Zed RTG Tests**
    5,957+ test files`"]
    L2["`**Lean 4 --trust=0 Proofs**
    1,085 modules`"]
    L3["`**--valgrind-slab + Strict Slab**
    0 errors, 0 leaks`"]
    L4["`**Bootstrapped Self-Fuzzer**
    16 pure-Zed generators`"]
    L5["`**933-Benchmark C Parity Gate**
    1 / 2 / 4 / 8-Core bit-exact`"]
    L0 --> L1 --> L2 --> L3 --> L4 --> L5
```

| Verification Layer | Primary Pure-Zed Gate / Source | Core Pass Requirement |
| --- | --- | --- |
| Zero-Python & Evergreen Docs | `zed/selfhost/tooling/check_zero_python.zed`, `verify_evergreen_docs.zed`, `verify_zero_python_cutover.zed` (`bash scripts/lib_zed_repo_gate.sh run evergreen-docs`) | Strictly `0` `.py` files and `0` Python runtime invocations across repo/CI/scripts; `0` raw `` ```zed `` fences, `0` stale versions, `0` deprecated branding, `CLI_REFERENCE.md` in sync with `SUBCMD_MAP`. |
| Pure-Zed Test Discovery | `scripts/check_all_test_suites.sh`, `zed/selfhost/tooling/zed_repo_gate.zed` | `5,957` discovered pure-Zed test files (`5,997` test & corpus files) with honest `executed` vs `checked_only` accounting. |
| Lean 4 Formal Proofs | `scripts/check_lean_proofs.sh`, `zed/selfhost/tooling/verify_lean4_proofs.zed`, `verify/lean/ZedVerify.lean` | `1,085` locked top-level Lean 4 modules (`1,268` `.lean` files, `2,241` axiom-guarded core theorems) verified under `lean --trust=0` + external `.olean` axiom auditor. |
| Opt-In `--valgrind-slab` & Strict Perceus Slab | `bash scripts/lib_zed_repo_gate.sh run valgrind-gate`, `run stage-z20d -- --valgrind-slab`, `zed/tests/v091_vg_slab_fuzz/` | Strictly `0` Valgrind symbols/NOPs/hooks in default builds (`0%` overhead); opt-in `--valgrind-slab` passes all 5 negative controls (0-overhead default, leak `rc=99`, UAF `Invalid read`, leading/trailing 16 B redzone OOB `Invalid write`, recycled-slot uninit read) + `2,342/2,342` live `0` errors / `0` leaks under Valgrind (`--error-exitcode=99`) + `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=86` leak trap, `rc=87` strict trap). |
| Live Sockets, DNS, Store, SQLi Taint, & `.so` Perceus E2E | `bash scripts/lib_zed_repo_gate.sh run user-zabi-dylib`, `w229_10_rtg_zedqlite_taint_txn_mapstore.zed`, `w225_01_fs_stat_readdir_meta_rtg_tests.zed` | All 25 `s1_net_*` TCP/UDP/Unix socket ops, 162 UDP + 6 TCP RFC-1035 DNS queries, cross-OS `fs_stat`/`fs_list_dir_with_meta`, `with store(...)` Map indexes, `zedqlite` SQLi `taint(#clean)`/`@sanitizer`, MPMC actors/channels, and live Zed-to-Zed `.so` Perceus RC handoffs pass strict & Valgrind with `0` leaks. |
| `libzed` 3-Tier & Split DAG Gates | `scripts/package_libzed_3tier.sh`, `scripts/verify_libzed_framework_split.zed`, `zed/selfhost/tooling/{verify_libzed_3tier_install,check_libzed_no_duplication}.zed` | Strict `src < zir < lib` monotonic timestamps, valid `.zed_meta` (`libzed.meta/v1` + binary `ZMET\x00\x01`), zero `bin/lib`, `0` upward `Platform -> Framework` edges, and zero duplicate stdlib definitions. |
| Kintex-7 SAT, Miter FEC, & OpenXC7 Sim | `zed/backend/fpga_kintex7/kintex7_{sat_sweep,miter_fec}.zed`, `scripts/test_kintex7_bitstream_sim.sh` | Conflict-budgeted CDCL SAT-sweep (`500` conflicts), cut-point XOR miter FEC (`2,000` conflicts), UG470 Word-50 ECC + CRC32-C bitstream checks, and `prjxray`/`fasm2bels`/Verilator cross-simulation. |
| Bootstrapped Self-Fuzzer | `scripts/run_bootstrapped_self_fuzz.sh`, `bash scripts/lib_zed_repo_gate.sh run colab-fuzz` | Multi-core deterministic RTG/concolic fuzzing across 16 pure-Zed generators with 4-way differential oracles and bounded AST `ddmin` shrinking. |
| `933`-Benchmark C Parity Gate | `bash scripts/lib_zed_repo_gate.sh run bench-933`, `zed/selfhost/tooling/run_c_vs_zed_1248_parity.zed` | Bit-identical `sha256(Zed@k) == sha256(C@k)` across `1/2/4/8` pinned physical cores (`798` `zedc` + `135` `zed-benchmarks`), `0` leaks, `0 NEEDED` static ELF audit. |

## Opt-In `--valgrind-slab` Memcheck & Strict Perceus Slab Checking

Default pure-Zed builds (`libzed_rt_pure_full.a`) import `zed/prelude/rt_exports_s1_abi/s1_abi_slab_hooks.zed` (`SLAB_HOOKS_ENABLED = 0`), emitting **zero** Valgrind symbols, **zero** magic-NOP bytes, and **0%** runtime overhead. Opting into `--valgrind-slab` builds `libzed_rt_pure_valgrind.a` using `s1_vg_slab_enabled.zed` + pure-Zed `s1_vg_client_req_elf.zed` (`688 B` `z20a_vg_client_req.o`), adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client requests (`MALLOCLIKE_BLOCK`, `FREELIKE_BLOCK`, `MAKE_MEM_NOACCESS`/`UNDEFINED`/`DEFINED`) alongside Perceus poison invariants (`0xDDDD_DDDD` / `0x5DDD_DDDD_DDDD_DDDD`):

```bash
# Enforce Zero-Python repository gate and Evergreen Docs + CLI sync
bash scripts/lib_zed_repo_gate.sh --zero-python --root .
bash scripts/lib_zed_repo_gate.sh run evergreen-docs -- --allow-missing-zedc
bash scripts/lib_zed_repo_gate.sh run cli-ref-sync

# Run any compiled pure-Zed binary with strict Perceus leak + poison checks
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./my_app

# Build the opt-in --valgrind-slab pure-RT archive (libzed_rt_pure_valgrind.a)
bash scripts/lib_zed_repo_gate.sh run rt-link-helper -- build-rt --valgrind-slab --compiler /path/to/zedc --out-dir ./vg_rt

# Run the pure-Zed Valgrind Memcheck benchmark gate (with rc=99 negative control)
bash scripts/lib_zed_repo_gate.sh run valgrind-gate
```

## Bootstrapped Self-Fuzzing Workflow

The unified self-fuzzing orchestrator compiles and drives pure-Zed generators and harnesses against the bootstrapped compiler with zero C shims and zero Python:

```bash
# Quick local smoke run (4 jobs, deterministic seed)
ZEDC_BIN=/path/to/zedc bash scripts/run_bootstrapped_self_fuzz.sh --smoke --jobs 4 --seed 1337

# Full local campaign with 200 iterations per generator
ZEDC_BIN=/path/to/zedc bash scripts/run_bootstrapped_self_fuzz.sh --jobs 4 --iters 200 --seed 1337
```

## Kintex-7 OpenXC7 Hardware Verification Commands

```bash
# Emit and verify direct Kintex-7 .bit bitstream (runs EXDC LUT6, CDCL SAT-sweep, miter FEC, P&R, CRC32-C)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit

# Emit FASM or SystemVerilog for external prjxray / fasm2bels / Verilator / Icarus Verilog cross-checking
zedc-cross build --target=kintex7 --part=xc7k70t --emit=fasm design.zed -o design.fasm
zedc-cross build --target=kintex7 --part=xc7k70t --emit=sv design.zed -o design.sv
bash scripts/test_kintex7_bitstream_sim.sh --check-tools
```

## Full `933`-Benchmark `1/2/4/8`-Core C Parity Gate

```bash
bash scripts/lib_zed_repo_gate.sh run bench-933 -- \
  --compiler /path/to/zedc \
  --cores 1,2,4,8 \
  --runs 3 \
  --out-json report_933.json \
  --out-md report_933.md
```
