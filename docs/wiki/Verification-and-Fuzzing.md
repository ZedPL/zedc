# Verification, Formal Proofs, Valgrind Slab Checking, and Fuzzing (`ZedPL`)

This wiki guide outlines the verification, opt-in `--valgrind-slab` Memcheck slab instrumentation, live socket/DNS/dylib E2E gates, Kintex-7 OpenXC7 hardware equivalence, fuzzing, and C-parity gates enforced on `ZedPL`. For deep Kintex-7 synthesis and verification internals, see [`docs/v091_features/FPGA_KINTEX7_AND_VERIFICATION.md`](../v091_features/FPGA_KINTEX7_AND_VERIFICATION.md).

## Verification Layers at a Glance

```mermaid
flowchart LR
    L1["Pure-Zed RTG Tests (5,957+ files)"]
    L2["Lean 4 --trust=0 Proofs (1,085 modules)"]
    L3["--valgrind-slab Memcheck + Strict Slab (0 leaks)"]
    L4["Bootstrapped Self-Fuzzer (16 generators)"]
    L5["933-Benchmark 1/2/4/8-Core C Parity Gate"]
    L1 --> L2 --> L3 --> L4 --> L5
```

| Verification Layer | Primary Script / Source | Core Pass Requirement |
| --- | --- | --- |
| Pure-Zed Test Discovery | `scripts/check_all_test_suites.sh` | `5,957` discovered pure-Zed test files (`5,997` test & corpus files) with honest `executed` vs `checked_only` accounting. |
| Lean 4 Formal Proofs | `scripts/check_lean_proofs.sh`, `verify/lean/ZedVerify.lean` | `1,085` locked top-level Lean 4 modules (`1,268` `.lean` files, `2,241` axiom-guarded core theorems) verified under `lean --trust=0` + external `.olean` axiom auditor. |
| Opt-In `--valgrind-slab` & Strict Perceus Slab | `scripts/test_66k_valgrind_slab_client_req_neg_controls.py`, `scripts/run_v091_valgrind_benchmarks_gate.py` | Strictly `0` Valgrind symbols/NOPs/hooks in default builds (`0%` overhead); opt-in `--valgrind-slab` passes all 5 negative controls (0-overhead default, leak `rc=99`, UAF `Invalid read`, leading/trailing 16 B redzone OOB `Invalid write`, recycled-slot uninit read) + `0` errors / `0` leaks under Valgrind (`--error-exitcode=99`) + `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=86` leak trap, `rc=87` strict trap). |
| Live Sockets, DNS, Actors, & `.so` Perceus E2E | `scripts/test_64h_live_sockets_loopback_valgrind.py`, `scripts/test_64i_dns_resolver_valgrind.py`, `scripts/test_w213_07_user_zabi_dylib_e2e.py` | All 25 `s1_net_*` TCP/UDP/Unix socket ops, 162 UDP + 6 TCP RFC-1035 DNS queries, MPMC actors/channels, and live Zed-to-Zed `.so` Perceus RC handoffs pass strict & Valgrind with `0` leaks. |
| Kintex-7 SAT, Miter FEC, & OpenXC7 Sim | `zed/backend/fpga_kintex7/kintex7_{sat_sweep,miter_fec}.zed`, `scripts/test_kintex7_bitstream_sim.sh` | Conflict-budgeted CDCL SAT-sweep (`500` conflicts), cut-point XOR miter FEC (`2,000` conflicts), UG470 Word-50 ECC + CRC32-C bitstream checks, and `prjxray`/`fasm2bels`/Verilator cross-simulation. |
| Bootstrapped Self-Fuzzer | `scripts/run_bootstrapped_self_fuzz.sh`, `scripts/run_colab_self_fuzz.py` | Multi-core deterministic RTG/concolic fuzzing across 16 pure-Zed generators with 4-way differential oracles and bounded AST `ddmin` shrinking. |
| `933`-Benchmark C Parity Gate | `scripts/run_v091_full_933_benchmarks_1248_gate.py` | Bit-identical `sha256(Zed@k) == sha256(C@k)` across `1/2/4/8` pinned physical cores (`798` `zedc` + `135` `zed-benchmarks`), `0` leaks, `0 NEEDED` static ELF audit. |

## Opt-In `--valgrind-slab` Memcheck & Strict Perceus Slab Checking

Default pure-Zed builds (`libzed_rt_pure_full.a`) import `zed/prelude/rt_exports_s1_abi/s1_abi_slab_hooks.zed` (`SLAB_HOOKS_ENABLED = 0`), emitting **zero** Valgrind symbols, **zero** magic-NOP bytes, and **0%** runtime overhead. Opting into `--valgrind-slab` builds `libzed_rt_pure_valgrind.a` using `s1_vg_slab_enabled.zed` + pure-Zed `s1_vg_client_req_elf.zed` (`688 B` `z20a_vg_client_req.o`), adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client requests (`MALLOCLIKE_BLOCK`, `FREELIKE_BLOCK`, `MAKE_MEM_NOACCESS`/`UNDEFINED`/`DEFINED`) alongside Perceus poison invariants (`0xDDDD_DDDD` / `0x5DDD_DDDD_DDDD_DDDD`):

```bash
# Run any compiled pure-Zed binary with strict Perceus leak + poison checks
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./my_app

# Build the opt-in --valgrind-slab pure-RT archive (libzed_rt_pure_valgrind.a)
python3 scripts/pure_zed_rt_link_helper.py build-rt --valgrind-slab --compiler /path/to/zedc --out-dir ./vg_rt

# Run the 5-way --valgrind-slab control + positive gate
python3 scripts/test_66k_valgrind_slab_client_req_neg_controls.py --compiler /path/to/zedc

# Run the curated Valgrind Memcheck benchmark gate (with rc=99 negative control)
python3 scripts/run_v091_valgrind_benchmarks_gate.py
```

## Bootstrapped Self-Fuzzing Workflow

The unified self-fuzzing orchestrator compiles and drives pure-Zed generators and harnesses against the bootstrapped compiler with zero C shims:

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
python3 scripts/run_v091_full_933_benchmarks_1248_gate.py \
  --compiler /path/to/zedc \
  --cores 1,2,4,8 \
  --runs 3 \
  --out-json report_933.json \
  --out-md report_933.md
```
