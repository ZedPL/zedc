# Verification, Formal Proofs, and Fuzzing (`ZedPL` `v0.9.1`)

This wiki guide outlines the verification, hardware equivalence, fuzzing, and C-parity gates enforced on `ZedPL` `v0.9.1`. For deep Kintex-7 synthesis and verification internals, see [`docs/v091_features/FPGA_KINTEX7_AND_VERIFICATION.md`](../v091_features/FPGA_KINTEX7_AND_VERIFICATION.md).

## Verification Layers at a Glance

```mermaid
flowchart LR
    L1["Pure-Zed RTG Tests (5,957+ files)"]
    L2["Lean 4 --trust=0 Proofs (1,085 modules)"]
    L3["Valgrind Memcheck + Strict Slab (0 leaks)"]
    L4["Bootstrapped Self-Fuzzer (16 generators)"]
    L5["933-Benchmark 1/2/4/8-Core C Parity Gate"]
    L1 --> L2 --> L3 --> L4 --> L5
```

| Verification Layer | Primary Script / Source | Core Pass Requirement |
| --- | --- | --- |
| Pure-Zed Test Discovery | `scripts/check_all_test_suites.sh` | `5,957` discovered pure-Zed test files (`5,997` test & corpus files) with honest `executed` vs `checked_only` accounting. |
| Lean 4 Formal Proofs | `scripts/check_lean_proofs.sh`, `verify/lean/ZedVerify.lean` | `1,085` locked top-level Lean 4 modules (`1,268` `.lean` files, `2,241` axiom-guarded core theorems) verified under `lean --trust=0` + external `.olean` axiom auditor. |
| Kintex-7 SAT & Miter FEC | `zed/backend/fpga_kintex7/kintex7_sat_sweep.zed`, `kintex7_miter_fec.zed` | Conflict-budgeted CDCL SAT-sweep (`500` conflicts), cut-point XOR miter FEC (`2,000` conflicts), and UG470 Word-50 ECC + CRC32-C bitstream verification. |
| Valgrind + Strict Perceus Slab | `scripts/run_v091_valgrind_benchmarks_gate.py`, `test_63l_zero_c_shim_zedc_valgrind_e2e.py` | Zero Valgrind symbols/NOPs in default builds; `0` errors / `0` leaks under Valgrind Memcheck (`--error-exitcode=99`) + `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (`rc=86` leak trap, `rc=87` strict trap). |
| Bootstrapped Self-Fuzzer | `scripts/run_bootstrapped_self_fuzz.sh`, `scripts/run_colab_self_fuzz.py` | Multi-core deterministic RTG/concolic fuzzing across 16 pure-Zed generators with 4-way differential oracles and bounded AST `ddmin` shrinking. |
| `933`-Benchmark C Parity Gate | `scripts/run_v091_full_933_benchmarks_1248_gate.py` | Bit-identical `sha256(Zed@k) == sha256(C@k)` across `1/2/4/8` pinned physical cores (`798` `zedc` + `135` `zed-benchmarks`), `0` leaks, `0 NEEDED` static ELF audit. |

## Strict Perceus Slab & Valgrind Checking

Default `v0.9.1` binaries emit zero Valgrind hooks and zero instrumentation overhead. To verify leak freedom, use-after-free, out-of-bounds, and recycled-slot poison invariants (`0xDDDD_DDDD` / `0x5DDD_DDDD_DDDD_DDDD` in `zed/prelude/rt_core/rt_slab_alloc.zed` and `rt_perceus_slab34.zed`), run binaries under strict runtime flags and Valgrind Memcheck:

```bash
# Run any compiled pure-Zed binary with strict Perceus leak + poison checks
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 ./my_app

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

## Kintex-7 Hardware Verification Commands

```bash
# Emit and verify direct Kintex-7 .bit bitstream (runs EXDC LUT6, CDCL SAT-sweep, miter FEC, P&R, CRC32-C)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit

# Emit FASM or SystemVerilog for external prjxray / Verilator / Icarus Verilog cross-checking
zedc-cross build --target=kintex7 --part=xc7k70t --emit=fasm design.zed -o design.fasm
zedc-cross build --target=kintex7 --part=xc7k70t --emit=sv design.zed -o design.sv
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
