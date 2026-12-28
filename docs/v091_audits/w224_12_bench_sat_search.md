# Wave 224 Audit (`w224_12`): C Parity, Allocation Churn & IR/Codegen Audit for DPLL/CDCL SAT, N-Queens, Sudoku, and Search Benchmarks

- **Task ID**: `w224_12_bench_audit_sat_smt_sudoku`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-zed `x86_64-linux-elf64`)
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`27b40723`)
- **Benchmark Corpus (`ZedPL/zed-benchmarks`)**: `origin/main` (`c026069c`) — all SAT/DPLL/CDCL, N-Queens, Sudoku, and combinatorial/LP solver workloads:
  1. `benchmarks/smt_cdcl_sat/` (`c/main.c` vs `zed/main.zed`) — 3-SAT DPLL batch solver (`NVARS=8`, `NCLAUSES=18`)
  2. `benchmarks/solver_shootout/` (`c/w1_w2.c`, `c/w3_w4.c`, `c/main.c` vs `zed/w1_cdcl_sat.zed`, `zed/w2_nqueens.zed`, `zed/w3_dlx_sudoku.zed`, `zed/w4_simplex_lp.zed`, `zed/main.zed`, `zed/neg_controls.zed`)
  - **Branch-and-bound corpus coverage gap**: A full-repository search across `ZedPL/zed-benchmarks` (`manifest.json` and all 102 benchmark directories) confirms there is currently **no dedicated branch-and-bound benchmark** (e.g., 0/1 Knapsack B&B, TSP B&B, or MIP B&B); `solver_shootout` covers 3-SAT (`w1`), bit-parallel N-Queens (`w2`), Dancing Links Exact-Cover Sudoku (`w3`), and Bland-rule Tableau Simplex LP (`w4`), while `smt_cdcl_sat` covers 3-SAT DPLL.
- **Method**:
  1. Compiled all 8 `.zed` modules with `s1_v25 check` and `s1_v25 emit-obj`, and built C11 baselines with `gcc -O3 -march=native -ffp-contract=off -std=c11`.
  2. Linked and executed all Zed binaries under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` to verify bit-exact `stdout` parity (`diff -u`) and zero memory leaks.
  3. Collected Core-0 hardware PMU counters (`PERF_COUNT_HW_INSTRUCTIONS`, `PERF_COUNT_HW_CPU_CYCLES`, `peak_rss_kb`, `wall_ms`) via `benchmarks/solver_shootout/pmu_run.c` for C11 vs `s1_v25` Zed and `1x -> 8x` scaling.
  4. Instrumented runtime calls via linker `--wrap` (`malloc`, `calloc`, `realloc`, `s1_box_alloc`, `s1_heap_alloc`, `s1_arr_*`, `s1_rc_drop`, `s1_int_*`) to separate hot-path allocation churn from cold BigInt stubs.
  5. Disassembled emitted ELF64 objects (`objdump -dr`) and cross-referenced every finding against `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

---

## Executive Summary

| Gate / Audit Dimension | Result | Key Findings |
|---|---|---|
| `s1_v25 check` | **8 / 8 PASS** (`8` warnings) | Zero errors; **8 `W_REDUNDANT_BLOCK_RETURN` warnings** in `w1_cdcl_sat.zed:274`, `w3_dlx_sudoku.zed:{71,123,168,213,307,308}`, `w4_simplex_lp.zed:187`. |
| `s1_v25 emit-obj` | **8 / 8 PASS** | Clean ELF64 emission (`smt_cdcl_sat.o`: 61,736 B; `solver_main.o`: 255,792 B; `solver_neg_controls.o`: 22,480 B). |
| C11 vs Zed Output Parity | **5 / 5 BIT-EXACT** | Zero-diff `stdout` across `smt_cdcl_sat` (`N=4096`), `solver_shootout --test`, and `solver_shootout all` (`w1..w4`), with `rc=0` and `0` leaks under `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`. |
| `1x -> 8x` PMU Scaling | **5 / 5 LINEAR PASS** | All 5 workloads scale at `7.62x–8.00x` instructions (`<= 9.0x` target); both negative controls (`neg_quad` `12.73x`, `neg_alloc` `1.36x` RSS) fail closed as designed. |
| **P0/P1 Allocation Churn (`w3_dlx_sudoku`)** | **31.64x inst / 20.80x cyc / 6.95x RSS** | **58.6 MB** `malloc` churn (`1,898` calls, `~30.8 KB/call`), **320,120 `s1_box_alloc`**, **36,673 `s1_heap_alloc`**, **4,758,978 `s1_arr_get_checked`**, **945,632 `s1_arr_set_checked_rc`**. Caused by `Dlx` record fields staying `RC == 2` across `cover`/`uncover`/`add_row` (`ir_opt_v9_multifield_steal.zed` and `ir_opt_v11_unique_field_arr_steal.zed` have **0 pipeline call sites**). |
| **P1 Tuple/Record Boxing (`smt_cdcl_sat`, `w1_cdcl_sat`)** | **5.14x / 4.14x inst** | `38,230` (`smt_cdcl_sat`) and `18,123` (`w1_cdcl_sat`) `s1_box_alloc` calls because `ir_opt_multival_reg_ret.zed:4-7` only unboxes 2-word returns (`(rax, rdx)`), leaving 3–9 word returns heap-boxed. |
| **P1 BigInt Tag Checks (`w2_nqueens`, `smt_cdcl_sat`)** | **3.34x inst** (`0` heap allocs in DFS) | `nq_dfs` executes **10 `movabs $0x5a45444249000000` (`ZEDBI`) sentinel checks per DFS node** because `ir_opt_bigint_elim_bitops_phi.zed:54-65` drops values passed to self-recursive calls. |
| **P2 Algorithmic / Parity Gaps** | **3 findings** | `w1_cdcl_sat.zed:200,214` computes dead `conflict_bt_level` (`if ... { ub } else { ub }`, absent in C); both `smt_cdcl_sat` and `w1_cdcl_sat` lack true 1-UIP CDCL / 2-watched literals; no dedicated branch-and-bound benchmark exists in `ZedPL/zed-benchmarks`. |

---

## 1. Compile, Parity, PMU & Allocation Churn Matrix

### 1.1 Core-0 Hardware PMU: C11 (`-O3 -march=native`) vs `s1_v25` Zed

Measured on Core 0 via `benchmarks/solver_shootout/pmu_run.c` (`pmu_ok: 1`):

| Workload | Scale (`N`) | C11 Inst | Zed (`s1_v25`) Inst | Inst Ratio | C11 Cycles | Zed Cycles | Cyc Ratio | C11 RSS (KB) | Zed RSS (KB) | Parity (`diff -u`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `smt_cdcl_sat` | `4096` | `26,553,906` | `136,409,037` | **5.14x** | `6,909,831` | `26,410,091` | **3.82x** | `1,468` | `1,672` | **EXACT** (`chk=ac14c6d1`) |
| `w1_cdcl_sat` | `2048` | `23,724,042` | `98,292,762` | **4.14x** | `11,393,845` | `30,277,338` | **2.66x** | `1,388` | `1,592` | **EXACT** (`hash=66460903007248192`) |
| `w2_nqueens` | `64` | `362,143,118` | `1,209,816,876` | **3.34x** | `223,040,322` | `366,693,774` | **1.64x** | `1,348` | `1,744` | **EXACT** (`hash=26882522409591511`) |
| `w3_dlx_sudoku` | `32` | `24,553,949` | `776,962,166` | **31.64x** | `19,778,142` | `411,437,703` | **20.80x** | `1,468` | **`10,200`** | **EXACT** (`hash=57161756448041079`) |
| `w4_simplex_lp` | `1024` | `3,449,864` | `24,582,567` | **7.13x** | `2,903,871` | `7,200,160` | **2.48x** | `1,340` | `1,624` | **EXACT** (`hash=5873782063158826`) |

*Note*: Compared against the legacy pre-`s1_v25` figures recorded in `benchmarks/solver_shootout/REPORT.md:56-62`, `s1_v25` already cut instruction ratios from `33.26x -> 4.14x` (`w1`), `16.85x -> 3.34x` (`w2`), `773.33x -> 31.64x` (`w3`), and `39.51x -> 7.13x` (`w4`). However, `w3_dlx_sudoku` still burns **31.64x** instructions, **20.80x** cycles, and **6.95x** peak RSS.

### 1.2 `1x -> 8x` Hardware-PMU Scaling (`s1_v25` Zed)

| Workload | `1x -> 8x` Args | `1x` Inst | `8x` Inst | Inst Ratio | `1x -> 8x` RSS (KB) | Gate |
|---|---|---:|---:|---:|---:|---|
| `smt_cdcl_sat` | `512 -> 4096` | `17,180,635` | `136,409,096` | **7.940x** | `1,588 -> 1,676` (`1.06x`) | PASS |
| `w1_cdcl_sat` | `256 -> 2048` | `12,346,169` | `98,292,713` | **7.961x** | `1,748 -> 1,764` (`1.01x`) | PASS |
| `w2_nqueens` | `8 -> 64` | `151,364,684` | `1,209,816,877` | **7.993x** | `1,752 -> 1,756` (`1.00x`) | PASS |
| `w3_dlx_sudoku` | `4 -> 32` | `97,631,474` | `777,045,611` | **7.959x** | `8,180 -> 10,684` (`1.31x`) | PASS (elevated RSS baseline) |
| `w4_simplex_lp` | `128 -> 1024` | `3,226,910` | `24,582,292` | **7.618x** | `1,788 -> 1,772` (`0.99x`) | PASS |
| `neg_quad` | `64 -> 512` | `188,311` | `2,396,491` | **12.726x** | `1,572 -> 1,572` | PASS (`> 10.5x`) |
| `neg_alloc` | `128 -> 1024` | `481,931` | `2,854,207` | `5.922x` | `1,776 -> 2,416` (`1.36x`) | PASS (RSS growth detected) |

### 1.3 Dynamic Runtime Allocation & Checked-Op Profile (`--wrap` Instrumentation)

All five C11 baselines perform **0 dynamic heap allocations** (`malloc`/`calloc`/`realloc` = 0; every solver state is stack-allocated). Dynamic counts for `s1_v25` Zed:

| Workload | `malloc` Calls (Bytes) | `realloc` (Bytes) | `s1_box_alloc` | `s1_heap_alloc` | `s1_arr_empty` | `s1_arr_push_rc` | `s1_arr_get_checked` | `s1_arr_set_checked_rc` | `s1_rc_drop` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `smt_cdcl_sat` (`4096`) | `2` (`128 B`) | `1` (`256 B`) | **`38,230`** | `0` | `4,096` | `8,192` | `0` (`548,902` unchecked) | `0` | `42,391` |
| `w1_cdcl_sat` (`2048`) | `12` (`1,216 B`) | `8` (`2,816 B`) | **`18,123`** | `1` | `14,344` | `30,780` | `30` | **`19,284`** | `39,483` |
| `w2_nqueens` (`64`) | `3` (`256 B`) | `2` (`512 B`) | `0` | `1` | `8` | `66` | `33` | `0` | `16` |
| `w3_dlx_sudoku` (`32`) | **`1,898` (`58,617,824 B`)** | `84` (`754,432 B`) | **`320,120`** | **`36,673`** | `296` | `16,332` | **`4,758,978`** | **`945,632`** | **`356,808`** |
| `w4_simplex_lp` (`1024`) | `6` (`448 B`) | `7` (`7,168 B`) | `1,024` | `1` | `1,032` | `19,512` | `28` | `0` (`81,920` `i2f`) | `2,064` |

*(Note: `w4_simplex_lp` also executes `81,920` dynamic calls to `s1_int_to_lowfloat`; all `s1_int_bit*` and `s1_int_*_slow` calls executed `0` times dynamically across all 5 benchmarks — their overhead is inline `ZEDBI` tag-check codegen bloat, not slow-path execution.)*

---

## 2. Detailed Engineering Findings

### Finding P0/P1-1: Catastrophic Multi-Array Record COW Churn & Boxing in `w3_dlx_sudoku` (58.6 MB `malloc`, 320K `s1_box_alloc`, 31.64x Inst)

- **Severity**: **P1 (Primary Performance & Memory Bottleneck)**
- **Affected Benchmark**: `benchmarks/solver_shootout/zed/w3_dlx_sudoku.zed` vs `benchmarks/solver_shootout/c/w3_w4.c:5-151`
- **Measured Impact**: `776.96M` vs `24.55M` instructions (**31.64x**), `411.44M` vs `19.78M` cycles (**20.80x**), `10,200 KB` vs `1,468 KB` peak RSS (**6.95x**), `1,898` `malloc` calls totaling **58,617,824 bytes** (`~30.8 KB/call`), `320,120` `s1_box_alloc`, `36,673` `s1_heap_alloc` + `s1_arr_from_words_rc`, `4,758,978` `s1_arr_get_checked`, `945,632` `s1_arr_set_checked_rc`, and `356,808` `s1_rc_drop`.
- **Root Causes (Exact File + Line Numbers)**:
  1. **Record-field aliasing forces `RC == 2` COW full-array clones (`3,250 * 8 B -> 32 KB`)**:
     - In `w3_dlx_sudoku.zed:16-26`, `Dlx` is a 9-field heap-boxed record owning seven 3,250-element `[int]` arrays (`l`, `r`, `u`, `d`, `col`, `row_id`, `sz`).
     - In `add_row` (`w3_dlx_sudoku.zed:91-134`), `cover` (`w3_dlx_sudoku.zed:137-179`), and `uncover` (`w3_dlx_sudoku.zed:182-224`), `m` remains live until the trailing record literal (`w3_dlx_sudoku.zed:123-133`, `:168-178`, `:213-223`) because `m.col`, `m.row_id`, `m.cnt`, and `m.steps` are read at the end.
     - Consequently, when `set_in(m.r, lc, rc)` (`w3_dlx_sudoku.zed:140`), `set_in(m.l, rc, lc)` (`:141`), and the nested `u`/`d`/`sz` updates (`:157-160`, `:199-201`) invoke `xs.set(i, v)` (`s1_arr_set_checked_rc`), the parent `Dlx` box `m` still holds a live reference, elevating the array refcount to `RC == 2` and triggering a `32,768`-byte heap clone.
     - **Compiler root cause**: `zed/selfhost/stage1_driver/ir_opt_v9_multifield_steal.zed` and `zed/selfhost/stage1_driver/ir_opt_v11_unique_field_arr_steal.zed` both exist in `zedc` specifically to steal multiple uniquely owned array fields from a dead/rebuilt record, but **both have `0` call sites** in `zed/selfhost/stage1_driver/ir_opt_pipeline.zed` and `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed`. Similarly, `zed/selfhost/stage1_driver/ir_opt_v12_loop_cow_hoist.zed` has **`0` pipeline refs**.
  2. **Per-node record boxing (`320,120` `s1_box_alloc` = `10,003` boxes/puzzle)**:
     - Disassembly of `solver_w3_dlx_sudoku.o` shows `dlx_search` has **18 `s1_box_alloc`**, **23 `s1_rc_drop`**, **44 `s1_int_dup`**, and **33 `s1_int_drop`** inside loop bodies; `cover` and `uncover` each allocate 2 `Dlx` boxes (`w3_dlx_sudoku.zed:168`, `:213`) and `dlx_search` allocates `SearchOut = { m, sol, found }` (`w3_dlx_sudoku.zed:266, 270, 272, 307, 308`).
     - In `dlx_search` (`w3_dlx_sudoku.zed:289`), `dlx_search(m_cov, sol.push(rid))` also keeps `sol` live across failed candidate rows `r'`, forcing `sol.push(rid)` to clone `sol` on every recursive call (unlike C `c/w3_w4.c:104`, which writes `sol[depth] = m->row_id[r]` in place).
  3. **Temporary 4-element array literals in `add_row` (`36,672` `s1_heap_alloc` + `s1_arr_from_words_rc`)**:
     - `w3_dlx_sudoku.zed:96-97` constructs `cs = [c0, c1, c2, c3]` and `ns = [n0, n1, n2, n3]` on every row insertion (`~573` rows/puzzle * `32` puzzles * `2` arrays = `36,672`, plus `1` in `fmt_row` = `36,673` exact).
     - `zed/selfhost/stage1_driver/ir_opt_stack_local_arr.zed:1-7` is wired in `ir_opt_pipeline_beyond_perceus.zed:23`, yet fails to promote `cs` and `ns` because they are indexed dynamically inside the `loop k` body (`w3_dlx_sudoku.zed:107-110`) with modular index expressions `(k + 3) mod 4` and `(k + 1) mod 4`.
  4. **Unelided bounds checks (`4,758,978` `s1_arr_get_checked`, `945,632` `s1_arr_set_checked_rc`)**:
     - `w3_dlx_sudoku.zed:85, 88` defines `get_or(xs, i, d) = xs[i] else #outOfBounds -> @sentinel d` and `set_in(xs, i, v) = if i >= 0 && i < xs.len { xs.set(i, v) } else { xs }`.
     - Disassembly of `cover` (`20` `s1_arr_get_checked`, `10` `s1_arr_set_checked_rc`), `uncover` (`20` / `10`), `choose_col` (`8`), and `dlx_search` (`11`) shows every circular pointer chase (`m.d[i]`, `m.r[j]`, `m.u[j]`, `m.col[j]`, `m.sz[cj]`) pays a full runtime call to `s1_arr_get_checked` or `s1_arr_set_checked_rc`.
- **Recommended Action**:
  - **Compiler (`zedc`)**: Wire `ir_opt_v11_unique_field_arr_steal.zed` (or `ir_opt_v9_multifield_steal.zed`) and `ir_opt_v12_loop_cow_hoist.zed` into `ir_opt_pipeline.zed` / `ir_opt_pipeline_beyond_perceus.zed` so `Dlx` fields are dismantled/stolen at `RC == 1` before `set_in`; extend `ir_opt_stack_local_arr.zed` to promote 4-element read-only local arrays indexed by `0..3` loop IVs.
  - **Benchmark (`zed-benchmarks`)**: Replace `cs`/`ns` array literals in `w3_dlx_sudoku.zed:96-97` with direct 4-node unrolled linking, use `with` record updates (or dot-setting) instead of trailing record literals at lines `71, 123, 168, 213, 307, 308` (also eliminating 6 `W_REDUNDANT_BLOCK_RETURN` warnings), and pass pre-allocated `sol` with `depth: int` (`set_in(sol, depth, rid)`) instead of cloning `sol.push(rid)` on every recursive call.

---

### Finding P1-2: Multi-Value Return Boxing Exceeding 2-Word Register Cap (`smt_cdcl_sat` 38,230 & `w1_cdcl_sat` 18,123 `s1_box_alloc`)

- **Severity**: **P1 (Allocation Churn in SAT Inner Loops)**
- **Affected Benchmarks**:
  - `benchmarks/smt_cdcl_sat/zed/main.zed` (`unit_propagate:200`, `backtrack_decision:296`, `solve_instance:331`, `set_var:141`, `rand_lit:151`) vs `benchmarks/smt_cdcl_sat/c/main.c` (`0` heap allocs)
  - `benchmarks/solver_shootout/zed/w1_cdcl_sat.zed` (`propagate:81` returning 9-field `PropOut:68-78`, `solve_instance:175` returning 3-field record) vs `benchmarks/solver_shootout/c/w1_w2.c:8-19, 67-180` (`0` heap allocs)
- **Measured Impact**:
  - `smt_cdcl_sat`: `38,230` `s1_box_alloc` and `42,391` `s1_rc_drop` across `4,096` instances (`~9.3` heap boxes per instance), contributing to `5.14x` instructions (`136.41M` vs `26.55M`) and `3.82x` cycles (`26.41M` vs `6.91M`).
  - `w1_cdcl_sat`: `18,123` `s1_box_alloc`, `14,344` `s1_arr_empty`, `30,780` `s1_arr_push_rc`, `19,284` `s1_arr_set_checked_rc`, and `39,483` `s1_rc_drop` across `2,048` instances (`4.14x` instructions, `2.66x` cycles).
- **Root Cause**:
  - `zed/selfhost/stage1_driver/ir_opt_multival_reg_ret.zed:4-7` explicitly restricts interprocedural register return unboxing (`IR[#ret_word]` / `IR[#call_word]` / `IR[#word_hi]`) to **2-word** tuples/structs returned in `(rax, rdx)`.
  - Every 3+ word return — `unit_propagate` (6-tuple), `backtrack_decision` (6-tuple), `solve_instance` (4-tuple) in `smt_cdcl_sat/zed/main.zed`, `PropOut` (9 fields) and `{sat, ops, model_h}` (3 fields) in `w1_cdcl_sat.zed`, `Dlx` (9 fields) and `SearchOut` (3 fields) in `w3_dlx_sudoku.zed`, and `{ok, pivots, obj_scaled}` (3 fields) in `w4_simplex_lp.zed` — falls back to heap `s1_box_alloc` + `s1_rc_drop`.
  - Additionally, `w1_cdcl_sat.zed:179-184` allocates 6 fresh heap arrays (`zeros(NVARS)` / `zeros(NVARS + 1)`) per instance (`6 * 2,048 = 12,288` + `2,048` in `gen_formula` + `8` in `fmt` = `14,344` `s1_arr_empty` calls), whereas `c/w1_w2.c:137, 186` uses stack-resident `SatState st = {0}` and `int cls[SAT_MAX_CLAUSES * 3]`.
- **Recommended Action**:
  - **Compiler (`zedc`)**: Extend `ir_opt_sret_and_frame_arena.zed` / `ir_opt_multival_reg_ret.zed` to support caller-stack `sret` slots (or 3–4 register returns) for non-escaping local functions returning 3–9 word records/tuples; enable `ir_opt_v12_sroa_record_unbox` across non-escaping single-call-site helpers (`unit_propagate`, `propagate`).
  - **Benchmark (`zed-benchmarks`)**: Reuse `cls` and the 6 small solver state arrays across the `n` instances in `run_w1_cdcl_sat` (`w1_cdcl_sat.zed:278-290`) instead of re-allocating 7 arrays per instance (eliminating `14,336` `s1_arr_empty` and `~28,672` `s1_arr_push_rc` calls).

---

### Finding P1-3: Per-Bitop `ZEDBI` (`0x5a45444249000000`) Sentinel Checks in `w2_nqueens` & `smt_cdcl_sat` (3.34x Inst on Zero-Alloc Bitmask DFS)

- **Severity**: **P1 (Scalar Hot-Loop Codegen Bloat)**
- **Affected Benchmarks**:
  - `benchmarks/solver_shootout/zed/w2_nqueens.zed:16-31` (`nq_dfs`) vs `benchmarks/solver_shootout/c/w1_w2.c:203-215`
  - `benchmarks/smt_cdcl_sat/zed/main.zed:106-148, 200-263, 331-403` (`bit_of`, `slot_get`, `slot_set`, `eval_lit`, `unit_propagate`, `solve_instance`)
- **Measured Impact**:
  - `w2_nqueens` executes **`0` dynamic heap allocations** inside `nq_dfs`, yet retires `1,209.8M` instructions vs C's `362.1M` (**3.34x**) and `366.7M` cycles vs `223.0M` (**1.64x**).
  - Disassembly of `zed$entry$nq_dfs` (`solver_w2_nqueens.o`, `251` instructions, `0x1890..0x1c00`) reveals **10 inline `ZEDBI` tag checks per DFS node**, each emitting a 4-instruction / 22-byte sequence:
    ```asm
    movabs $0x5a45444249000000, %r11   ; 10 bytes
    xor    %rdi, %r11
    shr    $0x18, %r11
    je     slow_path
    ```
    Even though `cols`, `d1`, `d2`, `avail`, and `lsb` are strictly bounded in `[0..2047]` (`FULL_MASK = 2047`) and `acc` is strictly bounded in `[65536 .. 166926*65536 + 2680] < 2^34`, every `bitOr`, `bitXor`, `bitAnd`, `neg`, and `shr` checks for the `ZEDBI` BigInt sentinel tag.
- **Root Cause**:
  1. `zed/selfhost/stage1_driver/ir_opt_bigint_elim_bitops_phi.zed:54-65` (`bitop_reg_bwd_step`) unconditionally calls `drop_reg(bs, rr, av)` for every argument passed to a non-external function call (`!(is_ext && bi_ext_arg_is_raw_word(nm, k))`). Because `nq_dfs` is self-recursive (`w2_nqueens.zed:27`), `cols | lsb`, `nd1`, and `nd2` are dropped from the `i64_no_ovf` unboxed region.
  2. Consequently, `zed/backend/x64_full/lower_bigint.zed:299, 304, 388, 428` (`lower_checked_bitop_body` / `lower_checked_alu_no_bi`) emits `emit_check_bi_tag` on every bitwise and negation op.
  3. Meanwhile, both `zed/selfhost/stage1_driver/ir_opt_v9_bitwise_idioms.zed` and `zed/selfhost/stage1_driver/ir_opt_v12_i64_range_narrow.zed` have **`0` pipeline refs**.
- **Recommended Action**:
  - **Compiler (`zedc`)**: Allow `ir_opt_bigint_elim_bitops_phi.zed:54-65` to preserve `i64_no_ovf` across self-recursive calls when all call-site arguments and initial entries are proven within a bounded non-BigInt range (e.g., masked by `bitAnd(..., 2047)` / `shr(..., 1)`), and wire `ir_opt_v12_i64_range_narrow.zed` and `ir_opt_v9_bitwise_idioms.zed` into `ir_opt_pipeline.zed`.

---

### Finding P1-4: Unwired Solver-Relevant Optimization Passes in `ir_opt_pipeline.zed` (Systemic)

- **Severity**: **P1 (Systemic Pipeline Wiring Gap)**
- **Evidence**: Auditing `zed/selfhost/stage1_driver/ir_opt_pipeline.zed`, `ir_opt_pipeline_beyond_perceus.zed`, `ir_opt_tier23_driver.zed`, and `ir_opt_bigint_elim.zed` against implemented `ir_opt_*.zed` modules reveals **8 directly solver-relevant passes with `0` pipeline call sites**:

| Unwired Pass (`zed/selfhost/stage1_driver/`) | Pipeline Refs | Direct Impact on SAT / N-Queens / Sudoku / Simplex Corpus |
|---|---:|---|
| `ir_opt_v9_multifield_steal.zed` | `0` | Steals `Dlx.{l,r,u,d,sz}` in `w3_dlx_sudoku` without `RC == 2` COW clones |
| `ir_opt_v11_unique_field_arr_steal.zed` | `0` | Eliminates `58.6 MB` `malloc` churn in `w3_dlx_sudoku::{cover,uncover,add_row}` |
| `ir_opt_v12_loop_cow_hoist.zed` | `0` | Hoists `RC == 1` uniqueness checks out of `w3_dlx_sudoku` / `w1_cdcl_sat` / `w4_simplex_lp` loops |
| `ir_opt_iv_nonneg_bce.zed` | `0` | Eliminates `s1_arr_get_checked` on `0 <= i < len` IVs in `w1_cdcl_sat` & `w4_simplex_lp` |
| `ir_opt_v11_dense_tensor_bce_licm.zed` | `0` | Eliminates checked `tab[r * 17 + c]` accesses in `w4_simplex_lp::{pivot,pick_leave}` |
| `ir_opt_v9_bitwise_idioms.zed` | `0` | Optimizes `avail & -avail` (`blsi`) and bitmask idioms in `w2_nqueens` & `smt_cdcl_sat` |
| `ir_opt_v12_i64_range_narrow.zed` | `0` | Elides `ZEDBI` tag checks on bounded bitmasks in `w2_nqueens` & `smt_cdcl_sat` |
| `ir_opt_v12_avx2_fma_unroll4.zed` | `0` | Vectorizes `rv - factor * pv` inner loop in `w4_simplex_lp::pivot` (`w4_simplex_lp.zed:129-135`) |

---

### Finding P2-1: `w4_simplex_lp` Checked Tableau Indexing, `81,920` `s1_int_to_lowfloat` Calls & 53-Iteration `trunc_nonneg_f64` Loop (7.13x Inst)

- **Severity**: **P2 (Numerical Solver Overhead)**
- **Affected Benchmark**: `benchmarks/solver_shootout/zed/w4_simplex_lp.zed` vs `benchmarks/solver_shootout/c/w3_w4.c:153-250`
- **Measured Impact**: `24.58M` vs `3.45M` instructions (**7.13x**), `7.20M` vs `2.90M` cycles (**2.48x**), `81,920` `s1_int_to_lowfloat` calls, `19,512` `s1_arr_push_rc` calls, and `1,024` `s1_box_alloc` calls.
- **Root Causes**:
  1. `build_tableau` (`w4_simplex_lp.zed:42, 49, 64`) emits `s1_int_to_lowfloat` `80` times per LP instance (`(8*8 + 8 + 8) * 1024 = 81,920` exact) instead of inline `cvtsi2sd` when the integer operand is proven small (`1..9`, `20..80`, `1..15`).
  2. `pivot` (`w4_simplex_lp.zed:110-139`) and `pick_leave` (`w4_simplex_lp.zed:92-107`) route every tableau access through `tab_at`/`tab_set` (`w4_simplex_lp.zed:73, 76`), leaving `5` `s1_arr_get_checked` and `2` `s1_arr_set_checked_rc` calls in `pivot` (and `5` `s1_arr_get_checked` in `pick_leave`) rather than contiguous `f64*` loads/stores with FMA/SIMD.
  3. `trunc_nonneg_f64` (`w4_simplex_lp.zed:148-160`) executes a manual **53-iteration** bit-by-bit loop to truncate `obj * 1000.0 + 0.5`, whereas C (`c/w3_w4.c:233`) emits a single `cvttsd2si` instruction (`(int64_t)x`). Replacing this loop with Zed's built-in `trunc(x) else #notFinite -> @sentinel 0` eliminates 53 iterations per LP instance.

---

### Finding P2-2: C-vs-Zed Algorithmic Parity, Dead Code, and Compiler Warning Hygiene in `zed-benchmarks`

- **Severity**: **P2 (Benchmark Fidelity & Hygiene)**
- **Concrete Findings**:
  1. **Dead `conflict_bt_level` computation in `w1_cdcl_sat.zed` (absent in C)**:
     - `benchmarks/solver_shootout/zed/w1_cdcl_sat.zed:200` calls `bt_raw = conflict_bt_level(p.levels, p.c_lit0, p.c_lit1, p.c_lit2, lvl)`, and line `214` writes:
       ```zed
       target_lvl = if bt_raw > 0 && bt_raw < ub { ub } else { ub };
       ```
       Both branches return `ub`, making `bt_raw`, `conflict_bt_level` (`w1_cdcl_sat.zed:165-172`), and the `c_lit0`/`c_lit1`/`c_lit2` fields of `PropOut` (`w1_cdcl_sat.zed:75-77, 109-111, 125-127, 147-149`) completely dead work. C (`benchmarks/solver_shootout/c/w1_w2.c:100-133`) omits all of it.
  2. **Pseudo-CDCL vs true CDCL labeling (`smt_cdcl_sat` and `w1_cdcl_sat`)**:
     - `benchmarks/smt_cdcl_sat/{c,zed}/main.zed` implements pure iterative **DPLL** (zero clause learning, zero 2-watched literals, zero non-chronological backjumping) despite the `smt_cdcl_sat` name. Both C and Zed match bit-for-bit, though Zed hand-bitpacks `assign`/`trail`/`dec_var`/`dec_pos`/`clauses` into scalar `int` words (`smt_cdcl_sat/zed/main.zed:48-148`) whereas C uses plain `int[]` arrays (`smt_cdcl_sat/c/main.c:58, 96-98, 165-169`).
     - `benchmarks/solver_shootout/{c/w1_w2.c:118-124, zed/w1_cdcl_sat.zed:227-232}` always backtracks chronologically to `ub` and appends a hardcoded binary clause `(!dv || !dv_prev)` without checking `dec_pol[ub - 1]` or performing 1-UIP conflict resolution. Both C and Zed share this identical heuristic so parity is exact, but it does not exercise real CDCL watched-literal pointer chasing or dynamic clause-database growth.
  3. **8 `W_REDUNDANT_BLOCK_RETURN` compiler warnings under `s1_v25 check`**:
     - `benchmarks/solver_shootout/zed/w1_cdcl_sat.zed:274`
     - `benchmarks/solver_shootout/zed/w3_dlx_sudoku.zed:71, 123, 168, 213, 307, 308`
     - `benchmarks/solver_shootout/zed/w4_simplex_lp.zed:187`
     - All 8 fail `zedc check --deny-warnings` under `s1_v25` until migrated from trailing anonymous record literals to dot-setting syntax (`.field = ...;`).
  4. **Missing Branch-and-Bound Benchmark Coverage**:
     - No dedicated branch-and-bound workload (e.g., 0/1 Knapsack B&B with upper-bound fractional relaxation or TSP Held-Karp/MST-bound B&B) exists in `ZedPL/zed-benchmarks`. Adding a C11-parity branch-and-bound benchmark would directly exercise priority-queue/stack node pruning, bound tightening, and zero-churn state representation.

---

## 3. Prioritized Remediation Roadmap

1. **[P0/P1 — `zedc`] Wire multi-field record steal & loop COW hoisting**: Wire `ir_opt_v11_unique_field_arr_steal.zed` (or `ir_opt_v9_multifield_steal.zed`) and `ir_opt_v12_loop_cow_hoist.zed` into `ir_opt_pipeline.zed` to eliminate the `58.6 MB` `malloc` churn and collapse `w3_dlx_sudoku` from `31.64x` toward `~2–4x` of C11.
2. **[P1 — `zedc`] Interprocedural `i64_no_ovf` across bounded self-recursion**: Relax `ir_opt_bigint_elim_bitops_phi.zed:54-65` for self-recursive calls with masked/bounded bitmask arguments and wire `ir_opt_v12_i64_range_narrow.zed` + `ir_opt_v9_bitwise_idioms.zed` to eliminate the 10 `ZEDBI` checks/node in `w2_nqueens::nq_dfs` (`3.34x -> ~1.1–1.3x`).
3. **[P1 — `zedc`] 3+ word `sret` / register return unboxing**: Extend `ir_opt_multival_reg_ret.zed` / `ir_opt_sret_and_frame_arena.zed` beyond 2-word returns to eliminate `38,230` (`smt_cdcl_sat`), `18,123` (`w1_cdcl_sat`), and `320,120` (`w3_dlx_sudoku`) `s1_box_alloc` calls.
4. **[P1 — `zedc`] Wire BCE & FMA passes**: Wire `ir_opt_iv_nonneg_bce.zed`, `ir_opt_v11_dense_tensor_bce_licm.zed`, and `ir_opt_v12_avx2_fma_unroll4.zed` to eliminate checked array calls in `w1_cdcl_sat`, `w3_dlx_sudoku`, and `w4_simplex_lp`.
5. **[P2 — `zed-benchmarks`] Clean up benchmark churn & warnings**: Remove dead `conflict_bt_level` in `w1_cdcl_sat.zed:200,214`, eliminate `cs`/`ns` 4-element heap arrays in `w3_dlx_sudoku.zed:96-97`, replace `trunc_nonneg_f64` 53-step loop in `w4_simplex_lp.zed:148-160` with `trunc(...)`, fix all 8 `W_REDUNDANT_BLOCK_RETURN` warnings, and add a dedicated C11-parity branch-and-bound benchmark.
