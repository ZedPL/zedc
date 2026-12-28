# Wave 226-04: Final Low-ZIR Peephole & Canonicalization Pass — Pipeline Audit, Design & Integration Blueprint

## 1. Executive Summary

This document audits Zed's existing pure-Zed Low-ZIR optimization pipeline (`zed/selfhost/stage1_driver/ir_opt_pipeline.zed` and `ir_opt_pipeline_beyond_perceus.zed`), identifies high-ROI tail-of-pipeline canonicalization gaps left behind by late passes, and documents the newly implemented, strictly sound **Final Low-ZIR Peephole & Size/Perf Canonicalization Pass** together with its RED->GREEN test suite and clean pipeline integration blueprint.

### Delivered Files (Strict Disjoint Ownership)
| File | Role | LOC | Max Col | Max Fn LOC | `PortCaps` |
| --- | --- | ---: | ---: | ---: | --- |
| `zed/selfhost/stage1_driver/low_zir_peephole_rules.zed` | Algebraic/bitwise identities, pow2 strength reduction, redundant narrow-mask elision, const `cmp` folding, compaction & pure DCE | 452 | <= 110 | 54 | `[]` |
| `zed/selfhost/stage1_driver/low_zir_peephole_cfg_rc.zed` | Intra-block load-after-store forwarding & dead immediate overwrite (DSE), compare/branch/trampoline/diamond->`IR[#select]` CFG cleanup, Perceus local RC cancellation & immortal constant elision | 452 | <= 110 | 56 | `[]` |
| `zed/selfhost/stage1_driver/low_zir_peephole_final.zed` | Bounded 4-round fail-closed fixpoint driver (`optimize_low_zir_peephole_final_fn`, `..._with_stats`, `..._workspace`), `LowZirPeepholeStats`, `@cryptosafe` & `ir_validate` gates | 167 | <= 110 | 29 | `[]` |
| `zed/selfhost/stage1_driver/tests/w226_04_low_zir_peephole_rtg_tests.zed` | Comprehensive RED->GREEN unit, Low-ZIR op-count shrinkage, interpreter parity, soundness negative-control, strict-RT, and Valgrind `0/0` suite | 432 | <= 110 | 42 | `[]` |
| `docs/v091_audits/w226_04_low_zir_peephole_pipeline_plan.md` | Pipeline audit, soundness contract, integration hook & benchmarking blueprint | — | — | — | — |

---

## 2. Audit of Existing Low-ZIR Optimization Pipeline

### 2.1 Current Pipeline Topology
The active Low-ZIR optimizer is orchestrated by `ir_opt_pipeline.zed` dispatching the 70-step sequence in `ir_opt_pipeline_beyond_perceus.zed::bp_pipeline_seq()`:

```text
[-1, 1, -2, -3, -4, 1, 2, 3, 4, 5, -5, 2, 3, 4, 5, 6, -11, 7, 31, 32, 33, 36,
  8, -12, 9, -10, 11, -6, 12, 34, 35, -7, 7, 31, 32, 33, 36, -12, 13, 14, 15, 39,
 -8, 30, 40, 17, 18, 19, 20, -9, 21, 28, 22, 5, -9, 3, 23, 29, 24, 25, 3, -9,
  4, 5, 39, 2, 40, 5, 3, 2, 20, 11, 12, 34, 35, 26, 27]
```

Where the tail of the pipeline runs:
- `20`: `ir_opt_store_sink`
- `11`: `ir_opt_rc_coalesce`
- `12`: `optimize_sese_rc_cancel_fn`
- `34`: `ir_opt_v12_dead_store_rc_elim`
- `35`: `ir_opt_v12_borrow_drop_sink`
- `26`: `ir_opt_cold_calls`
- `27`: `ir_opt_cold_layout`

### 2.2 Identified Tail-of-Pipeline Gaps
1. **No final algebraic/bitwise/DCE canonicalizer after late passes:** `ir_opt_scalar.zed` (`optimize_ir_func`) is invoked only inside `optimize_pgo_inline_workspace` (step `-5`). Redundant arithmetic/bitwise identities, double-negations, double-nots (`xor(xor(x, -1), -1)`), and dead pure instructions exposed by `loop_unroll` (`23`), `reassoc_height` (`29`), `tag_phi_thread` (`40`), `dead_store_rc_elim` (`34`), and `borrow_drop_sink` (`35`) remain uncollected at codegen entry.
2. **Missing narrow-width & power-of-2 unsigned strength reductions:** `ir_opt_scalar.zed` lacks `not(not(x)) -> x`, non-negative `u / 2^k -> shr(u, k)` and `u % 2^k -> and(u, 2^k - 1)` derived from local zero-extended producers (`rt_load_u8/u16/u32`, `cmp`/`fcmp`, `popcnt`/`lzcnt`/`tzcnt`, positive `and` masks, `shr >= 1`), and redundant zero-extension mask elision (`(x & m1) & m2 -> x & m1` when `(m1 & m2) == m1`, `rt_load_u8 & 0xFF -> rt_load_u8`, `cmp & 1 -> cmp`).
3. **Standalone V12 diamond if-conversion not wired in tail:** `ir_opt_v12_branchless_cmov_select.zed` is implemented and validated, but not invoked at the tail of `bp_pipeline_seq()` alongside negated-branch flipping (`cmp(x, 0, #e)` / `xor(bool, 1)` feeding `br_if`), same-target branch collapse (`br_if c, L, L -> jmp L`), and empty-jump trampoline threading.
4. **Local RC cleanup after late store/sink/branch folds:** Late constant-branch folding and store-to-load forwarding can expose adjacent `s1_rc_dup(x); s1_rc_drop(x)` / `s1_int_dup(x); s1_int_drop(x)` pairs and `s1_rc_drop`/`s1_int_drop` calls on statically immortal non-heap constants (`const_i64`, `const_f64`, `rodata_*`, `sym_addr_*`).

---

## 3. Pass Architecture & Soundness Contract

The final pass runs a bounded fixpoint (`#max_rounds = 4`) of five strictly ordered phases per round, gated by `ir_validate(cand) is [int]` on every round (fail-closed rollback on any invariant violation) and an immediate verbatim bypass when `f.cryptosafe == true`:

1. **Phase 1 — Algebraic, Bitwise, Strength Reduction, Narrow-Mask & Const Cmp (`peep_run_algebraic_pass`):**
   - **Identities (`TY[#i64]`, `imm == 0`, `secret == 0`):** `x + 0`, `0 + x`, `x - 0`, `x - x -> 0`, `x * 0 -> 0`, `x * 1`, `x | 0`, `x | -1 -> -1`, `x | x`, `x & 0 -> 0`, `x & -1`, `x & x`, `x ^ 0`, `x ^ x -> 0`, `xor(xor(x, k), k) -> x` (including `not(not(x)) -> x` for `k = -1`), `neg(neg(x)) -> x`, `x / 1 -> x`, `select(const, a, b)`, `select(c, a, a) -> a`.
   - **Strength Reduction (`imm == 0`, single-use constant):** `x * 2^k -> shl(x, k)` (`1 <= k <= 62`); `u / 2^k -> shr(u, k)` and `u % 2^k -> and(u, 2^k - 1)` **strictly gated** on `known_nonneg_mask(u) >= 0`.
   - **Redundant Mask / Narrow Elision:** `and(x, m) -> x` whenever `known_nonneg_mask(x) >= 0` and `(known_nonneg_mask(x) & m) == known_nonneg_mask(x)` (covers `(x & m) & m`, `rt_load_u8 & 0xFF`, `rt_load_u16 & 0xFFFF`, `rt_load_u32 & 0xFFFFFFFF`, `cmp & 1`, `fcmp & 1`).
   - **Constant Comparison Folding:** `cmp(c0, c1, cc) -> const_i64(0|1)` (checked only within `i62` bounds) and `cmp(x, x, cc) -> const_i64(eval(cc, 0, 0))` for `i64` only.
2. **Phase 2 — Intra-Block Memory Peepholes (`peep_run_mem_pass`):**
   - **Load-after-store forwarding:** `store_{i64,f64}(p, v, off); load_{i64,f64}(p, off) -> v` for exact `(base, off, type)` with no intervening aliasing write, non-read-only call, or `wipe`.
   - **Dead immediate overwrite (DSE):** `store_{i64,f64}(p, v1, off); store_{i64,f64}(p, v2, off) -> store_{i64,f64}(p, v2, off)` with no intervening aliasing load, call, or `wipe`.
3. **Phase 3 — Compare / Branch & CFG Cleanup (`peep_run_cfg_pass`):**
   - `br_if const, T, E -> jmp T/E` + unreachable block pruning.
   - `br_if c, L, L -> jmp L`.
   - Negated-branch flip: `cmp(x, 0, CC[#e])` or `xor(bool_x, 1)` feeding `br_if` -> branch on `x`/`bool_x` with swapped `(T, E)` targets.
   - Empty-jump trampoline threading: redirect `jmp`/`br_if` targeting an empty 1-op `jmp L` block (`bp_cnt[M] == 0`, `a2 == 0`, `bp_cnt[L] == 0`) directly to `L`.
   - Pure diamond if-conversion -> branchless `IR[#select]` via `run_ir_opt_v12_branchless_cmov_select_with_stats`.
4. **Phase 4 — Perceus Local RC Peephole Cancellation (`peep_run_rc_pass`):**
   - Cancels `s1_rc_dup(x); s1_rc_drop(x)` and `s1_int_dup(x); s1_int_drop(x)` on identical SSA vreg `x` when both have `uses == 0`, `secret == 0`, and every intervening instruction is strictly pure (no calls, no stores, no `wipe`, no terminators).
   - Elides `s1_rc_drop`/`s1_rc_dup` on statically immortal non-heap constants (`const_i64`, `const_f64`, `rodata_*`, `sym_addr_*`) and `s1_int_drop`/`s1_int_dup` on inline `i62` `const_i64` values.
5. **Phase 5 — Cascading Pure DCE (`peep_run_pure_dce`):**
   - Bounded fixpoint deleting 0-use side-effect-free, trap-free, non-secret instructions exposed by Phases 1–4.

### 3.1 Soundness Negative-Control Matrix (Verified in RTG Suite)
| Hazard | Guard Enforced | Verified Negative Control |
| --- | --- | --- |
| IEEE-754 `f64` NaN / `-0.0` | Algebraic/cmp rules require `ty == TY[#i64]` | `fsub(x, x)`, `fmul(d, 0.0)`, `fcmp(m, m, #e)` left untouched |
| Signed overflow (`IR_INT_CHECKED`) | Checked ops (`imm != 0`) never silently folded/reduced on non-constants | `add(px, 0, IR_INT_CHECKED)` preserved |
| Signed negative `div`/`mod` | Pow2 `div -> shr` / `mod -> and` require `known_nonneg_mask(lhs) >= 0` | Unknown-sign `param / 8` and `param % 8` preserved |
| Memory aliasing | Different base pointers conservatively assumed to alias | `store p, v1; load q; store p, v2` blocks DSE; `store p, v1; store q, v2; load p` blocks forwarding |
| RC escaping / mutating window | Any call or store between `dup(x)` and `drop(x)` terminates the window | `s1_rc_dup(x); s1_box_set(x); s1_rc_drop(x)` and `s1_rc_dup(x); store p, x; s1_rc_drop(x)` preserved |
| Trapping diamond arm | `v12_branchless_cmov_select` rejects `div`/`mod`/memory/call arms | Diamond with `IR[#div]` arm does not fold to `IR[#select]` |
| Constant-time `@cryptosafe` / `secret` | Top-level `f.cryptosafe` bypass + per-op `secret == 0` guard | `@cryptosafe` function skipped (`skipped_cryptosafe == 1`); `secret = 1` ops untouched |

---

## 4. Disjoint Pipeline Integration Blueprint

To wire the pass cleanly into the live Low-ZIR pipeline in a follow-up integration PR without merge conflicts during Wave 226 parallel development:

1. **Assign step ID `41`** in `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed`:
   - Place `41` immediately after step `35` (`v12_borrow_drop_sink`) and immediately before steps `26, 27` (`cold_calls`, `cold_layout`):
     ```zed
     // Tail of bp_pipeline_seq():
     ++ [35, 41, 26, 27];
     ```
   - Add `41` to `bp_handles_step(id)` (`|| id == 41`), set `bp_pass_gate_req(41) -> (0, 0)` (runs on all non-`@cryptosafe` functions, skipped automatically when `f.cryptosafe == true`), and dispatch in `bp_run_step`:
     ```zed
     41 -> optimize_low_zir_peephole_final_fn(f, fc, en),
     ```
2. **Fail-closed verification:** `bp_run_step` already wraps every per-function step in `fail_closed_fn(old_f, cand_f)` (`ir_validate` + `@cryptosafe` check), and `optimize_low_zir_peephole_final_fn` itself validates every round.
3. **Self-host smoke check after wiring:**
   - `s1_v25 check zed/selfhost/stage1_driver/main.zed`
   - `s1_v25 check zed/selfhost/bins/zedc_host/main.zed`
   - `optimize_workspace_full_verified` (mode `2` gate-drift parity check)

---

## 5. Benchmarking & Code-Size Verification Blueprint

Once wired at step `41`, measure impact across `zed-benchmarks` (`benchmarks/c_vs_zed/`) and self-hosted `zedc_host`:
1. **Low-ZIR op-count delta:** Compare total `IrFunc.ops.len`, `num_blocks`, and `LowZirPeepholeStats` counters before vs. after step `41` across the self-host compiler workspace (`23,458` functions) and benchmark kernels (`mandelbrot_avx`, `json_parse`, `regex_dfa`, `graph_bfs`, `sha256`).
2. **Code-size delta:** Compare stripped ELF `.text` section bytes (`size -A` / `readelf -S`) before vs. after step `41`.
3. **Runtime & PMU scaling:** Run Core-0 hardware-PMU `1x -> 8x` scaling (`taskset -c 0 env ZED_RT_ASSERT_UNIQUE=1 ZED_BENCH_REQUIRE_PMU=1`) and verify bit-identical `sha256sum` stdout parity plus Valgrind `0` errors / `0` leaks on representative workloads.

---

## 6. Verification Summary

All verification gates passed with `rc = 0`:
- `s1_v25 fmt --check` on all 4 new `.zed` files: `0` drift.
- `s1_v25 check` on all 4 new `.zed` files, `zed/selfhost/stage1_driver/main.zed`, and `zed/selfhost/bins/zedc_host/main.zed`: `rc = 0`.
- Hygiene audit: `LOC <= 452` (`<= 500`), `OVER_110 = 0`, `MAX_FN <= 56` (`<= 80`), `PortCaps = []`, `0` banned strings or machine paths.
- Native pure-Zed static ELF64 execution of `w226_04_low_zir_peephole_rtg_tests.zed`:
  - Non-strict run: `rc = 0`
  - Strict run (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`): `rc = 0`
  - Valgrind Memcheck (`--error-exitcode=99 --leak-check=full --show-leak-kinds=all`): `0 errors from 0 contexts`, `in use at exit: 0 bytes in 0 blocks`, `rc = 0`.
