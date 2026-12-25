# REA Performance & Reverse-Projection Audit — Batch 09: Compilers, E-Graphs, Interpreters, VMs & Regex Engines

**Scope:** All 16 benchmarks in `benchmarks/c_vs_zed/` across **x86-64 (`stage2_latest` / `/tmp/stage2_v19` + `/tmp/rt_shim_v13.o` vs `gcc -std=c99 -O3 -march=native -ffp-contract=off`)**, **AArch64 (`clang --target=aarch64-linux-gnu -O3` + pure-Zed `arm64_full` IR/backend trace + cross-target replay ELF)**, and **WASI (`clang --target=wasm32-wasip1 -O3` vs `zedc build --target wasm32-wasi`, `wasm-objdump`, `wasm2wat`, `wasmtime`)**.

**Evidence Base:** 16 REA + Ghidra 12.2 (`list_procedures`, `procedure_pseudo_code`, `analyze_function`) records, 17 REA `inspect_with_objdump` disassembly records, `perf stat -e instructions:u` + `perf record`/`perf annotate` hardware PMU profiles, and `LD_PRELOAD` heap allocation probes.

---

## 1. Executive Summary & Benchmark Scorecard (x64, ARM64, WASI)

Across the 15 completing benchmarks (all 15 match C99 output bit-for-bit), Zed retires **3.73x to 38.32x** more userspace instructions than GCC `-O3` C99 (geometric mean **9.53x**), plus **1 live soundness miscompilation** (`earley_cfg` enters an infinite loop in `count_parse_forest` due to a single-line bug in `ir_opt_int_range_loops.zed:418`) and **2 live WASI runtime traps** (4 GiB linear-memory OOM from unconditional array cloning in `func 41 -> func 21 -> func 16 -> func 4`, and `i64.mul` overflow `unreachable` in `wasm_aot_interp` `func 34`).

| Benchmark | Scale | C99 x64 Insns | Zed x64 Insns | Ratio | Parity | Zed x64 Heap (1x / 8x) | Build Matrix (`C_x64/Z_x64/C_A64/C_WASI/Z_WASI`) | Top Zed x64 PMU Hotspot |
|---|---:|---:|---:|---:|:---:|---:|:---:|---|
| **`earley_cfg`** | 1 | 50,401,362 | **TMOUT (>15B/s)** | **>1000x (BUG)** | **HANG** | — | OK / OK / OK / OK / OK (OOM) | `count_nt_cell` 83.78% (called in infinite loop by miscompiled `count_parse_forest`) |
| **`regex_pikevm_dfa`** | 1 | 88,332,063 | 3,384,642,891 | **38.32x** | MATCH | 7.17 MB (1x) | OK / OK / OK / OK / FAIL* | `s1_arr_set_trie_scalar_fast` 44.35%, `s1_arr_get_checked_other` 29.37% |
| **`prolog_wam_vm`** | 1 | 87,345,556 | 1,793,668,197 | **20.54x** | MATCH | 0.23 MB (slab) | OK / OK / OK / OK / FAIL* | `s1_box_set_slow` 22.47%, `s1_arr_set_trie_scalar_fast` 11.59%, `s1_arr_get_checked_other` 11.57% |
| **`compiler_ssa_gvn_dom`** | 1 | 10,550,217 | 161,126,882 | **15.27x** | MATCH | 5.97 MB (1x) | OK / OK / OK / OK / FAIL* | `insert_phis` 13.46%, `s1_arr_set_trie_scalar_fast` 13.34%, `s1_rc_drop*` 20.2% |
| **`wasm_aot_interp`** | 1 | 17,783,952 | 260,754,441 | **14.66x** | MATCH | 0.05 MB (1x) | OK / OK / OK / OK / OK (TRAP) | `run_vm` **cold BigInt twin** 86.35% + `s1_int_*` 11.76% |
| **`spirv_vm_compute`** | 1 | 6,534,795 | 86,367,121 | **13.22x** | MATCH | — | OK / OK / OK / OK / FAIL* | `exec_invocation` 99.62% (5,804 insns, 0 `jmp*`, 303 `je/jne`) |
| **`compiler_egraph_eqsat_ac`** | 1 | 69,177,363 | 861,136,102 | **12.45x** | MATCH | **9.16 MB / 71.51 MB** | OK / OK / OK / OK / OK (OOM) | `match_sides` 20.48%, `s1_arr_get_checked_other` 17.39%, `s1_arr_set_trie_scalar_fast` 10.47%, `s1_rc_drop_trie_scalar` 6.09% |
| **`lisp_eval`** | 1 | 49,736,206 | 570,620,005 | **11.47x** | MATCH | 0.80 MB (1x) | OK / OK / OK / OK / FAIL* | `eval_step` 32.36%, `apply_k_step` 26.36%, `apply_fn` 11.92%, `run_program` 10.47% (`59.3%` tuple unboxing), `s1_rc_drop` 3.81%, `s1_box_alloc` 2.05% |
| **`prolog_unify`** | 1 | 33,344,364 | 303,832,970 | **9.11x** | MATCH | — | OK / OK / OK / OK / FAIL* | `unify` 17.93%, `deref` 16.37%, `occurs_in` 13.19%, `step_clause` 12.89% |
| **`compiler_ssa_gvn_domtree`** | 1 | 204,928,538 | 1,372,997,572 | **6.70x** | MATCH | **35.04 MB (1x)** | OK / OK / OK / OK / FAIL* | `insert_phis` 24.34%, `s1_arr_set_trie_scalar_fast` 11.39%, `s1_drop_push_child`+`s1_rc_drop_iter` 17.29% |
| **`regex_nfa`** | 1 | 88,366,451 | 577,012,506 | **6.53x** | MATCH | 0.05 MB (slab) | OK / OK / OK / OK / FAIL* | `add_state` 53.93%, `nfa_search` 40.77%, `s1_rc_drop` 2.85%, `s1_box_alloc` 1.02% |
| **`wasm_vm`** | 1 | 42,717,943 | 269,301,461 | **6.30x** | MATCH | 0.07 MB (1x) | OK / OK / OK / OK / OK (OOM) | `vm_run` 99.81% (4,169 insns, 0 `jmp*`, 424B spill frame) |
| **`compiler_regalloc_ls`** | 1 | 14,908,408 | 79,282,172 | **5.32x** | MATCH | — | OK / OK / OK / OK / FAIL* | `verify_allocs` 34.04%, `compute_liveness` 23.62%, `run_graph_color` 17.59% |
| **`bytecode_vm`** | 1 | 211,256,110 | 1,087,279,714 | **5.15x** | MATCH | 0.20 MB (1x) | OK / OK / OK / OK / FAIL* | `vm_run` 99.86% (3,424 insns, 0 `jmp*`, 323 `je/jne`) |
| **`compiler_peephole_regalloc`** | 1 | 37,086,314 | 154,105,277 | **4.16x** | MATCH | — | OK / OK / OK / OK / FAIL* | `post_ra_and_hash` 28.61%, `liveness_intervals` 14.75%, `gen_func` 10.45% |
| **`toy_compiler`** | 1 | 57,246,941 | 213,499,692 | **3.73x** | MATCH | — | OK / OK / OK / OK / **OK (PASS)** | `exec_vm` 80.98%, `s1_arr_push_rc_slow` 2.89%, `s1_arr_get_checked_other` 1.84% |

*\*`Z_WASI` build failures on the other 11 benchmarks are strict refinement-type frontend checks in `zedc` (`int[0..]` on shift amounts / `#outOfBounds` return annotations), not codegen failures. `zedc build --target aarch64-linux` rejects dynamic `.args` and on fixed-scale copies runs cross-target replay (emitting a 1,032-byte `write`/`exit` ELF stub rather than native AArch64 hot-loop machine code), so ARM64 codegen is audited directly against `clang --target=aarch64-linux-gnu -O3` binaries AND the pure-Zed `zed/backend/arm64_full/` backend source.*

---

## 2. REA Evidence Ledger (Ghidra 12.2 + `inspect-with-objdump`)

| Artifact / Symbol | Arch | Provider / Op | REA Evidence ID | Key Quantitative Observation |
|---|---|---|---|---|
| `lisp_eval_z_x64` (all procs) | x86-64 | Ghidra 12.2 `list_procedures` | `ev_2edc03caa5a3524242f93ab40f9761b85329d6294de854f595df86ca22e31d67` | Full linked binary symbol inventory |
| `lisp_eval_z_x64` `eval_step` | x86-64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_767e8f3d4aa4fae7962299e80b19e31f491131001621d0aea8c66b5f2ccffce5` | **2,422 lines** decompiled C; 10× `s1_box_alloc(2, 1)` sites, 0 `switch` |
| `lisp_eval_z_x64` `eval_step` | x86-64 | `inspect_with_objdump` | `ev_1210810dbd71b815ed19977abbfdf83a492a81970d9ca2bf654c00eb864611bc` | **6,588 insns**, 498 calls (254 `s1_int_drop`, 10 `s1_box_alloc`), 489 `je/jne`, **0 `jmp*`** |
| `lisp_eval_z_x64` `apply_k_step` | x86-64 | `inspect_with_objdump` | `ev_7cab1dc1053ab0587c926421eb0a45e6e3a84712136b1b73f6af821229f12075` | **5,645 insns**, 411 calls, 414 `je/jne`, **0 `jmp*`** |
| `lisp_eval_z_x64` `run_program` | x86-64 | `inspect_with_objdump` | `ev_8172f39b656c2904b2e505ebc6693870c9ca4fd731de85b1292681ed91bce3a5` | 947 insns; **59.32% of `run_program`** in 45-insn inline `s1_box_take_field` + `s1_rc_drop` tuple unboxing (`0x44278a..0x44285a`) |
| `lisp_eval_c_arm64.o` `run_program` | AArch64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_06e338542e1d16a4d470694023c7acf13f724ceed8825f8d32467c884a012ef6` | **688 lines** inlined evaluator + GC; zero heap tuple boxing |
| `regex_nfa_z_x64.o` (procs) | x86-64 | Ghidra 12.2 `list_procedures` | `ev_27b2e8fa683ccf0fa61836a69fe15c143456fee8f6048545829329344dc39be9` | Object symbol inventory |
| `regex_nfa_z_x64.o` `nfa_search` | x86-64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_0e9d61c95b7f55488535193c502bbac6f110a7cb1c3d384bde41c1ca7738dc1b` | **925 lines** vs C99 ARM64 212 lines (**4.4x**); unboxes `AddRes` (`0x10007`) + `s1_rc_drop` every `add_state` |
| `regex_nfa_z_x64` `add_state` / `nfa_search` | x86-64 | `inspect_with_objdump` | `ev_8cd04e6fba0409475f9dc42099f69cefa10c3d208b99ce54f8d53b33ca6f89d2` / `ev_4efb283a7e09e58bee2bf9c7885e129314462866e025a603ed977a09831d238f` | `add_state` 1,412 insns (102 calls); `nfa_search` 2,162 insns (145 calls); per-access `$0x4000` flat-bit + bounds checks unhoisted |
| `regex_nfa_c_arm64.o` `nfa_search` | AArch64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_5ad8af9cb8bfae5a9767e2daea1f8dff1c43ae7f18857bc098b07a8b77fc38be` | **212 lines**; `add_state` & `byte_matches` fully inlined, zero heap allocations |
| `compiler_egraph_eqsat_ac_z_x64.o` (procs) | x86-64 | Ghidra 12.2 `list_procedures` | `ev_85ee7086556bdfdbe4cbdae39738eab848bcb30c0465c4a1f20f0fa6510d5b02` | Object symbol inventory |
| `compiler_egraph_eqsat_ac_z_x64.o` `eg_add_node` | x86-64 | Ghidra 12.2 `analyze_function` | `ev_44852b526f8c98f04599cff2ada695374e5f160f3b46ae6ed5ffc1d5c381196e` | **1,074 lines**; L153 bumps `local_88[-2] += 1` (`rc=2`) right before L170 `local_88[-2] == 1` -> ALWAYS misses fast path -> L183 `s1_arr_set_checked_rc` -> permanent 8-way trie demotion! |
| `compiler_egraph_eqsat_ac_z_x64.o` `match_sides` | x86-64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_5076d52780b8aeb3bc84c3f088dfcdae3c3d630b00548edd91c0bd2b5fdb1bd6` | **1,048 lines**; repeated `s1_arr_get_checked` fallback on trie-demoted `cls`/`nodes` |
| `compiler_egraph_eqsat_ac_z_x64` `eg_add_node` / `match_sides` / `apply_rewrites` | x86-64 | `inspect_with_objdump` | `ev_4951978b6db4f4f0571d05a3daaa46ae01f0bcb44dea3e68b85424693c161c8f` / `ev_cfd298f0ea8c96f2ea8e406ff345070f35bd069c4ab0a27ffd9fd214c42ebab1` / `ev_d44cfa9f094064fbf877e834759b770818edd1b9cbed5e62ce4a04b41443557e` | `apply_rewrites` **11,568 insns**, 952 calls, 1,040 `je/jne`, **0 `jmp*`**; `eg_add_node` `0x40f797..0x40f825` explicit `rc=1->2` before `cmp $1, rc` |
| `compiler_egraph_eqsat_ac_c_arm64.o` `eg_rebuild` | AArch64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_5cdf27fa08767fac696b5c797c67fa406c7dbc54e06e00b2632be21b7f8016c7` | **177 lines**; flat contiguous inline struct offsets (`+0x1000`, `+0x3000`, `+0x11000`), zero allocs |
| `wasm_vm_z_x64.o` (procs) | x86-64 | Ghidra 12.2 `list_procedures` | `ev_449f00b9a368fbdb37fbe32913db64ba3a7a3f15bb602f86a087dbb59d2e9ac6` | Object symbol inventory |
| `wasm_vm_z_x64.o` `vm_run` | x86-64 | Ghidra 12.2 `analyze_function` | `ev_d234ee7198f5dcc93b45e124b50513c46e4c13cbbfaca0020fe8cd2d55dbd312` | **2,071 lines** (10.2× C99 ARM64!); 0 `switch`, repeated `(meta & 0x4008) == 0x4000 && rc == 1` |
| `wasm_vm_z_x64` `vm_run` | x86-64 | `inspect_with_objdump` | `ev_aef2d20f91e69a194d148cfd362fd64ee8123668faee5436f18e31f93e3f73b9` | **4,169 insns**, 265 calls, 283 `je/jne`, **0 `jmp*`**, 424-byte stack frame, dead load `0x40d02f` before store |
| `wasm_vm_c_arm64.o` `vm_run` | AArch64 | Ghidra 12.2 `procedure_pseudo_code` | `ev_ec55fcf26c80731407cdddacc473b3dfae63978d7dfc68fc6f8de77853c982f1` | **203 lines**; Ghidra recovers `switch(uVar12)` backed by dual `adr + ldrb + add + br` compact byte-offset jump tables + `ldp` dual loads |
| `prolog_wam_vm_z_x64.o` (procs) / `step_vm` / `step_unify` | x86-64 | Ghidra 12.2 `list_procedures` + `procedure_pseudo_code` | `ev_89f9a5b529738e94dc962fe631923058610a2203ea436c9426fce41a3fcfac62` / `ev_f49d3b2814c561e1e0fa20d164844e3f582091c836ff9a1887f0aad6a97e4332` / `ev_b760cf2415356777d4698fe3dacaed261b7e9d49563d70030beb73bb2a592dbe` | `step_vm` 230 lines; `step_unify` 1,346 lines with 20 `s1_box_set(vm, 25, ...)` calls; `step_unify` `0x4190cd` dups `vm` (`rc=2`) -> 22.47% `s1_box_set_slow` |
| `earley_cfg_z_x64` `count_nt_cell` | x86-64 | `inspect_with_objdump` | `ev_bcc2c8c042d67668a2c5356750e0f947bb9e5f605ebdf8f859afe4c6e673e7dc` | 2,082 insns; called in infinite loop (`orig = 0, -1, -2, ...`) from miscompiled `count_parse_forest` |
| `bytecode_vm` / `spirv_vm_compute` / `wasm_aot_interp` / `regex_pikevm_dfa` | x86-64 | `inspect_with_objdump` | `ev_9b9b7414a03a451ff2ea5216e4e3e1c9c7327cc35cf1f6580c32d4470c0332b1` / `ev_305e60c07390a448482978d9d9252a55af50e76000f7980d9d68e1e935379ee` / `ev_21ad8a2751ea7388ebeee0d8e9b3bcaf877d2f5464b83a56a6f3aaebcfc1fdc6` / `ev_382f701376f97dc38dd62dbcfc5a8709a5576de38ce47df233173e935a75f902` | `bytecode_vm` `vm_run` 3,424 insns (0 `jmp*`); `spirv` `exec_invocation` 5,804 insns (0 `jmp*`); `wasm_aot_interp` `run_vm` 6,743 insns (100% trapped in cold BigInt twin `>=0x4194b0`); `pike` `pa` 1,663 insns |

---

## 3. Deep Root-Cause Forensic Findings & Exact Compiler Reverse-Projections

### Finding 0 (CRITICAL SOUNDNESS BUG): `refine_iv_down` Off-by-One Range Miscompilation Deletes `while orig >= 0` -> Infinite Loop in `earley_cfg`

- **Binary Evidence (`earley_cfg_z_x64`, `count_parse_forest`):**
  In `earley_cfg.zed:331-345`, `count_parse_forest` nests `loop k { while k <= n; loop { initial .orig = k; while orig >= 0; ... orig' = orig - 1; } }`. Disassembly of `count_parse_forest` (`0x418efe..0x418f71`) shows the compiler **deleted the `orig >= 0` exit branch completely**, constant-folded outer `k` to `0`, and emitted an unconditional infinite loop:
  ```asm
  418efe: xorl   %r15d, %r15d           ; orig = 0
  418f10: xorl   %r13d, %r13d           ; nt = 0  (NO `test %r15, %r15; js exit`!)
  ...
  418f41: movq   %r15, %r8              ; passes orig = 0, -1, -2, -3, ... to count_nt_cell
  418f47: xorl   %ecx, %ecx             ; outer k hardcoded to 0!
  418f49: callq  0x416690 <count_nt_cell>
  ...
  418f6a: leaq   -0x1(%r15), %r15       ; orig = orig - 1
  418f71: jmp    0x418f10               ; UNCONDITIONAL INFINITE LOOP!
  ```
  Verified with a 10-line standalone reproducer (`repro_earley.zed`): `loop k { while k <= n; loop { initial .orig = k; while orig >= 0; ... orig' = orig - 1; } }` reproduces the exact infinite loop (`0x88: leaq -0x1(%r8), %r8; 0x8f: jmp 0x80`).
- **Exact Compiler Reverse-Projection:**
  - **[`zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:375-420`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L375-L420) (`refine_iv_down`, exact buggy line `418`):**
    ```zed
    if sc.ok && sc.ins > 0 && sc.bks > 0 {
        set_fr(st, phi, 1, min(sc.lc, if sc.dm <= 1 then 0 else 0 - sc.dm), sc.hc, 0, 0, 1)
    }
    ```
  - **Mechanism:** When `orig` is initialized from `loop k` (`sc.lc = 0`), guarded by `while orig >= 0` (`gk == 2`, `lv = 0`, `CC[#ge]`), and decremented by `1` (`sc.dm == 1`), the final iteration executes `orig = 0 - 1 = -1` and jumps back to the header PHI with `orig = -1`. Because line `418` wrote `if sc.dm <= 1 then 0 else 0 - sc.dm`, it **falsely assigns lower bound `lo(orig) = 0`** (which is only sound for strict `>` when `lv == 0` and `sc.dm == 1`, NEVER for `>=`!). Downstream `ir_opt_sccp.zed:232` / `ir_opt_int_range_guards.zed` then folds `orig >= 0` to constant `true`, prunes the inner exit and outer latch, and creates an infinite loop.
- **Concrete Fix:** Replace line 418 with exact guard-aware lower bound:
  - Let `g_lo = gi(st.lo, lv, 0)` and `strict_g = (cc == CC[#g])` (track `cc` in `find_loop_guard` at `ir_opt_int_range_loops.zed:154-168`).
  - True PHI lower bound on backedge is `(if strict_g then g_lo + 1 else g_lo) - sc.dm`. For `while orig >= 0` with `sc.dm = 1`, `lo = 0 - 1 = -1` (sound!).
- **Impact:** Fixes catastrophic hang/miscompilation on `earley_cfg` (**>1000x -> ~5x**, restores bit-exact parity).

---

### Finding 1 (TOP PERFORMANCE KILLER — 12x to 38x): False-Shared `rc == 2` Multi-Field Struct Updates Trigger Two-Strike Permanent 8-Way Trie Demotion (`s1_arr_flat_to_trie` + `s1_box_set_slow`)

This single compounded failure accounts for **77.5% of `regex_pikevm_dfa` (38.32x)**, **57.2% of `prolog_wam_vm` (20.54x)**, **44.1% of `compiler_egraph_eqsat_ac` (12.45x; 71.51 MB heap at 8x)**, **43.9% of `compiler_ssa_gvn_dom` (15.27x)**, and **35.8% of `compiler_ssa_gvn_domtree` (6.70x; 35.04 MB heap at 1x)**.

#### A. Binary & Ghidra 12.2 Evidence
1. **`compiler_egraph_eqsat_ac` (`ev_44852b52...`, `ev_4951978b...`):**
   In `eg_add_node` (`0x40f791..0x40f825`, Ghidra L152–L183):
   ```c
   // Ghidra 12.2 decompilation of eg_add_node (ev_44852b52...):
   L152: if ((local_88 != (ulong *)0x0) && (local_88[-2] + 1 != 0)) {
   L153:   local_88[-2] = local_88[-2] + 1;   // <-- rc(eg.cls) bumped 1 -> 2!
   ...
   L170: else if (((local_88[-1] & 0x4008) == 0x4000) && (local_88[-2] == 1)) { // ALWAYS FALSE!
   L183:   s1_arr_set_checked_rc(local_88, local_98, lVar12, 0x322fdf93, 0);
   ```
   Because `eg` (`EGraph { cls[3072], nodes[10240], ht[4096], st[6] }`) is reconstructed via `EGraph(cls: c1, nodes: n1, ht: ..., st: st1)` instead of `eg with { ... }`, `eg` remains live until function exit, so EVERY array field gets `rc_dup` (`rc = 2`) before `si(...)`.
2. **`prolog_wam_vm` (`ev_b760cf24...`, `ev_6c7c70fe...`):**
   `step_unify` (`0x4190cd`), `step_term` (`0x415059`), `step_ctrl` (`0x4120c9`), and `restore_cp` (`0x4102d6`) all execute `addq $1, -0x10(%rbx)` (`rc(vm) = 1 -> 2`) immediately before `s1_box_set(vm, 25, ...)`. `perf annotate` on `s1_box_set_slow` (22.47% of total instructions!) puts **72.3%** of samples inside the 25-word `memcpy` + `s1_dup_elem` loop (`rt_shim.c:2447-2449`), which in turn bumps `rc` of all 6 `Wam` arrays (`heap[2048]`, `trail[1024]`, `xreg[16]`, `env[2048]`, `cps[2048]`, `pdl[512]`) to 2.
3. **The Two-Strike Permanent Trie Trap (`rt_shim.c:4196-4210`):**
   - Strike 1 (`rc == 2` on flat array with `len > 512`): clones the entire flat buffer AND stamps `S1_ARR_AUX_SHARED_COW` (`0x400`) onto **both** old and new headers (`rt_shim.c:4205-4210`).
   - Strike 2 (`rc == 2` on next write): `len > 512 && (aux & S1_ARR_AUX_SHARED_COW) != 0` calls `s1_arr_flat_to_trie(a, elem_rc)` (`rt_shim.c:4199`), **permanently converting the flat array into a 4-to-6-level 8-way trie** with **no demotion-reversal path back to flat** even when `rc` returns to 1!
   - Thereafter, **every read** (`gi`) misses inline flat access and `s1_arr_get_checked`'s flat path (`rt_shim.c:4128`), trapping into `noinline s1_arr_get_checked_other` (`rt_shim.c:4092`) to chase 4–6 pointer levels (`s1_leaf_for_inline`); **every write** (`si`) traps into `noinline s1_arr_set_trie_scalar_fast` (`rt_shim.c:4403`), path-copying 4–6 64-byte nodes and bumping 8 child RCs per inner node.
   - In `regex_pikevm_dfa`, `dp0` (374,660 ints -> **6-level 8-way trie**) spends **44.35%** in `s1_arr_set_trie_scalar_fast` + **29.37%** in `s1_arr_get_checked_other` = **2.50 BILLION wasted instructions**!

#### B. Exact Compiler & Runtime Reverse-Projections
1. **[`zed/selfhost/stage1_driver/lower_with.zed:268-396`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_with.zed#L268-L396) (`scan_with_reads`, `try_linear_take_with`, `step_with_push`):**
   - **Line 268–271:** `scan_with_reads` returns `#unsafe` if any RHS passes `vm` to a read-only helper like `get_slot(vm, b, c)` (`prolog_wam_vm.zed:169,213`), disabling linear take for the entire `with`.
   - **Line 366–379:** `try_linear_take_with` bails out (`return #none`) whenever `has_rc == false` — i.e., whenever `vm with { heap = uw.heap, e = gi(vm.cps, b+2), ... }` (`restore_cp`, `prolog_wam_vm.zed:124`) updates an RC field whose value was computed before `with` while reading a *different* field (`vm.cps`) inside `with`! Because it falls back to sequential `step_with_push` (`lower_with.zed:450-498`), the first `s1_box_set` runs while `vm` is still live for `vm.cps`, forcing `rc_dup(vm)` -> `s1_box_set_slow`!
   - **Call-argument ordering (`prolog_wam_vm.zed:208`):** `unify(vm with { s = sa + 1 }, sa, get_slot(vm, a, b))` evaluates `vm with { ... }` *before* the pure read-only sibling arg `get_slot(vm, a, b)`, forcing `rc_dup(vm)`!
2. **[`zed/selfhost/stage1_driver/ir_opt_field_steal.zed:57-146`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_field_steal.zed#L57-L146) & [`ir_opt_field_steal_helpers.zed:78-107`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed#L78-L107) (`scan_range_steal`):**
   - `fs_can_steal` only steals a field load (`s1_box_take_field`) when `s1_rc_drop(owner)` occurs in the **same basic block** (`lo..hi` inside block `b`) with no intervening branches/loops. Multi-field struct reconstruction across branches/loops (`EGraph(cls: c1, nodes: n1, ht: ..., st: st1)` in `eg_add_node`, `eg_rebuild`, `apply_rewrites`, and `compiler_ssa_gvn_dom*`) NEVER fires field-steal!
3. **[`zed/selfhost/stage1_driver/rt_shim.c:4196-4210`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/rt_shim.c#L4196-L4210) (`s1_arr_set_checked_rc_slow`):**
   - Two-strike permanent flat-to-trie demotion at `len > 512` with **zero hysteresis** (2 transient `rc == 2` writes permanently destroy flat layout for millions of subsequent `rc == 1` writes) and **no trie-to-flat promotion** when `rc == 1` resumes.

#### C. Concrete Fix & Estimated Savings
1. **In `lower_with.zed:340-396`:** Always hoist **ALL** field reads of `orig_p` (and pure borrowed helper calls on `orig_p` after inlining `get_slot`) BEFORE emitting the first `s1_box_set` — remove the `if !has_rc { return #none }` gate at line 378 so ANY `with` that reads `base.*` evaluates all RHS reads before mutating `base`.
2. **In `ir_opt_field_steal.zed` / `ir_opt_field_steal_helpers.zed`:** Extend field stealing to **cross-block post-dominated dead owners** (when every path from `load eg.f` either drops `eg` without re-reading field `f`, or overwrites `eg` via struct reconstruction `EGraph(...)`, emit `s1_box_take_field` at the last-use branch — or rewrite `S(f1: mut(x.f1), f2: x.f2)` into `x with { f1 = mut(x.f1) }` during lowering!).
3. **In `rt_shim.c:4196-4210`:** Raise flat-to-trie CoW threshold to consecutive persistent-fork counter (e.g., `cow_streak >= 8` AND `old` still alive at drop) instead of 2 strikes, AND re-flatten (`s1_arr_trie_to_flat`) if a trie experiences `>= 64` consecutive `rc == 1` writes.
- **Estimated Savings:** **-70% to -80%** on `regex_pikevm_dfa` (38.3x -> ~7x), **-60% to -70%** on `prolog_wam_vm` (20.5x -> ~6x), **-50% to -65%** on `compiler_egraph_eqsat_ac` (12.5x -> ~4.5x, cutting 8x heap from 71.5 MB -> <5 MB), and **-40% to -55%** on `compiler_ssa_gvn_dom*`.

---

### Finding 2 (ALL 3 ARCHITECTURES): Zero Jump Tables Across x64, ARM64, and WASI (`0` vs `67` x64 `jmp*`, `0` vs `9` ARM64 `br`, `0` vs `110` WASI `br_table`)

#### A. Multi-Arch Binary Comparison
| Benchmark | C99 x64 `jmp*` | Zed x64 `jmp*` | C99 ARM64 `adr+br` | C99 WASI `br_table` | Zed WASI `br_table` | Zed Hot Dispatch Function Size |
|---|---:|---:|---:|---:|---:|---|
| `wasm_vm` | 7 | **0** | 2 (`ev_ec55fcf2...`) | 2 | **0** | `vm_run`: **4,169 x64 insns** (283 `je/jne`), **5,357B WASI** (vs 1,255B C99) |
| `bytecode_vm` | 4 | **0** | 2 | 2 | N/A | `vm_run`: **3,424 x64 insns** (323 `je/jne`) |
| `lisp_eval` | 5 | **0** | 1 | 7 | N/A | `eval_step`: **6,588 insns** (489 `je/jne`), `apply_k_step`: **5,645 insns** (414 `je/jne`) |
| `spirv_vm_compute` | 4 | **0** | 0 (`ccmp`/`csel`) | 11 | N/A | `exec_invocation`: **5,804 insns** (303 `je/jne`) |
| `compiler_egraph_eqsat_ac` | 4 | **0** | 0 | 10 | **0** | `apply_rewrites`: **11,568 insns** (1,040 `je/jne`) |
| `prolog_wam_vm` | 3 | **0** | 1 | 7 | N/A | `step_unify`: **3,274 insns** (295 `je/jne`) |
| `toy_compiler` | 8 | **0** | 2 | 16 | **0** | `exec_vm`: 80.98% of runtime |
| `regex_nfa` / `regex_pikevm_dfa` | 5 / 5 | **0 / 0** | 0 / 0 | 6 / 12 | N/A | `nfa_search`: 2,162 insns; `byte_matches` linear `cmp $0/$1/$2` |
| **Total (all 16)** | **67** | **0** | **9** | **110** | **0** | **0 jump tables emitted anywhere** |

- **ARM64 Gold Standard (`wasm_vm_c_arm64.o` `vm_run`, `ev_ec55fcf2...`):** Clang emits two **1-byte-per-entry PC-relative jump tables** (`0xffc..0x102c`) plus paired `ldp` loads:
  ```arm64
  fd4: ldp  x18, x16, [x8]            ; fetch (op, arg) in 1 load
  ff4: ldp  x17, x18, [x16, #-0x10]   ; pop (a, b) in 1 load
  ffc: adr  x1, 0x100c                ; O(1) compact byte-offset jump table!
  1000: ldrb w2, [x11, x0]
  1004: add  x1, x1, x2, lsl #2
  1008: br   x1
  ```
- **WASI Disassembly Contrast (`wasm_vm_z_wasi.wasm` `func 91` vs `wasm_vm_c_wasi.o` `func 9`):** C99 uses 2 `br_table` instructions (`1,255` bytes total), while Zed WASI emits a **17-level deeply nested `if/else` staircase** (`5,357` bytes = **4.3x bloat**) with `0` `br_table` instructions.

#### B. Exact Compiler Reverse-Projection Across All 4 Trees
1. **[`zed/selfhost/stage1_driver/lower_match.zed:55-86`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_match.zed#L55-L86) (`test_match_arm_pat`):** Lowers every `match` arm as a sequential `cmp + br_if` chain — never emits a multi-way switch terminator.
2. **[`zed/backend/x64_full/x64_switch_opt.zed:14,56-98,154-270`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/x64_switch_opt.zed#L56-L98) (`match_eq_branch`, `walk_chain`, `optimize_switch_tree_mode`):**
   - Only builds **binary-search `cmp/jl` decision trees** (`sw_build_chain_nodes`), NEVER emits an `O(1)` `.rodata` jump table despite `encode.zed:258` already supporting `OP[#jmp_reg]`!
   - `match_eq_branch:87-91` rejects any chain block containing non-`const_i64` ops (e.g., range checks like `op >= OP_ADD && op <= OP_EQ` in `wasm_vm.zed:113`, or RC/BigInt guards in `eval_step`), so even binary search fails to fire on `wasm_vm`, `lisp_eval`, `apply_rewrites`, and `bytecode_vm`!
3. **[`zed/backend/arm64_full/ir.zed:283`](file:///home/luke/Work/zed-impl/zed/backend/arm64_full/ir.zed#L283) & [`arm64_full/lower_ctrl.zed:266-310`](file:///home/luke/Work/zed-impl/zed/backend/arm64_full/lower_ctrl.zed#L266-L310) (`build_rodata`):**
   - `arm64_full` **already has `IR_OP[#switch]` + `.rodata` jump tables**, but `stage1_driver` never emits `IR_OP[#switch]` into it!
   - Furthermore, `build_rodata:297` writes **8-byte `push_u64` offsets** per entry (8x larger `.rodata` cache footprint than Clang's 1-byte `ldrb` / 2-byte `ldrh` scaled-by-4 table!).
4. **[`zed/backend/wasm_full/lower_ops.zed:143-159`](file:///home/luke/Work/zed-impl/zed/backend/wasm_full/lower_ops.zed#L143-L159) (`lower_ctrl_op #brTable`) & [`wasm_full/lower_ir.zed:45`](file:///home/luke/Work/zed-impl/zed/backend/wasm_full/lower_ir.zed#L45):**
   - `wasm_full` **already supports `ZIR_OP[#brTable]`**, yet the WASI frontend/lowering (`zedc`) emits `0` `br_table` instructions across all 5 compiled `.wasm` benchmarks.

#### C. Concrete Fix & Estimated Savings
- Add a first-class **`IR[#switch]`** terminator in `x64_full/ir.zed` (matching `arm64_full/ir.zed:283`), detect dense integer `if/else if` & `match` chains (including contiguous sub-ranges like `1..=12`) in `x64_switch_opt.zed` (density `>= 50%`, `K >= 4`):
  - **x64:** Emit bounds check `sub lo, %reg; cmp span, %reg; ja default` + PC-relative 32-bit `.rodata` jump table `lea tbl(%rip), %r10; movslq (%r10,%reg,4), %r11; add %r10, %r11; jmp *%r11` (using existing `OP[#jmp_reg]`).
  - **ARM64:** Wire `IR[#switch]` -> `arm64_full` `IR_OP[#switch]` and compact `build_rodata:297` to 1-byte (`ldrb` + `lsl #2`) when max span `< 1024B` or 2-byte (`ldrh` + `lsl #2`) otherwise.
  - **WASI:** Lower dense `IR[#switch]` directly to `ZIR_OP[#brTable]` (`wasm_full/lower_ops.zed:143`).
- **Estimated Savings:** **-30% to -45%** instructions + massive branch-mispredict reduction on `wasm_vm`, `bytecode_vm`, `spirv_vm_compute`, `lisp_eval`, `prolog_wam_vm`, `toy_compiler`, and `compiler_egraph_eqsat_ac` (`apply_rewrites`).

---

### Finding 3: Unconditional Heap Boxing of Small Return Tuples & Structs (`s1_box_alloc` + 45-Insn Inline Unboxing + `s1_rc_drop`)

- **Binary & Ghidra 12.2 Evidence:**
  1. **`lisp_eval` (`ev_767e8f3d...`, `ev_8172f39b...`):**
     Every interpreter step calls `eval_step(m) -> ([int], int)` or `apply_k_step(m) -> ([int], int)`. Ghidra shows **10 separate `s1_box_alloc(2, 1)` calls** in `eval_step` alone (`ev_767e8f3d...` L96, L134...). Back in `run_program` (`0x44278a..0x44285a`), **59.32% of `run_program`'s total instructions** are spent on a **45-instruction unboxing sequence** (which even contains a verbatim duplicate block at `0x4427f7..0x442829`!) just to steal field 0 (`m`) and drop the 2-word tuple box via `s1_rc_drop` (`3.81%` + `s1_box_alloc` `2.05%` across the program)!
  2. **`regex_nfa` (`ev_0e9d61c9...`, `ev_4efb283a...`):**
     `add_state` returns 3-word `AddRes { buf: [int], llen: int, vis: int }`. On every epsilon transition, `add_state` heap-allocates `AddRes` via `s1_box_alloc(3, 1)` (`1.02%`) and `nfa_search` (`0x415358` = `5.57%`, `0x415ab3` = `2.36%`; Ghidra L171–L188) runs the 26-instruction `0x10007` field-steal unpack + `s1_rc_drop` (`2.85%`)!
- **Exact Compiler Reverse-Projection:**
  - **[`zed/selfhost/stage1_driver/lower_ret.zed:191-196`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_ret.zed#L191-L196) (`emit_fn_return_em`):**
    ```zed
    #tuple(_) -> match coerce_and_box_word(ro.mod_env, em_u, uval, ro.ret_type) {
        (em1, ptr) -> Emit(b: irb_emit_ret_checked(em1.b, ptr, ro.wipe_vregs), exts: em1.exts),
    }
    ```
    **Unconditionally heap-boxes EVERY tuple return**, even though `irb_emit_ret_word_checked` (returning 2 words in `(%rax, %rdx)` on x64!) already exists 43 lines earlier at **`lower_ret.zed:148`**!
  - **[`zed/selfhost/stage1_driver/lower_ret.zed:133-155`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_ret.zed#L133-L155) (`emit_struct_return_em`):**
    Only scalarizes returns when `s1_struct_is_scalarized(sl) && sl.fields.len <= 2` (which rejects BOTH any struct with an RC field like `AddRes.buf` AND any 3-word struct like `AddRes` or `([int], int, int)`!).
  - **ARM64 & WASI Impact:** AAPCS64 supports 8-register returns (`x0..x7`, 64 bytes!) and WebAssembly multi-value natively supports `(result i64 i64 i64)` with zero memory traffic, yet `lower_ret.zed` forces heap boxing before backends even see the function signature.
- **Concrete Fix & Estimated Savings:**
  1. Unbox all 2-element tuples `(T0, T1)` (including RC-containing `([int], int)`) into `IR_RET_WORD` (`%rax, %rdx` on x64; `x0, x1` on ARM64; `(result i64 i64)` on Wasm).
  2. Support caller-allocated stack `sret` / multi-register returns for 3–4 word structs/tuples (`AddRes`, `MatchRes`, `([int], int, int)`), transferring RC ownership directly without heap `s1_box_alloc`/`s1_rc_drop`.
- **Estimated Savings:** **-25% to -35%** on `lisp_eval` (eliminates 100% of hot `s1_box_alloc`/`s1_rc_drop` and 59% of `run_program`), **-18% to -25%** on `regex_nfa` & `regex_pikevm_dfa` (`pa`), and **-10% to -15%** on `compiler_egraph_eqsat_ac` (`canon_ab`, `ht_probe`, `eg_add_node`).

---

### Finding 4: Per-Access Flat/Null/RC Array Guards + Dead Load Before Store + 9-GPR Linear-Scan Spill Storm in VM Loops (`wasm_vm`, `bytecode_vm`, `spirv_vm_compute`, `regex_nfa`)

`wasm_vm` (`99.81%` in `vm_run`, **6.30x** vs C99), `bytecode_vm` (`99.86%` in `vm_run`, **5.15x**), and `spirv_vm_compute` (`99.62%` in `exec_invocation`, **13.22x**) make **ZERO** `rt_shim` calls in their hot loops — the entire 5x–13x slowdown is pure intra-loop codegen waste!

- **Binary & `perf annotate` Evidence (`wasm_vm_z_x64` `vm_run`, `ev_aef2d20f...`, `ev_d234ee71...`):**
  1. **Un-hoisted 12-instruction flat/null/RC guard on EVERY array read/write (`0x40cfe8..0x40d035`):** Even for `st = make_zeros(256)` created inside `vm_run` and never escaping, every single `OP_CONST`, `OP_ADD`, `OP_LOAD_LOCAL`, `OP_STORE_LOCAL` re-executes: `mov (%r13), %rdi; cmp; test %r13, %r13; mov -0x8(%r13), %rdi; and $0x4008; cmp $0x4000; mov -0x10(%r13), %rdi; cmp $1; mov 0x10(%r13), %rdi`!
  2. **Dead memory load before every scalar `int` array store (`0x40d02f`):**
     ```asm
     40d02b: leaq (%rdi,%rbx,8), %rdi
     40d02f: movq (%rdi), %r8          ; <-- DEAD LOAD OF OLD ELEMENT!
     40d032: movq %r13, %r8            ; <-- IMMEDIATELY OVERWRITTEN!
     40d035: movq %rax, (%rdi)
     ```
     Repeated at every `si()` site across all 16 benchmarks (including `count_nt_cell:416bd2` and `eg_add_node:40f891`)!
  3. **Severe register spilling (424-byte stack frame `-0x1a8(%rbp)`):** `vm_run` spills `halted` (`-0x120`), `arg` (`-0x128`), `insns` (`-0x118`/`-0x130`), `sp-2` (`-0x138`/`-0x1a0`), `code` metadata (`-0x98..-0xa8`), and loop PHIs (`-0x188..-0x1a8`) on **every single VM instruction** (`perf annotate`: >15% of `vm_run` is stack reloads/spills!).
- **Exact Compiler Reverse-Projections:**
  1. **[`zed/selfhost/stage1_driver/lower_arr_fast.zed:464-467`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_arr_fast.zed#L464-L467) (`emit_fast_flat_arr_set`):**
     Always emits `(b25o, old_w) = irb_load_i64(b25, elem_addr, 0)` before `irb_store_i64` solely to feed `emit_int_rc_guard("s1_int_drop", old_w)`. When `ir_opt_bigint_elim` deletes `s1_int_drop`, `ir_opt_sccp_eval.zed:137` (`sccp_is_dce_pure`) refuses to DCE dead `IR[#load_i64]` instructions — leaving a dead memory read before every array write in the entire compiler!
  2. **[`zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed:164-247`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed#L164-L247) (`match_site_at`, `safe_loop`):**
     `optimize_arr_uniq_fn` fails to hoist `st`/`cst`/`loc`/`mem` in `vm_run` (and `buf` in `add_state`) because `match_site_at` requires strict single-predecessor diamond block shapes (`solo(f, bn) && solo(f, fs)`) broken by `if i >= 0 && i < a.len { a.set(i, v) } else { a }` (`set_i` wrapper) and multi-site loop PHIs, and `safe_loop` rejects loops with cold-path `s1_arr_set_checked_rc` / `s1_arr_get_checked` calls across different branches!
  3. **[`zed/backend/x64_full/regalloc.zed:24`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/regalloc.zed#L24) (`GPR_POOL_REG`):**
     Only **9 physical GPRs** are allocatable (`rbx, r12..r15` = 5 callee-saved; `rdi, rsi, r8, r9` = 4 caller-saved). Five x86-64 registers (**`rax, rcx, rdx, r10, r11`** = 36% of x64's GPR file!) are permanently excluded from allocation! By contrast, [`zed/backend/arm64_full/regalloc.zed:3`](file:///home/luke/Work/zed-impl/zed/backend/arm64_full/regalloc.zed#L3) exposes **17 GPRs** (`x19..x28`, `x9..x15`). In any VM loop with `>= 6` loop-carried state variables (`st, sp, cst, csp, loc, fp, mem, pc, insns, halted`), cold calls force everything into the 5 callee-saved registers and spill the rest to `-0x108(%rbp)..-0x1a8(%rbp)`!
- **Concrete Fix & Estimated Savings:**
  1. Delete unused `IR[#load_i64]` when `old_w` has 0 uses after `ir_opt_bigint_elim` (or mark `old_w` removable in `ir_opt_bigint_elim_rewrite.zed`).
  2. In `ir_opt_arr_uniq_helpers.zed`, recognize loop-local freshly allocated arrays (`make_zeros` / `for _ in 0..<N { 0 }`) as provably `non-null, flat, non-RC, rc == 1` across the entire loop, hoisting `data_p` and `len` into preheader registers (eliminating 10–12 insns per read/write AND eliminating the cold `s1_arr_*` calls that inflate live ranges and destroy register allocation!).
  3. Expand `x64_full/regalloc.zed:24` to allocate `rcx`, `rdx`, `rax` (with fixed-register constraints only around `div`/`shift`/`call`) + split cold slow-path calls out of hot register pressure (`IR_COLD_CALL` shrink-wrapped save/restore).
- **Estimated Savings:** **-45% to -60%** on `wasm_vm`, `bytecode_vm`, `spirv_vm_compute`, `regex_nfa` (`add_state`), and `toy_compiler`.

---

### Finding 5: Whole-Function BigInt Twin Trap (`wasm_aot_interp` 14.66x) & 2.5x Code Bloat

- **Binary & `perf annotate` Evidence (`wasm_aot_interp_z_x64` `run_vm`, `ev_21ad8a27...`):**
  - `run_vm` is **6,743 instructions** (fast copy `0x415ac0..0x4194af`, cold BigInt twin `0x4194b0+`).
  - **`perf annotate` proves 100.0% of hot samples in `run_vm` (`86.35%` of total execution) execute at `>= 0x419ccc` — INSIDE THE COLD BIGINT TWIN**, accompanied by `s1_int_drop` (`4.03%`), `s1_int_cmp_slow` (`3.05%`), `s1_int_add_slow` (`2.01%`), `s1_int_sub_slow` (`1.54%`), `s1_int_dup` (`0.82%`), `s1_int_bitand` (`0.31%`)!
  - **Root Trigger:** In `wasm_aot_interp.zed:106`, `op == 10 { u32(a * b) }` multiplies two 32-bit unsigned ints (`a, b <= 2^32 - 1`), so `a * b` occasionally exceeds signed `i64::MAX` (`2^63 - 1`), triggering `jo -> cold_twin`. Even though `u32(...) = bitAnd(..., 0xffffffff)` immediately discards the upper bits and frees the transient BigInt (`g_s1_bigint_active` returns to `0` at `rt_shim.c:296`), the cold twin has **ZERO back-transition edge back to the fast i64 loop** — trapping `run_vm` in the 14.66x-slower BigInt loop for all remaining millions of VM opcodes!
  - Across ALL 16 benchmarks, whole-function BigInt twin cloning inflates `.text` by **2x–3x** (`apply_rewrites` 11,568 insns, `eval_step` 6,588 insns, `vm_run` 4,169 insns), hurting i-cache and branch predictor footprint.
- **Exact Compiler Reverse-Projection:**
  - **[`zed/backend/x64_full/x64_v3_fastrem_clever_ext.zed:204-218`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/x64_v3_fastrem_clever_ext.zed#L204-L218) + [`x64_full/lower.zed:249,398`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/lower.zed#L249) + [`x64_full/lower_clever.zed:397-462`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/lower_clever.zed#L397-L462):** Emits a full-function slow twin with one-way fast->cold jumps and NO cold->fast re-entry on loop backedges when `g_s1_bigint_active == 0`.
  - **[`zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed):** Fails to recognize modular masked `bitAnd(a * b, 0xffffffff)` / `bitAnd(shl(a, s), 0xffffffff)` where the result is immediately masked to `<= 32` bits and thus **never needs BigInt overflow checking at all** (hardware wrapping 64-bit `imul` / `shl` followed by `& 0xffffffff` is mathematically bit-identical to arbitrary-precision `int` for all `a, b >= 0`!).
  - **WASI Consequence (`wasm_aot_interp_z_wasi.wasm` `func 34`):** On WASI, `func 34` (checked `i64.mul`: `mul; div_s; ne -> unreachable`) has **no BigInt fallback** and **traps/crashes immediately** on the first `u32(a * b)` overflow!
- **Concrete Fix & Estimated Savings:**
  1. Add a **masked-modular arithmetic rewrite** in `ir_opt_bigint_elim`: when `bitAnd(op(a, b), M)` masks to `M <= 0xffffffff` (or any `(1 << k) - 1` with `k <= 62`) and `op in {add, sub, mul, shl}` with non-BigInt operands, strip `IR_INT_CHECKED` completely (sound on x64, ARM64, AND fixes the WASI `func 34` crash!).
  2. Add a `g_s1_bigint_active == 0` re-entry check on cold-twin loop headers (or use per-site out-of-line slow stubs instead of whole-function duplication for functions `> 300` IR ops).
- **Estimated Savings:** **-85% to -90%** on `wasm_aot_interp` (14.66x -> ~2.0x), **-50%** `.text` code size across all 16 benchmarks, and **fixes the WASI crash** in `wasm_aot_interp`.

---

### Finding 6 (CRITICAL WASI ARCHITECTURE FAILURE): Pure-Zed WASI `array.set` Unconditionally Clones Arrays via Non-Freeing Bump Allocator -> 4 GiB OOM `unreachable` Trap

- **Binary & Runtime Evidence (`wasmtime` + `wasm2wat` on all 5 compiled Zed WASI `.wasm` modules):**
  - `compiler_egraph_eqsat_ac_z_wasi.wasm`, `earley_cfg_z_wasi.wasm`, and `wasm_vm_z_wasi.wasm` ALL crash with **`wasm trap: wasm unreachable instruction executed`** at the exact same call stack (`func 41 -> func 21 -> func 16 -> func 4`):
    ```wat
    ;; func 41 (array.set) in compiler_egraph_eqsat_ac_z_wasi.wasm & wasm_vm_z_wasi.wasm:
    (func (;41;) (param i64 i64 i64) (result i64)
      ...
      local.get 0; i64.const 0; local.get 0; call 8; i64.extend_i32_u; i32.const 8
      call 21               ;; <-- UNCONDITIONAL FULL-ARRAY CLONE (slice 0..len + memory.copy)!
      local.tee 3
      local.get 1; i32.wrap_i64; call 19
      local.get 2; i64.store
      local.get 3)
    ```
    And `func 4` (linear-memory allocator) is a **pure monotonic bump pointer** (`global.get 0`, align 16, `memory.grow`, never frees), trapping `if ptr > 4294967280 { unreachable }` once repeated `O(N)` array clones exhaust the entire 4 GiB Wasm32 address space!
  - Only `toy_compiler_z_wasi.wasm` (whose arrays are tiny) completes under `wasmtime`; `wasm_aot_interp_z_wasi.wasm` hits `func 34`'s checked-mul `unreachable`.
- **Reverse-Projection (`zed/backend/wasm_full/` + `zedc` WASI emitter):**
  - `zed/backend/wasm_full/` already defines WasmGC mutable arrays (`wasmgc.zed:251` `emit_array_set`) and linear-memory loads/stores (`lower_ops.zed:113`), plus `br_table` (`lower_ops.zed:143`) and BigInt imports (`lower_bigint.zed:17-95`).
  - The current `zedc build --target wasm32-wasi` linear-memory runtime lacks Perceus `rc == 1` header words on arrays (`func 16` only stores `[len, 0]`, 8-byte header, zero RC word!), lacks a free-list/slab allocator (only monotonic `global 0` bump), and lacks `s1_int_*_slow` BigInt imports (emitting `unreachable` on `i64.mul` overflow in `func 34`).
- **Concrete Fix:** Add an 8-byte RC word to WASI linear-memory array headers (in-place `i64.store` when `rc == 1`), wire power-of-two slab free lists (mirroring `rt_shim.c`), wire `wasm_full/lower_bigint.zed` imports (or masked-u32 wrapping), and wire `ZIR_OP[#brTable]` for dense switches.
- **Estimated Savings:** Turns 4/5 WASI crashes into working binaries and reduces WASI array-update complexity from **`O(N^2)` time + `O(N^2)` leaked memory** to **`O(1)` time + `O(1)` memory**.

---

## 4. Prioritized Top-5 Cross-Arch Action Plan

| Priority | Fix | Exact Files & Functions | Targets Fixed | Benchmarks Impacted | Est. Speedup |
|---:|---|---|---|---|---|
| **P0 (Bug)** | Fix off-by-one `refine_iv_down` lower bound (`(strict ? lv+1 : lv) - sc.dm` instead of `sc.dm <= 1 ? 0 : -sc.dm`) | [`ir_opt_int_range_loops.zed:375-420`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed#L375-L420) (`refine_iv_down`, line 418) | x64, ARM64, WASI | `earley_cfg` (+ any downward `>= 0` nested loop) | Fixes **infinite loop** (>1000x -> ~5x) |
| **P1 (RC/Trie)** | Eliminate false-shared `rc == 2` COW + 2-strike trie demotion: hoist ALL `with` field reads before first `box_set`, enable cross-block field-steal / `S(...) -> with`, add hysteresis + re-flattening in `rt_shim.c` | [`lower_with.zed:268-396`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_with.zed#L268-L396), [`ir_opt_field_steal_helpers.zed:78-107`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed#L78-L107), [`rt_shim.c:4196-4210`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/rt_shim.c#L4196-L4210), WASI `func 41`/`func 4` | x64, ARM64, **WASI** | `regex_pikevm_dfa` (38.3x), `prolog_wam_vm` (20.5x), `compiler_ssa_gvn_dom*` (15.3x/6.7x), `compiler_egraph_eqsat_ac` (12.5x, 71.5 MB) + fixes 3 WASI OOMs | **2.5x–5.5x** faster; **-90% heap** |
| **P2 (Dispatch)** | Emit `O(1)` jump tables across all 3 ISAs: add `IR[#switch]` to `x64_full` + `stage1_driver`, lower dense/range-split chains to `jmpq *tbl(,%r,4)` (x64), compact `ldrb`/`ldrh`+`br` (ARM64), and `br_table` (WASI) | [`lower_match.zed:55-86`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_match.zed#L55-L86), [`x64_switch_opt.zed:56-270`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/x64_switch_opt.zed#L56-L270), [`arm64_full/lower_ctrl.zed:266-310`](file:///home/luke/Work/zed-impl/zed/backend/arm64_full/lower_ctrl.zed#L266-L310), [`wasm_full/lower_ops.zed:143-159`](file:///home/luke/Work/zed-impl/zed/backend/wasm_full/lower_ops.zed#L143-L159) | x64, ARM64, WASI | `wasm_vm`, `bytecode_vm`, `spirv_vm_compute`, `lisp_eval`, `prolog_wam_vm`, `toy_compiler`, `egraph` | **1.4x–1.8x** faster; **-30%–50%** hot branches |
| **P3 (ABI/Loop)** | Unbox 2-word tuple returns (`([int], int)` -> `%rax,%rdx` / `x0,x1` / Wasm multi-value) + 3–4 word `sret` structs (`AddRes`), DCE dead `old_w` array-store loads, hoist local-array uniqueness, expand x64 `GPR_POOL_REG` from 9 -> 12+ | [`lower_ret.zed:133-196`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_ret.zed#L133-L196), [`lower_arr_fast.zed:464-467`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/lower_arr_fast.zed#L464-L467), [`ir_opt_arr_uniq_helpers.zed:164-247`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed#L164-L247), [`x64_full/regalloc.zed:24`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/regalloc.zed#L24) | x64, ARM64, WASI | `lisp_eval` (11.5x), `regex_nfa` (6.5x), `wasm_vm` (6.3x), `bytecode_vm` (5.2x), `spirv_vm_compute` (13.2x) | **1.5x–2.2x** faster |
| **P4 (BigInt)** | Strip `IR_INT_CHECKED` on modular masked `bitAnd(a * b, 0xffffffff)` / `shl` ops AND add cold->fast loop-header re-entry (or out-of-line slow stubs instead of whole-function twin) | [`ir_opt_bigint_elim.zed`](file:///home/luke/Work/zed-impl/zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed), [`x64_v3_fastrem_clever_ext.zed:204-218`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/x64_v3_fastrem_clever_ext.zed#L204-L218), [`x64_full/lower.zed:249,398`](file:///home/luke/Work/zed-impl/zed/backend/x64_full/lower.zed#L249), WASI `func 34` | x64, ARM64, WASI | `wasm_aot_interp` (14.7x + WASI trap), plus **-50% `.text` size** across all 16 benchmarks | **6x–7x** on `wasm_aot_interp`; fixes WASI crash |
