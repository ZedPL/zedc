# Wave 224 Audit (w224_18): Number-Theory, Primality, BigInt RC, and Exact `rat` Benchmark Parity & IR Audit

- **Task ID**: `w224_18_bench_audit_num_prime_bigint`
- **Compiler Audited**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`)
- **Compiler Repository (`ZedPL/zedc`)**: `origin/main` (`27b4072`)
- **Benchmark Repository (`ZedPL/zed-benchmarks`)**: `origin/main` (`c026069`)
- **C11 Baseline Compiler**: `gcc -O3 -march=native -flto -ffp-contract=off -std=c11 -lm`
- **Method**: Audited every number-theory, primality, BigInt factorial/Fibonacci, and exact `rat` benchmark across `ZedPL/zed-benchmarks` (and cross-checked the two in-repo Miller-Rabin / Pollard-Rho C-vs-Zed benchmarks in `ZedPL/zedc/benchmarks/c_vs_zed/`). Ran `s1_v25 check` and `s1_v25 emit-obj` on all 5 targets, compiled and ran all 5 C11 `-O3` baselines, disassembled emitted ELF64 objects with `objdump -dr`, separated fast-path (`g_s1_bigint_active == 0`), cold `jo`/reserved-tag stubs (`0x5a45444249000000`), and slow-path (`g_s1_bigint_active != 0`) clones, and mapped every finding to exact file and line numbers in `zed/selfhost/stage1_driver/` and `zed/backend/x64_full/`.

## Executive Summary

| Gate / Category | Result | Key Findings |
|---|---|---|
| `s1_v25 check` & `emit-obj` | **5 / 5 PASS** | Zero front-end or Low-ZIR codegen failures across all 5 audited benchmarks (`7,360` B to `133,360` B ELF64 objects). |
| Corpus Coverage (`ZedPL/zed-benchmarks`) | **3 PRESENT, 3 ABSENT** | `bigint_exact_math`, `lang_suite/exact_bigint_rat`, and `bddicken_fibonacci` exist in `ZedPL/zed-benchmarks`. **Sieve of Eratosthenes**, **Miller-Rabin**, and **pidigits** are absent in `ZedPL/zed-benchmarks` (two Miller-Rabin/Pollard-Rho benchmarks live in `ZedPL/zedc/benchmarks/c_vs_zed/coreutils_factor_{pollard_rho,trial_pollard}`). |
| BigInt `g_s1_bigint_active` Sticky Poisoning | **P1 SYSTEMIC** | In `bigint_exact_math`, keeping `total` (~467-bit BigInt) alive across batches `s = 1..1999` keeps `g_s1_bigint_active != 0` for **99.95%** of runtime, forcing bounded `U30`/`U54`/`U60` functions (`highest_bit`, `gcd_u54`, `fib_2m::small`, `factorial_sum_scaled`, `exact_binom::fast`) onto their `s1_int_*_slow` + `s1_int_drop`/`s1_int_dup` clones (`81` `s1_int_drop` in `exact_binom`, `32` in `fib_2m`, `14` in `factorial_sum_scaled`). |
| Exact `rat` LICM & SCCP Parity | **P1 MISS (3.518x vs C11)** | In `lang_suite/exact_bigint_rat`, `gcc -O3` constant-folds `rat_step_bonus(i)` completely to `(i & 1) == 0 ? 19 : 11`, whereas `s1_v25` executes **18 `s1_rat_from_str`**, **5 `s1_rat_cmp`**, **4 `s1_rat_div`**, **3 `s1_rat_add`**, **1 `s1_rat_mul`**, and **26 `s1_rc_drop`** per iteration (`36` `s1_rat_from_str` / `52` `s1_rc_drop` across fast+slow clones) because `ir_opt_sccp.zed` does not fold `s1_rat_cmp` on constants. |
| Auto-Memoization & BigInt Guards (`bddicken_fibonacci`) | **P2 PARITY + RC** | `optimize_rec_dp_fn` (`ir_opt_pipeline.zed:406`) turns naive recursive `fibonacci(37)` into `O(N)` via `s1_memo1_*` (`0.014x` vs non-memoized C11), but `ir_opt_bigint_elim.zed` treats `s1_memo1_*` as opaque, leaving **5 `g_s1_bigint_active` guards** and **5 `s1_int_drop`** on bounded `n: int[0..=47]`. |
| Miller-Rabin / Pollard-Rho (`coreutils_factor_*`) | **P1/P2 IR** | `coreutils_factor_trial_pollard` (52-bit Montgomery) emits **124 reserved-tag checks** (`0x5a45444249000000`) in `brent_try_mont` and **34–38** in `mont_pow`/`mr_witness_pass`/`is_prime_52` because `ir_opt_bigint_elim*.zed` lacks `s1_int_shr` range rules; `is_prime_52` also heap-boxes `MontCtx` (`s1_box_alloc` + `s1_rc_drop`) with a redundant post-`s1_box_alloc` `g_s1_bigint_active` check (`x64_v3_fastrem_clever_ext.zed:205-210`). |

## 1. Audited Benchmark Inventory & Compile Matrix

| # | Workload Category | Benchmark & Source Path | `s1_v25 check` | `s1_v25 emit-obj` | C11 `-O3` Baseline Status | Primary Audit Finding |
|---|---|---|---|---|---|---|
| 1 | BigInt Fib / Factorial / Binom | `ZedPL/zed-benchmarks`: `benchmarks/bigint_exact_math/zed/main.zed` (`c/main.c`) | PASS (`14` fns, `1,037` insts) | PASS (`44,584` B) | PASS (`steps=16 digits=140 total=760714...5547`) | **P1**: `g_s1_bigint_active` poisons all `U30`/`U54`/`U60` fast paths on batches `s = 1..1999`; C11 vs Zed algorithmic asymmetry. |
| 2 | Exact `BigInt` + Exact `rat` | `ZedPL/zed-benchmarks`: `benchmarks/lang_suite/exact_bigint_rat/exact_bigint_rat.zed` (`exact_bigint_rat.c`) | PASS (`7` fns, `406` insts) | PASS (`37,240` B) | PASS (`534479510`; `3.518x` wall, `5.613x` insts vs C11) | **P1**: `36` `s1_rat_from_str` + `52` `s1_rc_drop` for constant `rat_step_bonus`; `mat2_mul` heap-boxes `Mat2` vs C11 stack `BigUint[16]`. |
| 3 | Recursive Fibonacci | `ZedPL/zed-benchmarks`: `benchmarks/bddicken_fibonacci/zed/main.zed` (`c/main.c`) | PASS (`5` fns, `192` insts) | PASS (`7,360` B) | PASS (`24157817`; `0.014x` wall vs C11) | **P2**: Auto-memoized `O(N)` vs C11 `O(2^N)`; `5` `g_s1_bigint_active` checks + `s1_int_drop` due to opaque `s1_memo1_*`. |
| 4 | Miller-Rabin + Pollard-Rho (64-bit) | `ZedPL/zedc`: `benchmarks/c_vs_zed/coreutils_factor_pollard_rho/coreutils_factor_pollard_rho.zed` (`.c`) | PASS (`33` fns, `2,630` insts) | PASS (`86,520` B) | PASS (`checksum=c08ff1dfad7efac4`) | **P2**: `7–17` reserved-tag checks in `mul_mod`/`is_prime`/`brent_try`; checked array ops in `factor_worklist`/`sort_factors`. |
| 5 | Miller-Rabin + Pollard-Rho (52-bit Mont.) | `ZedPL/zedc`: `benchmarks/c_vs_zed/coreutils_factor_trial_pollard/coreutils_factor_trial_pollard.zed` (`.c`) | PASS (`34` fns, `1,994` insts) | PASS (`133,360` B) | PASS (`checksum=19cf3d10aeffc35a`) | **P1**: `124` reserved-tag checks in `brent_try_mont`; `s1_box_alloc` + redundant post-alloc `g_s1_bigint_active` in `is_prime_52`. |
| 6 | Sieve of Eratosthenes | *Absent in `ZedPL/zed-benchmarks` (`c026069`) and `ZedPL/zedc/benchmarks/c_vs_zed/`* | — | — | — | **P2 (Coverage Gap)**: Add segmented bit-sieve benchmark with C11 `-O3` baseline. |
| 7 | Pidigits (Spigot `BigInt` $\pi$) | *Absent in `ZedPL/zed-benchmarks` (`c026069`) and `ZedPL/zedc/benchmarks/c_vs_zed/`* | — | — | — | **P2 (Coverage Gap)**: Add unbounded-`BigInt` spigot `pidigits` benchmark with GMP/C11 baseline. |
| 8 | Miller-Rabin (`ZedPL/zed-benchmarks`) | *Absent in `ZedPL/zed-benchmarks` (`c026069`)* | — | — | — | **P2 (Coverage Gap)**: Port deterministic 7-base Miller-Rabin from `zedc/benchmarks/c_vs_zed/coreutils_factor_*` into `ZedPL/zed-benchmarks`. |

## 2. Detailed Parity, BigInt RC, and IR Findings

### Finding P1-1: Global `g_s1_bigint_active` Sticky Poisoning Disables Bounded `U30`/`U54`/`U60` Fast Paths in `bigint_exact_math`

- **Severity**: **P1 (Systemic BigInt RC & Slow-Path Deoptimization)**
- **Affected Files**:
  - `ZedPL/zed-benchmarks`: `benchmarks/bigint_exact_math/zed/main.zed:9-15` (`U30`, `U54`, `U60`), `:99-110` (`gcd_u54`), `:113-120` (`highest_bit`), `:123-167` (`fib_2m`), `:170-192` (`factorial_sum_scaled`), `:195-242` (`exact_binom`), `:245-258` (`run_batches`).
  - `ZedPL/zedc`: `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed:465-482` (`ws_free`), `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:315-335` (`workspace_is_bigint_free_with_sigs`), `zed/backend/x64_full/x64_v3_fastrem_clever_ext.zed:224-255` (`x64_v3_bi_clone_eligible`).
- **Measured x86-64 Disassembly (`s1_v25 emit-obj`)**:

| Function (`bigint_exact_math`) | Insns | `g_s1_bigint_active` Guards | Clone Split | Reserved-Tag Checks (`0x5a45444249000000`) | Slow-Clone Calls Executed When `g_s1_bigint_active != 0` |
|---|---:|---:|---|---:|---|
| `highest_bit` (`main.zed:113`) | 62 | 1 (`0x1a28`) | `0x1a71` | 0 | `s1_int_shr:1`, `s1_int_cmp_slow:1`, `s1_int_drop:1` (in loop `0x1a80..0x1af0`) |
| `gcd_u54` (`main.zed:99`) | 168 | 2 (`0x17e9`) | `0x188e` | 1 | `s1_int_drop:5`, `s1_int_cmp_slow:3`, `s1_int_add_slow:1`, `s1_int_dup:1`, `s1_int_mod_slow:1` |
| `fib_2m` (`main.zed:123`) | 976 | 1 | `0x208f` | 26 | `s1_int_drop:32`, `s1_int_mul_slow:16`, `s1_int_cmp_slow:6`, `s1_int_add_slow:6`, `s1_int_sub_slow:4`, `s1_int_dup:1` |
| `factorial_sum_scaled` (`main.zed:170`) | 328 | 1 | `0x2bbe` | 7 | `s1_int_drop:14`, `s1_int_mul_slow:4`, `s1_int_cmp_slow:3`, `s1_int_add_slow:3` |
| `exact_binom` (`main.zed:195`) | 2,141 | 13 | `0x3a9b` | 37 | `s1_int_drop:81`, `s1_int_cmp_slow:32`, `s1_int_mul_slow:16`, `s1_int_dup:16`, `s1_int_add_slow:12`, `s1_int_sub_slow:9`, `s1_int_div_slow:9`, `s1_int_mod_slow:3` |
| `run_batches` (`main.zed:245`) | 627 | 3 | `0x54c0` | 10 | `s1_int_drop:20`, `s1_int_mul_slow:5`, `s1_int_add_slow:5`, `s1_int_cmp_slow:4` |

- **Root Cause**:
  1. `ir_opt_bigint_elim.zed:465` gates whole-program `IR_INT_CHECKED` / `IR_INT_RC_GUARD` stripping behind `ws_free = workspace_is_bigint_free_with_sigs(...)`. Because `fib_2m` and `run_batches` legitimately construct ~467-bit BigInts, `ws_free` is `false`.
  2. Per-function range narrowing (`aux_narrow_bigint_fn_full`, `ir_opt_bigint_elim.zed:450`) fails to prove even strictly bounded leaf functions BigInt-free:
     - `highest_bit(k: int[1..=1048576]) -> U30` lowers `k div 2` to `s1_int_shr(k, 1)`, and `ir_opt_bigint_elim*.zed` has **zero** range rules for `s1_int_shr` (verified `0` occurrences of `s1_int_shr` across all `ir_opt_bigint_elim*.zed` files).
     - `gcd_u54(a: U54, b: U54)` preserves `0 <= r < y <= 2e16 < 2^55` across `r = x mod y`, yet retains `IR_INT_CHECKED` and `g_s1_bigint_active` cloning.
  3. In `run_batches` (`main.zed:246-256`), batch `s = 0` promotes `total` to a ~467-bit BigInt that stays live across all remaining `N - 1` batches (`1,999 / 2,000` batches at `DEFAULT_N = 2000`). Consequently, `g_s1_bigint_active` stays nonzero for **99.95% of execution**, causing every entry check (`jne 0x1a71` in `highest_bit`, `jne 0x188e` in `gcd_u54`, `jne 0x208f` in `fib_2m`, `jne 0x2bbe` in `factorial_sum_scaled`, `jne 0x3a9b` in `exact_binom`) to jump immediately into the BigInt-RC slow clone—completely defeating the benchmark's hand-written `U30`/`U54`/`U60` unboxed prefixes.
- **Recommended Action**:
  1. Add `s1_int_shr` and non-negative `mod` (`0 <= x mod y < y`) range transfer rules to `ir_opt_bigint_elim_range.zed` so leaf functions whose parameters and loop phis are bounded (`U30`, `U54`, `U60`) strip `IR_INT_CHECKED`, `IR_INT_RC_GUARD`, and `g_s1_bigint_active` even when `ws_free == false`.
  2. For mixed functions (`fib_2m`, `factorial_sum_scaled`, `exact_binom`), strip `IR_INT_CHECKED` per-instruction (and per-loop) on proven-bounded `U30`/`U54`/`U60` values instead of gating the entire function behind a single global `g_s1_bigint_active` entry clone.

---

### Finding P1-2: Missed Constant `rat` Folding & `Mat2` Heap Boxing Explain `exact_bigint_rat`'s 3.518x Wall / 5.613x Instruction Gap vs C11

- **Severity**: **P1 (C-vs-Zed Parity & Hot-Loop `rat`/BigInt RC Churn)**
- **Affected Files**:
  - `ZedPL/zed-benchmarks`: `benchmarks/lang_suite/exact_bigint_rat/exact_bigint_rat.zed:17-61` vs `exact_bigint_rat.c:13-167` (`benchmarks/c_parity_dashboard/baseline.json:616-656`: Zed `147.98 ms` vs C11 `42.06 ms`, `3.518x` wall, `5.613x` PMU instructions, `3.96 MB` allocated at `N = 512`).
  - `ZedPL/zedc`: `zed/selfhost/stage1_driver/ir_opt_licm_rat.zed:26-49`, `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:32,430`, `zed/selfhost/stage1_driver/ir_opt_pipeline_beyond_perceus.zed:61-62` (`bp_pipeline_seq`), `zed/selfhost/stage1_driver/ir_opt_sccp.zed`.
- **Measured C11 `-O3` vs `s1_v25` Disassembly**:
  1. **Constant `rat_step_bonus` (`exact_bigint_rat.zed:43-49` vs `exact_bigint_rat.c:152-157`)**:
     - `rat_step_bonus` evaluates `r2 = (1r + rat_div(1r, 2r) + rat_div(1r, 3r)) * rat_div(3r, 4r) + rat_div(1r, 5r)` (`= 63/40 > 1r`), which is 100% loop-invariant.
     - In `exact_bigint_rat_c` (`gcc -O3`), `nm` and `objdump -d` confirm **zero** `rat_norm`/`rat_add`/`rat_mul`/`gcd_u64` calls exist in the binary—`gcc -O3` folds the entire rational expression at compile time into `(i & 1) == 0 ? 19 : 11` (`0x121f: mov $0xb, %edx`, `0x1239: add $0xb, %rdx`).
     - In `s1_v25`, `zed$entry$bench_exact_bigint_rat` (`1,587` insns, `35` `g_s1_bigint_active` checks, fast/slow split at `0x24d0`) executes **18 `s1_rat_from_str`, 5 `s1_rat_cmp`, 4 `s1_rat_div`, 3 `s1_rat_add`, 1 `s1_rat_mul`, and 26 `s1_rc_drop`** inside BOTH the fast and slow clones (**36 `s1_rat_from_str` and 52 `s1_rc_drop`** total in the function).
     - **Root Cause**: Although `bp_pipeline_seq()` (`ir_opt_pipeline_beyond_perceus.zed:61-62`) runs pass `#14` (`optimize_arr_licm_func` -> `optimize_rat_licm_fn` at `ir_opt_licm_arr.zed:430`) *after* `-5` (`optimize_pgo_inline_workspace`), each `rat_div(a, b)` expands to a conditional diamond `if b != 0r { a / b } else { 0r }` (`exact_bigint_rat.zed:43`). `ir_opt_sccp.zed` has **zero** constant-folding rules for `s1_rat_from_str` / `s1_rat_cmp`, so the 4 `b != 0r` diamonds remain live control flow and prevent `ir_opt_licm_rat.zed` from hoisting `r2` into the loop preheader.
  2. **`Mat2` Struct Boxing & BigInt Allocation (`exact_bigint_rat.zed:17-35` vs `exact_bigint_rat.c:13-98`)**:
     - `exact_bigint_rat.c:13-20` stores `struct BigUint { uint32_t limbs[16]; int len; }` and `struct Mat2` by value on the stack (`0` `malloc`/`free`, `0` RC traffic).
     - `s1_v25`'s `zed$entry$mat2_mul` (`283` insns, split at `0x224`) calls `s1_box_alloc` on the fast path and **8 `s1_int_mul_slow`, 4 `s1_int_add_slow`, 8 `s1_int_drop`** on the slow path (active whenever `g_s1_bigint_active != 0`, which holds after step `k ~ 15` of batch `i = 0`). In `cf_convergent_digest` (`741` insns, split at `0x91e`), `mat2_mul` is inlined into the 40-step loop, eliminating `Mat2` boxing inside `cf_convergent_digest`, but still executing **21 `s1_int_drop`, 10 `s1_int_mul_slow`, 6 `s1_int_add_slow`, 4 `s1_int_mod_slow`, and 1 `s1_int_dup`** on the slow clone—which is forced active for all 40 steps of batches `i = 1..1023` (even the first ~15 steps whose convergents fit in 62 bits!) whenever any BigInt remains live.
- **Recommended Action**:
  1. Add compile-time folding for `s1_rat_cmp(s1_rat_from_str(c1), s1_rat_from_str(c2))` in `ir_opt_sccp.zed` so `rat_div(1r, 2r)` collapses to an unconditional `s1_rat_div`, unlocking `ir_opt_licm_rat.zed` hoisting of the entire `r2` expression out of `bench_exact_bigint_rat`.
  2. Add BigInt small-operand fast-path reuse (in-place accumulation / Perceus unique-reuse on `s1_int_add_slow`/`s1_int_mul_slow` when `rc == 1`) in `rt_core` to eliminate the `3.96 MB` heap churn at `N = 512`.

---

### Finding P1-3: 124 Reserved-Tag Checks & Un-Scalarized `MontCtx` Boxing in Miller-Rabin / Pollard-Rho Benchmarks (`coreutils_factor_*`)

- **Severity**: **P1 (Hot-Loop Instruction Bloat & Heap Boxing in Primality Testing)**
- **Affected Files**:
  - `ZedPL/zedc`: `benchmarks/c_vs_zed/coreutils_factor_trial_pollard/coreutils_factor_trial_pollard.zed:158-240` (`mont_mul`, `mont_pow`, `mr_witness_pass`, `is_prime_52`, `brent_try_mont`) and `benchmarks/c_vs_zed/coreutils_factor_pollard_rho/coreutils_factor_pollard_rho.zed` (`mul_mod`, `pow_mod`, `is_prime`, `brent_try`, `factor_worklist`, `sort_factors`).
  - `ZedPL/zedc`: `zed/selfhost/stage1_driver/ir_opt_bigint_elim*.zed` (missing `s1_int_shr` range transfer) and `zed/backend/x64_full/x64_v3_fastrem_clever_ext.zed:205-210` (`x64_v3_is_bi_clobber_call`).
- **Measured x86-64 Disassembly (`s1_v25 emit-obj`)**:
  1. **`coreutils_factor_trial_pollard` (52-bit Montgomery Miller-Rabin & Pollard-Rho)**:
     - All operands are strictly 52-bit (`0..=2^52 - 1`) split into 26-bit limbs (`LIMB_MASK = 0x3ffffff`, `LIMB_BITS = 26`, `coreutils_factor_trial_pollard.zed:159-174`). Every intermediate product (`a0 * b0 < 2^52`) fits in signed `i64` with 10+ bits of headroom.
     - Yet because `ir_opt_bigint_elim*.zed` lacks `s1_int_shr` range rules, `s1_v25` cannot prove `mont_mul` BigInt-free and emits a **5-instruction reserved-tag check** (`movabs $0x5a45444249000000, %r11; xor; shr $0x18; je slow_stub; jo slow_stub`) on every arithmetic op in the fast path:
       - `mont_mul` (`623` insns): **18** reserved-tag checks.
       - `mont_pow` (`1,342` insns): **34** reserved-tag checks.
       - `mr_witness_pass` (`1,478` insns): **38** reserved-tag checks.
       - `is_prime_52` (`1,971` insns): **34** reserved-tag checks.
       - `brent_try_mont` (`4,695` insns): **124** reserved-tag checks!
     - Furthermore, `zed$entry$is_prime_52` allocates `struct MontCtx` on the heap (`0x4ec1: call s1_box_alloc`, freed at `0x5701: call s1_rc_drop`) on every primality test, **and** `x64_v3_fastrem_clever_ext.zed:205-210` emits a redundant `g_s1_bigint_active` re-check at `0x4ec9` immediately after `s1_box_alloc` because `x64_v3_is_bi_clobber_call` only exempts `ir_rc_drop_inline` and `ir_int_rc_guard` (omitting `s1_box_alloc` and `s1_rc_drop`).
  2. **`coreutils_factor_pollard_rho` (64-bit Deterministic 7-Base Miller-Rabin & Pollard-Rho)**:
     - Fast paths of `mul_mod` (`7` tag checks), `is_prime` (`8` tag checks), and `brent_try` (`17` tag checks) stay call-free when `g_s1_bigint_active == 0` (cold `jo`/tag stubs sit between the fast path and the slow clone), but `factor_worklist` retains **`8` `s1_arr_set_checked_rc` + `2` `s1_arr_get_checked`** and `sort_factors` retains **`6` `s1_arr_get_checked` + `4` `s1_arr_set_checked_rc`** inside inner loops.
- **Recommended Action**:
  1. Add `s1_int_shr(x, k)` range narrowing (`[lo >> k, hi >> k]` for `k >= 0`) to `ir_opt_bigint_elim_range.zed` so 26-bit/52-bit Montgomery kernels compile with **0** `g_s1_bigint_active` guards and **0** reserved-tag checks.
  2. Exempt `s1_box_alloc`, `s1_rc_drop`, and `s1_rc_dup` from `x64_v3_is_bi_clobber_call` (`x64_v3_fastrem_clever_ext.zed:205-210`).

---

### Finding P2-1: `bddicken_fibonacci` C-vs-Zed Algorithmic Divergence & Opaque `s1_memo1_*` BigInt Guards

- **Severity**: **P2 (Parity Disclosure & Unnecessary BigInt Guards)**
- **Affected Files**:
  - `ZedPL/zed-benchmarks`: `benchmarks/bddicken_fibonacci/zed/main.zed:39` vs `benchmarks/bddicken_fibonacci/c/main.c:16-21` (`README.md:55,66`: C11 `74.47 ms` vs Zed `1.05 ms`, `0.014x`).
  - `ZedPL/zedc`: `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:406,472` (`optimize_rec_dp_fn`), `zed/selfhost/stage1_driver/ir_opt_bigint_elim*.zed`.
- **Findings**:
  1. **C-vs-Zed Parity**: Both sources write textbook naive recursive `fibonacci(n)` (`N = 37`, output `24157817`). `s1_v25` runs `optimize_rec_dp_fn` (pass `#37`) which automatically inserts `s1_memo1_enter` (`0x8fa`), `s1_memo1_get_exit` (`0x928`), and `s1_memo1_store_exit` (`0x943`), reducing `O(2^N)` to `O(N)`. This is a legitimate compiler optimization (not a source cheat), but should be clearly documented as an automatic DP memoization pass rather than raw call-overhead parity against `gcc -O3` (`__attribute__((noinline))`).
  2. **BigInt RC Overhead**: Even though `n: int[0..=47]` bounds the return value to `F(47) = 2,971,215,073 < 2^32`, `ir_opt_bigint_elim*.zed` has **zero** knowledge of `s1_memo1_*` (`0` grep matches), leaving **5 `g_s1_bigint_active` guards** (`0x8e0`, `0x902`, `0x94b`, ...), **3 reserved-tag checks**, and **5 `s1_int_drop` + 1 `s1_int_dup`** in a 156-instruction function.

---

### Finding P2-2: C-vs-Zed Algorithmic Asymmetry in `bigint_exact_math` & Missing Corpus Benchmarks (`sieve`, `miller_rabin`, `pidigits`)

- **Severity**: **P2 (Benchmark Suite Parity & Coverage)**
- **C-vs-Zed Algorithmic Asymmetry in `bigint_exact_math`**:
  - `benchmarks/bigint_exact_math/c/main.c:202-245` (`fib_pair`) allocates **9 heap `BigInt`s via `calloc`/`free` per recursive frame** (~81 heap allocations per `fib_pair` call) plus a `calloc`/`free` inside every `bi_mul` (`c/main.c:172`), and performs neither unboxed Horner chunking in `factorial_sum_scaled` (`c/main.c:247-266`) nor unboxed prefix / GCD batching in `exact_binom` (`c/main.c:268-282`).
  - `benchmarks/bigint_exact_math/zed/main.zed:123-242` uses iterative fast doubling with `U60` prefixes, `U54` Horner chunks, and `U54` GCD-batched binomials—which would be an algorithmic advantage if Finding P1-1 (`g_s1_bigint_active` sticky poisoning) did not deoptimize those prefixes back to `s1_int_*_slow`.
  - For fair apples-to-apples parity once P1-1 is fixed, either align `c/main.c` with iterative scratch-reused fast doubling (or GMP `mpz_t`) or benchmark both naive and batched algorithms identically in C and Zed.
- **Missing Benchmarks in `ZedPL/zed-benchmarks` (`c026069`)**:
  1. **Sieve of Eratosthenes**: Absent. Recommend adding a segmented odd-only bit-sieve (`N = 10_000_000`) to audit bit-array BCE, `bitAnd`/`shr` BigInt-guard elimination, and C11 `-O3` cache-blocked parity.
  2. **Miller-Rabin Primality**: Absent in `ZedPL/zed-benchmarks` (present only in `ZedPL/zedc/benchmarks/c_vs_zed/coreutils_factor_*`). Recommend promoting a standalone deterministic 7-base 64-bit / 128-bit Miller-Rabin benchmark into `ZedPL/zed-benchmarks`.
  3. **Pidigits (Spigot `BigInt` $\pi$)**: Absent. Recommend adding the Benchmarks Game `pidigits` (`N = 10_000`) workload against C11 + GMP to stress unbounded multi-thousand-bit `BigInt` RC, Perceus unique-buffer reuse (`s1_int_mul_slow` / `s1_int_add_slow`), and exact division.
