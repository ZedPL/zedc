# Wave 224-01 Benchmark Audit: `mandelbrot`, `nbody`, `spectral_norm`, `fannkuch_redux`

- **Wave / Task**: `w224_01_bench_audit_mandelbrot_nbody`
- **Target Repos**:
  - `ZedPL/zed-benchmarks` (`c026069c3933008c009d7cb5172301ff3b9f7583`)
  - `ZedPL/zedc` (`e66c5a81214c2c67079b8cd8c747d0f20b8186ee`)
- **Compiler & Runtime Audited**:
  - Pure-Zed `s1_v25` (`zed-stage1 0.9.0`, `sha256=f4f59a856d79918215739ae9d3b6d11b649821f2eb19b015d16f81a93b17e208`), emitting ELF64 ET_REL `.o` via `build --dot-assign --no-dwarf --opt release`, linked statically against zero-C-shim `libzed_rt_pure.a` + `zed_start.o` (`61` members, `0` forbidden C-shim symbols) via `ld.lld -static -nostdlib --build-id=none -e _start`.
  - Reference C compiler: `gcc 12.2.0` (`-O3 -march=native -flto -ffp-contract=off -std=c11 -lm`).
- **Verdict**: **PASS** (33/33 C-vs-Zed output parity cases bit-identical; 4/4 `ZED_S1_VERIFY_LIVE_ZERO=1` and Valgrind `--leak-check=full` runs 0 errors / 0 leaks; concrete `s1_v25` IR/codegen boxing, BigInt-guard, RC-clone, and register-spill findings cataloged below).

## 1. Executive Summary

| Benchmark | Parity Matrix | `bench_n` C vs Zed (`s1_v25`) | Live-Zero & Valgrind (`smoke_n`) | Hot-Loop Boxing / Heap Alloc | Hot-Loop RC Calls | Primary `s1_v25` Emit / IR Finding |
| --- | --- | --- | --- | --- | --- | --- |
| `mandelbrot` | 10/10 exact match (`N=1,7,8,9,15,16,17,100,400,4000`) | 3226.2 ms vs 4876.8 ms (1.51x) | PASS (0 errors, 0 leaks) | `0` in hot loops (`1` `s1_box_alloc` on exit) | `0` on hot path; `60` `s1_int_drop` in `mandel_pair` cold paths | Tail-recursive `mandel_single` / `mandel_pair` fail bounded-`i64` stripping (`60` `g_s1_bigint_active`, `18` ZEDBI tag checks, `40` `movabs` f64 reloads, `1,433` stack `movsd` in `mandel_pair`) |
| `nbody` | 5/5 exact match (`N=0,1,100,50000,5000000`) | 1026.0 ms vs 1923.1 ms (1.87x) | PASS (0 errors, 0 leaks) | `0` in hot loop (`6` `s1_box_alloc` on exit) | `0` in hot loop (`2` `s1_rc_drop` on entry/cold path) | Cleanest BigInt/RC elimination (`0` `g_s1_bigint_active`, `0` ZEDBI checks inside `0x2930..0x3cde`); 1.87x gap is XMM register spilling (`332` stack `movsd`/tick) + un-CSE'd coordinate deltas (`60` `subsd`/tick) |
| `spectral_norm` | 10/10 exact match (`N=1,2,15,16,17,31,32,33,200,2000`) | 621.1 ms vs 751.8 ms (1.21x) | PASS (0 errors, 0 leaks) | `0` in hot loop (flat unboxed `f64` array fast path `0x4000`) | `0` on hot path (`s1_arr_push_rc` only in `flush16` outer-row epilogue) | Tail-recursive `eval_mat_16` retains `2` `g_s1_bigint_active` + `1` ZEDBI tag check per inner `j` step, `143` stack `movsd`/step, and `29` `movabs`+stack-bounce `f64` constant materializations |
| `fannkuch_redux` | 8/8 exact match (`N=2,3,4,7,8,9,10,11`) | 9334.1 ms vs 6693.5 ms (0.72x, faster than GCC) | PASS (0 errors, 0 leaks) | `0` in `fannkuch12`/`count_flips12` (`4` `s1_box_alloc` in `advance_arr` for `n>=13`) | `0` on hot path; `137` `s1_int_drop` in `count_flips12` cold clone + `22` in `fannkuch12` cold clone | `fannkuch12` hoists `g_s1_bigint_active` out of the `loop`, but retains `11` ZEDBI tag checks on the hot path and emits a dead cold BigInt clone with `137` `s1_int_drop` in `count_flips12` (`N12`/`Flips` are statically bounded) |

## 2. Exact C-vs-Zed Output Parity Matrix

All C binaries were compiled with `gcc -O3 -march=native -flto -ffp-contract=off -std=c11 <src> -o <bin> -lm` (matching `zed-benchmarks/manifest.json`). All Zed binaries were compiled with `s1_v25 build --dot-assign --no-dwarf --opt release` and linked statically against `libzed_rt_pure.a` + `zed_start.o`.

### 2.1 `mandelbrot` (`benchmarks/mandelbrot/c/main.c` vs `benchmarks/mandelbrot/zed/main.zed`)
- **Tested inputs**: `N in {1, 7, 8, 9, 15, 16, 17, 100, 400 (smoke_n), 4000 (bench_n)}` — **10/10 byte-identical** (`rc=(0,0)`).
- **Verified `smoke_n=400`**: `P4 400 400 bytes=20000 inside=63528 fnv64=9c122aacec6066b2` (`sha256=62a809484694e485...`, matches `manifest.json`).
- **Verified `bench_n=4000`**: `P4 4000 4000 bytes=2000000 inside=6351041 fnv64=2f3c6ddee3d2eba3` (`sha256=5038cb36cec9240c...`, matches `manifest.json`).
- **Non-multiple-of-8 tail padding**: `N=1, 7, 9, 15, 17, 100` exercise `mandelbrot/zed/main.zed:239-266` and `tail_mul` at `zed/main.zed:281-283` (`n8 = bitAnd(n, 131064)`), matching `c/main.c:46-52` bit-for-bit.
- **Minor CLI/doc discrepancies**:
  - No-arg default: `c/main.c:11` defaults to `4000` (`bench_n`), while `zed/main.zed:302-303` defaults to `400` (`smoke_n`).
  - Stale doc comment: `zed/main.zed:13-14` describes mutual tail calls `[mandel_row] <-> [mandel_byte8] <-> [mandel_tail]`, whereas `zed/main.zed:154-276` uses an iterative nested `loop` in `mandel_grid`.

### 2.2 `nbody` (`benchmarks/nbody/c/main.c` vs `benchmarks/nbody/zed/main.zed`)
- **Tested inputs**: `N in {0, 1, 100, 50000 (smoke_n), 5000000 (bench_n)}` — **5/5 byte-identical** (`rc=(0,0)`).
- **Verified `smoke_n=50000`**: `-0.169075164\n-0.169078071\n` (`sha256=bdcf7a5967f944dc...`, matches `manifest.json`).
- **Verified `bench_n=5000000`**: `-0.169075164\n-0.169083134\n` (`sha256=a209785651d3f855...`, matches `manifest.json`).
- **IEEE-754 operation ordering**: `zed/main.zed:228-315` preserves exact `(i, j)` pairwise impulse order (`0 <= i < j < 5`) and `(dx * m) * mag` left-associativity matching `c/main.c:72-91` under `-ffp-contract=off`.
- **Minor CLI/doc discrepancies**:
  - No-arg default: `c/main.c:95` defaults to `5000000`, while `zed/main.zed:336-337` defaults to `50000`.
  - Stale doc comment: `zed/main.zed:8-10` refers to 3 mutually tail-recursive functions `[step_p1] -> [step_p2] -> [step_p3]`, whereas `zed/main.zed:194-323` uses a single `loop step` inside `advance_n`.

### 2.3 `spectral_norm` (`benchmarks/spectral_norm/c/main.c` vs `benchmarks/spectral_norm/zed/main.zed`)
- **Tested inputs**: `N in {1, 2, 15, 16, 17, 31, 32, 33, 200 (smoke_n), 2000 (bench_n)}` — **10/10 byte-identical** (`rc=(0,0)`).
- **Verified `smoke_n=200`**: `1.274223601\n` (`sha256=b67dbde5e38808b9...`, matches `manifest.json`).
- **Verified `bench_n=2000`**: `1.274224152\n` (`sha256=a1c719a1eb113f34...`, matches `manifest.json`).
- **Boundary coverage**: `N=1, 2, 15` cover the `eval_mat_1` direct path (`zed/main.zed:240-241`); `N=16, 32` cover exact 16-row multiples in `eval_mat_16` + `flush16`; `N=17, 31, 33` cover the `eval_mat_16` -> `flush16` -> `eval_mat_1` remainder transition (`zed/main.zed:144`).
- **Subtle IEEE-754 ULP-level note**:
  - `c/main.c:11,18,28` computes `(1.0 / d) * u[j]`, whereas `zed/main.zed:95,219-234` computes `uj / d` directly. For `N <= 2000` formatted to `%.9f` this produces identical output, but `(1.0 / d) * u[j]` and `u[j] / d` can differ by up to 0.5–1 ULP when `d` is not a power of 2; higher precision or pathological `N` near a halfway decimal boundary could diverge by 1 ULP.
- **Minor CLI discrepancy**:
  - No-arg default: `c/main.c:40` defaults to `2000`, while `zed/main.zed:302-303` defaults to `200`.

### 2.4 `fannkuch_redux` (`benchmarks/fannkuch_redux/c/main.c` vs `benchmarks/fannkuch_redux/zed/main.zed`)
- **Tested inputs**: `N in {2, 3, 4, 7, 8, 9 (smoke_n), 10, 11 (bench_n)}` — **8/8 byte-identical** (`rc=(0,0)`).
- **Verified `smoke_n=9`**: `8629\nPfannkuchen(9) = 30\n` (`sha256=8240a83dc671a190...`, matches `manifest.json`).
- **Verified `bench_n=11`**: `556355\nPfannkuchen(11) = 51\n` (`sha256=496853c07b61c354...`, matches `manifest.json`).
- **Minor CLI discrepancies**:
  - No-arg default: `c/main.c:68` defaults to `11`, while `zed/main.zed:396-397` defaults to `9`.
  - Out-of-range `n < 2`: `c/main.c:69-71` returns exit code `1`, whereas `zed/main.zed:384` silently clamps `raw_n < 2` to `2`.

### 2.5 Build-Flag Compatibility Note (`manifest.json` vs `s1_v25`)
- `zed-benchmarks/manifest.json` specifies `zedc build --dot-assign --strip --no-dwarf --opt speed -o <bin> <src>`.
- Pure-Zed `s1_v25` currently accepts only `--opt release` (rejects `--opt speed`), rejects `--remarks`, and emits an ET_REL `.o` object requiring external static linking with `libzed_rt_pure.a` + `zed_start.o`.

## 3. `s1_v25` Emit / IR Audit: Boxing, BigInt Guards, and Redundant RC

Object files (`mandelbrot.o`, `nbody.o`, `spectral_norm.o`, `fannkuch_redux.o`) were audited with `nm -u` and `objdump -d -r` across both full function bodies and inner loop back-edge ranges.

### 3.1 Finding F1 (High — `mandelbrot`, `spectral_norm`): Self-Tail-Recursive Bounded-`int` Functions Retain Per-Iteration `g_s1_bigint_active` + ZEDBI Tag Checks + Cold `s1_int_drop` Bloat
- **Evidence in `mandelbrot.o`**:
  - `zed$entry$mandel_single` (`benchmarks/mandelbrot/zed/main.zed:74-105`, `iter: int[1..=50]`, `win: int[1..=2]`): `624` total instructions, `13` `g_s1_bigint_active` loads, `4` ZEDBI tag checks (`movabs $0x5a45444249000000`), `17` `s1_int_drop`, `1` `s1_int_dup`, `9` `s1_int_*_slow`. Inside the primary hot loop (`0xe10..0x1144`, `162` insns): `5` `g_s1_bigint_active` loads and `4` ZEDBI tag checks execute on **every** 4x-unrolled iteration.
  - `zed$entry$mandel_pair` (`benchmarks/mandelbrot/zed/main.zed:108-151`): inlines all 4 `mandel_single` tail-escape sites, bloating to `3,030` instructions (`4,385` disassembly lines including reloc/nop lines) with `60` `g_s1_bigint_active`, `18` ZEDBI tag checks, `60` `s1_int_drop`, `6` `s1_int_dup`, `42` `s1_int_*_slow`, and `1,433` stack `movsd` accesses. Inside the inner loop (`0x19e0..0x1d98`, `179` insns): `4` `g_s1_bigint_active` loads and `2` ZEDBI tag checks per 2-step iteration.
- **Evidence in `spectral_norm.o`**:
  - `zed$entry$eval_mat_16` (`benchmarks/spectral_norm/zed/main.zed:177-237`, `i, j: int[0..=1000000]`, `n: int[1..=1000000]`): `652` total instructions; inside the inner `j` loop (`0x2650..0x2f58`, `324` insns), `2` `g_s1_bigint_active` loads (`0x2650`, `0x2691`) and `1` ZEDBI tag check (`0x26ae`) execute on **every** `j` step (`40,000,000` times at `N=2000`), plus `4` `s1_int_drop` and `1` `s1_int_dup` in the cold paths.
  - `zed$entry$eval_mat_1` (`benchmarks/spectral_norm/zed/main.zed:77-96`): `296` total instructions; inner loop (`0x15b0..0x182a`, `130` insns) executes `4` `g_s1_bigint_active` loads and `2` ZEDBI tag checks per step.
- **Root cause & compiler pointer**:
  - Compare against `loop`-based `zed$entry$advance_n` (`nbody.o`, `0` `g_s1_bigint_active` and `0` ZEDBI checks inside `0x2930..0x3cde`) and `zed$entry$fannkuch12` (`fannkuch_redux.o`, `0` `g_s1_bigint_active` inside `0x2110..0x290a`). `s1_v25`'s `loop` unboxer hoists `g_s1_bigint_active` out of iterative `loop` headers, whereas self-tail-recursive functions (`mandel_single`, `mandel_pair`, `eval_mat_16`, `eval_mat_1`) using `min(iter + k, 50)` / `min(j + 1, 1000000)` fail range-proof stripping in `zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed:339-479` and `zed/selfhost/stage1_driver/ir_opt_bigint_elim_range.zed:52-81`, leaving `IR_INT_CHECKED` and `IR_INT_RC_GUARD` (`s1_int_drop`) intact.

### 3.2 Finding F2 (Medium — `fannkuch_redux`): Dead Cold BigInt Clone Bloat (`137` `s1_int_drop` in `count_flips12`) and Unstripped Hot-Path ZEDBI Tag Checks
- **Evidence in `fannkuch_redux.o`**:
  - `zed$entry$count_flips12` (`benchmarks/fannkuch_redux/zed/main.zed:81-111`, `p0..p11: int[0..=11]`, `flips: int[0..=255]`): `1,345` total instructions. Although `g_s1_bigint_active` is hoisted to function entry (`0xab9`), the hot flip loop (`0xaf0..0xe0e`, `211` insns) still executes a ZEDBI tag check (`0xb07: movabs $0x5a45444249000000`) + `jo` + stack spill/reload of `min(flips + 1, 255)` (`0xaf0..0xb48`) on every flip. Meanwhile, the unreachable cold BigInt clone emits **`137` `s1_int_drop` calls**, `1` `s1_int_dup`, and `2` `s1_int_*_slow` calls for parameters whose declared types (`int[0..=11]`, `int[0..=255]`) can never hold a BigInt handle.
  - `zed$entry$fannkuch12` (`benchmarks/fannkuch_redux/zed/main.zed:145-296`): `1,234` total instructions; hot loop (`0x2110..0x290a`, `441` insns) has `0` `g_s1_bigint_active`, `0` `s1_int_drop`, `0` `s1_box_alloc`, and `0` `s1_int_bitand` (all `bitAnd` ops lower to native `and` on the fast path), which explains why it runs at **0.72x** of GCC `-O3` at `N=11`. However, it still executes `11` ZEDBI tag checks on the hot path and carries a cold clone with `22` `s1_int_drop`, `7` `s1_int_bitand`, `6` `s1_int_sub_slow`, `3` `s1_int_add_slow`, and `5` `s1_int_cmp_slow`.
  - **Fallback path (`13 <= n <= 20`)**: `zed$entry$advance_arr` (`benchmarks/fannkuch_redux/zed/main.zed:344-355`) emits `4` `s1_box_alloc` calls to heap-allocate the returned 3-tuple `([Elem], [int[0..=20]], int[1..=20])` on every permutation step, plus `12` `s1_arr_*` calls and `18` `s1_int_drop` calls (`zed$entry$fannkuch_arr` adds `6` `s1_rc_drop` and `31` `s1_int_drop`).

### 3.3 Finding F3 (Medium — `spectral_norm`, `nbody`, `mandelbrot`): Zero Heap Boxing in Hot Loops, But Heavy XMM Spilling and Unhoisted `f64` Constant Materialization
- **Positive verification (zero hot-loop boxing / flat unboxed arrays)**:
  - `spectral_norm.o` (`zed$entry$eval_mat_16`, `0x25f3..0x267b`): checks array header bit `0x4000` (flat unboxed `f64` storage) once before the loop, hoists `len` (`%r9`) and `data_ptr` (`%r12`), and loads `u[j]` via a single `movsd (%r12,%rsi,8), %xmm1` (`0x267b`). `s1_arr_get_checked` is strictly off the hot path; `s1_arr_push_rc` (`x16`) executes only in `zed$entry$flush16` once per 16 rows (`N/16` times).
  - `nbody.o` (`zed$entry$advance_n`, `0x2930..0x3cde`): `0` `s1_box_alloc`, `0` `s1_rc_drop`, `0` `s1_int_*`, `0` `g_s1_bigint_active`, `10` hardware `sqrtsd`, `10` hardware `divsd`. The `6` `s1_box_alloc` calls (`0x3d3b..0x3f7c`) execute once on loop exit to materialize 5 `Body` structs + 1 `SolarSystem` struct, and the `2` `s1_rc_drop` calls (`0x401d`, `0x4120`) release `sys0` once on entry.
  - `mandelbrot.o` (`zed$entry$mandel_grid`): `0` `s1_box_alloc` and `0` `s1_rc_drop` inside all pixel loops; `1` `s1_box_alloc` on function exit to construct `MandelSummary`.
- **Remaining codegen bottlenecks**:
  - **XMM spilling**: `advance_n` (`nbody.o`) issues `332` stack `movsd` instructions per tick (`sub $0x258, %rsp`) for 30 loop-carried `f64` state variables and recomputes `(xi - xj)` repeatedly (`60` `subsd` per tick vs `30` unique coordinate deltas across 10 pairs in `benchmarks/nbody/zed/main.zed:228-285`). `eval_mat_16` (`spectral_norm.o`) issues `143` stack `movsd` instructions per inner `j` step (`sub $0x1d8, %rsp`) because 16 row accumulators + `d`, `step`, `rs`, `uj`, `dd` exceed 16 XMM registers.
  - **`f64` constant materialization inside hot loops**: `mandel_single` (`0xe18..0xe22`, `0xe5a..0xe64`, `0xe75..0xe7f`, `8` `movabs` per loop), `mandel_pair` (`40` `movabs`), `advance_n` (`25` `movabs` inside `0x2930..0x3cde`), and `eval_mat_16` (`29` `movabs` inside `0x2650..0x2f58`, several bouncing GPR -> stack -> XMM via `mov %r10, -0x98(%rbp); movsd -0x98(%rbp), %xmm14`, e.g. `0x26df..0x2701`) repeatedly materialize loop-invariant `f64` constants (`1.0`, `2.0`, `4.0`, `DT`, masses) instead of hoisting them to `.rodata` RIP-relative loads or loop-invariant XMM registers.
  - **Spilled 1-bit comparison flags**: `mandel_single` (`0xf00..0xf19`, `0xfc5..0xfde`) and `count_flips12` (`0xb29..0xb44`) emit `setcc %al; movzbq %al, %rax; mov %rax, -disp(%rbp); mov -disp(%rbp), %r10; test %r10, %r10; jne` instead of branching directly on flags.

## 4. Recommended Follow-Up Actions

1. **Propagate declared bounded-`int` parameter ranges across self-tail-recursion (`ir_opt_bigint_elim.zed` / `ir_opt_bigint_elim_range.zed`)**: Seed `int[lo..=hi]` bounds on self-tail-recursive loop headers (`mandel_single`, `mandel_pair`, `eval_mat_16`, `count_flips12`) and eliminate both hot-path `g_s1_bigint_active` / ZEDBI tag checks and unreachable cold BigInt clones (`137` `s1_int_drop` in `count_flips12`, `60` in `mandel_pair`).
2. **Hoist `f64` immediates to `.rodata` RIP-relative loads and eliminate GPR->stack->XMM bounces**: Removes `8`–`40` `movabs`+`movq`/stack bounces per iteration in `mandel_single`, `mandel_pair`, `eval_mat_16`, and `advance_n`.
3. **CSE pairwise coordinate deltas in `benchmarks/nbody/zed/main.zed:228-285` (or in IR GVN)**: Binds `dx_ij = xi - xj`, `dy_ij = yi - yj`, `dz_ij = zi - zj` once per pair, cutting `subsd` count from `60` to `30` per tick.
4. **Eliminate `advance_arr` 3-tuple heap boxing (`benchmarks/fannkuch_redux/zed/main.zed:344-355`)**: Return or inline the `(perm1, count, r)` transition inside `fannkuch_arr` so the `13 <= n <= 20` fallback path avoids `s1_box_alloc` per permutation.
5. **Align no-arg CLI defaults and doc comments in `zed-benchmarks`**: Match `c/main.c` defaults (`4000`, `5000000`, `2000`, `11`) or document the intentional `smoke_n` default, and refresh stale doc comments in `mandelbrot/zed/main.zed:13-14` and `nbody/zed/main.zed:8-10`.
