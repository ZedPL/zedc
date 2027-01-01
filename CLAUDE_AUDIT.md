# Claude audit, round started 2026-12-31

Branch: `claude/polish-20261231`, created from `main` at `0632822d3`. Nothing has been pushed or merged.
The previous log (45,766 lines, all items fixed) is at `git show 0632822d3:CLAUDE_AUDIT.md`.

Each bug fix is one commit with a regression test that failed before the fix and passes after it.
"Before" means the v34 compiler and runtime archive, built from `0632822d3`. "After" means a compiler and
runtime archive built from this branch. Each test was run at `-O0` and `-O3`, with the strict reference-count
checks and the leak check switched on.

Severity: P0 wrong answer or memory error; P1 supported feature broken; P2 edge case; P3 editorial.

Items 11, 12 and 16 need the runtime archive rebuilt as well as the compiler.

## Fixed

### 1. Bitwise builtins truncated the wider operand (P0) - `8b4bbd53d`

- Location: `emit_prim_int_bitwise` in `zed/selfhost/stage1_driver/lower_int_prim_wire.zed`.
- Cause: with operands of different integer types, both were converted to the type of one of them.
  `bitOr(u8 5, int 300)` was 45 (correct: 301); `bitXor(u64 5, int -1)` was 18446744073709551610 (correct: -6).
- Fix: operands of different types are combined so that no bits are lost.
- Test: `zed/tests/claude_p1_mixed_width_bitops_rtg_tests.zed`, exit 1 before, 0 after.

### 2. Builtins read wide integer arguments modulo 2^64 (P0) - `c3a2d4599`

- Location: `try_lower_builtin_call` in `zed/selfhost/stage1_driver/lower_rt.zed`.
- Cause: literals outside `i64`, and `u64` and `u128` values, reached `min`, `max`, `abs`, `shr` and others as
  raw machine words. `min(3, 9223372036854775809)` was -9223372036854775807; `shr(18446744073709551616, 62)` was 0.
- Fix: such arguments are converted to `int` first.
- Test: `zed/tests/claude_p2_wide_int_builtin_args_rtg_tests.zed`, exit 1 before, 0 after.
- Limit: functions compiled in cryptosafe mode are unchanged and still read the low word.

### 3. `main` returning `T | #atom` exited with the wrong status (P1) - `8bd5535b7`

- Location: `maybe_wrap_cli_main_ir` in `lower_cli_args.zed`; new file `lower_main_exit.zed`.
- Cause: the start code read the first result word, which is the union tag. Returning `#bad` exited with the low
  byte of the atom's hash (120) and returning 7 exited with 0. An atom whose hash ends in a zero byte would have
  reported success.
- Fix: a generated `-> int` entry calls the user's `main` and exits with the value, or with 1 for an atom, as
  specified in `design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md`.
- Test: `scripts/tests/test_claude_p3_main_atom_exit_rtg.sh`, 10 failures before, 0 after.

### 5. `bitNot` wrapped on unsigned types (P1) - `3c928c6c0`

- Location: `lower_int_prim_wire.zed`.
- Cause: `bitNot(u8 5)` was 250. The specification defines `bitNot(x)` as `-1 - x`, which is -6.
- Fix: the result is computed as `-1 - x` in a type that can hold it.
- Test: `zed/tests/claude_p5_bitnot_unsigned_rtg_tests.zed`, exit 1 before, 0 after.

### 6. Integer casts to 32 bits or fewer did nothing (P0) - `98884b9d0`

- Location: `emit_int_to_prim` in `zed/selfhost/stage1_driver/lower_int_prim.zed`.
- Cause: no mask for narrow types, so `u8(300)` was 300 and `i8(200)` was 200, outside their own types.
- Fix: the value is reduced modulo 2^bits, as casts to 64 and 128 bits already did.
- Test: `zed/tests/claude_p6_narrowing_cast_rtg_tests.zed`, exit 1 before, 0 after.
- Decision to confirm: the specification does not say whether an out-of-range cast wraps or fails. Wrapping was
  chosen to match the 64- and 128-bit casts.

### 7. `"${x}"` rejected fixed-width integers (P1) - `71061d976`

- Location: `zed/selfhost/stage1_driver/lower_interp.zed`.
- Cause: interpolating a `u8`, `u64`, `u128` and so on was a compile error, although interpolation is defined as
  `Utf8String(x)`.
- Fix: these values are formatted as decimal integers.
- Test: `zed/tests/claude_p7_interp_prim_int_rtg_tests.zed`, did not compile before, exit 0 after.

### 9. Programs with a `@cli` main did not build (P1) - `610b851c5`

- Location: `cli_init_ctx` in `lower_cli_ir_emit_helpers.zed`.
- Cause: the argument parser kept its frame in dynamically allocated stack space, which the machine-code verifier
  rejects ("Meets safety check failed in `main`").
- Fix: the frame is allocated on the heap and freed on every path out of the parser.
- Test: `scripts/tests/test_claude_p9_cli_main_rtg.sh`, 20 of 20 cases failed before, 0 after.

### 10. Constant and identity folds of bitwise calls dropped the high word (P0) - `0a4ecc3cb`

- Location: `zed/selfhost/stage1_driver/lower_call_args_aux.zed`.
- Cause: the folds read one 64-bit word per operand, so `bitOr(x, 0)` and `shr(x, 0)` on a `u128`, or a shift of a
  literal above 2^64, returned only the low word.
- Fix: operands with a fixed-width integer type skip these folds.
- Test: `zed/tests/claude_p1_bitop_fold_wide_int_rtg_tests.zed`, exit 1 before, 0 after.

### 11. Runtime functions freed BigInt arguments the caller still owned (P0) - `32199ccbc`

- Location: `s1_gap_arr`, `s1_gap_int_math`, `s1_gap_int_prim`, `s1_tail_iset_abi`, `s1_tail_rat_abi`,
  `rt_unified_gap_abi` and `rt_unified_math_str_abi` under `zed/prelude/`.
- Cause: compiled code passes integers to runtime functions as borrowed, but a runtime function written in Zed
  drops its `int` parameters on return. The BigInt was freed while still in use.
- Fix: these functions take a reference on entry.
- Test: `zed/tests/claude_p11_bigint_arg_ownership_rtg_tests.zed`, exit 86 (leak check) before, 0 after.
- Item 14 was fixed in the same commit because it is in the same functions: `ilog2` from 2^64 up was wrong,
  `sat_add` and `sat_sub` did not saturate when the exact result was a BigInt, and `lcm` and list `drop` leaked.

### 12. Automatic memoization corrupted BigInts (P0) - `51a3b881f`

- Location: the one-argument memo table, now in `zed/prelude/rt_exports_s1_tail/s1_tail_memo1_abi.zed`.
- Cause: the table stored BigInt pointers without taking a reference, so later lookups used freed memory.
- Fix: the table holds its own references, and releases them when the outermost call ends.
- Test: `zed/tests/claude_p12_memo_bigint_rtg_tests.zed`, exit 7 before, 0 after.

### 15. `popcnt`, `clz` and `ctz` of a BigInt counted the bits of its pointer (P1) - `4142c7697`

- Location: `bit_call` in `zed/selfhost/stage1_driver/ir_opt_lowzir_canon_ext.zed`.
- Cause: the optimizer replaced the runtime call by the machine instruction without proof that the operand is a
  plain word.
- Fix: the instruction is used only where BigInt elimination has proven that (`ir_opt_v2_strip_ext.zed`).
- Tests: `zed/tests/claude_p15_bitcount_bigint_rtg_tests.zed`, exit 2 at `-O0` and 1 at `-O3` before, 0 after;
  `claude_p15_plain_bit_count_rewrite_rtg_tests.zed` (includes cases where the rewrite must not happen).
- Speed: a loop of 300 million `popcnt(i) + ctz(i + 1)` at `-O3` took 0.18 s before and 0.12 s after.

### 16. The range table claimed `ilog2` is at most 64 (P1) - `0c5b62879`

- Location: `zed/selfhost/stage1_driver/ir_opt_bigint_elim_eval_aux.zed`.
- Cause: for BigInts `ilog2` can exceed 64, so range-based optimizations could remove needed checks.
- Fix: the upper bound was removed. Correct results from 2^64 up also need the runtime change in item 11.
- Test: `zed/tests/claude_p16_ilog2_range_rtg_tests.zed`, exit 1 before, 0 after.

## Open

### 4. `main` with an unsupported result type is accepted (P2)

`main` returning `Utf8String`, a tuple, `f64` or `bool` compiles and exits with an unrelated status (112, 86, 1, 0).
Proposed fix: reject these result types in `check.zed`.

### 8. A `main` result of 2^63 or more prints a number and exits 0 (P2)

`main() -> int = 2^100` prints the value and exits 0. The specification maps `int` `n` to exit `n` and does not
cover values that do not fit.

### 13. The memo table holds at most 340 entries (P2)

Recursions with more distinct arguments lose the benefit of memoization and can become exponential.
Proposed fix: a table that doubles when full, with a better hash.

### 17. Eleven runtime test files do not build, and one fails (P2)

Of the 20 test files for the runtime under `zed/prelude/` (and `zed/tests/w165_12`), 8 pass. The result is the
same on `0632822d3` and on this branch, so the eleven files below currently check nothing.

- `PortCaps = []` but the test calls a function that needs `foreign` or `env`: `rt_unified_pure_rtg_tests`,
  `m4_1_fast_bigint_karatsuba_knuth`, `audit_56v`, `audit_57s`, `audit_61r`.
- Duplicate exported symbol, reported by the checker: `rt_s1_tail_rtg_tests`, `audit_58g`, `audit_60c`.
- Duplicate symbol `s1_map_sort_idx_get`, reported by the linker: `rt_s1_gap_rtg_tests`, `audit_w200_11`.
- Unhandled `#rtErr` in `visit_child_words` of `rt.iter_drop`: `audit_58a`.
- Builds but fails: `w177_21_rt_unified_bigint_rc_elision`, exit 86.

Proposed fix: declare the missing capabilities, and import only one provider of each exported symbol per test.

Other tests that fail or do not build on `0632822d3` as well: `w231_19_cli_main_full_matrix` (192),
`audit_cli_d2_d7` (12), `audit_claude_d2_d7_cli_driver` (26), `audit_claude_d1_d6_stage1_cli` (40);
`w_o4_bigint_elim_tests`, `w314_stage1_cli_rtg_tests` and `w282_cli_attr_e2e` do not build.

### 18. Unguarded `popcnt` rewrite in a pass with no caller (P3)

`ir_opt_v9_bitwise_idioms*.zed` contains the same mistake as item 15. No production caller was found, so it has no
effect today. Proposed fix: delete the pass, or add the same proof before it is used.
