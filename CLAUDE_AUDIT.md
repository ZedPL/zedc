# Claude audit, round started 2026-12-31

Branch: `claude/polish-20261231`, created from `main` at `0632822d3`, with `main` (v35) merged in at
`052313651`, and again at `f52b42583` (`7df9009cd`), `e3ff63aa4` (`2f3e6b201`), `aca30deef` (`ab8019d25`) and
`ddb8c1898` (`327036aa5`). I have not pushed anything or merged it into `main`. Commits from this branch have
since been brought into `main` by someone else, so some fixes appear there under other hashes.
The previous log (45,766 lines, all items fixed) is at `git show 0632822d3:CLAUDE_AUDIT.md`.

Each bug fix is one commit with a regression test that failed before the fix and passes after it.
"Before" means the v34 compiler and runtime archive, built from `0632822d3`. "After" means a compiler and
runtime archive built from this branch. Each test was run at `-O0` and `-O3`, with the strict reference-count
checks and the leak check switched on.

Severity: P0 wrong answer or memory error; P1 supported feature broken; P2 edge case; P3 editorial.

Items 11 to 13, 16, 20 to 27, 28 to 33, 36, 53, 55, 61, 74, 101b, 102 and 119
need the runtime archive rebuilt as well as the compiler.

The merge of `main` lost parts of items 2 and 5; `2245eee6d` restored them.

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

### 13. The memo table stopped caching after 340 entries (P2) - `bd76c8bc9`

- Location: s1_tail_memo1_abi.zed, slab_tail_ext_release_all in s1_abi_slab_pool.zed.
- Cause: each memo slot held 340 entries and silently stopped caching after that, so a recursion over more
  distinct arguments became exponential again.
- Fix: a slot starts at 256 entries and doubles up to 2^20. Above 1024 it grows only while lookups hit.
- Test: claude_p13_memo_table_growth (exit 124, timeout, before; 0 after at -O0 to -O3).

### 21. List `map`, `filter` and similar closures leaked BigInts (P1) - `c0388fcee`

- Location: tmap_ld64_bi in s1_tail_map_abi.zed.
- Cause: the helper retained the loaded integer and then returned it, which retained it a second time.
- Fix: load through __rt_load_u64_bi, which returns one owned reference.
- Test: claude_p21_list_closure_bigint_leak (leak exit 86 before; 0 after at -O0 to -O3).

### 23. A boxed BigInt was released twice (P0) - `db4f6cc6a`

- Location: s1_any_rc_drop in s1_tail_box_any_abi.zed.
- Cause: the function owns its argument, so returning already drops a big integer; it also called
  s1_int_drop on it. The value was freed while the caller still held it.
- Fix: no explicit drop for big integers.
- Test: claude_p23_lambda_bigint_arg (exit 3, wrong value, before; 0 after at -O0 to -O3).

### 25. `xs.group(f)` compared keys by address and lost BigInt keys (P0) - `3d69ccaa1`

- Location: taf_enc_kk, taf_key_cmp, taf_val_eq and s1_arr_group in s1_tail_arr_fold_abi.zed.
- Cause: tuple and list keys were recorded as plain words, so each element got its own group. Comparing two
  big integer keys released references that the map still held, and a new key was stored without a reference.
- Fix: store the real key kind in the node, retain both keys around s1_nat_key_cmp, and retain a new key.
  The unused taf_cmp_str is removed, which keeps the file under 500 lines.
- Test: claude_p25_group_key (exit 1 before; 0 after at -O0 to -O3, together with the next commit).

### 26. `xs.group(f)` freed BigInts that the source list still held (P0) - `9670053f9`

- Location: taf_node_uniq in s1_tail_arr_fold_abi.zed.
- Cause: the copy held the same key and value words without a reference of its own, so dropping the map freed
  integers that the source list still held.
- Fix: load key and value through __rt_load_u64_bi.
- Test: claude_p26_group_keeps_source (exit 2 before; 0 after at -O0 to -O3).

### 20, 22, 24, 27. BigInt errors in list sort, `Map.remove`, structural order, set and map reduce (P0) - `ad41a66ca`

Found on v34, and fixed independently in `main` by v35. The commit adds only the four regression tests
(`claude_p20`, `claude_p22`, `claude_p24`, `claude_p27`), which failed on v34 and pass now.

### 28. An unreadable or corrupt store file was overwritten (P0) - `4bcfff9f5`

- Location: store loading in s1_gap_store.zed and s1_gap_store_aux.zed.
- Cause: an unreadable or corrupt file was treated as an empty store, and the next commit overwrote it.
- Fix: opening fails with #storeOpenFailed and the file is left untouched.
- Test: case `corrupt` in test_claude_p28_store_rtg.sh (failed before; passes at -O0 and -O3).
  w305_store_os_limits now expects the failed load.

### 29. A persistent store lost the types of its keys and values (P0) - `325f2c27b`

- Location: lower_persist_store.zed (new lower_persist_store_emit.zed) and s1_gap_store.zed.
- Cause: the lowering handled every key and value as a string, so int and bool values read back wrong, and a
  store with mixed value types was accepted.
- Fix: keys are int or string, values are int, string or bool, with one type each per store. Anything else is
  a compile error. Opening a file whose key kind differs fails with #storeOpenFailed.
- Test: cases get_int, get_bool, int_key_on_str_file, mixed_values and stored_get_result.
- Limit: a file of bool values and a file of int values are not told apart.

### 30. An unused store `get` result leaked (P2) - `780d8e851`

- Location: lower_persist_store.zed and lower_persist_store_emit.zed.
- Cause: a string returned by `db.get` and then ignored was never released (exit 86 in the leak check).
- Fix: drop the value when the block does not return it.
- Test: case `unused_get`.

### 31. A failed store write was not reported (P0) - `ceead1670`

- Location: s1_gap_store.zed, s1_gap_store_aux.zed and lower_persist_store.zed.
- Cause: the result of writing the file was ignored, so a program went on as if its data had been saved. A
  block that only reads also created or rewrote the file.
- Fix: a block that writes can now fail with the new atom #storeCommitFailed, and the staged changes are
  kept. A block that only reads does not write.
- Effect on callers: an `else` on a block that writes must also handle #storeCommitFailed.
- Test: cases `unwritable` and `read_only`.

### 32. `with store(path)` was silently ignored on some expressions (P1) - `d5c578314`

- Location: lower_persist_store.zed.
- Cause: on any other expression the store was silently ignored, so nothing was saved.
- Fix: compile error "`with store(path)` can only be attached to a `{ ... }` block or a lambda".
- Test: case `map_base`.

### 33. The store saved BigInts as process-local handles (P0) - `7b129a913`

- Location: zed/prelude/rt_exports_s1_gap/s1_gap_store*.zed and
  zed/selfhost/stage1_driver/lower_persist_store*.zed.
- Cause: an int of 2^63 or more is held as a tagged slot number that is only valid in the running process.
  `with store` wrote that word to the file, so a later run read another number or a freed slot and still
  exited 0. The store also kept no reference of its own, and the compiler did not release the reference that
  `get` returns when the result is an int.
- Fix: new store file tag 8 holds the sign, the limb count and the limbs. The store retains BigInt keys and
  values and releases them on overwrite, remove, rollback and close. The compiler releases int `get` results
  at the end of the block, as it does for strings.
- Effect on callers: a store file that contains such an integer cannot be read by older runtimes. Files with
  only small integers and strings are unchanged.
- Test: scripts/tests/test_claude_p33_store_bigint_rtg.sh, 15 cases. Before: 18 failures, with wrong values and
  exit code 0. After: all pass at O0 and O3.
- Limit: store hooks with BigInt keys or values use the changed code but are not tested.

### 36. List `map` and `whereMap` kept freed BigInts (P0) - `f08517646`

- Location: zed/prelude/rt_exports_s1_tail/s1_tail_arr_hof_abi.zed, `s1_arr_map_rc`
  and `s1_arr_where_map_rc`.
- Cause: the closure result is an owned local that is dropped at the end of the
  iteration, and it was pushed without taking a second reference. The list held a
  freed BigInt slot, so `[2^70].map(x -> x)` read a stale handle or stopped with a
  reference count error. The v34 runtime leaked here instead.
- Fix: push with a retaining push. The optional-pair branch of `whereMap` no longer
  joins a borrowed value with an owned one.
- Test: zed/tests/claude_p36_list_map_bigint_rtg_tests.zed. Before: exit 2 at -O0
  and -O3. After: exit 0 at -O0 to -O3.

### 37. `serializeText` printed wrong text after an unused set or map literal (P0) - `5be1b1567`

- Location: zed/selfhost/stage1_driver/ir_opt_cow_overlay_helpers.zed, ov_apply_vmap_and_reorder
- Cause: the overlay pass drops and reorders instructions and renumbers every table that names one, except
  rc_patch_vreg. irb_flush_rc_tables later wrote table offsets into the immediate of unrelated instructions.
  Any unused Map.set before a list, tuple or map serializeText printed wrong text with exit code 0, at every
  optimization level.
- Fix: renumber rc_patch_vreg with the same old-to-new map. ir_opt_cow_overlay_view_ext.zed already did so.
- Test: zed/tests/claude_p37_unused_set_literal_offset_rtg_tests.zed, exit 3 before the fix (O0 and O3) and 0
  after it at O0-O3. Ten random programs that printed wrong text before now match Python.

### 38a. Sets and maps were not converted to the declared integer width (P0) - `0381b07a2`

- Location: zed/selfhost/stage1_driver/lower_box_pred.zed (agg_needs_coerce_d), lower_box_tuple.zed
  (coerce_untagged_word_d, coerce_map_val_ir), lower_box.zed and lower_ret.zed (emit_fn_return_em).
- Cause: a Set was never converted when its element width changed, and a Set or Map result was returned
  without conversion. Map values were written with the word of their own type, not the type of the map. The
  runtime then read a 128-bit key pointer as a number, or a number as a pointer.
- Fix: Set and Map values are rebuilt with the element, key and value type that the target declares.
- Effect on callers: converting to another integer width costs time proportional to the size.
- Test: zed/tests/claude_p40_set_map_width_rtg_tests.zed. Before: segmentation fault (exit 139). After: exit 0
  at O0 to O3 with no leaks.

### 38b. `==` on containers with different integer widths read the wrong words (P0) - `8e78aa6ab`

- Location: zed/selfhost/stage1_driver/lower_zset_ops.zed (common_eq_target).
- Cause: `==` on two containers picked one operand's type as the common type. With [u64] against [int], or
  [u128] against [int], the words of one side were read with the wrong representation.
- Fix: when the element widths differ, both sides are converted to `int`, which holds every value.
- Test: zed/tests/claude_p41_list_eq_mixed_width_rtg_tests.zed. Before: exit 15 (wrong results). After: exit 0
  at O0 to O3.

### 38c. `serializeText` rejected 128-bit integers (P2) - `8b1ca7d1b`

- Location: zed/selfhost/stage1_driver/lower_serialize_text.zed.
- Cause: a 128-bit value held in two registers was not recognized as a concrete value, so the build stopped
  with "`serializeText` requires a concrete value".
- Fix: such a value is converted to `int` first, which prints the same digits.
- Test: zed/tests/claude_p43_serialize_int128_rtg_tests.zed. Before: build error. After: exit 0.

### 38d. Closures passed and returned `u64`, `i128` and `u128` values wrongly (P0) - `51f78a98e`

- Location: zed/selfhost/stage1_driver/lower_rt.zed, lower_guard.zed, lower_ret.zed, lower_surface_ext.zed,
  lower_clo_infer.zed, lam_ret_*.zed, and the new lower_int_fit.zed, lower_closure_widen.zed and
  lam_ret_expect.zed.
- Cause: an argument or result of a closure is one 64-bit word. The caller and the closure could disagree on
  what that word held: a raw u64, a pointer to a 128-bit value, or an `int`. Results were wrong, for example
  `(x: int) -> u128(x)` called with 4 gave a memory address, and a u64 of 2^64-2 came back as -2. The
  type inference of a lambda body also did not know the wide integer types, so some valid calls were
  rejected with "lambda return type in array `map` is unknown".
- Fix: a lambda passed to a list, set or map method takes its parameter types from the elements, and its
  result is converted to the type that the caller expects. A result of unknown type is returned as `int`.
- Effect on callers: a fold over a u64 seed with an untyped lambda now has type `int`.
- Test: zed/tests/claude_p38_closure_wide_int_rtg_tests.zed (before: exit 86 with 13 wrong values) and
  zed/tests/claude_p42_wide_int_lambda_infer_rtg_tests.zed (before: build error). After: exit 0 at O0 to O3.
- Limit: a lambda with untyped parameters stored in a variable is still rejected, as before.

### 38e. A function value with other integer widths was accepted (P0) - `045543c06`

- Location: zed/selfhost/stage1_driver/lower_call_typecheck.zed, using fn_reps_agree in lower_int_fit.zed.
- Cause: a value of type `(u128) -> int` was accepted where `(int) -> int` was expected, because the integer
  types are assignable to each other. Nothing converts the argument of a stored function, so the callee read
  an `int` word as a pointer.
- Fix: function types match only if the parameters and the result have the same representation. A lambda
  written in place is still accepted, because it is compiled for the expected type.
- Test: scripts/tests/test_claude_p39_fn_width_type_rtg.sh, 5 cases. Before: exit 139 and 86. After: a compile
  error, and the valid cases still run.
- Limit: a wide-typed function passed to a generic `(T) -> T` parameter is still accepted.

### 39. A one-field struct used as a map or set key crashed (P0) - `135b38fc5`

- Location: new zed/selfhost/stage1_driver/lower_map_key_kind.zed, used by every place that passes a key kind
  to the runtime (lower_rt_s53, lower_rt_coll, lower_builtins_coll_ctor, lower_map_joins, lower_bimap_remap,
  lower_remap_exec and nine others).
- Cause: a struct with one integer or bool field is stored as the bare field word. The key kind was chosen from
  the type alone, and every struct got the kind "pointer to a structure". The runtime then followed the
  integer as a pointer.
- Fix: s1_map_key_kind_env looks up the struct layout and uses the kind of the single field for such a struct.
- Reproducer: `struct B { x: int }` with `{ B(x: 65536) -> 10 }.len`. Before: segmentation fault (exit 139) at
  O0 and O3, also with the unmodified v34 and v35 compilers.
- Test: zed/tests/claude_p44_one_field_struct_key_rtg_tests.zed covers int, u64, i32, bool and values above
  64 bits, and literals, set, get, remove, index, `in`, equality, group, join and where. Before: exit 139.
  After: exit 0 at O0 to O3 with no leaks. The unit tests audit_claude_s87_c56_c54_c57_codex_t12_rt and
  audit_claude_d8_bootstrap_gate crashed for the same reason and now pass.

### 40. `m as k -> v into ...` never compiled, and its reducer was not typed (P1) - `ca4d30887`

- Location: `lower_expr.zed` `step_machine`; `lower_remap_exec.zed`; `lam_ret_ctx.zed`.
- Cause: the frame dispatcher ended in a wildcard arm that sent every unlisted frame to the STM/lock handler.
  `#remapStep` was never listed, so every remap failed with "internal STM/lock lowering frame dispatch error".
  The existing tests passed because they contain their own copy of the dispatcher. Behind that error, the
  reducer after `><` was called with raw words whatever the value type: `f64` sums were garbage, `u64` sums
  wrapped, and a `u128` sum crashed.
- Fix: list the remap frame and the three STM frames by name, so a missing frame is a compile error. Evaluate
  the reducer after the output value, in the scope outside the remap, and type it as `xs >< f` does: convert the
  value to the integer form the reducer reads, pick the operator version for the type, check the closure type.
- Test: `zed/tests/claude_p45_remap_rtg_tests.zed` does not build before the fix; passes at O0-O3 with strict
  reference counting and no leaks.
- Limit: `>< (++)` is still rejected ("unsupported operator closure"); `>< ((a, b) -> a ++ b)` works. A lambda
  reducer is allocated once per entry.

### 34. The remap collision atom had the wrong name (P3) - `b386d7c43`

- Location: `lower_remap_exec.zed`.
- Cause: a remap whose keys collide failed with `#keyCollision`. The specification (rule P3 in
  `design/01-philosophy-and-overview/01-design-philosophy.md`, the collections chapter and error code 19) calls the
  atom `#collision`, so a handler written from the documentation did not compile.
- Fix: use `#collision`. No remap could be compiled before item 40, so no working program used the old name.
- Test: `zed/tests/claude_p45_remap_rtg_tests.zed` (before: build error, unhandled `#keyCollision`).

### 41. Reject a primed write to a per-step loop binding (P1) - `391ce922d`

- Location: assign_primed_var in zed/selfhost/stage1_driver/lower_util.zed.
- Cause: `.r = 1;` in a loop body binds a new value in every step. Such bindings are added to the list of loop
  variables so that the loop result can expose them, and `.r' = ...` was then accepted as a state update. The
  written value was lost, so the program gave a wrong answer without a message.
- Fix: a per-step binding is not loop state. Writing to it is now the error "unknown loop state variable".
- Test: scripts/tests/test_claude_p46_primed_step_binding_rtg.sh, failed before, passes now.
- Effect on callers: programs with such a write no longer compile. They need `initial .r = ...`.

### 42. Type a constant `[..].concat([..])` as a list (P2) - `5f600dce9`

- Location: ct_infer_mcall in check_consts_ty_ext.zed and the #ctConcat rule in check_consts_ty.zed
  (zed/selfhost/stage1_driver).
- Cause: the constant type table knew `concat` only for strings, so `WORDS: [u32] = [1].concat([2])` was rejected
  with "expected `[u32]`, got `Utf8String`".
- Fix: `concat` on a list constant has the list type, and joining two values of unknown type stays unknown.
- Test: zed/tests/claude_p47_const_list_concat_rtg_tests.zed, did not build before, passes now at O0 and O3.
- Overlap: `e25abdd48` on `main` also changes the type of a constant list `concat`. I have not compared the two.
- `main` also changed how these constants are typed. The two versions conflict in `check_consts_ty_ext.zed` and
  `lam_ret_want.zed`; this branch has not been merged with that change yet.

### 43. Infer results of unannotated functions, methods and constants (P0) - `3621235d0`

- Location: new zed/selfhost/stage1_driver/check_ret_refine.zed, called from check.zed and check_discard_fail.zed.
- Cause: the signature pass gives an unannotated function the type "unknown" when it cannot type the body, for
  example because the body calls a function declared later. Nothing revisited that answer, and methods were
  assumed to return `int`. Floats printed as their raw bits, strings lost their quotes in serializeText, and
  failure atoms were not reported to the caller.
- Fix: after all signatures are known, the unknown result types are inferred again with the complete lambda body
  typing until nothing changes.
- Test: zed/tests/claude_p48_unannotated_result_rtg_tests.zed, failed before, passes now at O0 and O3.
- Effect on callers: a failure atom that was hidden before must now be handled.
- This commit had a fault: it rejected every unannotated function whose body only performs an effect,
  including `main`. Item 62 fixes it. `main` has this commit as `8feb447f5` and needs item 62 as well.

### 44. Accept module constants the constant evaluator cannot fold (P2) - `9105da66a`

- Location: register_scalar_or_fallback_const in zed/selfhost/stage1_driver/check_consts.zed.
- Cause: a string constant, and some integer constants, whose initializer the evaluator does not support were
  rejected with "unsupported string constant initializer". Constants of other types already fell back to a value
  computed by a getter function.
- Fix: string and integer constants use the same fallback.
- Test: zed/tests/claude_p49_const_getter_fallback_rtg_tests.zed, did not build before, passes now at O0 and O3.

### 45. Type untyped lambdas from every position with a declared type (P0) - `1782091c8`

- Location: extract_lam_ctx_expect in zed/selfhost/stage1_driver/lam_ret_ctx.zed; new lam_ret_want.zed.
- Cause: the declared function type was used only for a lambda passed directly as a call argument. In a binding,
  an `if`, `match` or block result, a struct field, `with`, a list, map or tuple element, a comprehension or loop
  state, the parameters had no type and the body was compiled as integer code, so `f: (f64) -> f64 = (x) -> x + x`
  gave `inf` for 1.5.
- Fix: the expected type is passed down through these positions.
- Test: zed/tests/claude_p50_lambda_position_types_rtg_tests.zed, failed before, passes now at O0 and O3.
- Limit: a lambda in a position without any declared type is not covered.

### 47. Keep the parentheses of a lambda that is a whole block (P2) - `cb48bf590`

- Location: zed/selfhost/syntax/format/prec.zed, canon_expr_ext.zed and expr.zed.
- Cause: `{ ((x) -> x + x) }` was printed as `{ x -> x + x }`, which does not parse. The formatter checks its own
  output, so it refused the file with "internal formatter check failed"; no file was damaged.
- Fix: parentheses are printed when a block consists of a single lambda.
- Test: scripts/tests/test_claude_p52_fmt_lone_lambda_block_rtg.sh, 2 of 3 checks failed before, all pass now.
  455 files sampled from the repository format the same as before.

### 46. Give untyped lambda parameters a type instead of compiling them as integers (P0) - `4764791cd`

- Location: plan_lambda_sig_params in zed/selfhost/stage1_driver/lam_ret_plan.zed, want_ty_at in lam_ret_want.zed,
  step_ops in lower_ops.zed; new lam_ret_param.zed.
- Cause: a lambda or local function parameter with no annotation and no declared type from its position kept the
  type "any". Its body was compiled as integer code and every argument was accepted, so `f = (x) -> x + x; f(1.5)`
  gave 9218868437227405312 and `((a, n) -> a + n)(1.5, 2.5)` gave 9222246136947933184. The payload type of an atom
  was not used either, so `#ready(x -> x + x)` with a declared `f64 -> f64` payload gave `inf`.
- Fix: a parameter takes its type from, in this order: the declared type at its position, now including atom
  payloads, `else` fallbacks and the result type of an enclosing lambda (new field LowerRo.clo_ret_ty); the
  arguments, for a lambda called where it is written; the other operand in the body; `int`, as for top-level
  functions. Arithmetic or an ordering comparison on an operand whose type is still unknown is now an error.
- Test: scripts/tests/test_claude_p53_untyped_param_rtg.sh, 19 of 32 checks failed before, all pass now.
- Limit: a parameter that is never used in arithmetic or a comparison, such as `f = (x) -> x`, stays untyped, and
  `f(1.5)` still prints the bits of the number.
- Effect on callers: `f = (x) -> x + x; f(1.5)` is now an error; write `(x: f64) -> x + x`.

### 48. Reject `++` on operands that are not text, bytes or lists (P0) - `e01a30ede`

- Location: step_bin_concat_em in zed/selfhost/stage1_driver/lower_ops_ext.zed.
- Cause: when neither operand was a list, both were passed to the string runtime function without looking at their
  types. `n ++ "a"` with `n: int` compiled, and the program read the integer as a string pointer and crashed. The
  same happened with floats, booleans, u8 and unions such as `Utf8String | int`; a set gave a wrong string.
- Fix: both operands must be `Utf8String` or both `Bytes`, apart from failure atoms. A value whose type the
  compiler does not know is still accepted.
- Test: scripts/tests/test_claude_p51_concat_operand_types_rtg.sh, 10 checks failed before, all pass now.
- Effect on callers: `Utf8String ++ Bytes` is now an error; it could build a string that is not valid UTF-8.

### 49. Reject comparisons between values of unrelated types (P0) - `e3963ec8f`

- Location: step_ops in zed/selfhost/stage1_driver/lower_ops.zed; new lower_cmp_types.zed.
- Cause: a comparison chose its machine code from the type of one operand and did not look at the other. With
  `n: int`, `"s" == n` and `n < "s"` read the integer as a string pointer and crashed; a struct compared with an
  int, a bool or a tuple, a map compared with a set, and `()` compared with an int all gave `true`.
- Fix: the two types must be comparable with each other, member by member for unions. A value whose type the
  compiler does not know is still accepted.
- Test: scripts/tests/test_claude_p54_comparison_types_rtg.sh, 13 of 24 checks failed before, all pass now.
- Effect on callers: a comparison of unrelated types, always wrong before, is now an error.
- This commit had a fault: comparing values of a recursive type crashed the compiler. Item 58 fixes it.

### 50. Reject union, intersect and diff of sets with different element types (P0) - `4d49368df`

- Location: lower_set_method in zed/selfhost/stage1_driver/lower_rt.zed.
- Cause: the argument was passed to the runtime without comparing its type with the receiver, which picks how
  elements are compared. `{"a"}.union({1})` read an integer as a string pointer and crashed, `{1}.union({"a"})`
  held an address as an integer, and a list argument gave a wrong set.
- Fix: the argument must be a set with the receiver's element type. A value whose type the compiler does not know
  is still accepted.
- Test: scripts/tests/test_claude_p55_set_operand_types_rtg.sh, 7 of 14 checks failed before, all pass now.
- This commit had two faults: it rejected some valid set unions in the compiler itself (item 59) and all
  operations on sets of different atoms (item 63).

### 51. Check and convert the arguments of builtins that call the runtime (P0) - `34dfca32f`

- Location: try_lower_ext_builtin_call_cap in zed/selfhost/stage1_driver/lower_builtins_ext.zed; new
  lower_builtin_args.zed. Some helpers moved to lower_iset_ctor.zed to stay below 500 lines per file.
- Cause: the word of each argument was passed on, whatever its type was, and extra arguments were dropped.
  `gcd("abc1", 12)` gave 12, `int_to_dec("ab1")` printed an address, `bytes_to_hex(1)` and `writeStdout(1)`
  crashed, `gcd(12, 18, 5)` gave 6. A u128 was cut to its low word (`isqrt` of 2^65 + 3 gave 1) and a u64 from
  2^63 on was read as a negative number (`isqrt` gave 0, `sign` gave -1).
- Fix: a table gives the number and types of the arguments. 64-bit and 128-bit machine integers are converted to
  `int` first. In `@cryptosafe` code, which must not call the runtime on a secret, a 64-bit word is still passed
  unchanged and a 128-bit integer is an error.
- Test: scripts/tests/test_claude_p56_builtin_arg_types_rtg.sh, 23 of 30 checks failed before, all pass now.
- Effect on callers: a wrong number or type of arguments is now an error.

### 52. Do not mix Utf8String and Bytes in concat, replace and split (P1) - `da398f865`

- Location: zed/selfhost/stage1_driver/lower_rt_str.zed.
- Cause: any text or bytes argument was accepted for either receiver and the result took the receiver's type, so
  `s.concat(b)` with `b: Bytes` could build a `Utf8String` that is not valid UTF-8.
- Fix: the argument must have the type of the receiver.
- Test: scripts/tests/test_claude_p57_text_method_args_rtg.sh, 5 of 9 checks failed before, all pass now.
- Effect on callers: convert explicitly, for example `s.bytes.concat(b)`.

### 53. Compute iroot and ilog exactly for integers of more than 64 bits (P1) - `a438f1d9b`

- Location: s1_math_iroot and s1_math_ilog in zed/prelude/rt_exports_s1_gap/s1_gap_int_math.zed.
- Cause: the loops stopped after 63 or 64 steps, the square root started at bit 62, and every root with k >= 63
  was taken to be 1. So `ilog(2, 2^65)` gave 64, `iroot(2, 2^65)` gave 4294967295 and `iroot(70, 2^140)` gave 1.
- Fix: no step limits (each loop ends by its own condition); the square root uses the exact s1_math_isqrt; the
  root is 1 only when k > ilog2(n).
- Test: scripts/tests/test_claude_p58_big_iroot_ilog_rtg.sh, 9 of 20 checks failed before, all pass now. The
  runtime archive must be rebuilt for the fix to take effect.

### 55. Keep sat_mul inside the 64-bit range when one operand is negative (P2) - `e701b8838`

- Location: s1_math_sat_mul in zed/prelude/rt_exports_s1_gap/s1_gap_int_math.zed.
- Cause: the overflow test compared an operand with `limit div other`. For a positive divisor `div` rounds down,
  so with a negative limit the test missed the products just past it: `sat_mul(3, -3074457345618258603)` gave
  -9223372036854775809.
- Fix: the exact product is computed and then limited to the range, as s1_math_sat_add does.
- Test: scripts/tests/test_claude_p59_sat_mul_range_rtg.sh, 2 of 14 checks failed before, all pass now. The
  runtime archive must be rebuilt for the fix to take effect.

### 57. Return Bytes pieces from Bytes.split (P2) - `bc77106b4`

- Location: `lower_str_bytes_method` in `zed/selfhost/stage1_driver/lower_rt_str.zed`; the same type was given
  in `lam_ret_methods.zed`, and `check_consts_ty_ext.zed` had no entry for it.
- Cause: `split` returned `[Utf8String]` for both receivers. Splitting `"é".bytes` at its second byte gave a
  `Utf8String` holding the single byte C3, which is not valid UTF-8.
- Fix: `split` on `Bytes` returns `[Bytes]`. The runtime result does not change, only its type.
- Test: `scripts/tests/test_claude_p60_bytes_split_type_rtg.sh`.
- Limit: a program that used the pieces as text no longer compiles. No file in this repository did.

### 58. Compare recursive types without endless recursion (P0) - `241b2f512`

- Location: `cmp_types_overlap` in `zed/selfhost/stage1_driver/lower_cmp_types.zed`, added by item 49.
- Cause: the check followed the payload of each atom that both types contain. With
  `type Chain = #end | #wrap(Chain)`, `a == b` followed `Chain` into itself until the compiler crashed.
  Four of the compiler's own test programs crashed it this way.
- Fix: the pairs of types still to compare are kept in a list, and each pair is visited once.
- Test: `scripts/tests/test_claude_p61_recursive_compare_rtg.sh`. Two of its three checks crashed the compiler
  before; all pass now.

### 59. Pass the alias set itself when merging unit tables (P2) - `a4e5e2793`

- Location: `rescale_call_args_units_recv` in `zed/selfhost/stage1_driver/static_units_lower.zed`.
- Cause: it passed `Set().union(unit_aliases.keys())`. `union` takes a set, and before item 50 it read a list
  argument as if it were one, which gives a wrong set. After item 50 the compiler rejected this call, so it could
  not compile itself.
- Fix: `unit_aliases` already is the `Set(Utf8String)` that the function needs, so it is passed unchanged.
- Test: `zedc check zed/selfhost/stage1_driver/static_units_lower.zed` failed before and passes now, and the
  compiler compiles itself again.
- Limit: no program was found in which the wrong set changed the result of a unit conversion.

### 60. Stop the nested range check from rejecting Bytes values (P1) - `6a0bec121`

The nested range checker modeled `Bytes` as the array type `[int[0..=255]]`
and gave the property `.bytes` no type at all. Nearly every `Bytes` value
passed to, returned from, bound to or stored in a `Bytes` slot was therefore
rejected with "array expression violates nested ... range".

RED: `g(s: Utf8String) -> Bytes = s.bytes` is rejected.

Fix: `Bytes` is its own type in the checker, with elements 0..=255. `Bytes(..)`,
`.bytes()` and `.bytes` produce it. A program's own `local type Bytes` or
struct of that name still takes precedence (the compiler's own source has
two). `nty_for_key` moved to `static_range_nested_ty_ast.zed` for the file
length limit.

Test: scripts/tests/test_claude_p62_bytes_range_check_rtg.sh (14 checks,
8 RED before, 3 rejecting controls).

Limits: the separate scalar range check still does not know the element range
of a `Bytes` value read through the property `.bytes`, `++`, `.slice` or
`.chunks`, so passing such an element to an `int[0..=255]` parameter is
rejected, as before.

### 61. Accept wave graphs whose outer scope reads an inner feedback loop (P1) - `17aa1b351`

`wave_validate_graph` must reject a graph only if a cycle without a delay
contains a node of the scope being checked. The exported runtime check
(`s1_tail_wave_memo_abi.zed`) peeled off nodes with no remaining inputs and
rejected every scope node left over. Nodes downstream of a legal inner loop
are also left over, so a graph with an inner delayed loop feeding an outer
node was always `#invalid`.

RED: [0,1,1,0] with edges (0,1,2,0,0) (1,2,0,0,0) (2,1,1,1,0) (2,3,3,0,0)
gives #invalid; w167_28 (C77) exits 1.

Fix: find strongly connected components (iterative Tarjan over the same
scratch mapping), as `rt_core/rt_dbsp_wave.zed` already does, and reject only
a component of more than one node that has a node at the scope. Self-loops are
still rejected while the edges are read.

Test: scripts/tests/test_claude_p63_wave_graph_rtg.sh (12 checks, 4 RED
before, 8 rejecting controls). 600 random graphs against a separate reference:
7 wrong before, 0 after. 50k to 400k nodes: 8.0x instructions; about 8% more
instructions than the old check.

Limits: one pass per distinct scope level, and finding the distinct levels is
quadratic in the number of nodes when every node has its own level (not
changed). The runtime archive must be rebuilt.

### 62. Let an effect-only body return () (P1) - `c1c4a3768`

- Location: `ret_unit` in `zed/selfhost/stage1_driver/lower_ret.zed`, new `void_ret_as_unit` in
  `lower_ret_check.zed`.
- Cause: a body that only performs an effect (`m.stdout <- "a";`) has the internal type `#void`. The result check
  compared it with the result type `()` and found a mismatch. Functions with an explicit `-> ()` were always
  rejected. Since 3621235d0, which infers the result type of unannotated functions, those were rejected too,
  including `main(m: MainArgs) { m.stdout <- "a"; }` and 15 programs in `zed/corpus`. That second part is a
  regression I introduced.
- Fix: when the result type admits `()`, an effect-only body returns `()`.
- RED: 14 of 18 checks fail on the branch before this commit; 10 of 18 fail on the unmodified v35 compiler.
- Test: `scripts/tests/test_claude_p64_effect_only_unit_result_rtg.sh` (18 checks, O0 and O3).
- A tree that took 3621235d0 alone (on `main` it is 8feb447f5) needs this fix as well.

### 63. Accept set operations on sets of different atoms (P0) - `11336cdf2`

- Location: `lower_set_method` in `zed/selfhost/stage1_driver/lower_rt.zed` and
  `resolve_set_bytes_method_ty` in `lam_ret_methods.zed`.
- Cause: 4d49368df made set operations require equal element types. Every atom is its own type, so
  `{#red}.union({#amber})` was rejected. Before that commit it was accepted with the wrong result type
  `Set(#red)`, and a `match` on an element read `#amber` as `#red`.
- Fix: sets whose element types differ only in atoms are accepted, and `union` has the merged element type.
  Differing payloads of the same atom, and element types other than atoms, are still rejected.
- RED: 14 of 24 checks fail before this commit; 14 of 24 fail on the unmodified v35 compiler.
- Test: `scripts/tests/test_claude_p65_atom_set_operations_rtg.sh` (24 checks).
- Consequence: a `match` over the elements of such a union must now cover the added atoms.

### 64. Reject extra file arguments of zedc build and emit-obj (P2) - `fd1d35f7d`

- Location: `parse_host_build_opts_for_host` in `zed/selfhost/bins/zedc_host/host_build_opts.zed`.
- Cause: positional arguments after the last one used were ignored. `zedc build a.zed b.zed` built only `a.zed`
  and exited 0.
- Fix: usage error, exit 2, with the message `zedc-cross` already gives: "unexpected extra argument 'b.zed'".
- RED: 3 of 5 checks fail before this commit.
- Test: `scripts/tests/test_claude_p66_build_extra_argument_rtg.sh`.
- No script in the repository passes an extra argument.

### 65. Reject float literals outside the range of their type (P2) - `252323c71`

- Location: new `zed/selfhost/stage1_driver/static_float_lit_range.zed`, called from `ws_static_check.zed` and
  `ws_static_check_par.zed`.
- Cause: `1.0e999` compiled to infinity and `1.0e-999` to zero. The specification
  (04/02-domains-and-solvers.md, decimal literals) makes both a compile error.
- Fix: one pass over the literals in expressions and patterns of each unit, for `f64`, `f32`, `f16` and `bf16`.
  It adds 0.1% to the instruction count of `zedc check`.
- RED: 12 of 19 checks fail before this commit.
- Test: `scripts/tests/test_claude_p67_float_literal_range_rtg.sh`.
- None of the 89081 float literals under `zed/` is rejected.
- Limits: a literal without a suffix that takes a narrower type from its context (`x: f32 = 1.0e39`) is checked
  against `f64` only. The 4, 6 and 8 bit formats, which saturate, and `f128`/`tf32` are not checked.

### 69. Check that `zedc build` programs use the runtime page pool (P2) - `29d3d34dd`

a0130dbf3 added `--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap` to the link command without a test. Without the flags
every short-lived runtime buffer costs one mmap, one page fault and one munmap.

The new test builds a loop of 20,000 number-to-text conversions at O0 and O3 and counts page faults.
RED with a compiler from before that fix: 40047 and 40045 page faults. GREEN after it: 46 and 44.

### 70. Do not copy the list in match xs.pop() when the #empty arm reads it (P2) - `d8f138c55`

- Location: `popped_list_name` and `bind_popped_empty`, used by the `match` lowering in
  `zed/selfhost/stage1_driver/` (`lower_match.zed`, `lower_match_util.zed`, `lower_frames.zed` and callers).
- Cause: `match xs.pop() { #empty -> (xs, ..), (rest, x) -> .. }` kept a second reference to `xs` for the
  `#empty` arm. The runtime then copied the whole list at every pop, so emptying a list took quadratic time.
- Fix: in the `#empty` arm `xs` is known to be empty, so the name is bound to a new empty list there.
- RED: 8 times the length took 62.4 to 62.9 times the instructions in 4 checks; now 8.0 times.
- Test: `scripts/tests/test_claude_p70_pop_empty_arm_cost_rtg.sh`.
- Limits: three forms still copy the list at every pop: `xs.pop() else #empty -> (xs, ..)`, a list that is a
  field of a struct, and `xs.slice(0, xs.len - 1)`.

### 71. Store lists of @unboxed structs like every other list (P0) - `bf84783ae`

- Location: new `structs_for_lowering` in `zed/selfhost/stage1_driver/s1_unboxed_check.zed`, called from
  `mod_graph.zed` and `check.zed`.
- Cause: `[U]` with an `@unboxed` struct `U` had inline storage in literals, indexing and some loops, while other
  list operations and the runtime treated each element as one word. Mixing them gave wrong values or crashed.
- Fix: the `@unboxed` rules are still checked, then the mark is removed before lowering, so `[U]` has the
  ordinary list layout in every operation.
- RED: 13 checks fail before this commit.
- Test: `scripts/tests/test_claude_p71_unboxed_struct_list_rtg.sh`.
- Limits: this departs from the specification, which promises inline storage (02-lexical-and-syntax/02 section
  2.6, numerics section 8.5). In a benchmark (200,000 structs of 3 fields, 50 passes) it takes 2.2 times the
  instructions, 2.5 times the cycles and 2.1 times the memory of the inline layout. `.asPtr()` on `[U]` is now
  rejected with `E_FFI_BORROWED_NON_CONTIGUOUS`. Bringing inline storage back needs support in every list
  operation of the runtime.

### 72. Store [f32] and complex, quat and oct lists like every other list (P0) - `29f495977`

- Location: `lower_agg.zed` (`finish_array_lit`, indexing), `lower_is_payload_lit_aux.zed` (`#finiteFloat`),
  `lower_borrowed_ffi.zed` in `zed/selfhost/stage1_driver/`.
- Cause: list literals and `xs[i]` used a packed layout (4 bytes per `f32`, inline components for the others),
  while `push`, `map`, `for`, `slice`, `++` and every other operation used one 8-byte word per element. A list
  built one way and read the other gave wrong values or crashed. Introduced by `e7687d1f2` (2026-12-28).
- Fix: literals and indexing use the one-word layout as well.
- RED: 18 of 23 checks fail before this commit.
- Test: `scripts/tests/test_claude_p72_flat_list_layout_rtg.sh`.
- Of 162 existing tests of these layouts, 29 that failed now pass and none got worse.
- Limits: these lists no longer have the packed layout, so they take more memory. `.asPtr()` on `[f32]` is now
  rejected with `E_FFI_BORROWED_NON_CONTIGUOUS`, because the elements are not 4 bytes apart.
  `lower_arr_packed.zed` is now used only by its own unit test.

### 79. Do not take an integer for a reference because it is a small multiple of 8 (P0) - `16d80f1d8`

- Location: `emit_is_heap_cond` in `wasm_rt_embed_v091.zed`, used by `s1_ptr_is_heap`, `s1_any_rc_dup` and
  `s1_any_rc_drop`; the allocator in `wasm_rt_embed_alloc.zed`.
- Cause: for a value of unknown type the wasm32 runtime took every multiple of 8 below the end of the heap for a
  reference, and then changed the count word in front of that address, which can lie inside a live object.
- Fix: the allocator stores `address xor constant` in the unused second header word of a live block and clears it
  when the block is freed. `emit_is_live_ptr` accepts an address only if that word matches, or if it is static data.
- RED: a closure holding `i * 8` in a loop trapped (exit 134) at O0 and O3; now it prints the right sums.
- Test: `scripts/tests/test_claude_p79_wasm_int_taken_for_reference_rtg.sh`.
- Limits: an integer equal to the address of an object that is alive is still taken for a reference to it. Wasm
  addresses are small, so this can happen. A complete fix needs a tag in the unused upper half of a reference, or a
  heap that starts at a high address.

### 80. Pass the alias set, not a list of its keys, to the unit tables (P0) - `284e044e3`

- Location: `mt_of_ro` in `zed/selfhost/stage1_driver/static_units_lower_wire.zed`.
- Cause: `Set().union(unit_aliases.keys())` passes a list where `Set.union` needs a set. Older compilers accept
  that and the runtime reads the list header as a set header, so the result contains arbitrary names or the
  compiler crashes. Came in with `c70c206af`/`ab8019d25` on `main`.
- Fix: `unit_aliases` already is the needed set; use it directly.
- RED: a compiler with fix 50 refuses to build the compiler: `mt_of_ro] E_TYPE_MISMATCH: type mismatch in call to
  union arg #0: expected Set(_), got [Utf8String]`. Compiled with v35, a small program with the same expression
  prints `true` for a name that is not in the set and then ends with a segmentation fault. Now the compiler builds.
- Test: building the compiler; the `union_list` case of `scripts/tests/test_claude_p55_set_operand_types_rtg.sh`
  covers the rejected call. The commit message names a `p50` script, which does not exist.
- Limits: the effect on the unit checker of `main`'s own v37f build was not measured.

### 82. Count the reference when a field of a generic struct is read (P0) - `8ea76f126`

- Location: `s1_box_get_rc_word` in `wasm_rt_embed_core.zed` and `wasm_rt_embed_box_take.zed`.
- Cause: the native runtime adds a reference to the field it returns and reports whether the field is a counted
  reference. The wasm32 version did neither, so the field was freed with the struct while still in use.
- Fix: `emit_box_get_rc_word_rt` does what the native function does, using the field loader of `s1_box_take`.
- RED: two BigInts read from temporary generic structs printed wrong numbers and then trapped (exit 134) at O0 and
  O3; now they print correctly.
- Test: `scripts/tests/test_claude_p82_wasm_box_field_retain_rtg.sh`.
- Limits: none known.

### 74. Containers built by generic functions own their elements (P0) - `f844a4605`

- Location: every place that stores a word of type `T` in a container: list literal, `push`, `fold`, `loop`,
  `for`, `map`, `scan`, map and indexed definitions, joins, `where`, structs, tuples, closures
  (`lower_agg.zed`, `lower_for.zed`, `lower_coll_ext.zed`, `lower_box_tuple.zed`, `rc_lower.zed` and others),
  and the wasm32 runtime's list `push` and `set` (`wasm_rt_embed_arr.zed`).
- Cause: the "elements are counted references" flag was computed from the static type. For a type parameter
  that gave a constant 0, so the container neither kept its elements alive nor released them. `mk(x: T) -> [T]
  = [x]` called with text returned a list whose element was freed after the first read: the second read
  printed other data. Structs, tuples and closures leaked instead. One cause, three symptoms: use after free
  (item 74), leaks in generic functions (item 75) and the O3-only leak of a generic repeat, which this branch
  had introduced (item 77). On wasm32, `push` and `set` also ignored the list's own flag, unlike the native
  runtime.
- Fix: new `rc_word_flag.zed`. For a word of unknown type the flag is computed at run time from the word
  itself (`s1_word_rc_flag`, `s1_words_rc_flag`), with the test `s1_any_rc_dup` already uses. Known types are
  unchanged. wasm32 `push` and `set` now merge the caller's flag with the list's flag and store the result, as
  native does.
- RED: 118 of the 350 checks of the new test fail before (wrong text, exit 86 for a leak, exit 134 on wasm32).
- Test: `scripts/tests/test_claude_p74_generic_container_ownership_rtg.sh`: 18 ways to build a container, 5
  element types (integers are the negative control), O0 and O3, strict reference counts and leak check, native
  and wasm32.
- Limits: the runtime archive must be rebuilt (two new symbols). A native integer of unknown type that equals
  the address of a live object is taken for a reference, as in `s1_any_rc_dup` before. On wasm32, where
  addresses are small numbers, that would be likely, so there the element is kept alive for good and never
  freed: no wrong data, but such elements are not reclaimed. Structs of more than 48 words built in generic
  functions can still leak. List building in a generic function costs about 11% more instructions.

### 84. Accept generic functions in `zedc check` (P1) - `ac2a85714`

- Location: `zed/selfhost/bins/zedc_host/host_type_check.zed`, `zed/selfhost/zedc_full/boot_type_check.zed`
  and `zed/selfhost/zedc_full/builtin_type_names.zed`.
- Cause: the unknown-type check of `zedc check` accepted a single-letter type parameter only inside a generic
  struct. Generic functions declare no parameters (`id(x: T) -> T = x;`), so the letter was reported as an
  unknown type, although `zedc build` accepts the same program and the specification
  (`design/02-lexical-and-syntax/01-lexical-structure.md`) defines it as a type variable.
- Fix: new module `signature_types.zed` lists the types written in a function's own signature. The letters
  found there are type variables in scope for that function's signature and body, and nowhere else.
- RED: `id(x: T) -> T = x;` passed `zedc build` and failed `zedc check` with an unknown-type error, on v35 and
  on this branch before the fix.
- Test: `scripts/tests/test_claude_p84_check_generic_functions_rtg.sh` (14 cases: generic functions, lists,
  function types, bodies, imported functions; negative controls: a misspelled type, a letter that the
  signature does not contain, a letter in a constant). Before: 7 fail. After: 14 pass.
- Limits: type variables of the form `T1` are in the specification but are still rejected by the lowering.

### 66. Check long `+`, `++` and `else if` chains without copying the work lists (P2) - `49750cd0c`

- Location: `zed/selfhost/stage1_driver/`: `static_check.zed`, `static_check_aux.zed`, `static_ext.zed`,
  `static_ext_calls.zed`, `static_ext_elem.zed`, `check_int_ranges.zed`.
- Cause: the unit check of a binary operator inferred both operands again at every level of the chain, each
  time with an empty cache, so a chain of n terms cost n^2. `is_unbound_exposed_block` copied its work list at
  every step.
- Fix: a chain of binary operators is checked once from its innermost operand outward, with one inference
  cache for the whole chain; the inference function takes and returns that cache. The work list is now popped
  in the form that keeps its reference count at 1.
- RED (retired instructions, 8 times the input): `+` 49.9x, `++` 52.3x, `else if` 103.8x on v35.
  After: 14.0x, 13.1x, 35.3x.
- Test: `scripts/tests/test_claude_p69_check_chain_scaling_rtg.sh`, with negative controls showing that unit
  errors at the start, middle and end of a chain are still reported.
- Limits: still more than proportional. The remaining cost is in other walkers that copy their work lists
  (audit item 78), so the test's limits are 20x, 20x and 45x, not the 9.5x target.

### 76. Carry secret labels through every call of a generic function (P1) - `106fe52da`

- Location: `check_fn_ret_facets` (`static_ext_calls.zed`), call results in `static_field_facets_types.zed`,
  `static_taint_infer_engine_aux.zed`, `static_taint_d16_consts.zed` and `static_taint_s80_refine.zed`; new file
  `static_taint_generic.zed`.
- Cause: a parameter of type `T` carried a label meaning "accepts anything". Inside the function's own body the
  same label was read as a secret, so `opt(x: T, k: bool) -> T | #none` was rejected although nothing was secret.
  At calls, the label of the argument reached the result only when the function was called by name and returned
  `T` itself. `s.id()`, `1 ~snd~ s`, `ap(s, f)` with `ap(x: T, g: T -> U) -> U`, and results such as `-> bool`
  lost it, so a secret could reach a public result without an error.
- Fix: the body check uses a separate marker for type parameters. At every form of call the result carries the
  labels of the arguments bound to generic parameters, unless the return type already shows where they go.
  Functions marked `@sanitizer` or `@declassify`, and those returning `#clean`, are exempt.
- RED: 10 of 23 checks failed before (1 valid program rejected, 9 leaks accepted).
- Test: `scripts/tests/test_claude_p76_generic_function_labels_rtg.sh`, 0 failures after.
- Limits: the rule is cautious. The result of `cnt(xs: [T]) -> int` on a list of secrets is secret,
  and so is that of `fst(3, s)` with `fst(a: A, b: B) -> A`, which was accepted before. A call that passes any
  argument by name counts all arguments.
  Programs that leaked this way, or that relied on such a result being public, are now rejected; `@declassify`
  states the intent. Covers items 76, 85 and 86.

### 73. Hand C a list pointer only when C can read the elements (P1) - `ff9340ea9`

- Location: `s1_borrowed_elem_is_contiguous` in `zed/selfhost/stage1_driver/lower_borrowed_ffi.zed`.
- Cause: every list element is stored as an 8-byte word, but `xs.asPtr()`, `xs.asMutPtr()` and
  `BorrowedBuf(xs)` accepted `[bool]`, `[u8]`, `[i16]`, `[i32]`, `[i128]` and `[int]` too. The specification
  (5.6, section 3.2) promises C elements of 1, 2, 4 or 16 bytes for these and says that `[int]` is rejected.
  A C function declaring `const int32_t *` would have read wrong values.
- Fix: only `i64`, `u64` and `f64` elements are accepted; the error names them.
- RED: 18 of 26 checks failed before.
- Test: `scripts/tests/test_claude_p73_borrowed_pointer_elements_rtg.sh`, 0 failures after;
  `tests/w213_08_borrowed_ffi_rtg_tests.zed` now expects `[int]`, `[u8]`, `[i128]` and `[bool]` to be rejected.
- Limits: the packed layouts that the specification describes are not implemented, so the narrow types stay
  unsupported. Programs that passed `[int]` must use `[i64]`. The wrong reads were inferred from the layout; no C
  function was run.

### 90. Repair the helper that kept 37 audit tests from building (P2) - `a3e04b90a`

- Location: 37 files `audit_*` in `zed/selfhost/stage1_driver/tests/`.
- Cause: their text-search helper compared `a.byte_at(i) else ..` with `needle.byte_at(j)`. The second call can
  fail with `#outOfBounds`, and the comparison did not handle it, so the compiler rejected the files. Most of
  the repository's regression tests for secret labels therefore checked nothing.
- Fix: the second call now has its own `else` arm.
- State after this change: 11 of the 37 still do not build because of other errors in their own helpers, and 4
  exceed the build time limit I used. Of those that run, some exit with a nonzero failure code. The result of
  each file is the same with the compiler from before and after this branch's label changes, so these are not
  regressions from those changes. I have not investigated them yet; item 90 in `CLAUDE_AUDIT.md` lists them.

### 91. Prove that secret `int` conversions cannot expose a BigInt handle (P0) - `46c10cab5`

- Location: `emit_prim_to_int` and `emit_int_to_prim` in `zed/selfhost/stage1_driver/lower_int_prim.zed`.
- Cause: since `327036aa5`, conversions between `int` and a fixed-width type are skipped for secret values in
  `@cryptosafe` functions, because the runtime conversion branches on the value. That is only right if the value
  is not a BigInt. Otherwise the function computed with the BigInt's internal handle, or returned a large `u64`
  that was then read as a handle.
- Fix: new module `lower_secret_words.zed`. Lowering records each skipped conversion, and when the function is
  complete every one of them must be proved: the value comes from word arithmetic, constants, or parameters with
  a declared range. What cannot be proved is a compile error that says to keep the width or declare a range.
- RED: 16 of 22 cases in the test failed with `main`'s version: results such as 6504680288289816577 instead of a
  sum, and leaked BigInts (exit 86).
- Test: `scripts/tests/test_claude_p91_cryptosafe_secret_conversions_rtg.sh`; all cases pass after the fix. All
  37 `@cryptosafe` modules of the repository compile.
- Limits: a secret `int` parameter without a range can no longer be converted to a fixed width. Every mask or
  shift on a secret `u64` is still rejected by the older `E_CRYPTOSAFE_UNBOUNDED_INT` check, although it is safe.

### 94. Read the payload of `#syntaxError` as the integer it is (P2) - `e6a62f7ad`

- Location: `t01` to `t05` in `zed/tests/port_rust_suites/grammar_codecs/`, and
  `t12_struct_grammar_pe_compile_interval_set.zed` in `zed/tests/pure_zed_pre_retire_parity/`.
- Cause: the tests matched `#syntaxError(e)` and read `e.pos`, but the payload is the position itself. Newer
  versions of the compiler reject the field access, so the files did not build.
- Fix: the pattern is now `#syntaxError(pos:)`, and `t12` uses `#syntaxError(_)`.
- State after this change: `t01` and `t02` pass all checks. `t05` passes 1 of 3, and I have not yet looked at the
  other two. `t03`, `t04` and `t12` use grammar features without a codec (item 96) and do not build.

### 96. Reject grammars without a codec instead of returning the input (P0) - `72e2cdd8e`

- Location: `lower_grammar_parse_or_any` in `zed/selfhost/stage1_driver/lower_grammar_codec.zed`, and the text
  plan and scanner in `lower_grammar_codec_plan.zed`, `_lex.zed`, `_text.zed` and `_text_scan.zed`.
- Cause, item 96: if a grammar could not be compiled, `parseText` and `parseBytes` fell through to a generic
  runtime function that wrapped the input bytes and returned them as the parsed struct. Every input was
  accepted, and reading a field read the wrong memory. `parseTextRecovering` always did this.
- Cause, item 97: `int`, `f64` and `bool` fields of a text grammar were stored as pieces of text but typed as
  numbers, so reading, updating or serializing such a field used an address as the number, or crashed.
- Fix: a grammar type without a compiled codec is a compile error that lists the unsupported constructs. Scalar
  text fields are converted when parsed and formatted when serialized. Token patterns that are sequences or
  alternatives of literals, and repetition of a class, are compiled exactly.
- RED: 14 of 18 cases of the test fail on v35 and on `main` at `327036aa5`. `V(x: 1, y: 2).serializeText`
  exited 139.
- Test: `scripts/tests/test_claude_p96_grammar_codec_rtg.sh`, all pass after the fix (4 are controls).
- Programs that no longer build: corpus `07-json-parser` (recursive grammar; it built before but printed wrong
  output), and 11 test files that use recursion, `sep`, tagged groups or `parseTextRecovering`. None of them
  passed before: eight crashed (exit 139), and three passed only some of their checks (`t04` 0 of 3, `t11` 1 of
  2, `t12` 2 of 3). The checks that did pass in `t11` and `t12` no longer run.
- Changed existing test: `v37h_crypto_str_codec_rtg_tests.zed` expected a recursive JSON grammar to compile. It
  now expects the error.
- Limits: those constructs still have to be implemented. Ordered alternatives where one is a prefix of another
  (`"a" | "ab"`) take the first match, whereas the specification wants them rejected. `f32` fields keep f64
  precision, `inf` and `nan` are not parsed, and a constructor accepts 300 for a `u8` field.

### 98. Do not guess the slot kinds of a box that was built elsewhere (P0) - `1fc2b0a05`

- Location: `check_phi_slots` in `zed/selfhost/stage1_driver/ir_opt_sroa_phi_analyze.zed` and `check_grp_slots`
  in `ir_opt_sroa_fip_v2_ext.zed` (both run at `-O2` and `-O3`).
- Cause: where a box allocated in this function merges with a box from a call, a list element or a parameter,
  the pass replaces the merged box by its slots. It assumed that the other box holds the same kinds of value as
  the local one, added a retain on that assumption, and released the other box before its slots were used. If
  the two boxes are different cases of a union, an integer payload was treated as a pointer.
- Fix: a used slot of a box from elsewhere is unpacked only if it is an f64 or the program itself retains it.
- RED: `zed/tests/v091_fuzz_suites/w169_14_grammar_binary_rtg_tests.zed` exits 139 at `-O2` and `-O3` and 0 at
  `-O0` and `-O1`. The pass is unchanged since v35. After: 0 at all four levels.
- Test: `zed/selfhost/stage1_driver/tests/claude_p98_phi_sroa_foreign_box_kinds_rtg_tests.zed` runs the real
  passes on IR (10 checks; 6 are controls that must still be optimized). Before: 4 fail. After: 0.
- Changed existing test: check 1 of `sroa_steal_devirt_fip_pmu_tests.zed` expected the unsafe rewrite. Its IR now
  retains both loaded slots, which makes the rewrite valid, and it passes with the old and the new pass.
- Limits: some merges that happened to be safe are no longer optimized. I have no small source program that
  shows the crash; the evidence is the IR test and the w169_14 program.

### 99. Do not release a raw 64-bit word as an `int` after merging two boxes (P1) - `2eae5d91e`

- Location: `check_phi_slots` in `zed/selfhost/stage1_driver/ir_opt_sroa_phi_analyze.zed`, `check_grp_slots` in
  `ir_opt_sroa_fip_v2_ext.zed` and `resolve_grp_slots` in `ir_opt_zero_alias_sroa_phi.zed`.
- Cause: if one merged box holds an `int` in a slot and the other a raw word such as a `u64`, the merged slot was
  released as an `int`. A raw word whose bits equal a BigInt handle would release an unrelated BigInt.
- Fix: the merge is refused unless every box built here holds an `int` in that slot, or a value that is known not
  to have the bits of a handle.
- Test: `zed/selfhost/stage1_driver/tests/claude_p99_phi_sroa_mixed_int_kinds_rtg_tests.zed` runs the real passes
  on IR (15 checks with controls). Before: 6 fail. After: 0.
- Limits: found by reading the code for item 98. I have no source program that fails because of it.

### 100. Print and parse a union of grammar structs with each member's own grammar (P0) - `2932c130a`

- Location: `try_lower_union_text_parse` and `serializeText` lowering in
  `zed/selfhost/stage1_driver/lower_grammar_codec.zed`.
- Cause: `type Req = Get | Buy` with `Get` and `Buy` declared by text grammars had a union `parseText`, but no
  union `serializeText`. The generic serializer ran instead and printed the stored fields, or a number for a
  member with one field. The joined parse result was also not marked as reference counted, and a failed parse
  reported the position of the last member tried instead of the furthest position reached.
- Fix: `serializeText` of such a union selects the member's grammar by its tag. The joined parse result is marked
  for reference counting, and the error position is the furthest one. The code is in the new module
  `lower_grammar_codec_union.zed`.
- RED (v35 and the branch before this commit): corpus program `30-client-server` prints wrong text.
- Test: `scripts/tests/test_claude_p100_grammar_union_rtg.sh` runs a union program and that corpus program at
  `-O0` and `-O3` with the strict and leak checks. Before: 4 of 4 fail. After: 4 of 4 pass.
- Limits: a union that mixes grammar structs with other types still uses the generic serializer.

### 104. Use the grammar of the right module when two modules declare the same name (P0) - `7ca797e38`

- Location: the lookups of structs, token aliases and scalar aliases in
  `zed/selfhost/stage1_driver/lower_grammar_codec_{names,plan,tok,bin_plan}.zed`.
- Cause: a grammar was looked up by its bare name over all modules, and the first match was used. The names inside
  a grammar were also resolved from the module that uses the struct, not from the one that declares it.
- Fix: the new module `lower_grammar_codec_find.zed` resolves the name through the scope of the module and returns
  the declaring module with the grammar, so that nested names are resolved there. The lookup callbacks that were
  passed through the planners are no longer needed and are removed.
- RED (v35 and the branch before this commit): with `struct G grammar { "aa" x: W }` in `ma` and
  `struct G grammar { "bb" x: W }` in `mb`, a `G` of `mb` prints `aa 12`, not `bb 12`. Two binary structs of the
  same name stop the build with "`ma::P.serializeBytes` is not supported", although each alone is supported.
- Test: `scripts/tests/test_claude_p104_grammar_same_name_rtg.sh` at `-O0` and `-O3`. Before: 2 of 2 fail.
  After: 2 of 2 pass.

### 105. Give the fields of a grammar struct their real types (P0) - `341ed181b`

- Location: `build_grammar_struct_layout` in `zed/selfhost/stage1_driver/check_struct.zed`.
- Cause: every field of a grammar struct got the unknown type `#any` in the struct layout. Code that read a field
  outside the grammar codec therefore handled it as a raw word.
- Fix: the new module `lower_grammar_codec_layout.zed` takes the field types from the grammar plan (the one the
  codec uses) and puts them in the layout after all units are checked. `StructLayout.is_grammar` keeps such a struct
  in its boxed form, which the codec expects.
- RED (before this commit): an `f64` field printed through `serializeText` gives its bits as an integer, a text
  field prints without quotes, `0.0 == -0.0` is false for two fields, and a lambda over a field does not build.
- Test: `scripts/tests/test_claude_p105_grammar_field_types_rtg.sh`, 10 programs at `-O0` and `-O3`. Before: 9 of
  10 fail at each level. After: 20 of 20 pass with the strict reference-count and leak checks.
- Changed behavior: a grammar struct with a float field is now rejected as a set element or map key
  (`E_INVALID_KEY_TYPE`), as an ordinary struct already is.
- Limits: a function without a declared return type that returns a grammar field can still get the type `#any`.
  `int?` fields are still unsupported, and the error message for them is misleading.

### 101b. Reduce, sum and scan float lists in the order the specification gives (P1) - `26038edda`

- Location: `zed/selfhost/stage1_driver/lower_surface_ext.zed` and `s1_arr_sum_f64`, `s1_arr_reduce`, `s1_arr_scan1`
  in the runtime; the two interpreters (`ws_eval_hof.zed`, `cli_ast_eval.zed`); the wasm runtime.
- Cause: `design/03-core-calculus-and-semantics/03-collections-and-remapping.md` requires the "canonical tree" for
  IEEE floats: `tree(x[0..<n]) = op(tree(x[0..<p]), tree(x[p..<n]))`, `p` = largest power of 2 below `n`. Every
  backend folded from the left instead, so `.sum`, `>< op` and `.scan(op)` gave other last digits than specified.
- Fix: new runtime functions `s1_arr_reduce_tree` and `s1_arr_scan1_tree`, and `s1_arr_sum_f64` in tree order, in
  `s1_tail_float_tree_abi.zed`. `lower_float_tree.zed` selects them for float elements (also complex, quaternion and
  octonion). `ws_float_tree.zed` and `ws_eval_hof_tree.zed` do the same for the interpreters.
- RED (before this commit): `test_claude_p101_float_reduce_tree_rtg.sh` fails 18 of 20 checks, and
  `ws_float_tree_rtg_tests.zed` 4 of 6.
- Tests: both pass now (20 of 20 at `-O0` and `-O3` with the strict reference-count and leak checks; 6 of 6).
  The numbers of `zed/corpus/04-running-variance` now agree with its expected output except for the text format.
- Changed test: test 3 of `w271_simd_autopar_rtg_tests.zed` expected the left-to-right result `0.0`; it now expects
  `254.0`, the result of the tree order, worked out by hand.
- Changed behavior: float sums, reductions and scans can change in the last digits.
- Cost: `.sum` on 1,000 floats takes 14 instructions per element instead of 4 (1.4 times the cycles). A scan with a
  float element type takes O(n log n) operations in the worst case instead of O(n).
- Limits: lists whose element type is unknown or a union still fold from the left. `.sum` and `.scan` on float lists
  still fail to build for wasm with a clear error; `><` works. The interpreters choose the order from the values (all
  floats), not from the declared type. `.sum` on `[f32]` is still rejected.
- The unused exported function `wasm_hof_idx_empty` is removed. The runtime archive must be rebuilt.

### 110. Number the stages of a codec chain from the position before the push (P3) - `7565da17c`

- Location: `trace_chain_from` in `zed/selfhost/opt/codec_fuse_compose.zed`.
- Cause: the loop read `.st_list.len` after `.st_list*.push(st)`. The compiler gives the new length there, so the
  sink index and the edge ends were one too high, and a chain that filled `max_stages` lost its last edge. The
  check that a carrier does not escape walks the edges, so it skipped that carrier.
- Effect: small. The pass does not rewrite anything yet; it only counts chains and reports why it rejects them.
- Fix: read the length once, before the push. This is right whichever meaning `.st_list` has after the push.
- Test: `zed/selfhost/opt/tests/al_codec_types_compose_tests.zed` checks the indexes and the number of edges.
  Exit 8 before, 0 after, at `-O1` and `-O3`.
- Also changed: that file had no `main`, so nobody ran it. It has one now. One of its tests expected loops to be
  recognized as codec stages, which an earlier fix (B132) removed on purpose; the test now expects none.

### 112. Accept a test table after a function body that ends in a brace (P2) - `ccabd32b6`

- Location: `inline_test_needs_semi` in `zed/selfhost/stage1_driver/test_eval_inline.zed`.
- Cause: `zedc test` cuts the attached `test { .. }` table out of the source and puts `;` in its place, except
  after `}`. That is right for `f() { .. }` but not for `f() = if c { a } else { b } test { .. }`, the form the
  tooling spec itself uses (`clampUnit`). The next declaration then failed with `expected ;, found ..`.
- Fix: after `}`, look back for the `=` of the declaration; an expression body gets its `;`.
- Test: `zed/selfhost/stage1_driver/tests/inline_test_brace_body_rtg_tests.zed` (if, match and block bodies,
  several in a row, and one that already has `;`). Exit 1 before, 0 after, at `-O1` and `-O3`.

### 111. Compile the tests that `zedc test` runs (P1) - `49667beb9`

- Location: `zed/selfhost/bins/zedc_host/host_driver.zed` and `host_x64_backend.zed`.
- Cause: `zedc test` evaluated tests with a small interpreter (`stage1_driver/test_eval*.zed`) that has no structs,
  lambdas, `match` on atoms, interpolation, floats or loops. Nearly every test failed with "unsupported .. in pure
  evaluator", although it was valid. The specification asks for one lowering path and a check for leaked objects
  (`05-compilation-and-runtime/04-codegen-and-targets.md:15`, `01-zir-and-memory.md:233`). 3,192 test files in this
  repository have no `main`, so `zedc test` is the only way to run them.
- Fix: new `host_test_run.zed`. It adds one `bool` function per test to the tested module, builds it with the same
  pipeline as `zedc build`, and runs each test in its own process with the strict reference-count and leak checks.
  A false result, a leak, a reference-count error, a crash and a stack overflow each have their own message.
- RED: of 14 tests with ordinary code, 13 of them valid, only `1 + 2 == 3` passed; now all 13 pass.
  `al_codec_types_compose_tests.zed` went from 0 of 4 to 4 of 4.
- Test: `scripts/tests/test_claude_p111_zedc_test_native_rtg.sh`.
- Changed behavior: a compile error in one test fails the whole file (the message names the test). `--compile-only`
  now works; it was ignored. The optimization level comes from `ZED_OPT_LEVEL` (default 2). A test may now call the
  operating system as far as its module's `PortCaps` allow.
- Limits: results are not cached. `zedc cover` and `zedc bench` still use the small interpreter (item 113).

### 103. Apply `.patch` edits to maps whose values are unions (P0) - `c956ce336`

- Location: `zed/selfhost/stage1_driver/lower_map_patch_where.zed`.
- Cause: the edit `#set(v)`, `#insert(v)` or `#update(f)` was lowered with the type of its payload, not with the
  value type of the map. For a map whose value type is a union (`int | #missing`), a plain word was stored where
  the map holds a tagged value, and reading the map back crashed (exit 139).
- Fix: every edit converts its value to the value type of the map before it is stored. An `#insert` on a key that
  exists records `#exists`, and a `#delete` or `#update` on a key that is absent records `#missing`, as
  `design/03-core-calculus-and-semantics/04-generations-and-recursion.md` requires, when the value type of the map
  contains that atom. Edits whose payload does not fit the value type are rejected.
- RED (before this commit): `test_claude_p103_map_patch_union_rtg.sh` fails 6 of 8 checks with exit 139;
  `zed/corpus/19-bank-ledger` does not give its expected output.
- Tests: all 8 checks pass at `-O0` and `-O3` with the strict reference-count and leak checks; corpus 19 passes.
- Limits: if the value type of the map has no `#exists`/`#missing`, a failing edit is still ignored silently. The
  specification wants the result type widened to `V | #exists | #missing` instead (item 116). A delta whose value
  type is unknown is ignored.

### 115. Reject function values whose union parameters or results are stored differently (P0) - `512478af3`

- Location: `fn_reps_agree` in `zed/selfhost/stage1_driver/lower_int_fit.zed`, `check_bind_type` in
  `lower_util.zed`.
- Cause: a function value passes each argument in one word: a plain integer directly, a tagged union as a pointer.
  The type check accepted `(int) -> int` where `(int) -> int | #none` was expected (and other pairs that differ
  like this), so the caller read an integer as an address. The program crashed with a segmentation fault.
- Fix: two function types are compatible only if each parameter and result is stored alike. This applies to call
  arguments, struct fields, returned values, list elements and loop state. The error for a call argument names the
  workaround, a lambda: `(x: T) -> f(x)`. A local with a type annotation keeps the function's own type, so calls
  through it are correct; it is still accepted (new file `lower_fn_bind.zed`).
- RED (before this commit): `test_claude_p115_fn_value_union_rep_rtg.sh` fails 8 checks: 7 programs that must
  be rejected are accepted. Probes of this kind crash when run (exit 139), also when built by the v35 compiler.
- Tests: the script passes, including 7 programs that must still run at `-O0` and `-O3`.
- Changed behavior: a loop variable annotated with a function type and started with a function of a different
  representation is now rejected. Some of these programs ran correctly, because the variable took the type of its
  first value; the same programs crashed when started from a lambda.
- Limits: the compiler does not insert the lambda itself.

### 117. Accept an `if` with a loop in one branch whatever the loop body ends in (P1) - `dd528eed9`

- Location: `check_if` in `zed/selfhost/stage1_driver/static_check.zed` and the same test in `lower_steps_ctrl.zed`.
- Cause: to tell whether a branch gives a record of dot-exposed fields, the check looked at the last expression
  inside the loop body. A loop opposite a record literal was therefore rejected with `E_BRANCH_SHAPE_MISMATCH` or
  accepted depending on what its body ended in.
- Fix: new function `branch_shapes_differ` in `check_int_ranges.zed`. A loop with state fields is a value that is a
  record, so it fits either kind of branch. The type check still compares the fields.
- RED (before this commit): `test_claude_p117_loop_branch_shape_rtg.sh` fails 7 of 12 checks.
- Tests: all 12 pass. Of 10 test files that failed with this error, 8 now pass completely; one stops at another
  error, and one timed out and is not verified.
- Changed behavior: only programs that were rejected are affected; nothing is newly rejected.

### 118. Name the function in errors of the static checks (P3) - `f8ae40a0e`

- Location: `run_unit_static_checks_core_tbl` in `zed/selfhost/stage1_driver/static_check.zed`.
- Cause: errors such as `E_BRANCH_SHAPE_MISMATCH` carried neither a file, a line nor a function name, so in a large
  module they could not be located.
- Fix: `err_in_fn` in `static_check_aux.zed` appends ``(in `module::function`)``. It is appended, not put in front,
  because the LSP and MCP tools read the error code from the start of the message.
- RED (before this commit): `test_claude_p118_static_error_location_rtg.sh` fails 2 of 2 checks.
- Tests: both pass.
- Limits: there is still no line number.

### 102. Read standard input once, so that every mention of `m.stdin` sees it (P0) - `877adae21`

- Location: `s1_main_stdin_get` in `zed/prelude/rt_unified_pure/rt_unified_gap_abi.zed`; new file
  `rt_unified_stdin.zed`, to which the code that reads and splits the input moved.
- Cause: each mention of `m.stdin` read file descriptor 0 again. The first one read it to the end, so every later
  one gave an empty list, without an error. `design/03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md`
  says "Reading a stream never consumes or mutates it".
- Fix: the first use reads the input and keeps the list of lines in the runtime state; later uses return the same
  list. Threads that ask at the same time wait for the first. The list and its strings are pinned (reference count
  -1), because reference counts are not atomic. `s1_verify_live_zero` releases them at exit
  (`s1_abi_map_sort_idx.zed`).
- RED (before this commit): `test_claude_p102_stdin_read_once_rtg.sh` fails 8 of 14 checks. Example: a program that
  prints the line count, one line and all lines of a three-line input printed `3 4 0 ?`, not
  `3 4 3 two one|two|three`.
- Tests: all 14 pass at `-O0` and `-O3` with the strict reference-count and leak checks. One of them runs a program
  with 8 threads 150 times per level; it fails if the list is not pinned.
- Limits: the lines stay in memory until the program ends. Invalid UTF-8 is still not reported (item 119). The
  Windows version of `s1_verify_live_zero` does not release the list. The runtime archive must be rebuilt.

### 119. Stop with an error when standard input is not valid UTF-8 (P2) - `691679343`

- Location: `ug_stdin_lines` in `zed/prelude/rt_unified_pure/rt_unified_stdin.zed`.
- Cause: the function split the bytes into lines without checking them, so a `Utf8String` from `m.stdin` could hold
  invalid text. `06-ports-capabilities-and-units.md` says that `m.stdin` validates its input as UTF-8.
- Fix: check the whole input once with `gl_valid_utf8`. Invalid input ends the program with status 1 and the message
  `standard input: invalid UTF-8`, which is what `s1_stdin_lines`, the function the specification names, does.
- RED: `test_claude_p119_stdin_utf8_rtg.sh` failed 14 of 22 checks; the seven kinds of invalid input were accepted
  at both levels.
- Tests: all 22 pass at `-O0` and `-O3`, including the first and last code points of each sequence length. p102 and
  the corpus programs give the same results as before.
- Changed behavior: programs that read input in another encoding through `m.stdin` now stop.
- Limits: the runtime archive must be rebuilt.

### 120. Reject the history of a loop instead of returning 0 (P0) - `4c92895f6`

- Location: `finish_field_or_prop` in `stage1_driver/lower_agg.zed`, `finish_val_prop` in `lower_rt_coll.zed`,
  `lower_read_facet_expr` in `lower_sym_ref.zed`.
- Cause: `run::frames` and `run::len` on the result of a `loop` are not implemented, but two fallbacks accepted the
  names `frames` and `len`: on a record they gave the constant 0, and on a number a field read at slot 0. So
  `run::len`, `run::frames[t]` and the lookback `w::frames[t - 1]` built and gave 0 or unrelated values. When the loop
  returned a list, `run::len` was the length of the list.
- Fix: `::frames`, and `::len` on a `loop` or on a name bound to one, are rejected with the new error
  `E_LOOP_HISTORY`, which names the workaround. The two fallbacks are gone, so `.len` on a record without that
  field, on a number, on a truth value and on a function is an error.
- RED: `test_claude_p120_loop_history_rtg.sh` failed 12 of 24 checks; each wrong use was accepted.
- Tests: all 24 pass at `-O0` and `-O3`.
- Changed behavior: `zed/corpus/15-spreadsheet.zed`, which printed wrong output, no longer builds. The same holds for
  `zed/tests/loops_gen/frames_lookback.zed` (0 of its 4 tests passed) and `loop_exits.zed` (4 of 5).
- Limits: the feature itself is still missing (item 121). `::len` of a loop result that went through a function call
  or a data structure is not recognized and is the length of the value.

### 4, 18. Fixed on `main` in `44cfb81c6`

- 4: `main` with a `Utf8String`, `bool`, `f64`, `u128`, list or tuple result was accepted and exited with an unrelated
  status. I checked 16 result types on the merged compiler: the unsupported ones are now build errors.
- 18: the unguarded `popcnt` rewrite in `ir_opt_v9_bitwise_idioms*.zed` now requires proof that the operand is not a
  BigInt (read in the source, not run).

## Open

### 8. A `main` result of 2^63 or more prints a number and exits 0 (P2)

`main() -> int = 2^100` prints the value and exits 0. The specification maps `int` `n` to exit `n` and does not
cover values that do not fit.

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

### 19. `main` can be called or used as a value (P3)

The specification rejects both; the compiler accepts both, and about 20 tests in the repository call `main()`.
Proposed fix: decide which one is right, then change the compiler or the specification.

### 35. Specified list methods are missing from the native compiler (P2)

`distinct`, `distinctBy`, `dedup`, `pairs`, `frequencies`, `countsBy`, `takeWhile`, `dropWhile`, `span`,
`isSorted`, `startsWith` and `reduce` on lists are rejected with a build error (specified in
`03-collections-and-remapping.md:385-397`). `xs >< f` works in place of `reduce`. Proposed fix: implement them in
Zed in the prelude.

### 56. `serializeText` prints raw bits for a value whose type is unknown (P1)

- Reproducer: `f = (x) -> x; m.stdout <- f(1.5).serializeText;` prints `4609434218613702656`; with
  `f = (x) -> [x];` it prints `[4609434218613702656]`. `f("a").serializeText` prints `a`, while
  `"a".serializeText` prints `"a"`. `"${f(1.5)}"` is rejected at compile time.
- Location: the `#any` case of `emit_ser_leaf_word` in `lower_serialize_text_fn.zed` calls the runtime's
  `s1_serialize_text`, which guesses the type from the bits.
- Cause: a lambda bound to a name has no declared type, and nothing in `(x) -> x` says what `x` is.
- Proposed fix: infer the parameter types of a bound lambda from its calls, and report an error when they
  disagree. Rejecting `#any` in `serializeText` alone is not enough: the empty list `[]` also has the type
  `[#any]` and must still print.

### 78. `zedc check` time still grows faster than the length of an operator chain (P2)

Item 66 removed the largest quadratic steps. What is left is in checker passes that keep their work list in a
list and copy it on each step (`fn_needs_unit_scan`, `check_s80_extra_calls`, `run_df_wl`, `run_worklist`, `scan_fx`
and others), and in the lowering of long `&&` chains. Measured for 8 times the length: `+` 14.0 times the
instructions, `++` 13.1, `else if` 35.3. The target is 9.5. Proposed fix: pop from the end of a list that has one
owner, as in item 70.

### 67. Four programs in `zed/corpus` do not give the expected output (P1)

Checked by running each program with its `.in` file and comparing the output with its `.out` file. My earlier
comparisons ran the programs without input and missed these failures. All four also fail on v35.

- `04`: prints `2` where the expected output has `2.0`, see item 101.
- `07-json-parser`: now rejected, because its recursive grammar has no codec (item 96). Before, it built and
  printed wrong output.
- `15-spreadsheet`: now rejected, because it reads the history of a loop (items 120 and 121).
- `19-bank-ledger`: correct since item 103.

### 68. `zedc fmt --check` prints the name of a missing file twice (P3)

`zedc fmt --check nofile.zed`. Proposed fix: drop the name from one of the two messages.

### 81. `zedc_full/cross_main.zed` does not build (P3)

- Location: `zed/selfhost/opt/string_builder_fuse/common.zed:392`, `(rid, _) = stack[last];`:
  `E_UNHANDLED_FAILURE: unhandled failure atom #outOfBounds in discarded expression`. The unmodified v35 compiler
  reports the same.
- Releases are built from `zed/selfhost/bins/zedc_cross/main.zed`, which builds.
- Proposed fix: delete `cross_main.zed` if nothing uses it; otherwise handle the failure in `common.zed`.

### 87. `==` on two values of a type parameter is rejected (P2)

`same(x: T, y: T) -> bool = x == y;` fails with "expected `int` in comparison lhs, got `T`". The native compiler
compiles one copy of a generic function for all types and cannot tell from a machine word whether to compare
numbers, text or records, so rejecting it is safe, but the message blames the caller's types. v35 does the same,
or reports the false label error of item 76 first. Proposed fix: say that `==` is not supported on a type
parameter and suggest passing a comparison function; supporting it needs one copy per type.

### 88. Calls of functions that take a generic struct and return its field type are rejected (P1)

`get(b: Box(T)) -> T = b.v;` and `Box.get() -> T = this.v;` fail at the call with "expected `int`, got `T`".
v35 does the same. Cause: the compiler's type for a struct (`S1Type.#struct(name)`) has no type arguments, so
`Box(int)` and `Box(T)` are the same type and `s1_unify_call_tvars` in `s1_tvar.zed` has nothing to bind `T` to.
Proposed fix: add the type arguments to `#struct` and bind them in `s1_unify_call_tvars`. This changes a type
used throughout the lowering, so it needs a decision first.

### 89. A union result with a label on one member is rejected (P2)

`f(s: int with taint(#secret), k: bool) -> (int with taint(#secret)) | #none = if k then s else #none;` fails
with E_TAINT_RETURN_VIOLATION although the declared result permits the label. v35 does the same. Proposed fix: in
`check_fn_ret_facets` (`static_ext_calls.zed`) compare the labels member by member.

### 92. `@export_c` functions trust the upper bits of narrow arguments and mishandle `f32` (P1)

- Reproducer: export `widen(x: i32) -> int = int(x) * 2;` and call it from C compiled with `gcc -O2`. The C ABI
  leaves the upper 32 bits of the register undefined, so `widen(-21)` gave 8589934550 instead of -42.
  `mulf(1.5f, 2.0f)` with `f32` parameters gave 0 instead of 3.
- Location: `emit_fn_params_box_vals_impl` in `lower_box_aux.zed`. `main` fixed `i32` for wasm only.
- Proposed fix: extend narrow integers and `bool` on entry; reject `f32` in an exported signature until it is
  passed in the right registers.

### 93. Narrow results of `@foreign` functions are not normalized, and `f32` is passed wrongly (P1)

- Reproducer: a C function `unsigned char f(void)` that leaves 300 in the register gives 300 instead of 44; a C
  function returning `float` 3 gives 1.48e-321.
- Location: `aux_emit_foreign_fn_call` in `lower_call_args_aux.zed`.
- Proposed fix: narrow the result to the declared width, and convert `f32` arguments and results.

### 101. The text of a whole `f64` differs from the corpus (P2, needs a decision)

The compiler prints `2` for `2.0` and a long decimal for large values; `zed/corpus` program `04` expects `2.0`
and `8.26446280991735e30`. I found no rule for this in the specification. Proposed fix: decide on the format,
write it in the specification, then change the formatter or the expected output.

### 106. A binary grammar struct accepts values its fields cannot hold (P2)

`H(a: 300)` is accepted for a field `a: u8`, and `serializeBytes` writes the low 8 bits, so
`parse(serialize(v)) != v`. v35 does the same. Proposed fix: check the range when the struct is built.

### 107. Grammar constructs that are specified but not built (P2)

The compiler rejects these since item 96: recursion, `sep`, `?`, `(u8 | u16) with tagged(..)`, nested binary structs
with `X* with length(count)`, and `parseTextRecovering`. Two more limits are accepted without an error:
`("a" | "ab")` always takes the first match, and `any*` followed by a literal never matches. About 24,000 lines
under `selfhost/syntax/user_grammar/` and `selfhost/rt/user_grammar_full/` implement a fuller grammar engine, but
no shipped program reaches them. Proposed fix: connect that engine, or delete it and reject the two cases above.

### 108. `@cryptosafe` rejects every operation on a secret `u64` (P2)

`x.bitAnd(255)` on a secret `u64` fails with E_CRYPTOSAFE_UNBOUNDED_INT although the type bounds the value. v35 does the
same. `eval_cs_int_interval` in `static_crypto_iv.zed` knows no range for fixed-width types. Workaround: a range
type such as `int[0..=4294967295]`. Proposed fix: return the range of the fixed-width type.

### 109. After `x*.m(..)`, a bare `x` in the same loop step reads the new value (P0, needs a decision)

- The specification says `.xs*.push(v)` means `.xs' = .xs.push(v)`, and that bare `.xs` keeps the value from before
  the step (`design/03-core-calculus-and-semantics/04-generations-and-recursion.md`, lines 30-43, 174 and 193; the
  authoring guide, lines 295-300, says the same).
- Observed: `.xs*.push(.acc); .acc' = 100 + .xs.len;` gives `{[0,101,102],103}` after three steps. Written as
  `.xs' = .xs.push(.acc); ..` it gives `{[0,100,101],102}`. All levels from `-O0` to `-O3` and v35 do the same.
- Cause: `step_mut_method_done` in `zed/selfhost/stage1_driver/lower_rt_coll.zed` binds the result to the bare name
  as well as to the primed name.
- Who depends on it: `zed/lib/format/ini_env.zed:173,182`, `zed/lib/coreutils/tree_dir_render.zed:121`,
  `zed/backend/arm64_full/coff64.zed:360` and about ten test files need the new value. Item 110 was a place that
  needed the old value.
- Recommendation: follow the specification. Bind only the primed name, remove the marker `"*" ++ root` and its two
  users (`lower_ctrl.zed:395`, `rc_live_steps_v4_ext.zed:329`), do the same in `ws_eval_mut.zed`, and rewrite the
  places above to read `.xs'`. Not changed yet, because it changes the meaning of existing programs.

### 113. `zedc cover`, `zedc bench` and the wasm playground still evaluate tests with the small interpreter (P2)

- `zed/selfhost/stage1_driver/test_eval*.zed` knows integers, strings and simple calls. Item 111 replaced it for
  `zedc test`. Still using it: `host_subcommands_ext.zed` (`cover`), `run_src_cmd_bench.zed` and `cli_bench_live.zed`
  (`bench`), stage1's `main.zed`, `zedc_full/compiler_cli_core.zed` and `zedc_full/wasi_main.zed`.
- Proposed fix: let `cover` and `bench` build and run native code like `host_test_run.zed`. In wasm, use the
  workspace interpreter `ws_eval*.zed`.

### 114. A stack overflow ends a program with a bare segmentation fault (P2)

`deep(n) = 1 + deep(n - 1)` with a large `n` ends with signal 11 (exit 139) and no message, at `-O0` and `-O2`; v35
does the same. The specification asks for exit 3 (`06-ports-capabilities-and-units.md:238`) and a diagnosis from a
signal handler on its own stack (`01-zir-and-memory.md:259`). Proposed fix: install such a handler in the start code
that compares the fault address with the guard page, prints one line, and exits 3.

### 116. A `.patch` edit that fails is still ignored on most maps (P1)

The specification (`04-generations-and-recursion.md`, map patches) says that a failing `#insert` gives `#exists`, a
failing `#delete` or `#update` gives `#missing`, and the value type of the result gains these atoms. The compiler
types the result as the original map (`lam_ret_methods.zed:248`). Since item 103 the atoms are stored when the value
type already contains them; on every other map the failing edit is dropped without an error. Proposed fix: widen the
result type. An analysis for this exists in `zed/selfhost/check/coll_ops/patch_splice.zed` but nothing calls it.

### 121. The history of a loop is specified but not built (P1)

`run::frames[t]`, `run::len` of a loop and the lookback form `w::frames[t - k].x` are described in
`03-core-calculus-and-semantics/04-generations-and-recursion.md`, and
`04-type-system-and-verification/04-facets-units-and-security.md` says that they are "Enforced & lowered
end-to-end". The compiler has no lowering for them. Since item 120 they are an error; before, they gave 0 or an empty
value. `zed/tests/loops_gen/frames_lookback.zed` passed 0 of its 4 tests. Code under `zed/selfhost/check/gen` and
`zed/selfhost/check/elab/lower_gen` handles them, but no shipped program calls it. Proposed fix: rewrite such a loop to
keep a hidden list of its steps and a step counter, or change the specification.

### 122. Test files without `main` that fail or do not compile (P2)

`zedc test` can run these files since item 111. A random sample of 300 of the 3,192 files gave 237 that pass, 17 that
fail and 46 that do not compile. Of the failures traced so far, all are tests that no longer match the code they
test, except one: the validator `zed/backend/x64_full/check_alloc.zed` no longer matches the allocator, and only
tests call it. Most of the files that do not compile have an unhandled failure atom, some of them in production
modules that no shipped program reaches through that function. Proposed fix: repair or delete the stale tests.
