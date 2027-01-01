# Zed language review

[Per-file coverage and outstanding lines](audit-evidence/COVERAGE.md) are tracked separately from findings.

Feature branch `codex/language-polish-20261231` is based on `0c449b0c4`. Each entry names its bugfix commit on this branch.

1. **The playground removed source text from multiline literals and block comments.** Commit `53afa3482`. The workbench mistook directive-like lines inside a literal or nested comment for standalone input/output declarations. It now checks the lexer’s comment spans before consuming a line. The CRLF regression previously created a phantom input named `inString`. Run `node docs/site/test_workbench.mjs` to verify that the source survives and actual directives still work.
2. **The release packager accepted an Arm-only compiler for the Intel macOS extension.** Commit `8de9d9ccf`. A fat Mach-O magic number bypassed the target CPU check. The VSIX packager now checks the architecture table and the bounded slice’s own header for the requested CPU. The release-path regression creates actual Arm and Intel binaries with Clang and LLVM. Before the fix, it packaged the Arm-only file for Intel. Afterward, it rejects that file and packages the two-architecture control. Run `bash scripts/tests/test_vsix_macho_target.sh`.
3. **A delayed playground Format response could overwrite newer source.** Commit `2fc5239f7`. Formatting now applies results only when the originating editor revision and request are still current. The production UI regression delays the formatter, changes the program from 41 to 42, and checks that the edit survives. It also checks a normal successful format and a late error after switching examples. Run `node docs/site/tests/test_w1_abort_on_nav.mjs` and `node docs/site/tests/test_w10_w11_regressions.mjs`.
5. **The documentation CLI rejected a flag-shaped input filename after the option terminator.** Fix `b40c0e6c3`; direct production-parser verification and refactor `71142c6eb`. The installed CLI reproduced the failure for `zedc doc -- --strict-links`. The doc handler now uses the same parser as the six-case regression. Options that take an argument still consume a literal `--` as their value. The installed compiler checked the unchanged regression and production parser; the native fixture returned 1 with terminator handling disabled and 0 with it enabled. Run `~/.local/bin/zedc check zed/selfhost/zedc_full/tests/doc_operand_termination_tests.zed`. Native linkage used the historical runtime shim at `4094cb8c0`. The full compiler executable was not rebuilt.
6. **Valid signed 64-bit nanosecond timestamps and differences were rejected near both endpoints.** Fix `db51afe5d`; obsolete constant removal `6b539e662`. The old guard checked whole seconds before accounting for the fractional adjustment. The new guard checks the exact combined integer. The focused native test covers the minimum, maximum, one nanosecond outside each, and a difference that borrows across a second. It returned 1 before and 0 after. The installed compiler built the unchanged production declarations through `datetime_diff` plus the committed endpoint test. Linkage used the runtime shim at `4094cb8c0`. Later parser declarations in the full module require newer syntax than the installed compiler accepts.
7. **REPL highlighting split the fractional literal `1.0e8m0` at the exponent.** Commit `a1a4aaedb`. The decimal scanner now recognizes the complete suffix on a fractional literal and keeps ordinary scientific notation intact. The committed regression calls the public renderer. A seven-case native scanner probe returned 11 before and 0 after. That probe adapted loop-state spelling to the installed 0.9.0 compiler; the full renderer fixture required the v34 run recorded below.

## Earlier verification with 0.9.0

The checked-in browser playground binary fails the release verifier’s Rust-origin check. The docs packaging test stops before its mock documentation generator runs; its missing invocation log is a downstream symptom. Attempting a fresh source build with the installed `~/.local/bin/zedc` stopped during the initial checks of `docs/site/wasm/playground_abi_real.zed` with `E_LEADING_DOT_EXPR`. Rebuild the artifact with a compiler supporting this checkout’s loop syntax, then run the artifact and packaging gates. The original binary is still in place.


## Verification with the sealed v34 compiler

`/tmp/boot_v34/s3/zedc` reports version 0.9.1, host-only static x86_64-linux. Its SHA-256 is `7caf8ca507646a36a129ec66f04dd5be184f44c4139afebaa4f7c406f98581b7`, identical to the stage-2 binary. Native runs used its matching runtime and startup object:

```sh
export ZED_PURE_RT_ARCHIVE=/tmp/boot_v34/rt/lib/zed/rt/libzed_rt_pure.a
export ZED_START_OBJ=/tmp/boot_v34/rt/lib/zed/rt/zed_start.o
compiler=/tmp/boot_v34/s3/zedc
```

Entries 5–7 passed both `"$compiler" check` and `"$compiler" run` on the complete checked-in documentation operand, datetime, and REPL highlighting fixtures. All three native runs exited zero without compatibility edits or the historical C shim. The extension smoke and bundled binary tests also passed. The full extension suite stopped after its live LSP client waited 30 seconds for an initialize response.

8. **Playground serialization and evaluation used obsolete nominal struct shapes.** Commit `4676b6efd` on `codex/language-polish-20261231`. The native serializer test initially failed to compile with `E_UNREACHABLE_MATCH_ARM` because `#vStruct` now includes declaration-order metadata. After correcting its pattern matches and forwarding the field order through the default-field continuation, the native serializer fixture passed and retained canonical key ordering.
9. **Playground block evaluation still accessed the removed `ExprBlock.tail` field.** Commit `843070678` on the same branch. The production ABI entry failed checking at `pg_step_mach`. Reading the tail through `arena_block_tail` restored checking across its entire graph (2,669 functions).

10. **The W288 ABI fixture fed the evaluator an obsolete loop expression.** Commit `e615063f5` on the same branch. The unchanged embedded program failed v34 checking with `E_SYN_UNDOTTED_FIELD_REF`. The corrected accumulator references pass checking and return 45. The complete `docs/site/wasm/tests/w288_playground_wasm_rtg_tests.zed` now exits zero under v34 with the paired runtime, including the omitted struct-field default case.

All 20 top-level browser-playground Zed modules now pass the release builder’s formatting and type checks. Artifact generation stops at target selection: the host compiler rejects `--target` and `emit-wasm`. The v34 stage-3 directory contains no companion `zedc-cross`. No replacement Wasm was promoted.

### MCP version and transport

The configured Codex server command was `~/.local/bin/zedc mcp`. The executable and its initialize response both identify it as 0.9.0. It stayed connected during 382 external library outline requests, returning 136 successful outlines and 246 parse errors. A parse error on one source did not establish a transport failure.

Direct tests of sealed `/tmp/boot_v34/s3/zedc mcp` with valid JSON-RPC initialize requests returned error −32700 and exit 86 with both newline and Content-Length framing. The separate 0.9.1 host built by v34 from the corrected sources, SHA-256 `f1d7fc943d9114ac262186d5a7a9bc48f009375341da9ef10580f9620a0f087f`, initialized with stdin held open, listed 25 tools and returned symbols for `zed/selfhost/span/lib.zed`. The configured 0.9.0 server listed 20 tools and returned a parse error on the same source. Audit MCP results from the corrected host are in `audit-evidence/mcp-v091-symbols.tsv`, using project tree `adce0187d3260db3def21e4f666b1c665fb21206`.

The integrated v34-built host at source snapshot `d784ef6670a2b8be52db13b4b0ae27614ad441e0` passed the fixed-width pattern, or-list, NF4 codebook, grep ERE, regex, sort/uniq, and checksum regressions. All nine GGUF and Llama suites passed against the paired v34 runtime after correcting the fixture dimensions and expected error. This host predates the most recent main rebase.

## Open investigations

- The native IO sweep recorded 233 ordinary entry points. Its initial results were 194 successful runs, 28 compilation failures and 11 nonzero native runs. Individual follow-up fixes are recorded below. The raw first-pass results remain available in `audit-evidence/stdlib-io-native.tsv`.
- Corpus 04's prefix floating-point reduction disagrees with the normative largest-power-of-two split. Corpus 15 computes the correct final spreadsheet but returns no completed frames. Corpus 17 and 29 use a provisional time-window argument that v34 rejects. Corpus 19 initially fails patch-argument type checking.
- The 64-bit dataframe bounds failure involved a borrowed BigInt being released by the runtime. The original application object exited 8 against the sealed runtime and 0 against the separately repaired runtime on `claude/polish-20261231` (commit `32199ccbc`). The same branch's compiler fix `8b4bbd53d` passes the CRC and seeded-shuffle oracles against the sealed runtime. These independent fixes are outside this branch.
- The historical Lean module lock contains 1,085 entries. Two current top-level proofs lack entries. At the coordinator's first byte-level comparison, 169 recorded source hashes disagreed with the files after refreshing the two proof models under review. The JavaScript baseline check verifies the merged theorem and definition data. Full module revalidation remains open.
- The v34-built LSP host passed live initialization, shutdown and exit. A later host with the transitive-import fix cleared a false missing import in a three-module workspace. The CLI lane is validating qualified module names through the full extension smoke test.

## Repository-wide review

Branch `codex/language-polish-20261231`. The per-file range receipts in `audit-evidence/` document substantive review. Compiler outcomes and test runs are recorded separately.

11. **A stopwatch could count the same interval twice.** Commit `6f8d93af1`. Resuming at a tick before the recorded pause now fails. The same-tick control still succeeds. The complete clock regression changed from exit 16 to 0 with v34 and the paired runtime.

12. **The CSV writer prevented callers from compiling the parser module.** Commit `a5a28b992`. The writer indexed the row array from a nested column loop beyond the checker’s established bounds. It now binds the row in the guarded outer loop. The complete CSV RFC 4180 regression now checks and runs, including its writer round-trip.

13. **A truncated final source line could be reported as a valid empty diagnostic range.** Commit `8f82d99c1`. The range query now checks that the indexed final line fits the supplied source. The full line-index regression changed from exit 4 to 0.

14. **Median interpolation rounded subnormal samples prematurely.** Commit `4f049147f`. For the least positive subnormal t, the median of t and 5t was 2t. Scaling the endpoints before interpolation yields 3t. The native statistics suite changed from exit 1 to 0.

15. **The Gregorian calendar module failed v34 checking.** Commit `68ed570ef`. Month-band tuple access now occurs inside its bounds guard. The existing full calendar fixture previously failed with E_UNHANDLED_FAILURE and now executes successfully, including its 400-year cycle check.

16. **Decimal literals with cancelling exponents could overflow.** Commit `9bdd01ff1`. An explicit exponent cancelling 1,048,576 leading fractional zeros now produces 1.0 in binary32 and binary64. The v34 regression changed from exit 1 to 0.

17. **Empty byte spans could expand into a Unicode scalar.** Commit `c115cb05c`. Check for empty and reversed ranges before snapping to scalar boundaries. The native clamped-span test changed from exit 2 to 0.

18. **Frame header decoding could consume payload bytes.** Commit `b983309d2`. The direct helper now reads only the declared width. A two-byte-header regression in both byte orders changed from exit 1 to 0.

19. **The npm publisher accepted incomplete platform bundles.** Commit `3918cd0be`. Validate the declared platform tarballs before publishing. The shell regression rejects a missing ARM64 package and publishes the CLI last for a complete fixture.

20. **CSV grouping failed to compile for callers.** Commit `5f824e827`. Capture the current row and update its existing bucket under the index guard. The native CSV grouping and CLI regression now passes.

21. **Empty x64 copy edges bypassed operand validation.** Commit `e1a8d8bf0`. Validate source arity and live-through operands before the fast path. The v34 regression covers invalid GPR and XMM plans and a valid empty plan, changing from exit 1 to 0.

22. **Delimited table round trips dropped single-column null rows.** Commit `d5ff5a0e5`. Quote the empty field for this case so the reader retains the record. CSV and TSV regressions cover headers and mixed null and valid rows. Native suite exit changed from 7 to 0.

23. **USTAR octal validation ignored digits after NUL.** Commit `a54701e4e`. Validate the entire fixed-width field while accepting legal padding. The native tar suite changed from exit 1 to 0.

24. **Markdown block parsing merged lines separated by carriage returns.** Commit `aa502e587`. Recognize CR, LF and CRLF as individual terminators. The document-level regression changed from exit 1 to 0.

25. **The UTF-8 diagnostic regression failed static checking.** Commit `a041f38f9`. Replace a fallible test-only substring scan with exact expected diagnostics. The v34 suite changed from exit 1 to 0.

26. **The binary trees benchmarks could not format their counters.** Commit `d2d9176c6`. Serialize counters explicitly. Both native variants matched optimized C on node counts and hash, including a two-thread run.

27. **Unix setup accepted incorrectly nested installation directories.** Commit `343dddd3e`. Make the layout failure explicit in the composite action. Executing its shell body against fixtures now rejects both invalid layouts and accepts the clean one.

28. **Sketchbook reported failed kernel evaluations as successful cells.** Commit `e56b00f4b`. Display the protocol error, clear the previous digest and propagate failure. The controller smoke test passes. The sealed compiler lacks the kernel command, so the end-to-end kernel path remains unverified.

29. **CSV averages could retain excess decimal places.** Commit `9e03b94ee`. Scale the divisor when input precision exceeds six digits and round once. The public CLI regression for ties, carry and multiple rows changed from exit 94 to 0.

30. **CI and release gates accepted missing staged tools.** Commit `4c1806b64`. The CI loop previously returned success for an empty bin directory. Independent checks now fail that fixture and accept a complete stage.

31. **Dataframe integer-to-float conversion rounded large values incorrectly.** Commit `137bb1cf8`. Use native conversion. Regression tests include both signs and sticky bits beyond 100 bits. Suite exit changed from 8 to 0.

32. **Span facade regression tests failed to compile.** Commit `a221baec3`. Destructure registration results explicitly and check complete diagnostics. Both aggregate executables pass, including the dense Unicode reference oracle.

33. **GPU fork lowering lost literal operands and inputs aliasing the result register.** Commit `44cbd6afc`. Preserve both operands before assigning the result. The native lowering regression changed from exit 19 to 0. Subsequent hardware checks returned the expected value 9 on an RTX 3050 and via Mesa Lavapipe software Vulkan. The emitted SPIR-V also passed Vulkan 1.2 validation.

34. **The decimal checker accepted repeated exponent signs.** Commit `369d03599`. Consume the sign eligibility on the first sign. The native regression rejects all four doubled-sign combinations and accepts valid controls. Malformed token reachability from the source lexer remains unverified.

35. **Forward differentiation overflowed a reciprocal for equal subnormal operands.** Commit `d7b5877e2`. For 1e-310 divided by itself with the numerator tangent set to 1e-310, both value and tangent should be one. The native regression changed from exit 1 to 0.

36. **x64 cycle breaking could overwrite an assigned register.** Commit `25ab26b96`. Reserve all destination registers in scratch selection. The native fixture covering independent GPR and XMM swaps changed from exit 1 to 0.

37. **The binary128 literal parser discarded digits needed to round large negative powers.** Commit `5fd6364d7`. Preserve the additional precision required for binary128. The native fixture for an exact midpoint and a value one digit above it changed from exit 1 to 0.

38. **The package removal hook overwrote the shell list when filtering failed.** Commit `a3827d9da`. Preserve the old file and propagate grep errors. Injected exit 2 now leaves the file identical, and normal removal still succeeds.

39. **The public unified patch parser failed v34 checking.** Commit `b84a4dc09`. Match successful tuple shapes and typed parser errors explicitly. Both native unified patch and GNU parity tests pass.

40. **Power-of-two scaling rounded binary64 subnormals at intermediate steps.** Commit `0bf130b7a`. Apply the final factor once. Scaling a subnormal with bit pattern 5 by one eighth now yields the minimum subnormal. The native regression changed from exit 1 to 0.

41. **Rounding a binary128 subnormal up to the smallest normal yielded zero.** Commit `3a8f018f2`. Preserve the carry into the exponent. The native regression for both sides of the boundary changed from exit 2 to 0.

42. **Binary trees ignored the benchmark scale operand.** Commit `7478be326`. Scale the iteration counts in C and Zed. The 1× and 8× runs now process 14,592,688 and 116,741,504 nodes respectively. Both implementations reject invalid scale operands.

43. **ZDF1 writing silently truncated out-of-range signed cells.** Commit `c2d769c5a`. Reject unencodable values with the established empty-buffer error result. The native fixture covers both limits and one past each, changing from exit 9 to 0.

44. **The x64 two-move fast path could overwrite a destination during a spill copy.** Commit `903d4302d`. Schedule the copy first when possible and choose another scratch register for dependent moves. The native fixture changed from exit 2 to 0.

45. **An incomplete kernel response contaminated the next Sketchbook session.** Commit `47c90e821`. Keep input buffers and callbacks scoped to their child process. A two-process smoke test previously raised a JSON syntax error and now passes.

46. **ULID encoding lost entropy bits under v34.** Commit `51707e5f3`. Use exact radix-256 accumulation. The maximum timestamp and entropy vector now contains the expected Z digit. The full native test changed from exit 1 to 0.

47. **Both automatic differentiation modes lost a representable atan derivative.** Commit `67303408f`. Factor the denominator to avoid intermediate overflow near ±1e155. The native regression changed from exit 3 to 0.

48. **A user short option could shadow built-in help in combined flags.** Commit `7f972f54a`. Use the same help dispatch for combined and standalone flags. Both native CLI regression suites now pass.

### Paired external standard library

These commits belong to the separate libzed repository, on its own branch `codex/language-polish-20261231` based on `74241440ef877de4df121cbeb95653ef2513828e`.

- `3325eb0` fixes the loss of representable subnormal powers of two. The native regression checks exponents −1022, −1024, −1074 and −1075 and changed from exit 1 to 0.
- `950697b` fixes rejection of finite, nonzero ray directions whose squared norm underflows. The public API regression with a direction component of 1e−200 changed from exit 72 to 0. A native runner for all three geometry test functions also passed.
- `6038742` preserves singleton BVH and R-tree bounds for finite coordinates beyond ±1e300. The native public probe changed from exit 76 to 0.
- `cda84c0` preserves a representable ray-plane intersection time when intermediate unscaled distance overflows. A native public probe changed from exit 77 to 0.

- `12649c5` rejects R-tree parents whose boxes exclude child entries. The native structural regression changed from exit 79 to 0.

- `2394690` caches block prefix counts for UTF-16 line lookups. The native 104,800-byte benchmark with 300 queries improved from 148.27 ms to 5.53 ms median across five process launches. Regression cases cover an astral scalar crossing a block, CRLF and exact block-aligned EOF.

- `229831f` The BinReader API promised 70-bit unsigned LEB128 values, while its kernel and the existing codec archive regression require rejection at 2^63. Corrected the public contract to distinguish the 63-bit value range from the maximum ten encoded bytes. v34 rejected a ten-byte unsigned maximum-value probe as documented by the fix.

- `bad8aa6` v34 rejected build_env_key because Utf8String did not accept its constrained integer fields. Using the decimal formatter preserves the cache-key bytes and lets architecture modules import the target specification. v34 check of src/sys/arch/spec.zed now passes, and a real x86_64 build-environment lookup executes.

- `3f0fa75` Build environments with different debug stripping, SIMD tiers, deterministic settings and source epochs shared a cache key. The key now serializes every BuildEnv and TargetSpec field. Its new format invalidates existing cache entries. A v34 native collision probe changed from exit 88 to 0, and the architecture validation suite passed with the new golden keys and separation tests.

- `5a7dab9` Direct v34 checking of the math prelude failed with E_AMBIGUOUS_CALL because lcm referenced a name also provided by the builtins. Both exported integer operations now use the same locally named magnitude helper. The module checks and native signed-input and zero LCM/GCD cases pass.

- `e851822` The public Unicode lowercase module and text pushdown suite failed v34 checking with E_UNHANDLED_FAILURE inside tuple indexing. Its run search now checks both ends of the exact index it dereferences and removes a redundant clamp. The module checks and the complete native text pushdown suite passes, including lowercase and line-index tests.

- `f640b10` unicode_to_lower returned U+0130 unchanged. Comparing all 1,507 entries of the compressed table against the installed UnicodeData simple-lowercase field isolated the single missing mapping, U+0130 to U+0069. Added it without changing the distinct full lowercase result U+0069 U+0307. Native simple-case probe changed from exit 93 to 0 and both behaviors pass in the text suite.

- `839d2be` lerp promised exact endpoints, but interpolation from 2 to infinity at t=0 failed to return 2, and endpoints could lose the sign of zero. It now returns the endpoint before arithmetic while retaining NaN propagation. The v34 probe changed from exit 94 to 0 and the permanent native regression covers infinite endpoints, signed zeros and the finite midpoint.

- `618b325` FMA of the negative minimum subnormal times 0.25 plus positive zero produced positive zero. The separate zero addition erased the sign of the rounded product. Returning the product directly for finite nonzero operands preserves single-rounding semantics. Native public probe changed from exit 97 to 0 and the committed regression verifies both signs.

- `9229fe2` An empty source span lying strictly inside another span was reported as overlapping in both operand orders. Computing the bounds of the intersection enforces half-open semantics. Native probe changed from exit 98 to 0, and regression coverage includes the empty span intersected with itself.

- `6e5fcab` SourceMap mapped the second byte of é to the following character’s column. The standard line index now snaps arbitrary offsets to the scalar start before counting, in agreement with FastLineIndex. Native public source-map probe changed from exit 101 to 0, and the existing span/source-map suite passed.

- `5bf9c70` The public Euclidean 3D vector norm squared its inputs before taking a square root. It returned zero for magnitude 1e-200 and infinity for 1e200 even though the lengths are representable. Reusing the scaled hypot helper restores both results. Native wrapper changed from exit 102 to 0 and the GJK/EPA geometry suite passed.

- `b60b437` A unit square translated to (1e9,1e9) had computed area zero because differences of products of absolute coordinates cancelled. The hull area now sums a triangle fan from the first vertex. Native public probe changed from exit 104 to 0 and the full GJK/hull regression suite passed.

- `83c21d2` Louvain optimized weighted gains at the requested resolution, then returned an unweighted score at resolution 1. Undirected CSR self-loops were also counted only once in vertex degree. The public score and Louvain now agree on nonnegative weights, loop degrees and resolution. Native analytical-oracle probe changed from exit 105 to 0 and all five graph parity tests pass.

- `5b01ddf` Tarjan biconnected-component extraction stopped at a reverse parallel edge and discarded the DFS tree edge. The native v34 two-edge regression reproduced offsets [0, 1] instead of [0, 2] before the fix. All three graph structure test groups pass after matching the tree edge in DFS direction.

- `0d20d14` Dinic reported cut capacity zero for equal terminals but put positive-capacity reachable vertices on the opposite side. Preserve its zero-flow convention and compute the source side from residual reachability. The three-vertex native v34 regression exited 24 before the fix, and all three network flow test groups pass afterward.

- `999f098` The public next_pow2_clamped helper doubled its minimum directly, so bounds [3, 16] gave 12 for a request of 7, and [2, 10] could produce 16. Round actual powers of two inside the interval, returning zero for intervals without one. Native v34 failed the baseline checks and passed six fixed boundary cases.

- `0268407` BiMap validation accepted eight copies of a single pair with length eight, and accepted false used-slot counters. Validate each occupied slot against its lookup position and count tombstones on each index. Native v34 rejected the old result (exit 27) and both the rehash/involution suite and expanded negative controls pass.

- `d0e0238` Jacobi SVD discarded left singular vectors below its sweep tolerance and underflowed representable column norms. Compute each norm through the scaled L2 implementation on a strided view, and normalize every nonzero column. The native v34 diag(1, 1e-14) check failed before the fix, and diag(1, t) now preserves both t and its unit vector for t = 1e-14, 1e-200 and 1e-308.

- `879a2af` The thin SVD emitted an all-zero singular vector for each exactly zero singular value. Complete these columns from the least-aligned coordinate axis with two orthogonalization passes. The native v34 rank-one square regression exited 30 before the fix; Gram matrices now match identity for both factors on zero-square, tall-rank-one, and wide-rank-one fixtures.

- `8af5fb5` Regex whitespace and its complement put vertical tab and form feed in the wrong class. Include the full ASCII TAB-through-CR range with space. Native v34 reproduced the mismatch and passed the expanded literals, classes and alternation suite after the fix.

- `e7b86d3` Householder QR overflowed its reflector dot for the column [1e308, 1e308] although its norm and factors are finite. Recompute extreme dots with a scaled column and cancel before rescaling when needed. Native v34 reconstruction failed on the baseline and passed afterward for both the extreme column and an ordinary control.

- `50dfd8d` lu_det used the solve-time conditioning threshold and returned zero for invertible diag(1, 1e-16). Factor using exact-zero pivot detection for determinants while preserving public solver tolerance. The native v34 diagonal oracle failed on the baseline and passed after the fix.

- `f55ee47` LU determinant multiplication could permanently overflow or underflow before later pivots restored a representable result. Accumulate the signed mantissa and integer exponent separately and round subnormals at the end. Native v34 passed diagonal products near one in both orders after the original failure, plus permutation sign, singular, and smallest-subnormal rounding checks.

- `bfd4d8f` shape_numel rejected [10000, 10000, 0] but accepted the same axes permuted. Retain a saturated count until the last dimension, still rejecting negative extents and genuinely oversized tensors. The three-case native v34 regression failed before the change and passed after it.

- `26cc006` Tensor broadcast accepted an oversized logical view whose numel then reported zero, in disagreement with tensor arithmetic and constructors. Apply the same validated element-count limit to output-shape inference and direct view creation. Native v34 verified both public APIs reject a nonallocating 8193-by-8193 fixture.

- `4276ede` The mean of finite [1e308, 1e308] overflowed before division. Global and axis means now recompute exceptional sums with scaling and account for actual infinite inputs separately. Native v34 checked the original global/axis failure plus cancellation, opposite infinities and mixed finite overflow with a single infinity.

- `68502ae` Matrix multiply, batched matrix multiply and outer product omitted the common logical output limit. Validate destination shapes before materialization. A native v34 post-fix regression with bounded input views confirmed all three operators return #shapeMismatch for an oversized destination.

- `33d37ee` A multi-file repair whose own edits overlapped could knock out an independent repair before the sweep rejected it. Validate each candidate’s sorted edit intervals up front. A native v34 four-edit, two-file regression went from rejecting both candidates to retaining the valid one.

- `afe63a0` The hand-written CLI float parser counted leading zeros against its 18-digit budget, turning ordinary decimal inputs such as 0000000000000000000000001.5 into zero. Use native finite f64 conversion. Native v34 reproduced the old failure; its full CLI validators executable passed the added precision, overflow and strict-input regressions.

- `e74e235` CLI mutually-exclusive and required-flag checks ignored repeatable options. Include the parsed multi-value map in presence checks. Native v34 failed for --tag=alpha with a boolean flag before the fix and passed the full CLI validators executable with both constraint cases afterward.

- `892e531` The typed CLI parser passed UTF-8 byte offsets to scalar-indexed string slicing and counted stacked flags by bytes. Multibyte long/short names now retain their complete names and attached values. Native v34 reproduced the old failure and passed the validator suite with --café=été and -é=été.

- `66769f2` The native UTF-8 decoder aborted on valid multibyte scalars when forwarding its validated width to a private refined-parameter helper. Keep the public validation and pass the width as an ordinary integer. A v34 build decoding the literal bytes [195,169] now returns U+00E9, previously exit 134.

- `ab64e4c` URL component, query and normalization scans used UTF-8 byte offsets to slice strings by Unicode scalar index. Delimiter scans now use the same units as slicing. A native file:/été?café=水#ø component and normalization probe previously returned 57 and now succeeds, as does café=été&x=水 query decoding.

## Additional findings on the Zed feature branch


49. **Shipped-asset synchronization replaced valid files after a failed copy** Commit `815c45a0f`. The write helper ran inside an if condition, disabling Bash errexit inside the helper. A failed copy was followed by chmod and rename of the empty temporary file, and the command reported success. Each prerequisite now checks its status before publishing the temporary file. With cp returning 1 in an isolated --installers-only run, the original exited 0 and emptied both installed scripts. The fix exited 1 and preserved both originals. A normal write followed by a parity check passed.

50. **LLVM surface splitting accepted crossed delimiters** Commit `5abea8b0c`. The splitter counted nesting depth, so ([)] was accepted as a balanced expression. It now stacks expected closing delimiters and diagnoses the first mismatch. An isolated v34 native probe executing the actual splitter body and resolve text helpers returned 1 before and 0 after, including a valid mixed-nesting control. Full-module native compilation currently reports E_BRANCH_SHAPE_MISMATCH before linking.

51. **Integer logarithms returned truncated results on large inputs.** Commit `ceea9dd6f`. The binary-log implementation stopped after 1,024 limb shifts and the general-base loop stopped after 4,096 divisions. Both now terminate when the remaining integer reaches the required range. Native v34 rt_ilog_precision_tests.zed exited 3 before and 0 after for log2(2^33000) and log4(2^8200). The existing rt_int_math_rtg_tests.zed returned 7 in its separate C-runtime parity group both before and after.

52. **Binary128 square root dispatched to integer conversion.** Commit `37dcf9d11`. The shared builtin lowering function emitted a tagged integer conversion for sqrt(f128). Routing square root through the width-specific arithmetic checker produces its unsupported-format diagnostic. The native v34 dispatch regression returned 1 before the fix and 0 afterward.

53. **Form serialization encoded the wrong punctuation** Commit `c69bef664`. codec.url_percent used RFC 3986 unreserved characters for HTML form components. It encoded asterisk and kept tilde, the reverse of URLSearchParams. The shared query-form encoder now preserves asterisk and emits %7E for tilde. Node URLSearchParams returned *%7E+%2B for the sample key; the paired v34 native URL suite failed exit 1 before the fix and passed after.

54. **Unchecked HTML parser test accesses prevented the flagship regression suite from building.** Commit `9a9a30411`. The suite now checks parser output through total accessors. Its binary linked with the paired v34 runtime and exited 0.

55. **GGUF lost nondefault alignment on readback** Commit `a88bff540`. Serializing a 64-byte-aligned payload without an explicit metadata key allowed the reader to treat padding as tensor data. The writer now emits missing nondefault alignment and rejects conflicting or unrepresentable alignment metadata. The paired v34 native round-trip test exited 1 before the fix and 0 afterward.

56. **Unix installers rejected zero-source libzed releases** Commit `84b8aab4b`. The universal installer, mise/asdf postinstall and Unix setup action required src/ even when the producer explicitly omits it. They now honor tier_mode=zero-source and enforce absence of src/ in that mode. A local tar.xz release with the canonical layout failed before the change and installed successfully through the full mise/asdf entry point afterward. An inconsistent archive containing src/ failed. The Unix action body passed with the canonical layout and both shipped installer copies passed parity checks.

58. **The Euler verifier failed v34 checking.** Commit `6b5422476`. Unpack the edge tuple inside its guarded branch. The native planar and centroid suite now passes duplicate-ID, wrong-orientation, empty and disconnected cases.

59. **The npm smoke check misread successful early matches on large archives.** Commit `a6b260281`. Read the captured tar listing without a pipe that can fail on SIGPIPE. The large valid fixture passes and a missing compiler still fails.

60. **The LSP JSON parser rejected valid requests with multiple object members.** Commit `07b299460`. Update parser state explicitly in each unwind branch. A two-member request previously exited 86. The native parser now accepts nested initialize requests and rejects malformed separators. The sealed compiler still contains the old parser.

61. **LSP line lookup treated a negative index as line zero.** Commit `f7743825b`. line_span_at now returns its documented missing-line result for negative indices. A native v34 regression changed from exit 1 to 0, with controls for the first line and an index past the final line.

62. **The syntax API and grammar disagreed with the lexer on four-bit float suffixes.** Commit `39f3ac7ef`. Recognize f4, fp4 and nf4 in the public splitter, validator and grammars. The native suffix regression changed from exit 1 to 0.

63. **The generic octal tar decoder rejected values supported by its encoder.** Commit `1ea21a2cd`. Honor the declared field width. A 14-byte field containing 2^36 now round-trips and the native tar suite changed from exit 1 to 0.

64. **UUIDv7 timestamps and ULID entropy reads could lose high bits.** Commit `5a897a15f`. Accumulate bytes using exact radix-256 arithmetic in the text implementation. Its native UUID and ULID suite changed from exit 3 to 0.

65. **The straight-line register allocator counted placeholder operands as uses.** Commit `ba245535c`. Share opcode operand masks between validation and interval construction. A native regression for a one-register function changed from exit 1 to 0.

66. **Kruskal edge access failed v34 bounds checking.** Commit `ebba2ae28`. Check heap-supplied edge IDs at both tuple reads. The graph algorithms, MST and max-clique native suites pass.

67. **The bridge test oracle dereferenced a reported edge before checking its ID.** Commit `c3d989cd6`. Check the ID before indexing. The graph algorithms regression now executes under v34.

68. **Concurrent Lean self-tests deleted each other’s fixtures.** Commit `78a49c4b4`. Use a private temporary directory per invocation and clean it up inside that invocation. A concurrent setup and cleanup check verified distinct paths and preservation of the still-running fixture. The script also passes bash syntax checking.

69. **Matrix-chain optimization and its reference oracle shared an incorrect upper bound.** Commit `caddad7c0`. Initialize both minima from actual candidates. The native regression checks the expected cost of 2^75 independently and changed from exit 28 to 0.

70. **Named binary128 constants used the scalar binary64 lowering path.** Commit `3750b62f8`. Carry the emitter and external-symbol state through named constants and static mix arguments. The native IR regression changed from exit 1 to 0 and the existing module constant suite checks.

71. **The native register allocator undercounted peak liveness after spills.** Commit `5f7b502c5`. Include occupied spill slots. The same add now reports a peak of three across three register budgets. The native regression changed from exit 2 to 0.

72. **Automatic differentiation quadrature overflowed on a representable integral.** Commit `56ff6a7d7`. Rescale the weights when the original sum overflows. The constant 1e308 integrated from zero to one half now passes. Both the focused and broader native tests passed.

73. **Decimal refinement bounds were rounded twice.** Commit `a5e4bf71f`. Round to the destination format directly. The native f16 midpoint regression changed from exit 1 to 0.

74. **The npm and wheel builders rejected canonical zero-source library bundles.** Commit `91b2c99be`. Honor the producer’s tier mode when checking for source. The release regression builds six platforms and verifies six wheels, while rejecting inconsistent source contents.

75. **The graph adjacency parser accepted out-of-range isolated vertices.** Commit `27e9ec620`. Check the vertex on each row even when it has no edges. Native tests cover a trailing declaration and an in-range isolated row, changing from exit 1 to 0.

76. **The LSP transcript reader accepted lengths above the shared 64 MiB limit.** Commit `d88359184`. Reject the declared length before attempting to read the body. The native boundary regression changed from exit 1 to 0.

77. **The X.509 regression contradicted the established zero-serial parser behavior.** Commit `996b5b573`. Assert successful preservation of the zero byte. The native suite changed from exit 8 to 0.

78. **Sort parity checks could not unpack validated options.** Commit `fdb21c0a7`. v34 rejected verify_sort_case with E_UNHANDLED_FAILURE. Matching parsed option tuples explicitly repairs the parity module and lets its full native suite link. Execution then exposed a GNU sort fixture discrepancy and differing outputs for repeated calls to shuf with the same seed.

79. **Unique sort fixtures selected the wrong representative.** Commit `00dd2b178`. LC_ALL=C GNU sort -t: -u -k1,1 retains a:9 when it precedes a:1, and sort -nu retains 1 and 2 when those precede 001 and 02. Updating both fixtures makes the native canonical sort cases pass, independently of the shuffle parity cases.

80. **DOM lookups returned the last element with a duplicate ID.** Commit `9e434b3e1`. Keep the first element in tree order as each node enters the ID index. The parser and public ID lookup regression exited 1 before the change and 0 after a v34 build with the paired runtime.

81. **Exponent-only float aliases fell through to untyped conversion.** Commit `ba9c6c179`. The typed conversion dispatcher omitted f8e8m0 and f8e8m0fnu. Both now select the same conversion opcode as e8m0, and the type resolver and scalar-width lookup recognize the FNU spelling. The native v34 alias regression returned 1 before and 0 after.

82. **Channel publication overwrote the user’s global Git identity** Commit `1657da022`. Both release website synchronization and the standalone Omarchy script wrote release-bot credentials into global Git configuration. These commands now supply the author and committer identity through the publishing process environment, including annotated tags. A local clone-failure fixture with an isolated existing maintainer identity changed the global file on the old script and left it byte-identical on the fixed script.

83. **Long E8M0 scale suffix left part of its name in the decimal stem.** Commit `3831c1935`. Parsing 1.0f8e8m0 removed only e8m0, leaving 1.0f8 as an invalid mantissa. Match the complete spelling before its tail. The native e8m0_literal_spelling_tests.zed regression changed from exit 1 to exit 0 with v34 and checks the exact bits of 1.0.

84. **Four-bit literal aliases synthesized the wrong carrier.** Commit `b832fdab7`. An independent suffix list in checker inference omitted f4, fp4 and nf4. Use the canonical syntax suffix classification so the three aliases and f4e2m1 all synthesize f32. Native four_bit_literal_carrier_tests.zed exited 1 before and 0 after, using the v34 compiler.

85. **Removing URI parent segments repeatedly copied the path stack** Commit `3734dc3ed`. The RFC 3986 dot-segment helper rebuilt an array of every preceding path component for each parent segment, giving quadratic copying. It now uses the standard array pop operation. A paired v34 native benchmark resolving 4,096 /a components followed by 4,096 /.. components and /b returned /b in both builds. Across seven runs median user CPU time fell from 101.0 ms to 1.95 ms. The complete URL regression suite passed.

86. **Four CI and release gates accepted identical WASI host and cross compilers** Commit `f7ca3f5de`. The workflows relied on a standalone negated cmp, which Bash exempts from errexit. They now require cmp status 1, rejecting both identical files and comparison errors. Executing the actual cross-OS workflow block on identical nonempty inputs previously returned 0 and now returns 1. Two different inputs still pass.

87. **Typing a closing delimiter on a deeply indented REPL line put the cursor past the delimiter.** Commit `2937dcdaa`. Electric dedent rebuilt the prefix using a 64-space cap, while moving the cursor by the uncapped width. Keeping the existing prefix preserves opener alignment and the text after the cursor. The actual editor key-step regression with a 72-space opener changed from exit 1 to 0 under v34.

88. **Unchecked PageRank score indexing prevented the weighted regression suite from compiling.** Commit `9b7a86e12`. The test now handles missing scores with a sentinel that fails the weight assertion. The native graph suite returned 0 with the paired runtime.

89. **Matrix corpus consumed standard input twice** Commit `a72f78d8f`. The v34 native executable emitted no rows for the existing 2×3 and 3×2 fixture. Materializing the standard input lines once lets the header and the operands share the same data. The repaired executable produced the two golden rows byte-for-byte and returned 39 for a separate 1×2 times 2×1 example.

90. **Decimal exponent caps changed numeric and LLVM parser results** Commit `2e98e0419`. After 1,048,576 fractional zeros, 1e10485760 should overflow, but the LLVM parser reduced the exponent to 1,000,000 and returned zero. Both parsers now bound exponents by literal byte length plus the binary64 range margin. V34 native execution of the isolated production LLVM conversion path exited 1 before and 0 after. The complete numeric-library parse suite passed; its former one-billion-digit cancellation threshold was not exercised at full size.

91. **Binary128 literal low words could expand to BigInt.** Commit `a6b2db17b`. The parser assembled the low word with an unbounded left shift. The predecessor of 2 requires the machine word -1 but produced a positive 64-bit magnitude. Reusing the signed machine-word packing helper keeps the result in the signed word domain. Native v34 regression returned 1 before and 0 after.

92. **Archive layout gates rejected valid large releases and accepted invalid paths** Commit `8eb04ff7b`. The release workflow piped cached archive listings into grep -q under pipefail. An early match closed the pipe and could reject a valid archive with status 141. Standalone negated pipelines also let forbidden paths pass. Release TAR, DEB, RPM, Windows, npm, Arch and wheel listing checks now read directly from the captured listing, with explicit failure for forbidden paths. Tested the actual npm gate with 6,000 trailing entries: valid layout changed from 141 to 0, a nested bin/lib exited 1, and clean paths passed. The workflow parses as YAML.

93. **Resolver grant graph assertions could not run on v34** Commit `9a2b2b13f`. The graph tests accessed possibly missing map entries and array elements. They now handle missing nodes as test failures and bind the output array before its size checks. v34 check changed from E_UNHANDLED_FAILURE to success. All four functions returned true in a compiled native harness.

94. **x64 SIMD bundling reordered loads across runtime stores** Commit `de5a99511`. The SLP memory-barrier check recognized regular scalar stores but allowed runtime byte stores, atomics and bulk operations inside candidate bundles. It now fences those operations and checks runtime loads following participating stores. A v34 native harness compiled from the four-lane regression fixture returned exit 2 before and 0 after. The unmodified alias-free control still produces one bundle.

95. **Simulation reorder regression tested already durable frames** Commit `f4ea086d4`. The test flushed every individual WAL frame before expecting reordering, although only pending frames can be reordered. Queue two frames before the flush and independently check that two separately flushed frames keep their order. The native simulator suite exited 8 before and 0 afterward.

96. **The planned standalone CUDA build had no main function** Commit `cce331559`. The generated CUDA source only exported zed_cuda_launch, while gpu_tool_args asked nvcc to link an executable. The standalone build now defines a macro that enables an entry point, reports the result and propagates device faults. The library API remains available. The old planned nvcc command failed at link time with an undefined reference to main. The new command compiled v34-emitted source with CUDA 13.5 and ran on an RTX 3050 (sm_86), returning the expected integer 9 and exit status 0.

97. **PMU runner awarded scaling passes to fixed workloads** Commit `8256b27ed`. A constant-output C/Zed test case on real hardware received an O(n) PASS at 1.00× instruction growth because the runner blindly passed 1 and 8 without establishing a scale contract. A distinct pair explicitly configured by the benchmark or operator now enables the scaling gate. Otherwise the runner measures one baseline and marks scaling unavailable in JSON and Markdown. The v34 native reproduction now emits the baseline entry, and the B19 suite passed all 76 assertions on rerun. This check records a declaration; it does not establish that arbitrary benchmark code implements it correctly.

98. **Pure runtime bit-count exports ignored high integer limbs.** Commit `3a44ec01e`. The ctz, clz, popcnt and ilog2 exports only examined 64 bit positions. They now use magnitude limbs for boxed integers, including negative BigInts and positive integers boxed because their bits overlap a reserved tag. v34 native rt_unified_big_bit_counts_tests.zed failed before the fix and passed afterward with live-zero checking. The v34 archive itself was left intact. The broader rt_unified_pure_rtg_tests.zed is blocked by its env capability declaration.

99. **The CSS cascade regression could not execute on v34.** Commit `a1d22a981`. Handle DOM lookup failure explicitly. Missing IDs now fail every assertion, including the gap assertion whose expected value is zero. Before the fix v34 rejected an unhandled failure atom. The rebuilt suite exited 0.

100. **Delimited writer could emit values outside the byte range** Commit `bbe587bc6`. The writer accepted every integer as a separator, including 999, and produced a buffer its corresponding CSV/TSV reader rejected. Both entry points now accept comma and tab. The v34 native dataframe-core suite exited 10 before the fix and 0 afterward.

101. **Markdown table formatting lost backslashes before pipes** Commit `0ddf481d6`. The formatter escaped a pipe without escaping the literal backslashes immediately before it. Pandoc GFM rendered an input backslash followed by a pipe as a bare pipe. Duplicating the preceding backslashes preserves their count through Markdown decoding; verified using Pandoc for runs up to three source backslashes. New native test returned 4 before the change and 0 after. Both CLI suites pass.

102. **LSP edit offsets and document ranges disagreed with the source index on bare carriage returns.** Commit `9dcf0d86f`. The line span, UTF-16 edit offset, and final position now use the same LF/CRLF/CR scan. A mixed-ending document containing an emoji and a trailing bare CR changed from exit 1 to 0 on v34. The legacy framing suite additionally reports an unrelated discarded #notFound in bench_cmd.

103. **The PEG evaluator failed to compile and mapped missing clause handles to clause zero** Commit `ff6dca76c`. Use checked rule and child table lookups, reject invalid clause IDs, and bound the ANY cursor before indexing. The existing slice-A parity program failed v34 checking before the fix and then ran successfully. The new clause_table_bounds executable verifies a successful ANY rule and rejection of two malformed rule-body tables.

104. **Interval midpoint and radius overflowed for finite endpoints** Commit `ec7186d98`. For [-1e308, 1e308], subtracting endpoints overflowed before division, so both midpoint and radius were infinite. Handle overflowing intermediate sums or differences by halving endpoints and preserve ordinary arithmetic on subnormals. Native interval suite exited 1 before and 0 afterward.

105. **Combining the Lean baseline and citation flags silently skipped citation checking.** Commit `8bf080796`. An otherwise valid Lean file citing a missing Zed source exited zero with both options. It now fails with the missing path. A valid file still passes. With no explicit files the two checks finish without launching the full proof compiler.

106. **Static string equality proof comments overstated the checked guarantees.** Commit `97ea443c8`. The model uses list length, assigns zero allocation cost by definition, and proves the default for an empty arm list. Corrected all three claims in the standalone and merged proof. The unchanged formal baseline, strict Lean compilation, kernel replay and axiom audit passed.

107. **The Stage-1 bootstrap frontend failed to type-check with v34** Commit `20faa2437`. s1_resolve_step projected a pop result without narrowing #empty. The v34 checker rejected its declared return type because both projected fields could be #empty. Explicitly matching the pop result restores the previous scope or reports a resolver error for unbalanced scopes. The same v34 check now passes. A v34 run of the changed frontend accepted a nested block referring to its enclosing local, and correctly rejected a local escaping a nested block.

108. **Unified runtime suite could not type-check its argv regression.** Commit `8e1352c1d`. The suite calls s1_argv_get with an explicitly empty capability declaration. Declaring #Env changes v34 check from E_PORT_CAP to success. Native run then reaches a separate linker failure because the suite imports runtime exports and the paired archive also defines them, including s1_map_sort_idx_get. The standalone BigInt regression for 3a44ec01e links and runs.

109. **Three more corpus examples lost the data following their headers** Commit `9f14051d0`. The clustering, weighted-pick, and heat-stencil native v34 programs each exited successfully with empty stdout on their shipped inputs. They now share one ordered input array between header parsing and subsequent reads. All three compiled, linked against the paired runtime, and matched their existing output files byte-for-byte with live-zero verification enabled.

110. **PPM decoder rejected valid header whitespace** Commit `4d0c59759`. Whitespace in a Netpbm P6 header includes vertical tab and form feed; the decoder only recognized four of six whitespace bytes. A new fixture uses both as delimiters and starts its raster with space, LF and tab. ImageMagick independently returned the six expected bytes. The v34 image suite returned 2 before the fix and 0 after.

111. **Benchmark medians overflowed for two equal finite samples** Commit `b8c37fb3e`. median_f64([1e308, 1e308]) returned positive infinity. The midpoint now halves the endpoints when their sum overflows and otherwise halves their sum to preserve subnormal precision. A v34 native executable invoking the exported median returned a failure before and 0 after. Both signs are covered by inline tests.

112. **The website split method names after line breaks.** Commit `a3cb1953b`. A regex backtracked within .replace(), rendering .replac as a field and only e as the function. Prevent matching a field prefix. The exact public highlighter output failed before and passed after; existing field and primed-field cases remain covered.

113. **Interval subdivision passed infinite endpoints to user callbacks** Commit `e86486029`. Range bounding the identity over [-1e308,1e308] failed with four subintervals because the step size overflowed. Compute interior boundaries by interpolating endpoints for overflowing widths. The native interval suite exited 5 before the fix and 0 afterward.

114. **x64 FMA fusion could consume an operand after its explicit wipe** Commit `5c2af9859`. On an ordinary approximate-math function, a multiply may use its input before a wipe and its result after the wipe. The fusion planner tracked instruction results but missed the in-place operand write, moving the multiply to the add and computing with zero. It now tracks the location actually written. The v34 native regression exited 1 before and 0 after for both register and spilled inputs, with an unaffected fusion control.

115. **PPM comments were consumed across carriage returns or rejected after Maxval** Commit `05309ad09`. The decoder only stopped comments at LF and disallowed a comment immediately following Maxval. It now stops before CR or LF, consumes exactly the raster separator, and preserves whitespace-valued pixels. The new reference fixture passes the v34 image suite (red exit 2, green exit 0). [Netpbm PPM format](https://netpbm.sourceforge.net/doc/ppm.html) and its [comment grammar](https://netpbm.sourceforge.net/doc/pbm.html).

116. **Stage-1 branch backpatching did not type-check with v34** Commit `1900a93c1`. The backend assumed that checking stack length before pop removed its #empty result type. The v34 checker rejected s1_emit_zir_node because its declared arrays could be #empty. Matching both pop outcomes keeps the existing empty-stack sentinel and narrows the backpatch pair. The module now passes v34 check. A v34 execution compiled a nested if/else through the corrected frontend, lowered it to ZIR and evaluated the expected integer 7.

117. **Benchmark suite discovery failed checking before it could report functions without samples.** Commit `04cd6dbff`. A map membership test followed by indexing left an unhandled #notFound. One lookup with the existing empty-sample fallback passes v34 checking and native execution. The test collects samples for one of two functions and verifies one pass and one failure.

118. **Daily recurrences could begin one day late.** Commit `ec049a8db`. A DAILY;COUNT=3 rule anchored on 2024-05-10 started on May 11. In this call path v34 evaluated days_from_civil as Unix day 19854 instead of 19853. Calendar conversion now uses the March-based month index and year offset arithmetically. The existing cron_rrule_tests native runner changed from exit 6 to 0, and the datetime_iso8601_tests full-era suite passed with the same paired v34 runtime.

119. **Integer roots lost low-order digits for wide results.** Commit `56f008699`. The bisection in iroot returned its best estimate after 128 steps even when the interval still spanned many integers. It now completes when that interval is exhausted. v34 native rt_iroot_precision_tests.zed exited 1 before and 0 after, for the exact cube of (2^160 + 3) and the neighboring value one below it.

120. **Interval Newton reported convergence above the requested tolerance** Commit `e7693a58e`. An unchanged pair of endpoints marked a root search converged regardless of bracket width. A sqrt(2) search at tolerance 1e-30 now returns the existing convergence failure once refinement stalls. The native interval suite exited 4 before and 0 after.

122. **Stage-1 ZIR evaluator invented arguments for a parameterized entry point** Commit `dca659403`. The ZIR validator accepted an arbitrary function with parameters as main, although the frontend requires zero arguments. The evaluator then silently supplied zeros. The shared validator now enforces the same entry-point arity. A v34 probe compiles inc(x) alongside a normal main, confirms the normal result is 5, and rejects a module selecting inc as the entry. It failed before the change and passed afterward.

123. **Duration conversion discarded digits before multiplying by the unit.** Commit `072682ae3`. Parsing 0.0000000000000116d returned zero, although the exact value is 1.00224 ns. Multiply decimal digits by the unit from right to left before truncating nanoseconds. The public parser suite changed from exit 21 to 0. A separate native probe matched Python Fraction on 75 generated unit, exponent and boundary combinations.

124. **HSL rounding desaturated dark and near-white RGB colors** Commit `894c4e551`. Subtracting nearly equal binary64 numbers discarded chroma near black in both directions and near white in the forward conversion. The forward saturation denominator uses the sum of the channels or their distances from white, and the inverse uses twice the distance to the nearest lightness endpoint. The red and near-white controls failed native exit 2 before the fix; the complete color suite passed after.

125. **Large sigma broke benchmark outlier filtering** Commit `7381ec9b6`. With three identical samples and finite sigma 1.7e308, an intermediate infinity times zero made the filter drop all samples. The same sigma accepted a 1e20 outlier with a 1e-300 MAD. The filter handles zero MAD first and rescales overflowing threshold comparisons. Overflowed deviations now sort at the upper endpoint. A native v34 probe checking both sample arrays failed before and passed after.

126. **GCD and LCM could return incorrect values after 256 Euclidean steps.** Commit `f887d08cb`. Euclidean reduction now ends at a zero remainder. The native v34 regression rt_gcd_precision_tests.zed uses consecutive Fibonacci numbers starting at index 300 and checks both gcd = 1 and lcm = product. It exited 1 before and 0 after.

127. **Interval Newton accepted a point with a nonzero function value** Commit `1b2e84df0`. A sufficiently narrow starting domain bypassed function evaluation altogether. For x²−2 the point [3,3] was returned as a converged root bracket. Evaluate the enclosure before returning success, rejecting images that exclude zero. The native interval suite exited 4 before and 0 afterward.

128. **The keypath proof certified dot-separated output while the runtime emits bracketed lists.** Commit `ae25530c8`. The old empty model returned a dot and its two-segment rendering used a dot separator. Both model implementations now emit brackets and comma-space separators, with independent empty and two-segment byte examples. The standalone strict proof, kernel replay, axiom audit and merged baseline passed.

129. **Small hue offsets vanished in RGB interpolation** Commit `25624ea3c`. The shared HSL/HSV conversion lost the secondary channel near hue zero by subtracting its tiny fractional hue from one twice. Evaluate the ascending and descending half-sectors directly. The new 6e-18 degree test expects 1e-19 green at full HSV saturation and value; the paired v34 color suite went from exit 2 to 0.

130. **POSIX path operations corrupted non-ASCII names.** Commit `a683ca99d`. Path normalization, dirname, basename, stem and extension located separators in bytes and passed the offsets to character-indexed Utf8String.slice. Use UTF-8 byte slices at the known ASCII boundaries. Cases including é/β/../日 and 名.文 failed before the change and now pass in the native posix_path_tests suite (exit 1 to 0).

131. **Compositing nearly transparent colors overflowed the inverse opacity** Commit `7b1bd9365`. For output opacity 1e-310, evaluating its reciprocal overflowed and produced nonfinite channels in straight sRGB or black channels in linear compositing. Dividing each opacity weight by their sum before blending keeps both weights finite and preserves the source color over transparent black. Native color suite exit 5 before, 0 after.

132. **Interval-to-affine conversion could return invalid noise coefficients** Commit `ddcbd2469`. For endpoints at the finite f64 limits the outward-rounded coefficient overflowed to infinity, violating the finite-coefficient invariant of a successful AffineForm. The constructor now returns #nonFinite. The v34 native interval suite exited 7 before and 0 after.

133. **The editor sent LSP document events before the server finished initialization.** Commit `26f37a885`. Opening or editing during startup immediately wrote didOpen and didChange to the transport. Queue notifications with their child session and flush in order after initialized. A scripted server observed the premature events before the fix. Six client-session tests and nine lifecycle assertions pass, and a load-sensitive MCP test passed on an isolated retry.

134. **A required PMU benchmark could pass using a wall-clock fallback.** Commit `e0a0436da`. Generic counter-open errors now take the same required-PMU failure path as unavailable counters. The native v34 regression changed from exit 1 to 0 and verifies the optional-PMU path still falls back to wall time.

135. **CUDA structural validation rejected the compiler’s own output** Commit `724673a69`. The validator required a zed_entry symbol, while the emitter generates compute_program and zed_cuda_launch. Its regression provided the missing text in a comment inside an instruction name. The validator now accepts the emitted entry points and the regression exercises a real program with and without a CUDA toolchain. Its native v34 runner exited 29 before the fix and 0 afterward.

136. **Exact literal parsing rejected the short FP4 aliases.** Commit `e15e8f99c`. The extended-format parser maintained a second suffix spelling table, so it did not parse 1.875f4 or 1.875fp4 even after inference recognized their type. Reuse the canonical lexical suffix classification. The native fp4_literal_alias_bits_tests.zed regression changed from exit 1 to exit 0 and verifies both aliases and the canonical spelling round to exactly 2.

137. **Git ignore rules lost Unicode directory and pattern boundaries.** Commit `750afe359`. Rule parsing stripped CR, final spaces, and slashes using character-indexed slices with byte offsets. Parent-directory comparisons made the same mistake. Use byte slices at ASCII boundaries. A données/ CRLF rule now ignores its résumé child, and a café.tmp rule ending in unescaped spaces matches correctly. Updated native glob_match_tests failed before and passed after.

138. **Elementary numeric routines returned negative integers for unsigned IEEE bit patterns** Commit `b08ea8285`. The elementary float module materialized its 64-bit sign mask through a signed native constant. f64_to_bits(-1.0) was negative and disagreed with 0xbff0000000000000. The sign and width masks now use the same 32-bit-half construction as the canonical numeric module. A native v34 bit-pattern probe failed before and returned 0 after.

139. **The bootstrap retirement auditor failed v34 type-checking on release tag prefixes** Commit `c82996455`. The loop inferred the index bounds of prefix but indexed a second byte string, leaving #outOfBounds in a bool accumulator. The guarded slice comparison proves the required length and performs the same byte comparison. The whole module now passes v34 check. A v34 run covered matching, exact, empty, too-long and mismatching prefixes.

140. **The ABI allocation regression suite referenced a removed string type.** Commit `679f420ef`. Replacing the undefined String result type with Utf8String lets the unchanged w177_19 regression assertions compile and run. The v34 baseline reported E_RES_UNRESOLVED and the repaired suite exited 0.

141. **Min-cost flow rejected expensive but reachable paths.** Commit `56dae4354`. The solver represented unreachable vertices by 2^61−1. Positive reduced distances at or above that threshold were never enqueued. It now reserves −1 for unreachable, outside the nonnegative Johnson distance domain. A network with two paths beyond the old ceiling verifies limited and unrestricted flow including residual optimality. The v34 native suite changed from exit 1 to 0.

142. **Two ECS suites still called obsolete model exports.** Commit `7dd447205`. Generational-pool and dense-array model functions had been renamed from s1_ecs_* to rtk_ecs_* while both suites still used the old names. Baseline v34 checks diagnosed unresolved calls. With the call sites corrected, both s1_ecs_v091_rtg_tests.zed and w177_26_rt_ecs_packed_dense_rc_elision_rtg_tests.zed ran natively and exited 0.

143. **The RFC 4648 Base64 benchmark failed its v34 build** Commit `4889f59f3`. v34 rejected direct unsigned-integer interpolation of its scale and payload count. Explicit serialization restores the benchmark. The declared scaling pair now reports byte-for-byte parity with optimized C for 128 and 1,024 payloads, including checksums bd5f2b9f114e7ff6 and 25113c556549a29f, with live-zero verification enabled.

144. **Matrix-chain verification accepted contradictory plan dimensions** Commit `f4933bec9`. Changing the final dimension recorded in an otherwise valid plan still passed verification. Check its dimension vector against the supplied chain before replaying steps. Native planner suite exited 29 before and 0 after.

145. **PEG reports incorrectly described decoded empty literals as consuming input** Commit `e9f2c146c`. A raw Unicode escape which PEG lowering drops could leave zero literal bytes. The verifier had used source length to compute nullability. The v34 decoded_literal_nullable test now checks agreement of parser, verifier and engine, including a NUL scalar and a discarded escape followed by text. Exit changed from 1 to 0.

146. **Longest repeated substring reported the wrong first occurrence.** Commit `811570ac9`. On abaa, the winning substring a occurs at offsets 0, 2 and 3. The old suffix-array implementation only looked at the first adjacent matching pair and reported 2. Search the full contiguous run sharing the winning prefix to find its earliest occurrence, preserving linear time. The suffix_lcp_tests native regression changed from exit 2 to 0.

147. **Compact x64 encoding accepted instructions rejected by normal encoding** Commit `03b036584`. Eliding a self-copy skipped register validation. Rewriting a move also accepted an out-of-range signed immediate or an EAX-only move targeting another register. The compact forms now require valid original operands. The native regression compares both encoders for invalid XMM/GPR registers and immediate moves, both flags modes, and a valid self-copy. v34 exited 1 before and 0 after.

148. **Benchmark page sync interpreted dollar signs as replacement syntax** Commit `85ff361a0`. Passing the generated data as a regular-expression replacement string caused JavaScript to consume sequences such as $$ in benchmark notes. Returning the generated string from a replacement callback preserves all literal text. An isolated real generator run changed a two-dollar fixture before the fix. It now preserves the note and passes both fixture and repository --check.

149. **Seeded shuffle produced different permutations for repeated identical calls.** Commit `a23700697`. The exact six-item seed-42 Fisher–Yates permutation is [0,1,4,5,2,3]. The sealed v34 binary failed both the exact vector and its original equality test. Compiler fix 8b4bbd53d restores exact mixed-width bitwise results. A v34-built compiler containing that fix passed the entire sort and shuffle suite with the original v34 runtime. Added the independent reference vector to the existing suite.

150. **Join corpus accepted corrupt rejoined orders** Commit `36a07241f`. The corpus reported rejoined equal solely from the number of entries. On v34, a mutation adding one to every low-range amount still passed. The check now concatenates and compares the full ordered key/amount pairs. The shipped input matches the golden, and the same mutation reports rejoined different.

151. **Unhandled empty-frame pop blocked compiler bootstrap** Commit `3ea83f69d`. The caller checked the lexer frame stack but its two mode helpers accepted an arbitrary LexState and destructured potentially empty pop results. Both helpers now return a lexical error for empty input stacks. V34 check on verify/kernel_gate/lean_lex.zed changed from E_UNHANDLED_FAILURE to success; its native maximal-munch, Unicode and interpolation regression executable returned 0.

152. **NDJSON reader rejected the writer’s empty table** Commit `faffb7163`. An empty NDJSON sequence denotes zero records and is emitted by the public writer. With a positive column count the reader now returns that empty table, consistent with the handling of blank lines. Native core suite exited 11 before and 0 after.

153. **PMU runner invented full active time for incomplete counter samples** Commit `e9cba9891`. A v34 native workload measured via real perf, with only the running-percentage field removed after the startup probe, was counted as a verified pair. The runner now requires an explicit 100.00% on every measured event and marks missing coverage as a failure. Identical test data went from measured_pairs=1 and hard_failures=0 to measured_pairs=0 and hard_failures=1. All 78 B19 assertions passed, including the new regression.

154. **QPACK rejected legal 57–62-bit prefixed integers** Commit `309ebc4b5`. The HTTP/3 QPACK primitive capped values at 56 bits. Encoding and decoding now honor the 62-bit upper bound, and the decoder checks each continuation before shifting. Native tests round-trip the old boundary and 2^62−1 for prefix widths 1 through 8, compare a known maximum wire vector, and reject 2^62. Full suite red exit 1, green exit 0. [RFC 9204 §4.1.1](https://www.rfc-editor.org/rfc/rfc9204.html#section-4.1.1).

155. **Suffix-array matches could return unrelated text or partial characters.** Commit `8511275b6`. The longest repeated substring used character slicing with a byte offset and accepted partial UTF-8 scalar matches. Restrict candidates to whole scalars and extract the original byte range. 日éXéY now reports é at byte offset 3 with length 2, and éê has no repeated substring. The suite exited 2 before and 0 after. An independent brute-force oracle agreed on text, byte length and earliest offset for 120 deterministic mixed-script strings.

156. **Wasm overflow and NaN parity fixtures accepted a broken runner as a guest trap** Commit `10285b6b8`. Two test branches classified any nonzero Wasmtime exit with empty stdout as a guest trap. They now require the Wasmtime trap diagnostic, making invocation and configuration errors fail the fixture. Running the actual fixture functions with a failing runner previously passed. Both now reject it, while both pass with the installed Wasmtime executing an unreachable instruction.

157. **The REPL did not compile because its arrays used an unresolved Vec type.** Commit `321e62459`. Use current array types for REPL tapes, argument arrays, caches and nested slot tables; update the built-in help. v34 previously rejected imported REPL modules with E_RES_UNRESOLVED. All twelve production modules and the facade then passed v34 check. A native executable linked three existing parser tests for commands, valid forms, and error controls, and exited 0. The pure test evaluator could not run these same cases.

158. **The runtime heap teardown module could not compile under v34.** Commit `8279a0914`. Ignored failure diagnostics in two queue loops prevented compilation of the module and its callers. Exhaustive matches now unpack successful transitions and retain the first #rtErr for the caller. v34 check passes and the new iter_drop_queue_tests.zed natively drops an allocated tuple and verifies zero live objects. The older al_iter_drop_2_tests still fail their native assertions and zedc test independently reports unknown constructor RtStats.

159. **The x64 SIMD regression suite failed to compile with v34** Commit `04898ef3d`. Unchecked indexing and a fallible block-map construction prevented the six-part x64 SIMD suite from reaching its assertions. The tests now pair the per-lane numerical inputs with expected values, handle array and map failures, and guard bundle indexing. With the paired v34 runtime and CRT, the complete simd_avx2_multilane_pmu_tests.zed executable changed from E_UNHANDLED_FAILURE to exit 0, including the new runtime-store alias regression.

160. **The ambiguous-newline quick fix introduced a syntax error** Commit `585997c9a`. The warning suggested placing a semicolon immediately after a braced control statement, which the current grammar forbids. The repair now parenthesizes and terminates the preceding expression. The newline_repair_reparse executable applies the real diagnostic and reparses the result for conditionals, loops, calls and subtraction. v34 went from exit 1 to 0.

161. **Branch relaxation left avoidable long jumps in larger cascades** Commit `c22b89fc4`. The x64 instruction-stream encoder stopped shortening local branches after 16 rounds, even when its last round had made other jumps eligible for rel8. It now runs until no instruction size changes. Each changing round permanently shortens at least one jump. A native 42-branch cascading regression returned exit 1 before and 0 after, including the existing forward-distance boundary controls.

162. **Three bootstrap fixture modules could not execute their array-comparison regressions on v34** Commit `d37aa7c0a`. All three tried to mutate an unchecked index in a returned array. The checker rejected each set with an unhandled #outOfBounds before any test could run. A bounded fixture helper changes the chosen element only when present, so an incorrect fixture length still fails the divergence assertions. All three modules now pass both v34 check and v34 run.

163. **Memo status decoder was rejected for an unreachable failure arm.** Commit `c8d11e105`. The numeric bounds already proved both reverse lookups total while a second not-found case remained inside each branch. A single checked reverse lookup now rejects unknown codes. The native v34 memo_wire_status_tests.zed covers all six valid variants and both adjacent invalid codes for each decoder; the baseline reported E_UNREACHABLE_MATCH_ARM.

164. **Markdown AST rejected valid fences of 1,000 or more delimiters.** Commit `26816145c`. The line classifier combined character and length as character × 1000 + length. Lengths of 1,000 or greater changed the decoded character. Store fence kind in the line-kind tag and keep the length separately. The 1,001-tilde fence regression returned exit 1 before the change and 0 after in markdown_ast_tests.

165. **Malformed Lake manifests could pass the Lean toolchain gate.** Commit `3d24f5428`. JSON null previously passed as a package-free manifest. Require an object, an array when packages is present, and nonblank textual revisions. Eight fixtures verified rejection and acceptance, including the supported omitted package list. The repository manifest passes.

166. **The LSP handler facade could not load its semantic and navigation modules.** Commit `97d935418`. Replace unresolved Vec annotations in signatures, records and accumulators with current array types. v34 went from E_RES_UNRESOLVED to accepting the full handler facade. An executable linked existing hover, inlay, telemetry, go-to-definition and semantic-token tests against the paired runtime and exited 0.

168. **Partial SemVer constraints used incorrect interval endpoints** Commit `9aa913fd0`. The range expander interpreted <=1.2 as <=1.2.0, admitted versions under >*, and allowed prereleases past generated upper bounds when a comparator in the same clause enabled them. The expansion now respects wildcard intervals and their lowest prerelease boundary. Ten examples were checked against the installed npm semver library; the sealed v34 semver/cron suite failed with exit 1 and then passed.

169. **Equivalent Unicode JSON keys bound to different dataframe columns** Commit `7a6fe24d1`. The object reader stripped the backslash from Unicode escapes, treating an escaped key as literal hexadecimal digits. Decode scalar values (including surrogate pairs) into UTF-8, recognize JSON5 hexadecimal escapes and reject malformed values. Tests cover reordered rows with literal and escaped spellings. Native dataframe suite exited 12 before and 0 after.

170. **Elementary f64 scaling repeated the subnormal double rounding** Commit `9caca42e6`. The elementary math module had its own scaler, which rounded a five-unit subnormal scaled by one eighth to zero. Both numeric entry points now use one single-round implementation. Native v34 reproduction changed from exit 1 to 0; the full Payne–Hanek and canonical float/power regression executables also returned 0.

171. **Non-ASCII text could select the wrong foreign ABI** Commit `e379ed697`. Converting each UTF-8 byte to a string discarded every multibyte character, so waéSm became wasm and GπPU became gpu. Fold ASCII uppercase over Unicode scalar values. The native library_abi_inference regression changed from exit 4 to 0.

172. **The reactive playground evaluator used unresolved Vec annotations.** Commit `bb9fe01cf`. Migrate graph state and helper array types. The public evaluator now passes v34 check, and its negative-divisor, diamond update and batch error regression suite built with the paired runtime and exited 0.

173. **Named-slot diagnostic tests could not compile with v34.** Commit `891cf9b11`. The eleven error cases and final explicit error should produce twelve diagnostics, but the indirect length expression did not prove that indices 0, 1, 4 and 7 exist. Assert the fixture’s exact expected count. The suite previously failed with E_UNHANDLED_FAILURE (#outOfBounds); after the fix the four named-slot regression functions all returned true in a native v34 runner.

174. **Hungarian assignment could pick the more expensive column.** Commit `65c0a5419`. A row priced [2^61+1, 2^61] was assigned to the first column because its finite initial slack capped both costs. Seed each initial slack from the actual first row and choose the first real candidate before comparing subsequent ones. The v34 public-API probe changed from exit 1 to 0 and verifies exact cost and dual feasibility. The complete bipartite suite still exits 139 on v34.

175. **The packed-width ECS interoperability matrix imported retired ABI names.** Commit `ec0c21fad`. The 1-through-16-bit matrix now imports and calls the current rtk_ecs_dense_* model exports. On v34 its unresolved s1_ecs_dense_alloc_words import prevented execution; the repaired native suite exited 0.

176. **Mutually dependent short x64 jumps remained in long form** Commit `c3c6b586a`. A forward jump and backward jump across 124 NOPs each fit rel8 only if both are short. Starting from long encodings returned 134 bytes even at a fixed point. The encoder now starts eligible local jumps short and widens only out-of-range jumps, following the same monotone rule as MachBuffer relaxation. The 128-byte boundary fixture checks both signed displacements and changed from v34 exit 7 to exit 0. The earlier cascading and forward-boundary cases still pass.

177. **Indented Markdown fences added spaces to code blocks.** Commit `41056a2d1`. Both the AST and HTML parsers preserved the indentation belonging to the opening fence. Strip up to the opening indentation on each content line while preserving extra spaces. New cases with more, less and zero indentation failed both native suites before the change and pass both after.

178. **The Homebrew formula rejected canonical zero-source releases** Commit `f7437e982`. Both formula installation and brew test required a physical src directory, and timestamp rewriting discarded the zero-source epoch sentinel. Both now read tier_mode and accept the documented source-free layout. An isolated Ruby fixture executed the actual install method and formula test with Homebrew DSL stand-ins: the original stopped at missing src, and the changed version installed, passed its assertions and retained mtime_src_epoch=0. Ruby syntax check passed. No Homebrew installation was performed.

179. **SemVer parsing imposed an undocumented limit on core component values** Commit `e717125cd`. The decimal parser rejected valid larger version components once the accumulator exceeded a hard-coded threshold, although Zed int can represent them. The round-trip control uses major 18446744073709551616000000000107 and checks formatting returns the same digits. The sealed v34 SemVer/cron suite returned 1 before and 0 after.

180. **Plain Markdown text repeatedly joined the entire accumulated prefix.** Commit `9a122b35c`. parse_inlines_d built a complete text node on every scalar and discarded it on ordinary text. Flush buffered text only before a successfully recognized inline node and once at the end. An identical v34 native driver checking one 12,000-character text node took 1.98 s before and 0.02 s after in this workspace. The full markdown_ast_tests runner passed.

181. **Doc-link hover included the scalar after the closing bracket** Commit `cb131b545`. The scanner records an exclusive Unicode scalar end column, but position lookup treated it as inclusive. The period in “/// é [x].” resolved to x. A v34 native probe now recognizes the closing bracket and excludes the period (exit 1 before, 0 after). The existing regression also checks the two positions and guards its fixture lengths before indexing.

182. **Restore two native control-statement regression suites** Commit `759b214ac`. Both suites failed v34 compilation at unchecked diagnostic array accesses. Removing unchecked accesses then exposed stale expectations about braced control statement terminators. Updated fixtures and repair positions to match the normative grammar. Both suites now compile and run with exit 0.

183. **x64 stream relaxation substituted zero for invalid layout metadata** Commit `88f5f646b`. An out-of-range local branch target resolved to address zero, and an out-of-range relocated instruction copied zero bytes into the output as if they had existed in the input. The layout pass now rejects invalid spans and target indices before emission. A label exactly at the end of a stream remains valid. The v34 native regression exited 8 before and 0 after for the two invalid cases and existing valid layouts.

184. **The WAL reader lacked a statically provable upper bound in its frame search.** Commit `310e6b032`. The checker could not prove from the computed minimum frame length alone that indexing bytes at the cursor was valid. Adding the cursor bound preserves the existing frame-size check. It resolves E_UNHANDLED_FAILURE and the native WAL replay regression truncated the trailing incomplete frame as expected.

185. **The relational join policy table used an unchecked lookup.** Commit `f2aa5410d`. The classifier excluded the degenerate policy but the checker could not prove all remaining keys were present. The reverse translation now handles a missing entry as the defined all-drop policy. Native v34 round-trips all 15 meaningful kinds and the degenerate kind; baseline failed static verification.

186. **Generated Arch recipes could not package prerelease tags** Commit `7074bfad1`. The standalone package builder already converts the hyphen in prerelease versions to an underscore for Arch pkgver. The AUR and Omarchy recipes instead reused the upstream tag verbatim. They now follow the same pkgver rule and keep the original tag in download URLs and archive root paths. Sourcing both rendered recipes for v1.2.3-rc.1 changed the invalid pkgver to 1.2.3_rc.1 and preserved both architecture URLs.

187. **Simplex tableau module failed to compile with v34** Commit `ed42e52ad`. The solver and its helper put floating coefficients and integer sentinels in the same map, so vector comprehensions inferred [f64 | int] where [f64] was required. Group constants by value type. The existing native simplex tableau suite failed at compilation before the fix and built and exited 0 afterward.

188. **The direct WASM verifier rejected its own WASI modules.** Commit `28d70e211`. The generated _start wrapper has five instruction bytes before end; the verifier expected six. Check the emitted calls and conversion at their actual offsets. The existing native direct-WASM suite changed from exit 71 to 0, including the WASI constant and data-bearing module cases.

189. **Editor and compiler file URI helpers corrupted Unicode paths.** Commit `4a2a1a3b0`. Encoding sliced UTF-8 one byte at a time and decoding preserved percent-escaped non-ASCII bytes as literal percent signs. The URI helpers now use the RFC 3986 codec for well-formed paths and share the existing compatibility handling for malformed escapes. Both editor and host round-trips pass the native v34 fixture for café, an emoji, a space, a hash and a question mark (previous exit 1).

190. **The recursive type growth checker failed to compile with the bootstrap compiler.** Commit `01df58bd5`. The iterative Tarjan traversal checked only the upper end of its edge cursor before destructuring edges[ei]. v34 lost the nonnegative refinement of the tuple field and reported E_UNHANDLED_FAILURE (#outOfBounds), blocking the compiler self-build and five checker entry points. Adding the lower bound let the native growing_cycle_bounds_tests.zed exercise cycles, disconnected components and invalid targets with exit 0.

191. **The matrix-chain benchmark could not print its dimensions on v34** Commit `ed1c226ab`. The compiler rejected the narrowed u8 dimension constants in the output interpolation. Explicit serialization lets the original matrix-chain workload build and run. Declared 1× and 8× workloads produced 80 and 640 trials with zero verification errors. Both native outputs matched C, including checksums 2c12292d1a80e140 and e957c1ed59d30905.

192. **Doc-link scanner rescanned the remaining block on each line** Commit `a112a152d`. A contiguous 1,024-line item documentation block triggered quadratic work finding the attachment line. The scanner now caches that boundary until the cursor passes it. A v34 native probe checked all 1,024 spans and distinct subsequent block boundaries. Three runs of the same fixture took 0.277–0.293 CPU seconds before and 0.0031–0.0036 after.

193. **Large Arch packages failed their self-verification with status 141** Commit `590547d49`. The standalone Arch builder piped the full path list to head and grep -q under pipefail. Built a valid 2,100-file fixture through the public local packaging command: the original exited 141 and exposed no artifacts. Feeding the captured listing directly to these readers produced both x86_64 and aarch64 package archives. Repository database creation was omitted because repo-add is unavailable.

194. **Joining many path parts rescanned every growing prefix.** Commit `ca657e0d5`. path_join_all normalized the accumulated path after each component. Keep nonempty pieces since the last absolute replacement, concatenate once and normalize once. The same native 400-component test took 0.49 s before and under 0.01 s after. Existing and new empty-prefix, absolute-reset and Unicode tests pass.

195. **Cost-unit regression tests bubbled #none from string-literal extraction.** Commit `4930ac613`. The fixture compared two optional strings directly against expected units, propagating #none out of a bool test. Missing values now make either positive assertion false. v34 previously rejected the fixture, and the native units and diagnostic regression functions now both return true.

196. **Arch and Omarchy staging rejected zero-source standard libraries** Commit `1aa0265fa`. Both makepkg recipes and the standalone package builder required and traversed src/ unconditionally. They now read the canonical tier_mode, preserve the zero source epoch, and require src/ only for full packages. The original public local builder rejected the fixture. It now completes zero-source and full builds for both architectures. The actual package() functions in both rendered recipes also staged a prerelease zero-source bundle and retained its metadata. Pacman repository publication was not exercised.

197. **Sparse cube CSR conversion insertion-sorted tile indexes** Commit `71ae7f7ff`. The converter shifted every earlier index for each tile in reverse coordinate order and then built a second sorted tile array. It now uses sortBy on the (x,y,z) coordinate tuple and directly reuses the sorted tile array. Seven native runs on 2,048 reversed tiles had median user CPU 61.5 ms before and 3.15 ms after; the CSR boundary rows and full native data cube suite passed.

198. **Dataframe square root lost accuracy at the smallest subnormal** Commit `957698468`. The column-specific implementation stopped range reduction after 520 iterations, before the least positive subnormal was ready for Newton refinement. Delegate to the shared full-range math routine. The native dataframe suite exited 15 before and 0 after.

199. **The xtask Lean lexer could not compile its interpolation parser.** Commit `74f40b931`. Handle frame stack pop results and use the popped frame for closing a string. v34 changed from an unhandled empty atom to a clean module check. A native lexer fixture verified that interpolated code is retained and surrounding string text is stripped. The umbrella xtask still hits independent range-check errors.

200. **Dense x64 switch ranges could wrap from INT64_MAX to INT64_MIN** Commit `e0e9b8557`. The LUT and indirect jump-table emitters normalized keys with machine subtraction but never checked their last logical key. A two-entry table starting at INT64_MAX therefore selected its second entry for INT64_MIN. Both emitters now require the whole table range to fit signed 64-bit keys. The v34 native regression exited 1 before and 0 after and also accepts tables ending exactly at INT64_MAX and starting at INT64_MIN.

201. **Dense NF4 arrays used incorrect codebook entries and decision thresholds.** Commit `88f9c5895`. Repacking the second codebook entry through a dense array changed its value and the native v34 regression exited 2. The compiler now derives widened codewords and adjacent midpoints from exact Q27 coefficients. A v34-compiled check of the new encoder and decoder IR matched all 15 midpoints and all 15 noninitial decoder selections against independently computed binary64 words.

202. **Blocked Strassen matrix multiplication benchmark failed v34 compilation** Commit `195513302`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

203. **Tiled binary64 matrix multiplication benchmark failed v34 compilation** Commit `6bf83497c`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

204. **Rigid-body impulse solver benchmark failed v34 compilation** Commit `ddf113357`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

205. **NF4 literals retained unquantized binary64 values.** Commit `6e0f8096e`. The width-literal dispatcher returned raw binary64 for NF4, so 0.01nf4 remained nonzero. It now compares the exact parsed decimal rational against dyadic codebook boundaries, including decimal values that round to the same binary64 midpoint. The native v34 parser regression returned 1 before and 0 after.

206. **CSV and TSV writers silently lost a leading U+FEFF field character.** Commit `9ffd612c1`. A first field beginning with U+FEFF looked like a stream BOM when read back. The writer now quotes that initial field; subsequent fields retain their existing representation. Both CSV and TSV round-trip regressions in csv_rfc4180_tests failed (exit 32) before the change and pass after.

207. **Open — v34 native simplex LP maximization suite crashes** Commit `adaf1155d`. The ordinary simplex_lp_tests binary built but terminated with SIGSEGV. The recorded stack passes through a generated parallel worker, pp_run_slice, s1_par_for_range_rc and lp_solve_max during the first normal minimization/maximization test. A 64 MiB stack did not resolve it. This commit contains execution evidence. The underlying compiler or runtime defect is unresolved.

208. **Winograd benchmark output did not compile** Commit `5422ef6b4`. Explicitly serialize fixed-width dimensions and batch counts. Paired v34 now compiles the workload and computes the same numeric totals as C; testing then exposed a separate hexadecimal rendering failure.

209. **The parallel integer fold proof modeled sequential accumulation in both branches.** Commit `bf1ae9567`. Initialize the second worker independently with zero, combine its result with the first, and prove equality by integer addition associativity. The old proof failed on the independent-worker model. Lean compilation, kernel replay, axiom checking and the refreshed baseline passed.

210. **The sort/uniq key parser rejected explicit end-of-field positions.** Commit `0b70fb57e`. GNU sort -k2,2.0 uses character zero to designate the end of field two, while a starting position of zero is invalid. Pass the position role into the parser. A public flag-parse and sort regression matches GNU output and changed from exit 1 to 0 in native v34. The complete baseline suite separately failed the numeric key modifier case.

211. **Optional subtrees prevented the persistent-map reduction from compiling.** Commit `5e4e67eea`. Matching the pair of optional reduction results left one operand typed PamVal | #none. The reducer now folds the optional left and right in order, skipping only absent subtrees. v34 native map_reduce_order_tests.zed concatenates three values in key order and verifies the empty-tree identity.

212. **Dataframe quantiles overflowed on opposite finite endpoints** Commit `04385c26a`. The median of [-1e308, 1e308] was infinite, and asking for the first sample produced NaN. The dataframe now uses the statistics module’s shared interpolation routine, with exact endpoint handling. Native dataframe suite exited 16 before and 0 after, and the statistics suite also passed.

214. **Interval coalescing failed to type-check in both canonicalization and union.** Commit `036eec65b`. Both implementations updated an array through an index whose bounds the checker could not infer. They now share a helper with a proven index and preserve sorted, non-overlapping output. Native v34 runs both existing interval algebra regression groups through coalesced_interval_native_tests.zed.

215. **The ABI roundtrip harness referenced an unresolved String type.** Commit `e6916748f`. Use Utf8String for the record label. v34 now checks the existing ABI test module, and a native public API roundtrip covering arrays, records and strings returned success.

216. **The bootstrap formatting gate treated timeout or compiler failure as successful drift detection** Commit `933156a7e`. Any nonzero status in the second-file fmt --check case was reported as a pass. It now requires the documented drift exit code 1 and a diagnostic identifying the deliberately unformatted file. In the actual gate function, a simulated timeout previously passed and now fails, while the genuine v34 formatter succeeds on the gate.

217. **Markdown table escaping corrupted cells containing multibyte characters** Commit `edbecac77`. The scanner located delimiters by byte offset, but string slice accepts codepoint positions. The formatter now extracts byte-aligned runs before escaping each delimiter. A header containing é, a pipe and 猫 and a row containing π followed by a newline were misrendered before the correction. Native regression exit 4 before, 0 after; both CLI suites passed.

218. **Formatting shorthand record updates could fail on the next comment** Commit `001dc91f3`. The formatter expanded r with { x: } into two identifier tokens and rejected the subsequent comment anchor. Recognize the parser-synthesized value span and keep shorthand updates compact. A native exact-anchor and second-pass idempotence regression covering both shorthand forms and an explicit assignment changed from exit 1 to exit 0.

219. **Nested record update lowering failed its bounds check at compile time.** Commit `235dc5268`. The kernel lowering loop destructured an indexed field/update pair after checking only the upper bound on a cursor read from its frame. v34 reported an unhandled #outOfBounds in rebuild_kwith_iter. After checking both bounds the native all-paths fixture passed, including empty, deep, and invalid-node trees.

220. **DLPack descriptors accepted values wider than their C ABI fields** Commit `ff8738f8a`. The constructor and wire verifier accepted nonrepresentable device IDs, singleton strides, empty-tensor extents and byte offsets, and flags. Validation now enforces signed 32-bit device IDs, signed 64-bit dimensions and strides, and unsigned 64-bit offsets and flags before constructing a descriptor. The boundary regression exited 33 before the fix and 0 afterward; all six DLPack module tests passed in a native v34 runner.

221. **Public cron schedule inputs accepted invalid field masks.** Commit `24f4f727f`. The scheduler validated only nonzero masks. Directly constructed CronExpr values could specify a negative mask, minute 60, weekday 7 or day/month zero. Validate all five mask ranges and the two reserved zero bits before scheduling. The native cron_rrule_tests zero-count checks exercise the public validation contract without searching the schedule. They returned exit 3 before the change and pass after.

222. **x64 interval bitsets matched wrapped signed keys** Commit `16e3ea291`. The 64-bit mask always compared its normalized index with 64, even if the mask base was INT64_MAX. High mask bits could match keys near INT64_MIN. Compact masks now clamp their guarded width to the representable domain, and explicit bitset and dense-prefix spans that cross the boundary are rejected. v34 regression tests checked the emitted compare widths at INT64_MAX and INT64_MAX-1 and both explicit-span paths, changing from exit 3 to 0.

223. **Release sync-commit reported failure after a successful single-file stamp** Commit `d9794368c`. When only --cli-targets-file was supplied, the final test for an absent --cli-parse-flags-file became the command exit status. A public sync-commit run previously wrote the requested hash but returned 1. Independent conditionals now return 0 after the same verified update.

224. **The agent-review authority diff failed v34 type checking.** Commit `b24896824`. Handle empty input in the sorter and represent exhausted merge inputs explicitly when comparing function names and fingerprints. v34 previously rejected unhandled indexing failures in both operations. The production module now checks and a linked native executable of its existing diff regression exited 0.

225. **Formatter emitted invalid semicolons between control statements and dotted continuations** Commit `7cde6a6be`. A conditional followed by a loop field mutation caused a bare semicolon to be emitted after the closing brace, and the formatter rejected its own output. Both printers now enclose a braced control expression when an explicit terminator is needed in dot-assignment mode. The native parser/formatter reproducer changed from reparse failure to exit 0 across two formatting passes.

226. **Unicode options lost their values or failed inside bundles** Commit `2b37dcec6`. The parser searched for an equals sign by byte but sliced keys and values by codepoint, and advanced through short bundles by byte count. It now uses codepoint positions for both. Long --模式=雪 and bundled -é模=雪 controls verify both option matching and the intact value. Native args/table suite exit 1 before and 0 after; bundled help regressions also passed.

227. **Column means and standard deviations inherited intermediate overflow** Commit `b93ad2adb`. Two samples of 1e308 had an infinite mean and variance despite their constant value. The population standard deviation of [-1e308,1e308] overflowed despite being representable. Compute squared deviations in power-of-two-scaled coordinates and rescale the mean separately when a sum overflows. Native dataframe suite exited 17 before and 0 after; the stats suite passed.

228. **Householder QR benchmark failed v34 compilation** Commit `5fb18ff61`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

229. **Cloth constraint solver benchmark failed v34 compilation** Commit `068a34f88`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

230. **Ray-triangle BVH benchmark failed v34 compilation** Commit `b261eaf81`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The native fixed workload matched the full C result, including its digest, with live-zero verification enabled.

231. **Stamping release metadata silently removed group and other read permissions** Commit `ded9e47c8`. sync-version and both sync-commit variants renamed a 0600 mktemp file onto the source. A shared replacement helper now copies the original file mode before the atomic rename. A 0640 source became 0600 on the original version stamper. Current public command tests preserve 0640 for version, CLI target commit and full-driver commit sources.

232. **Foreign ABI manifests could contain invalid JSON control bytes** Commit `d93e80a53`. The local serializer copied NUL, backspace, form feed, and other control bytes into JSON strings. Reused the shared RFC 8259 encoder for fields and parameter elements. The native test with four distinct controls returned 3 before the fix and 0 after.

233. **Run plan constructors accepted incompatible verified-only and pure-runtime modes.** Commit `928877307`. The CLI rejected this combination but both plan constructors returned a contradictory plan without a pure-runtime link step. Both now return the conflict and preserve same-named arguments after the option terminator. The native v34 regression changed from exit 1 to 0.

234. **Preserve consecutive tab stops during unexpand** Commit `e395cd629`. A single space reaching a stop immediately followed by a tab lost one complete tab advance. GNU unexpand emits two tabs in that case. The expanded native expand_tabs_tests suite exited 40 on v34 before the fix and 0 afterward.

235. **The release builder stamped invalid semantic versions** Commit `43d742119`. The old tag pattern accepted leading zeros in core and numeric prerelease identifiers, and empty dotted identifiers. Source stamping and GitHub release-ref recognition now share the full identifier rules, preserving valid leading zeros in build metadata and alphanumeric prereleases. A public sync-version matrix of six valid and eight invalid versions passed after the change. The original accepted 01.2.3.

236. **CSV round trips dropped a leading U+FEFF from field data** Commit `001d3322e`. The default reader strips a document BOM, but minimal quoting let the writer place a literal field BOM at byte zero. The writer now quotes such a field only at the beginning of the document. A two-row test preserves both occurrences and verifies the second row remains minimally quoted. Native CSV suite exit 5 before, 0 after.

237. **An infinite value poisoned later full-weight moving averages** Commit `b048d4dd8`. At alpha=1 the old value should contribute nothing, but multiplying its infinity by zero yielded NaN across all subsequent outputs. Return the current observation directly at full weight and carry it across nulls. Native dataframe suite exited 5 before and 0 after.

238. **E8M0 literals retained arbitrary binary64 values** Commit `88cc90495`. The literal parser returned binary64 encodings for all three E8M0 aliases. A typed literal of 3 kept the value 3 while run-time conversion gave 4. Compare exact decimal rationals against adjacent power-of-two midpoints and apply the run-time tie and saturation rules. The pinned v34 compiler ran tests/e8m0_literal_rounding.zed with exit 1 before the fix and exit 0 afterward, including neighboring decimals, negative zero, extreme exponents, and all three spellings.

239. **Validate empty UTF-8 slices at character boundaries** Commit `75f42e699`. The checked slicing helper accepted empty ranges inside a multibyte scalar despite its documented boundary guarantee. Added a continuation-byte check and probes at the interior and end of é. Full v34 expand_tabs_tests exited 70 before the fix and 0 afterward.

240. **AArch64 and Wasm switch and membership emitters also wrapped signed key windows** Commit `29f01c467`. Both targets had the signed-key wrap verified in x64. All three now share the exact 64-bit span checks and clipped mask width. A v34 cross-target fixture changed from exit 1 to 0, checking ARM64 MOVZ and Wasm compare operands plus LUT, jump-table and hybrid failures. I also linked and executed the emitted x64 object and instantiated the emitted Wasm module in Node. Both returned 1, 0, 0 for INT64_MAX, INT64_MIN and INT64_MAX-1. ARM64 machine execution was not available.

241. **The patch interpreter reused the same symbol for distinct atoms** Commit `c7f1f0086`. With module symbol 4294967295 present, the saturating allocator assigned that symbol to the overflow atom and every subsequent fresh VM atom. Reverse lookups then returned the last external atom even for earlier values. Private VM IDs now grow past the maximum existing module symbol. A native v34 regression with two distinct external atoms and a maximal module symbol exited 41 before and 0 after the change.

242. **Correct the fold fixture for double-width Japanese characters** Commit `0b62e1c82`. The four-column fixture expected seven display columns on its first line. Updated the oracle to break after 日本, then 語ab, then c. The entire native v34 line_wrap_tests suite changed from exit 3 to exit 0.

243. **Native string case conversion only transformed ASCII letters.** Commit `f0a5a6c8d`. The runtime now keeps its ASCII fast path and uses the existing Unicode 18 tables on non-ASCII input. This handles simple mappings, multi-scalar expansions and contextual lowercase sigma. Native v34 regression rt_unified_unicode_case_tests.zed failed on the old runtime exports and passed with the replacements through both the ABI and ordinary .upper()/.lower() calls, using strict and live-zero settings. The installed archive was left intact.

244. **Unicode case table probes blocked dependent native builds** Commit `d5ea22b61`. V34 reported E_UNHANDLED_FAILURE in lower_run_count and lowercase_with because the tuple lookup indices lacked a provable lower bound. Both loops now check the same named index against zero and the table length. The module checks and the complete native rolling Unicode test executable returned 0.

245. **Parentheses inside backtick commands changed when the REPL submitted input.** Commit `70a6410a1`. The completeness scanner counted parentheses inside a backtick command as code. It now handles backticks with the existing single-line escape and interpolation rules. Native v34 submission, pending-input and matching outer-parenthesis controls changed from exit 1 to 0.

246. **The JavaScript baseline check ignored the lockfile’s module table.** Commit `242dcaed7`. It previously accepted duplicated, missing and changed module records. It now checks key uniqueness, count and the aggregate digest, matching the existing Zed gate. Five CLI cases passed after the fix, including the unmodified lockfile. Source-to-record verification for pre-existing stale entries remains open.

247. **Relative change overflowed for opposite extreme observations** Commit `287fee0a9`. Changing from −1e308 to +1e308 produced negative infinity instead of −2 because the intermediate difference overflowed. Use the ratio form when the difference is nonfinite. Native dataframe suite exited 5 before and 0 after.

248. **Three diagnostic suites could not check their expected results under v34** Commit `fd358740f`. Source-window, ANSI-rendering and verified-fix-plan tests accessed byte offsets and nested arrays without proving both bounds, so checking stopped with E_UNHANDLED_FAILURE. The tests now check lookup outcomes and array lengths, and the ANSI helper bounds its scan. All three files pass v34 check. The native parity and Issue 19 executables returned 0.

249. **CUDA and SPIR-V returned different incorrect atoms for integer overflow** Commit `0aae52acb`. For signed minimum divided by minus one, CUDA returned unassigned atom 0 and SPIR-V returned the division-by-zero atom. Both emitters now use the configured integer-overflow atom for checked addition, subtraction, negation, multiplication and division overflow. On an RTX 3050 and on Vulkan Lavapipe the v34-generated test programs went from different payloads (0 versus 1) to the expected payload 2, with exit status 1 correctly reporting the device fault.

250. **Preserve a first field beginning with U+FEFF in three CSV/TSV encoders** Commit `278c0dd0c`. A decoder interpreted a leading data marker as the optional document marker. The string writers now quote the affected first field and the byte writer emits a document marker before such raw field bytes. Native v34 format, text, and binary regression drivers failed with exits 1, 6, and 32 before the fixes and all passed afterward, including strict TSV, escaped TSV, and quoted CSV.

251. **Preserve exact paragraph layout costs** Commit `bff93b260`. The optimizer and public cost evaluator silently clamped valid cubic penalties at 10^15. Seed each suffix optimum from its first legal line break and retain full integer costs. The 100001-column slack regression checked the exact cube through both public entry points. The full v34 fixture exited 4 before the fix and 0 afterward.

252. **Formatting adjacent conditionals before a dotted mutation changed their parse** Commit `b60c2f7ca`. The parser treats a direct loop field mutation as a fresh statement. The formatter classified the dot as a continuation and introduced parentheses that could attach to an earlier conditional. Mirrored the parser rule for direct mutable method receivers. A v34 native driver now formats all five previously failing stage1 source files with AST and comment verification enabled.

253. **PyPI prereleases generated wheel filenames the Python packaging parser rejects** Commit `97ef340f8`. Both wheel tools accepted names like zedpl-1.2.3-rc.1-py3-none-win_amd64.whl. Python interpreted rc.1 as an invalid build number. Wheel construction and verification now share a PEP 440 version conversion, including metadata and directory names; changelog URLs retain the upstream tag. Release gates reuse the wheel verifier for the expected set, binary modes, plugins, stdlib and RECORD. All six v1.2.3-rc.1 wheels now pass the Python packaging filename parser, match metadata 1.2.3rc1, and preserve the changelog URL. Stable zero-source wheel fixtures also pass. No registry publication was performed.

254. **CSV rebuilt multibyte fields one codepoint at a time** Commit `8c544f6fb`. A field in a non-ASCII document was decoded by appending each codepoint to an ever-growing string. The parser and writer can extract the already validated UTF-8 byte span directly because their separators are ASCII. A native round trip of a 24,576-codepoint field took median user CPU 990 ms before and 1.05 ms after across five runs. A 4,096-field ASCII control measured 121 ms in both builds. The full CSV suite passed.

255. **Out-of-domain interval endpoints were accepted by all three machine emitters** Commit `95ee29b52`. The x64, AArch64 and Wasm interval validators checked ordering and disjointness but accepted Zed integers outside the 64-bit operand domain. Serialized bounds could no longer represent the source interval. The three emitters share one check for representability, ordering, gaps and the existing pair limit. The v34 regression exited 2 before and 0 after, testing both invalid extremes and the full valid signed interval.

256. **Low sampling temperatures erased finite logit rankings** Commit `fbb46c11f`. At temperature 0.25, distinct large finite logits both overflowed before softmax and became tied. Center finite logits before amplification; follow-up commit 82669786b preserves already-infinite winners without manufacturing ties from finite neighbors. Native sampler regression exited 1 before centering and 3 before the infinite-winner case was handled, then 0 with both fixes.

257. **Rank-48 fast matrix multiplication benchmark failed v34 compilation** Commit `301b54863`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

258. **CLI isolation import graph construction failed v34 type checking.** Commit `7d6c896e7`. Read line and import delimiters using total byte lookups to keep index failure out of inferred subsystem types. v34 changed from E_TYPE_MISMATCH to a successful build. A native fixture verified two edges including a braced import at EOF. The larger CLI suite builds but returns 2 in its separate host flag test.

259. **Reject trailing input after a single CSV record** Commit `84bdf7f10`. parse_csv_record returned a successful first row and silently discarded all following input. It now reports the exact starting location of the second record via multiple_records. A quoted multiline single-record regression with trailing data changed the v34 native runner from exit 2 to 0.

260. **Three cycle and capability resolution suites failed to build** Commit `e9b7e84da`. Nested cycle access and fixture array replacement could propagate an out-of-bounds result. Fail the relevant assertion when a fixture index is missing. All three previously rejected modules now execute all six exported tests successfully in one v34 native harness.

262. **Or-patterns rejected list element and tail bindings** Commit `a10881293`. The dispatch that chooses the binding join path omitted lists. Reuse the binding collector shared with the binder so each list alternative extracts its own values. v34 rejected the test source with E_UNSUPPORTED_OR_PATTERN. Compiling the same list and tail alternatives through the patched compiler produced a native program that returned 0.

263. **Measure formatted paragraphs using display columns** Commit `8c60910ca`. The layout optimizer, independent break evaluator, and maximum width report counted Unicode scalars. Double-width words crossed the margin and a zero-width combining mark could force an extra line. Shared column tracking now measures the same width as folding. Both Unicode layouts pass in the full v34 suite, previously exit 4.

264. **CSV table parsing compared every pair of column names** Commit `82d42ed99`. Header validation used a nested linear search for each column. A seen-name set now identifies the same first duplicate in input order. On 4,096 distinct column names the sealed v34 native parser took median user CPU 119 ms before and 7.47 ms after across seven runs. Full CSV suite passed.

265. **GGX path tracer failed before generating its benchmark report** Commit `1d471d0b0`. Explicit serialization of fixed-width output parameters repairs the v34 build. Native verification still found two unresolved correctness failures: narrow-integer material matching changes the image, and even with equivalent material comparisons the primitive-test count varies across runs while C returns 222329. The image checksum in that diagnostic copy exactly matches C (12309e7479b882de). This benchmark does not yet establish C/Zed parity.

266. **Apply Porter suffixes at UTF-8 byte boundaries** Commit `ae045489c`. The suffix length and offset were measured in bytes then passed to a scalar-indexed string slice. English suffixes on multibyte roots could remain unchanged or be replaced at the wrong position. Two native porter2_stem vectors for cafés and caféing now reduce to café. The complete stemmer driver changed from exit 4 to 0.

267. **Sparse switch emitters accepted keys that cannot be machine operands** Commit `391257aa2`. The native binary-search emitters truncated out-of-domain Zed integers and the Wasm emitter could serialize an invalid i64 literal. The six binary-search and equality-scan entry points now check representability. Ordered binary search still requires increasing keys; direct scans preserve first-match semantics for duplicates. The v34 cross-target regression exited 3 before and 0 after.

268. **Heap diagnostic formatting discarded an inferred runtime failure.** Commit `de9e3c1d1`. The formatter now matches success and failure explicitly while updating its work stack. The baseline checker rejected format_word_diag_bytes; native v34 keypath_diag_bytes_tests.zed verifies both byte and text output for a signed integer.

269. **Prefixed unit spellings lost non-ASCII capitalized names** Commit `c74267cf7`. The unit registry used a partial hand-written uppercase map. Words starting with č or Deseret 𐐨 retained their lowercase initials. Prefix generation now reuses the shared Unicode uppercase table for non-ASCII heads and preserves the rest of each word. A native probe covering both characters and prior å/ß behavior changed from failure to 0, and both existing unit-prefix test functions passed using the sealed v34 compiler and paired archive.

270. **Preserve a single empty field in standalone CSV records** Commit `c527099e1`. encode_csv_record emitted an empty wire string for both [] and [""]. The standalone writer now quotes a single empty field so the standalone reader distinguishes their arities. Regression driver v34 exit 2 before and 0 after.

271. **Canonical flat-map iteration failed to compile in its merge sort.** Commit `86dc6a813`. The sort now merges ascending runs with independently checked cursors and appends the remaining tail. The original element accesses triggered an unhandled bounds failure at check time. The existing sorted-entries and invariant tests passed natively through flat_map_sorted_native_tests.zed.

272. **The Unix installer replaced active tools with a mixed-version release** Commit `ecdafbec1`. Every staged binary only had to return success from --version. A correctly checksummed v1.0.0 fixture containing zedi 0.9.9 replaced the existing installation. Preflight now compares each staged banner version with the requested release before backup or swap. The original accepted the fixture; the fix rejected it and preserved the prior executable. A matching bundle installed successfully and the distribution script parity check passed.

273. **Repair byte-exact od fixtures** Commit `ab6999462`. Formatting had already gained GNU-compatible final newlines, aligned stacked formats, and four-byte unsized types. The old fixture rejected those results. Compared decimal/hex/no-address stacked -t output against GNU od, updated expected bytes and unsized-o tag, and ran all v34 fixture groups (exit 10 before, 0 after).

274. **Winograd workload lacked a declared scaling pair** Commit `91f678433`. After fixed-width literal matching was repaired on main, the rebuilt compiler passed the unchanged Winograd benchmark at workload sizes 1 and 8. Both native outputs compared byte-for-byte against their C reference, including the digest. Declare the verified workload pair so it participates in PMU scaling checks.

275. **Closing ZIR call guards failed to compile on v34.** Commit `32293d412`. close_zir_pre_guards calculated a reverse index into an array of guard tuples, then supplied zero region/value identifiers as a fallback. v34 still reported unhandled #outOfBounds in the tuple destructure. Consume the worklist with pop under its nonempty guard. The native guard-and-close test passed, including empty and nested guards.

276. **Keep quoted empty TOML tables distinct from the document root** Commit `f5b41c833`. An empty string represented both the root and an explicitly empty table name. Parsing a root key and the same key under the empty quoted table incorrectly produced a duplicate-key error. The parser now tracks the qualified section prefix. The format driver changed from exit 1 to 0.

277. **Staged npm publication overwrote the user’s npm configuration** Commit `d18ed3a50`. The token-based publisher truncated ~/.npmrc before staging. It now copies existing settings into a private temporary npm configuration, appends the environment-variable reference and cleans it up on exit. An isolated fake registry CLI reproduced the overwrite with real platform and CLI tarballs. With the fix it found the auth setting, staged both packages and left the original configuration byte-identical. The publication dry-run regression also passed.

278. **Control-continuation warnings missed carriage-return line endings** Commit `36055a0a9`. The lexer recognizes both CR and LF, while the warning recognized only LF, including inside line and block comments. Reused the lexer line-break predicate and added repair/reparse cases for a bare CR and both comment forms. Native v34 regression returned 4 before and 0 after.

279. **Hermite constructors returned splines with infinite tangents** Commit `78531068c`. Two finite neighboring knots separated by the least subnormal produced an infinite slope from a unit change in value. Natural, clamped and Catmull–Rom constructors now validate computed tangents before publishing a spline. Native spline suite exited 7 before and 0 after.

280. **Repository gates ran binaries compiled from another worktree** Commit `b223e28e5`. The launcher cached gate executables by basename in one shared temporary directory. A recent build from one checkout could therefore pass the timestamp checks in another. The cache path now includes the canonical source worktree path. Exercised the normal --zero-python entry point with two distinct checkout fixtures compiled with v34 and its paired runtime. The original returned 3 for both repositories, while the fix returned the expected 3 and 4.

281. **Reject unordered permutations before Kasai LCP construction** Commit `c2745c548`. The public constructor accepted an arbitrary permutation whose order violates the Kasai reuse invariant. Validate adjacent first bytes and successor ranks in linear time. The v34 suffix_array_lcp_tests suite exited 5 on a swapped same-prefix pair before the fix and 0 afterward. An independent enumeration of all 50,363 binary strings and permutations through length six agreed with direct suffix sorting.

282. **Preserve ZIR facts when refining integer intervals** Commit `7568b473b`. Integer interval propagation discarded congruences and finite sets, made unreachable edges reachable, and reported identical refinements as changes. Preserve independent domain fields, keep bottom intact and compare the updated interval. The native v34 regression changed from exit 1 to 0. The existing intersection and primitive-tightening tests also passed.

283. **Declared map and set key types accepted dense float arrays** Commit `0fec4c020`. The type resolver skipped the element of @dense arrays when checking key types, although value lowering already rejected keys that may contain NaN. The sealed compiler accepted a function with a Map(@dense [f32], int) parameter. The v34-hosted resolver regression returned 0 after the fix for dense f32 map keys, dense f16 set elements, integer keys, and float map values.

284. **Preserve XML whitespace during serialization** Commit `31ec7f902`. Literal tab, carriage return, and line feed attribute values became spaces when read by an XML processor, and text carriage returns became line feeds. Emit numeric references for the affected characters. Python ElementTree confirmed the interoperability case and the paired v34 XML suite changed from exit 3 to 0.

285. **Hermite batch evaluation bypassed the scalar segment checks** Commit `9ad925ce7`. Public spline structs with valid array sizes but a NaN tangent yielded successful NaN outputs in the batched value, derivative and integral calls. Validate segment invariants before traversing the spline. Native spline suite exited 7 before and 0 afterward.

286. **The PEG seal regression suite could not run under v34** Commit `e06578fa8`. Unchecked nested rule and SCC array accesses, and layer comparisons that propagated missing values, prevented compiling the suite. Check the rule lookup, match layer values, and compare expected SCC and layer vectors directly. All six native test groups passed after the change.

287. **Repository gates reused stale code after an imported module changed** Commit `d344f9570`. The launcher checked the entry source timestamp and, for one gate, one named import. It now checks source files, manifests and source directories under zed before reuse, excluding generated build caches. Running the public --zero-python command twice in one isolated v34 fixture, changing only an imported helper, previously returned 3 both times; it now returns the updated 4. The two-worktree regression remained green. Edits to unrelated Zed sources can conservatively trigger a rebuild.

288. **Range-check the exact result of checked ISO date addition and subtraction** Commit `a3c027a08`. The signed helpers allowed an out-of-range left operand through when adding zero, and subtraction rejected an in-range result when its right operand fell below the symmetric range. They now test the computed arbitrary-precision result against the documented bounds. The native v34 regression returned 95 before and 0 after, including the existing 400-year calendar suite.

290. **Documentation links could not compile for fallback page URLs** Commit `b249b948c`. The backwards URI scan indexed bytes without proving the upper bound. The end-to-end test also redeclared its result six times and lost its span-length check through a Boolean alias. The native module and regression now build; the existing v34 executable covering resolution, hover, generated HTML and fallback behavior returned 0.

291. **Manifest validation accepted a closing brace for an open array.** Commit `0061994ca`. The validator counted nesting depth and accepted a mismatched closing delimiter, including across lines. Carrying the expected closers preserves quoted braces and enforces the matching type. The v34 native regression returned 1 before the fix and 0 afterward for single-line and nested multiline mismatches and a valid quoted control.

292. **Full corpus runner skipped all multi-file program goldens** Commit `afad1f811`. The --all-run loop discovered fewer programs than the checker and silently skipped missing fixture pairs. A paired-v34 run accepted intentionally wrong output for the real stats package. The runner now executes the same program list that passed checking, maps package entry points to their fixtures, and fails on a missing input or output. A regression with the real word-count and stats programs verifies correct output, mismatched package output and missing package output.

293. **The VFS DEFLATE reader could not compile with its declared error outcomes.** Commit `f7e66a027`. Bit input and Huffman decoding produce #decompressFailed. Declaring and matching that result directly preserves the distinct errors from output budgeting. The aligned u16 reader now requests 16 bits from the little-endian reader. v34 previously rejected the module; native deflate_native_stream_tests.zed now decodes an independently generated raw zlib stream to banana.

294. **Two user-grammar test suites failed to compile on optional values and diagnostic array accesses** Commit `6734d6da5`. Replaced partial lookups with whole-list comparisons for singleton diagnostics and used pattern tests for optional stack and layout results. All nine exported binary parser, serializer, and grammar verification tests now execute successfully under v34.

295. **Reject unrepresentable unary i64 interval endpoints** Commit `f66277649`. The IR range query advertised 9223372036854775808 as a signed 64-bit endpoint for abs and neg of an interval including INT64_MIN. Return the unknown interval in that case. An existing builder-based regression extended with both operations failed before and passed after under native v34.

296. **Verify each rollback union-find component cardinality** Commit `47447d2e9`. Two different roots could exchange recorded sizes and pass the invariant verifier while public size queries returned the wrong values. Accumulate membership counts by roots already traversed and compare each root individually. Native disjoint_set_rollback_tests exited 1 before the fix and 0 afterward.

297. **Hermite derivatives overflowed or underflowed their knot spacing** Commit `be5039811`. Squaring or cubing the span in a denominator made the derivative of a flat short segment NaN and the finite curvature of a long segment zero. Divide by each span factor in turn. The native spline suite exited 2 before and 0 afterward.

298. **Avoid reconstructing XML tokens codepoint by codepoint** Commit `667436d51`. The byte-slice helper decoded individual scalar values into an intermediate array and re-encoded them even though the tokenizer already tracks UTF-8 boundaries. A 24,576-codepoint mixed-script token preserved its full content and median v34 native user CPU fell from 4.79 ms to 0.94 ms across five runs. The complete XML suite passed.

299. **Typechecker corpus could not infer its symbol fold accumulator** Commit `7e97d44a9`. A bare #none seed inferred a singleton type, so the compiler rejected the callback that adds declarations and collisions. Give the initial value the full SymEntry union type. The package now emits and links with v34, and its diagnostics and report match the shipped golden byte-for-byte with live-zero verification.

300. **Memo DAG traversal indexed its stack without a checker-visible bound.** Commit `770350d90`. A single nonempty pop replaces a separate top-index read and prefix slice. The module now type-checks and the native memo_dag_traversal_tests.zed confirms identical keys for shared versus separately stored equal child values.

301. **A multiline dependency table created a dependency named path.** Commit `876866616`. Manifest validation accepted the table, but resolution parsed its field assignment as a new package and lost the declared name. Assemble each complete logical value before extracting the dependency root. A v34 native test returned 1 before and 0 after with a commented multiline table and an adjacent scalar dependency.

302. **Reject unaligned AArch64 branch destinations even through a veneer** Commit `ae41d2d68`. A direct branch accepted equally misaligned instruction and target addresses because only the displacement was checked. Veneers also accepted a misaligned final destination. Check instruction virtual addresses for all ARM64 instruction fixups and check the veneer destination before generating its indirect branch. Unaligned absolute data pointers remain supported. The direct relocation and veneer suites both failed before the fix (combined exit 3) and passed under v34 (exit 0).

303. **Handle both exact Unix nanosecond endpoints** Commit `3c543ff85`. Two timestamp modules checked whole seconds before applying the fractional part, rejecting representable instants near the signed 64-bit boundaries. Both now check the final nanosecond value and the inverse time API rejects inputs outside its declared int64 domain. Native v34 time and parse regression suites changed from exits 42 and 1 to 0, exercising the minimum, maximum and their out-of-range neighbors.

304. **Diagnostics and code actions reported locations on the wrong line after a bare carriage return.** Commit `05cd0d54b`. Three byte-to-position implementations discarded carriage returns and disagreed with the document index. Share one UTF-16 conversion for diagnostics, edits and the standalone server. The v34 native fixture returned 1 before and 0 after, checking bare CR, the midpoint and end of CRLF, and a supplementary-plane character.

305. **Verify each ordinary union-find component cardinality** Commit `136ccebcf`. The independent collections union-find verifier accepted two two-member groups whose stored sizes were one and three. Check each cardinality after validating and flattening the forest. Native disjoint_set_uf_tests exited 4 before the fix and 0 afterward.

306. **Chess retrograde endgame tablebase benchmark failed v34 compilation** Commit `f0fc78a8f`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

307. **npm retained previous release binaries when rebuilding a package directory** Commit `e534ea03b`. Two public builder invocations staged v1 with zedc-cross then v2 without it. Previously the v2 package contained the v1 binary. The builder now stages the seven packages afresh, verifies ownership of existing output directories, and replaces their contents. The two-version regression and zero-source release suite passed.

308. **Normalize XML source whitespace without changing reader offsets** Commit `77109fedd`. The reader returned literal CR and CRLF in text, CDATA, comments, and processing instructions, and literal tab/newline values in attributes. Normalize literal source segments before reference expansion while retaining byte offsets into the source. Expat supplied independent expected values for each event. The full v34 native suite changed from exit 10 to 0.

309. **Accept the most negative signed nanosecond duration** Commit `aca04b2b5`. Fixed duration conversion bounded the magnitude before applying the sign. It rejected −9223372036854775808, whose positive magnitude lies one above INT64_MAX. It now checks the signed result, with tests for both valid limits and their immediate invalid neighbors. Native v34 parse driver changed from 1 to 0.

310. **The od parity module could not compile its attached-argument decoder.** Commit `170ff2a18`. Decode one UTF-8 byte slice instead of building one string per byte with a fallible subscript. The v34 closure check that failed before now succeeds, and the complete od formatting/CLI regression binary exited 0.

311. **Keep linker import order independent of import ID magnitude** Commit `1b7442bf5`. At import ID 1,048,576 a live import of library zero and import zero of library one had equal sort keys. The linker could group IAT or GOT symbols under the wrong library. Sorting only by library uses the existing stable argsort to preserve increasing ID within each library. A native v34 regression at the exact collision returned 1 before and 0 after.

312. **Global gradient clipping erased a representable update** Commit `977b6609f`. Clipping a gradient of 1e308 to a norm of 1e-100 yielded zero because the shared scale underflowed before multiplication. Normalize each component first for subnormal scale factors in both the clipping API and AdamW updates. The native optimizer suite exited 5 before and 0 afterward.

313. **Elaboration stored narrow decimal literals at binary64 precision.** Commit `14a917fca`. The kernel expression and pattern emitters discarded the declared precision after parsing the stem as f64. Use the checker’s exact single-rounding parser before widening f16, bf16 and f32 literals. Native literal_precision_tests.zed changed from exit 1 to exit 0 for all three formats using decimals just above midpoints, including a negative bf16.

314. **SPIR-V validation rejected valid exports from large objects** Commit `e88be70db`. An assembled object with 9,001 exported symbols reproduced false symbol-not-found for the first symbol. The resolver now directs the symbol table into grep without a pipefail/SIGPIPE race. The real nm extraction and resolver returned the expected export on the same object.

315. **Zero-shim hygiene regression failed before reaching its checks** Commit `8989c12f2`. Nested loops referred to found and dups as ordinary variables instead of loop fields. Qualifying those updates and reads fixed E_SYN_UNDOTTED_FIELD_REF. The complete test executable compiled and ran with paired v34, returning zero with live-zero verification enabled.

316. **Import line-number calculation repeatedly scanned the source prefix** Commit `702a81bf5`. Every import scanned from byte zero to its declaration to report a source line. On 1,000 equally spaced declarations this repeats work over roughly 170 million bytes in a 340 KB source. Carry the previous offset and line forward; ordered imports now visit each prefix byte once. A pinned v34 regression verified all 400 line numbers across repeated LF, CRLF, and bare-CR separators.

317. **Skip initial UTF-8 signatures in XML event streams** Commit `486d1858c`. A UTF-8 document signature was returned as a text event before the root element. Skip its three bytes on reader construction, preserving interior U+FEFF as content. ElementTree confirmed the expected event data and the v34 native suite changed from exit 11 to 0.

318. **Keypath traversal discarded collection index failures.** Commit `4f1dc4c55`. A separately decremented reverse cursor left #outOfBounds unhandled on both map and set entries. Removing entries from the nonempty tail preserves reverse push order and restores v34 checking. The existing collection-and-range regression passes through a native test entry point.

319. **LSP symbol lookup returned offsets inside UTF-8 characters** Commit `90b215456`. The scalar column conversion stopped after the leading byte of a multibyte scalar, and out-of-range columns mapped to the end of the line. The new native test checks offsets after é and 🌿 on the second line, resolves x::ref immediately afterward, and rejects a cursor beyond the line. The pinned v34 build exited 1 before the fix and 0 afterward.

320. **Switch lookup optimization hoisted unrelated reference-count operations** Commit `4603a598f`. The table builder compared only the number of retain/release operations across arms and then emitted the default arm operations for all keys. Compare the ordered operations and their operands. The targeted v34 native regression changed from exit 1 to 0; identical nonempty prefixes and suffixes remain eligible.

321. **Check civil day limits after applying the Unix epoch shift** Commit `ab5b4431d`. Converting the civil date of the last representable Unix day back to days incorrectly returned overflow. The pre-shift absolute era count exceeded the limit while the final epoch-relative day was representable. Native 400-year-calendar driver changed from exit 3 to 0, verifying INT64_MAX days and rejecting the following day.

322. **OCI builds rejected canonical zero-source libraries** Commit `9054001ab`. Ran the exact Dockerfile staging RUN shell under /bin/sh with temporary path prefixes. Originally a valid payload without src failed; the corrected command passes full and zero-source layouts, preserves mtime_src_epoch=0, and rejects both incompatible source-directory/mode pairs. No container build was required to test this command.

323. **The Lean header scanner could not compile its keyword boundary checks.** Commit `651ef666b`. Use total byte lookups for the neighbors of let and letI, representing a missing neighbor as a non-word byte. v34 changed from E_UNHANDLED_FAILURE to a clean check; a native public scanner test confirmed correct assignment offsets for both let and outlet.

324. **The native compiler closure demo omitted its filesystem and host capabilities.** Commit `16b459d57`. v34 rejected fileExists with E_PORT_CAP. The entry point now declares the filesystem, console, environment and clock effects used throughout its end-to-end probe. The v34 native executable passed argv, environment, filesystem, math and clock checks in a fresh temporary directory.

325. **Formatting a chain of independent control statements could turn it into a call** Commit `89b5af1b2`. When a later conditional had to be parenthesized, the preceding bare conditional could consume that opening parenthesis. Both printers now calculate control statement terminators in a single backward pass. A native two-conditional case followed by unary minus failed its structural formatting check before and passes two formatting passes after the fix.

326. **An oversized cache GC limit wrapped to zero.** Commit `880757969`. The cache command accepted --max-bytes 18446744073709551616 as zero, and the shared signed and unsigned parsers also wrapped values outside their result type. Use one checked decimal parser and handle the full signed range. The native v34 fixture returned 1 before and 0 after, including the signed minimum, maximum, one-past-bound values and cache CLI status 2 for the invalid limit.

327. **AdamW warmup overflowed for finite base learning rates** Commit `8ac84a610`. A four-step warmup at 1e308 returned infinity instead of 5e307 at step one and 1e308 at step three. Multiply the base by the bounded warmup fraction. The native v34 AdamW suite exited 4 before the fix and 0 afterward.

328. **Include the time of day before range-checking Unix seconds** Commit `168fb3ceb`. The earliest representable UTC instant occurs partway through a day whose midnight is outside the supported symmetric range. The converter rejected the entire day before adding the time. The new regression round-trips that instant and changed the native v34 suite exit from 43 to 0.

329. **A built-in name collision disabled core scaling regressions** Commit `f103a7665`. The local gcd helper and the language built-in made the recursive call ambiguous. Naming the local Euclidean routine explicitly preserves the intended workload. Paired v34 now builds and its native runner returned the expected nine successful checks.

330. **COPR failed to build zero-source RPMs** Commit `9fb1e12f9`. rpmbuild -bb failed in %install for the canonical layout without src. The spec now recognizes tier_mode, preserves the zero source epoch, and validates source presence. Built real full and zero-source RPMs from local mock release archives; both mismatched mode/directory controls were rejected.

331. **The directory mount discarded failures when unpacking scan results.** Commit `f31452d3d`. v34 rejected ordinary directory mounting with E_UNHANDLED_FAILURE on #ioError. Typed match arms propagate errors from adding a child, scanning a directory, and opening a file descriptor. The native regression mounts a single file with its correct size and observes #budgetExceeded when the entry budget is zero.

332. **Honor the unused Zstandard frame-header bit** Commit `572e42f16`. The decoder rejected bit 4 together with the reserved bit 3. RFC 8878 section 3.1.1.1.1.3 requires decoders to ignore bit 4. A raw five-byte frame decoded to hello with the installed zstd command. The same native v34 fixture changed the Zed suite from exit 5 to 0. [RFC 8878](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.1.3)

333. **Fixed-width cast dispatch intercepted the Unicode char32 constructor.** Commit `822c8d140`. v34 rejected a #invalid arm on char32(int) as unreachable (it inferred u32) and refused char32("é") because the argument was a string. Reserve char32(...) for the existing Unicode lowering while retaining the type name. The native char32_constructor_dispatch_tests.zed fixture passed for integer and string operands through both dispatch functions. A rebuilt-driver test of the full corpus is still pending.

334. **COPR prerelease version fields produced unparseable RPM specs** Commit `45fb292db`. The rendered v1.2.3-rc.1 spec failed rpmspec with illegal character in Version. Render RPM prerelease versions with a tilde and normalize identifier hyphens while keeping literal upstream archive URLs and directory names. rpmspec parsed stable, RC, and prerelease-plus-build fixtures and returned the expected package versions.

335. **Large finite gradients failed AdamW updates with representable moments** Commit `3062942eb`. With gradients ±2e155 and beta2 just below one, squaring the gradients overflowed before multiplication by the second-moment weight. The unweighted bias-corrected variance also overflowed before a representable square root. Weight before squaring and take the ratio of square roots for overflowing corrected variance. The sealed v34 suite exited 2 before the fix and 0 afterward, with the expected signed parameter updates and second moment.

336. **Accept explicit zero Zstandard dictionary identifiers** Commit `df80494ea`. The frame reader rejected every dictionary ID field, including the 1-, 2-, and 4-byte encodings of zero. Decode dictionary-free frames with each encoding, while preserving the unsupported-dictionary error for nonzero IDs. The reference zstd CLI decoded all three five-byte fixtures. Paired v34 native suite changed from exit 3 to 0.

337. **Persistent B-tree bulk load and right-biased merge discarded out-of-bounds failures.** Commit `3a3903a0f`. Guard both cursor bounds before unpacking each key/value entry and copy the appropriate suffix after one cursor finishes. v34 reported E_UNHANDLED_FAILURE before the change. Both existing native suites for asymmetric splits, bulk load, range scan and merge pass.

338. **The coverage JSON schema reader failed to compile on v34.** Commit `c7423f73a`. Check the full-document cursor in the JSON parser and use total reverse object lookups. The old schema reader lost the cursor refinement across the module boundary and propagated a possible index failure. The updated public parser accepts an empty data array with trailing whitespace and rejects extra content in a native executable.

339. **Document symbol lookup disagreed with LSP line boundaries on CR and CRLF** Commit `f8a4866a5`. Symbol extraction and its byte offset calculation each implemented different LF-only line splitting. Sharing LSP framing line bounds excludes the carriage return from CRLF columns and finds symbols after standalone CR. The pinned v34 native regression exited 7 before the change and 0 after.

340. **Large projection indices could substitute a different field or tuple element** Commit `c9bfe1483`. Packed CSE keys for different bases overlapped when an index crossed the positional stride. Both optimizer implementations now assign disjoint keys outside the compact range. The dedicated native v34 projection check changed from exit 1 to 0. The pure kernel suite also covers its smaller stride.

341. **Canonical formatting rebuilt its entire offset array for every punned argument** Commit `0ddaeca60`. The default comment verifier insertion-sorted its byte offsets, repeatedly allocating and copying the prefix. Both formatter entry points now reuse native integer array sorting. On 9,000 descending offsets, three v34 native runs gave median wall time 1.59 s before and 0.0058 s after, including process startup. The benchmark checked both output order and original-array preservation; ordering coverage also checks duplicates.

342. **Build artifact extraction accepted trailing junk after a JSON object.** Commit `6a00c39cf`. Use the whole-document parser for machine-readable artifact lines. An otherwise valid executable record followed by extra tokens is now ignored, while trailing whitespace is accepted. The v34 native regression changed from exit 1 to 0.

343. **The standalone language server reported missing imports from unopened dependencies.** Commit `b3346ff95`. The host loaded only the current document's direct imports. Walk the reachable imports once per URI and retain open editor overlays. On identical live initialize/didOpen/diagnostic messages for a three-module workspace, the prior v34-built host returned missing module c imported from b, and the fixed host returned an empty diagnostic list.

344. **Restore compilation of the typed CLIF lookup emitter** Commit `2e6a07ac4`. A discarded bidirectional map lookup raised an unhandled #notFound during v34 compilation. Eliminate the unused lookup and map. The new native regression imports the real emitter, generates a scalar table and verifies its register, rodata and instructions.

345. **Affine unit identity conversions lost small Celsius and Fahrenheit readings** Commit `dafc8a7f4`. The units regression now requires 1e-20 Celsius and -1e-20 Fahrenheit to round-trip exactly to their own units. Combining the source and destination offsets first removes cancellation and permits equal offsets to take the linear path. The sealed v34 units suite changed from exit 30 to 0, and the independent coreutils units suite passed.

346. **Generate unwind codes for the actual Windows ARM64 stack frame** Commit `cb4133f0c`. The simple PE linker forced every frame through the stack-probing-call encoder and discarded the frame-pointer flag. Leaf functions restored a frame register they never saved; the Windows demo had unwind instructions for calls absent from its prologue. Encode the optional saved FP/LR pair, frame allocation and shared epilogue precisely. A paired-v34 native regression went from exit 7 to 0, and the PE unwind validation suite passed. LLVM assembled independent small, medium and large frame records matching the new regression bytes; llvm-readobj decoded both unwind records in a v34-generated Windows demo. The broader cross-target suite currently stops in the separate zedc_full.target_emit plan_parallel_copies checker diagnostic.

347. **Mock-store replay tests used the wrong read failure arity.** Commit `0add61a9a`. A store get returns #err(faults, error) while commit returns three fields. The old three-field get arm was unreachable and rejected by v34. The native suite now asserts injected commit/read failures, missing and existing keys, and all seven mock replay checks.

348. **Remove redundant B+ tree node-copy loops** Commit `78b25f545`. Splits, borrows, and merges traversed bounded arrays in custom element-copy loops. Use native array slicing and concatenation. The v34 object for an 8,192-key build/delete workload decreased from 195,448 to 176,280 bytes. Five alternating native runs had median user CPU of 158 and 154 ms respectively. The full snapshot and invariant suite passed.

349. **Reactive differential probes still used the previous memo API.** Commit `51607fb13`. The smoke probe omitted the ordered input vector on both memo operations, and the engine suite unpacked unresolved wave errors. Updated both callers, asserted a miss with different inputs, and matched successful wave tuples explicitly. The evaluator and the ten-field incremental-wave probe passed natively under v34.

350. **Avoid repeatedly copying escaped INI and dotenv values** Commit `851c51847`. The quoted-value parser appended each escape and newline to the entire decoded prefix. It now retains fragments and joins once at the closing quote. Three-run medians for an ordinary 32,000-escape native v34 parse and exact-content check were 5.16 s before and 0.0325 s after on this shared host. The native INI/dotenv suite also passes with a 2,048-escape assertion.

351. **Descent checking skipped callables inside indexed keys and bounds** Commit `35953507f`. Top-level and statement indexed definitions exposed only their right-hand side to callable discovery. Both now reuse the indexed-expression visitor for key, boundary key, boundary value and body. A pinned v34 native regression exited 1 before the fix and 0 after it, covering both syntactic forms.

352. **Primitive scalar type annotations silently discarded type arguments** Commit `16fbf5975`. The sealed compiler accepted int(bool) on a function parameter. The resolver now diagnoses type arguments on non-generic scalar types, preserving pointer and container applications, named generic definitions and parameterized decimal aliases. Native resolver regression returned 0 for int, bool, f64, Ptr and Set cases; the final resolver passed v34 check.

353. **The x86-64/AArch64 parallel copy planner failed v34 checking** Commit `86ac02300`. The planner indexed pending moves with an index found by a nested loop, but only restated its lower bound. The sealed compiler rejected target_emit.zed and transitive users with E_UNHANDLED_FAILURE. Restating the upper bound on the ready-copy branch lets the checker verify indexing. The same v34 check now succeeds across 968 functions in the emitter and its imports.

354. **Four Windows installation paths rejected canonical zero-source libraries** Commit `b52583aef`. Executed the exact Universal installer validator, Windows setup action validator, Scoop post_install, and Chocolatey extracted-library logic in PowerShell 7.4.19 on Linux. Valid source-free payloads failed previously. All 16 combinations across those four validators now correctly handle full and zero-source libraries and reject both inconsistent layouts, with source epoch zero preserved. Updated the shipped installer too.

355. **Motif generation introduced a failure variant into a byte array** Commit `857abe2eb`. An unchecked byte_at in the Zstandard parsing benchmark changed the generated block from [int] to [int | #outOfBounds], preventing v34 compilation. The guarded access now handles the bounds result at the read. Its v34 native workload matched optimized C at scale 1, including the decode roundtrip and output checksum.

356. **Honor the result register representation when packing switch constants** Commit `b3d42d619`. Three switch-table builders chose a single scalar register whenever all arms had the same kind, even when the result required a two-register boxed word or a different scalar type. Require a matching scalar type, use full tag/payload pairs for boxed outputs, and reject incompatible scalar requests. The native v34 regression changes from exit 1 to 0 across all three builders.

357. **Two tests accepted zero joules for a positive electronvolt reading** Commit `959a34fd8`. The absolute tolerances exceeded the expected results. With the expected result deliberately changed to zero in temporary copies, both sealed v34 test suites incorrectly passed. Tightening the tolerances to the scales of the expected readings gave native exits 21 and 20 for the wrong answers and 0 for both original reference values.

358. **Reject SSTable sequence numbers too wide for their on-disk field** Commit `5fba508f0`. The block, batch, and streaming writers accepted 2^64, silently storing zero in the two 32-bit sequence words and changing merge precedence. All three now check the uint64 limit and continue to accept 2^64−1. A focused v34 native suite changed from exit 2 to 0. The existing package suite separately exited 1 with the sealed image before this change.

359. **Emit each PE base adjustment once per pointer slot** Commit `a399baa20`. A duplicate absolute fixup at the same address produced duplicate DIR64 records. The loader would add its image-base difference twice to that pointer. Deduplicate sorted RVAs while preserving page grouping and padding. A two-page native v34 regression checks exact entries and block sizes, returning 1 before and 0 after.

360. **PMU split-cache sampling silently discarded failed perf runs** Commit `f80dbab2e`. When the two cache events could not be scheduled together, failure of a previously probed single cache event silently produced a successful measurement. With a real v34 executable, forcing an L1 counter failure changed measured_pairs from one to zero and hard_failures from zero to one after the fix. Added controls for independent L1 and LLC failure; all 82 harness assertions passed.

361. **Windows installer rollback deleted existing binaries following a partial backup failure** Commit `f0e1011a0`. In PowerShell, a simulated failure backing up the second of three existing executables left only the first executable installed. Cleanup now distinguishes backup from activation, only touches the active library after a complete backup, and retains its recovery directory if restoration fails. Verified all three prior executables survive both backup-phase and activation-phase failures.

362. **Avoid quadratic copies in the stable key sorter** Commit `13767d72a`. Each emitted line copied the entire current merge and each completed run copied the preceding output again. Thread one destination array across adjacent runs and push each item once per pass. A checked 8,192-line alternating-key v34 benchmark took 2.12–3.23 s before and 0.03 s after across three paired runs. The separate v34 human-key compiler failure remains reproducible at fixture exit 81.

363. **Valid ZIP central directories could not pass v34 checking.** Commit `34ca41d9c`. The ZIP64 extra-field helper only returns #corruptContainer on error but exposed the whole VFS error set, leaving failures unhandled during record extraction. The narrower result and a single UTF-8 validation per name retain the original format handling. A native stored-file central directory test verified the name and size.

364. **Windows installer accepted mixed-version release binaries** Commit `55dacdd8c`. Both staged executables returned exit 0 but the second reported 1.0.0 for the requested 1.2.0 package. The PowerShell preflight accepted it previously. It now validates each native command’s version and passes the matching control while rejecting the mixed pair before any swap.

365. **The guarded build and object dispatch API called the emitter for help requests.** Commit `30a3b1c29`. The resolver correctly identified --help, but the dispatcher still invoked its normal compiler and writer callbacks. Return the corresponding usage text immediately. A v34 native regression with rejecting callbacks returned 1 before and 0 after for build --help and emit-obj -h.

366. **Strict formatter suite checked obsolete control-statement syntax** Commit `fdf75a61b`. Valid-input fixtures used forbidden bare semicolons after braced if and for. Updated ordinary statements, explicitly terminated expression forms and expected canonical output, preserving independent tail and continuation checks. All formatter suite groups now pass under v34 (original exit 2, final exit 0).

367. **Llama pow_f64 lost the sign of negative bases for odd powers** Commit `68855c456`. The parity shortcut started at 2^52, one bit before all representable binary64 exponents become even. Signed zero and infinity also lost their sign for odd powers above 64. The sealed v34 regression exited 1 before the fix and 0 afterward on powers near 2^52 and 2^53, signed zero, infinity, and a noninteger control.

368. **Tar and PAX traversal discarded failure atoms while unpacking successful entries.** Commit `3a8ea3ed8`. Narrow the PAX tuple parser to #corruptContainer, propagate step failures explicitly, and handle zero blocks before advancing. v34 now compiles the mounted view and its native regression reads the path override and size of a valid two-byte file.

369. **The collection and UTF-8 parity suite matched obsolete failure atoms.** Commit `b6fd5eaf4`. Array first and last return #none on empty input; str_from_bytes returns #badEncoding. Correct the tests and cover empty endpoints explicitly. The old match arms failed v34 checking, and the complete rebuilt suite exited 0.

370. **Reject TOML scalar/table conflicts and explicit table redefinitions** Commit `27bc28b85`. The flattened table and value maps independently accepted documents such as a=1 followed by [a.b]. The parser now tracks scalar, dotted, implicit and explicitly declared table paths by original components. It admits parent tables declared after their children and preserves quoted-dot identity. Native v34 regression 1→0. Acceptance matched Python tomllib over 512 generated three-statement documents after accounting for the 28 valid documents with colliding flat output keys, which the existing API rejects.

371. **Use shared Unicode display widths in both wc counters** Commit `57d507ff8`. Two partial copies of width tables counted a Hebrew combining point as a separate display column and treated U+231A WATCH as narrow. GNU wc -L confirmed one column for the base-plus-point and two for the watch. The v34 fast and streaming suites changed from exits 24 and 60 to 0. The shared wc/head/tail fixture also passed.

372. **The reciprocal power fast path rounded a representable subnormal result to zero** Commit `7dfd34796`. Computing 1e155 raised to -2 first overflowed its positive square, then took the reciprocal of infinity. When the positive power overflows, exponentiate the reciprocal base. The native v34 regression now returns 1e-310 exactly and its suite changed from exit 7 to 0.

373. **Formatting the minimum signed integer trapped in span and resolver diagnostics** Commit `41de30fd4`. Both separate decimal conversion loops attempted to negate the full minimum magnitude. The shared span formatter now decomposes the negative value without overflow, and the resolver reuses it. Native v34 formatting of −9223372036854775808 changed from process exit 86 to 0; both existing suites pass with exact minimum-value coverage.

374. **BWT/MTF roundtrip benchmark failed during v34 output lowering** Commit `48b6c70c5`. Explicitly serialize bounded counts in the benchmark summary. This restored the build and exposed an independent inverse-transform error; the unmodified C oracle recorded zero differing bytes, whereas the initially compiling Zed path reported 1,032,457 differences.

375. **Inverse Burrows-Wheeler traversal corrupted reconstructed blocks** Commit `9c5b2b86e`. The benchmark stored an LF index and a byte in one shifted integer. Keeping the complete index in the LF table and reading the byte from the existing transformed array restored the exact roundtrip. On 64 blocks, mismatches fell from 1,032,457 to zero and the reconstructed checksum matched both the original input and C (b10f81607dfa6d44). The live-zero native run matched the entire C report.

376. **Preserve the identity of live Windows and macOS import names** Commit `fa731f9e2`. The linkers accepted a nonempty import containing an embedded NUL. Both binary formats use NUL-terminated symbol names, so the serialized import referred to the shorter prefix. Reject embedded NULs for live native imports. A v34 test through both public linkers went from exit 1 to 0, including controls for discarded imports and valid names.

377. **The ZIR else-handle proof verified a brace format the writer never emits** Commit `c135ee2c7`. The proof now models the body region, ordered escaped arm fragments and optional default in the real S-expression. Both production output goldens execute as Lean examples. The strict Lean gate passed with kernel replay and the axiom audit.

378. **Write the documented MVCC WAL signature and read earlier signatures** Commit `529d530fd`. The public magic number encoded ASCII MVDC despite documenting MVCC. Emit the documented four bytes and continue to accept historic MVDC records, including a mixed stream across upgrade. The native compatibility regression changed from exit 1 to 0.

379. **The differential varint probe treated fallible encoders as tuples.** Commit `8f585d940`. Unsigned and signed range errors previously prevented the old probe and RPC regression suite from compiling. Returning length -1 for a failed encode preserves the output vector shape. Paired v34 checked the RPC suite and ran the valid 300/-2 round trip plus both out-of-range values natively.

380. **ZIR validation accepted cost bounds its binary format cannot represent** Commit `4cc90ab25`. The validator allowed negative work and allocation counts, as well as integers wider than the unsigned 64-bit wire fields. Check every count and keep the existing relative ordering rules. The native boundary regression accepts UINT64_MAX and rejects negative and oversized values across all three cost variants.

381. **LZ4 high compression benchmark failed v34 compilation** Commit `0bffac91e`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

382. **RLE/MTF/BWT block compression benchmark failed v34 compilation** Commit `f8b4a0ff3`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

383. **B+tree MVCC range scan benchmark failed v34 compilation** Commit `7916e483f`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

384. **Report the physical line of oversized CSV table rows** Commit `618c18061`. Header projection numbered records, producing the wrong column-count error line after embedded newlines in quoted fields. On a mismatch it now accounts for preceding LF characters within fields as well as record boundaries. The native v34 regression checks mixed LF and CRLF inside quoted header and data fields and changed from exit 16 to 0.

385. **Multicall zedi and zedsh silently ignored a script when inline code was supplied.** Commit `98bcc9c2c`. Both standalone parsers diagnose this conflict, but the multicall route executed the snippet and discarded the script path. Reject the combination in both personas while preserving script arguments after a chosen path. The v34 native regression returned 1 before and 0 after.

386. **Avoid rebuilding every cursor for each indexed paste cell** Commit `f6ba76f37`. Indexed paste rebuilt the complete array of stream positions after consuming a single record. Replace the reconstruction loop with a bounds-checked array set. With 1,024 streams and eight records each, the checked native benchmark took 0.28 s before and 0.03 s after. The existing parallel, serial, repeated-index and NUL-delimited fixture passed.

387. **Failed Stage-2 build verdicts could serialize invalid JSON** Commit `95f3c7599`. The JSON serializer interpolated raw byte strings in quoted fields, so a failed verdict containing a quote or a backslash was unreadable as JSON. Reused the existing RFC 8259 byte escaper. A v34 executable generated a full failure record and matched the expected JSON byte-for-byte after the fix; it returned status 9 before.

388. **The grammar quick-fix regression suite could not validate its edits under v34** Commit `3f025730e`. Indexed edit accesses inside the collector and predicates exposed #outOfBounds to the type checker. The repaired suite names the checked edit list and explicitly rejects absent edit zero in its predicates. The original failed to check; the complete rebuilt test binary exited 0.

389. **The text report for test --compile-only claimed that tests passed.** Commit `5c1b763aa`. The compiler deliberately skips executing tests in this mode. Print the compiled target and mode while retaining warnings. A v34 native regression returned 1 before and 0 after and asserts the test-passed message is absent.

390. **SiLU clamped finite negative activations and gradients to zero** Commit `40bb3219b`. Llama and Torch discarded nonzero binary64 outputs when exp(-x) overflowed or exp(x) underflowed, and Torch discarded their gradients too. Evaluating the far negative tail with two half exponentials preserves the scale through the final multiplication. Independent 90-digit decimal references cover -710 and -746. Both native v34 parity and Torch audit suites changed from exit 1 to 0.

391. **Installer fixtures conflated mismatched releases with optional-binary compatibility** Commit `083674848`. The v0.9.1 positive three-binary fixture incorrectly shipped v0.9.0 banners, and the broken-cross fixture could fail at its first tool before testing zedc-cross. Fixed the fixtures and added an explicit negative case that checks the zedi version diagnostic. All five release integration sections passed in a temporary checkout using current main’s flake.nix, which already corrects the stale release-version field on this branch.

392. **Discard completed transaction buffers during WAL replay** Commit `44df4ba05`. Replay replaced completed transactions with empty placeholders and rebuilt/scanned their identifier array on every subsequent record. Keep writes in a map keyed by active transaction and remove entries on commit or abort. The native crash-recovery and GC fixtures passed. For 1,024 sequential transactions, median paired v34 user CPU over five runs dropped from 599 to 161 ms.

393. **Low-precision float codec tests failed to check and derived expected infinity bits from production tables** Commit `8fa529dd6`. Build expected sign and infinity bits from their IEEE fields. This removes the unhandled #notFound from constant map lookups and checks the production encoding against independently constructed expectations. All five low_float test functions passed in a pinned v34 native harness.

394. **Stage-2 verdict reporting trapped on the minimum signed size** Commit `aaf1aa34d`. A failed snapshot can carry an invalid negative byte count into diagnostics. The private decimal routine negated INT64_MIN and trapped with status 86. Reused the tested bootstrap decimal formatter. v34 serialized the complete expected record for -9223372036854775808 and for an ordinary size.

395. **The benchmark oracle passed a possible lookup failure as a complexity class.** Commit `f7f2ae595`. Handle #notFound using the documented O(n log n) fallback. v34 previously rejected the possible failure; the rebuilt oracle suite returned its documented count of five passing tests.

396. **The parallel runtime pool regression used the removed String type.** Commit `d3537ffb8`. Its StressRec now declares Utf8String and the module header documents its existing foreign capability. v34 initially rejected the unresolved type and now checks and links the original executable against the paired runtime. The linked stress executable was not run.

397. **Mutable-method target-slot regression leaked the #none result** Commit `6001eb2b5`. Comparing the optional lookup directly to 1 made the bool test bubble #none. The positive assertion now matches the optional value and fails on absence. Pinned v34 had rejected the test at type checking. The target slot assertions now execute successfully in a native run.

398. **Index CSV headers during duplicate detection** Commit `1d9478d4e`. The projection and writer compared each header with every earlier header. Membership in a set now detects the first repeated header in source order. For 4,000 distinct headers on this shared host, three interleaved native v34 runs had medians of 0.418 s before and 0.260 s after. A 1,024-name regression verifies which of two duplicate names is reported.

399. **Reverse-indexed tuple reads prevented ZIR and remap kernel lowering from compiling** Commit `79de040ae`. Pinned v34 rejected both zk_wrap_lets and wrap_preamble_lets with unhandled #outOfBounds. Both now wrap let bindings through the same nonempty pop loop in the term arena, eliminating impossible invented fallback bindings. Native regression checks empty identity and exact nested symbol, value and body order.

400. **C bridge missing-prototype test passed on an unrelated syntax error** Commit `673131a1e`. Capturing GCC diagnostics showed duplicate declaration specifiers left by the negative fixture transformation. Remove both prototype lines and prove the control remains valid C without -Wmissing-prototypes, then require rejection with that warning enabled. The complete regression passed.

401. **Validate watch frame row lengths before comparing frames** Commit `c1b351955`. Public frame validation checked row-count metadata but accepted negative row lengths or rows longer than the grid. Reject inconsistent snapshots with the existing dimension error. The native watch regression suite checked both boundaries, exiting 52 before the fix and 0 afterward.

402. **Prevent one target’s relocation codec from modifying another target’s instructions** Commit `712889797`. The native linkers accepted an x64 PC32 relocation on AArch64 BL, overwriting the instruction word with a raw displacement. The reverse combination was also accepted. The shared relocation pass now matches each live relocation to the target ISA before patching. v34 public-linker regression covers both mismatches under ELF, Mach-O and PE paths, and valid x64 and AArch64 ELF controls (native exit 1 before and 0 after).

403. **The ZIR type proof used generic angle brackets and erased empty constructors** Commit `40c6756c7`. It now models scalars, empty constructors, and populated S-expressions with nested preformatted children. The strict Lean gate and executable goldens for int, an empty tuple, and a nested map passed.

404. **E2M1 quantization biased every tie toward the larger magnitude** Commit `d042b2dba`. Four of the seven exact positive midpoints rounded to an odd encoding, contrary to the nearest-even codec contract. Updated the alternating midpoint comparisons and tested every midpoint and its nonzero negative counterpart. Native v34 regression exited 1 before and 0 afterward.

405. **Use exposed loop fields in the syntax parity suite** Commit `e5251d2de`. The slice-B native suite returned 255. The sum_to case initialized .acc but attempted to update a separate acc. Using .acc on both sides makes the suite run its parser, formatter, PEG and parity checks successfully under v34.

406. **Eliminate repeated Unicode string reconstruction in INI and dotenv parsing** Commit `c16785305`. The byte-slice helper decoded and appended one codepoint at a time, rebuilding long token prefixes. Slice the input bytes directly and convert the bounded UTF-8 result. The full native codec suite passed. A 24,576-codepoint INI value round-tripped exactly; median user CPU across three v34 runs fell from 1,054 ms to 0.83 ms.

407. **The trie relation suite passed an optional truth value to all().** Commit `d483a681b`. Missing columns return #none. Matching the optional column before comparing its value restores a bool predicate; the existing validation and ordering suite passes natively.

408. **Two text/binary varint suites read bytes from unresolved codec failures.** Commit `432e777e2`. Route the encode results through the existing success-byte helper and assert exact encodings for zero, 300, -1 and -1000. v34 rejected both before. The native harness passed the six codec checks and full varint branch regression.

409. **Arch release CI looked up prerelease packages under the wrong filename** Commit `974fbed56`. Built actual x86_64 and aarch64 .pkg.tar.zst archives from a v1.2.3-rc.1 fixture. The release workflow expected a dash in pkgver while Arch emits an underscore, so it failed its file check. Executed the workflow build and verification shell with the local package-builder mode: both archives and all payload checks now pass.

410. **Reject bare carriage returns outside quoted RFC CSV fields** Commit `e7389dadb`. The parse.csv_rfc4180 scanner silently included bare CR in unquoted values, even though it only accepts LF or CRLF record terminators. A new bareCr(line) diagnostic handles unquoted values and the byte after a closing quote; quoted CR remains valid data. Native v34 regression 16→0.

411. **Instruction test interpreters rejected register operands and dropped ARM64 high registers** Commit `dcfb48f00`. The x86-64 interpreter failed v34 checking when reading encoded register indices, blocking emitter regressions. The ARM64 helper allocated ten slots and ignored loads to higher numbered registers. Use bounds-aware reads and model X0 through X30; XZR reads as zero and discards writes. Native tests exercise PUSH/POP of R12 and load/store through X16 with the original stack pointer. The v34 helper check and both native cases passed.

412. **The E2M1 codec lost the signed-zero bit in both directions** Commit `82c4a2b2d`. Binary code 8 decoded to positive zero, and negative zero or a negative value rounding to zero encoded as 0. Negate the decoded magnitude and retain the sign on zero input and underflow. The sealed native FP4 suite changed from exit 2 to 0; the quantization block suite also passed.

413. **Restore generator, remap and grammar parser regression suite** Commit `785d44690`. Four formerly positive inputs failed to parse. Three assigned exposed loop fields through plain identifiers and one terminated a bare braced control with a stray semicolon. The native suite now exits zero, including its original negative controls.

414. **Projection CSE reported a changed module when it had only identified hoisting candidates** Commit `fa44a13f7`. The pass records loop-invariant loads but never moves them. The change predicate and rewrite count now reflect the eliminated loads. The native v34 driver passed the candidate-only case, the mixed seven-elimination case and projection-key kernel regressions.

415. **Reject unrepresentable RFC 3339 offsets and years** Commit `fd054444c`. The offset-preserving formatter silently dropped seconds from a UTC offset and emitted signed or extended years. Match the four-digit year and minute-offset checks already used in time.datetime. Ordinary Gregorian and epoch conversions retain their full input range. The full date_strftime_tests fixture exited 60 before the fix and 0 afterward.

416. **VSIX validation misclassified both platform and universal packages** Commit `97c22a524`. Constructed real ZIPs with 8,501 entries. The validator rejected a platform archive containing exactly its expected binary and accepted two universal archives containing forbidden binaries. Supplying the full listing directly to grep removed SIGPIPE under pipefail. All three fixtures passed.

417. **Run the three braced-control suites against the current statement grammar** Commit `4afc9c2da`. Updated non-bound control fixtures, exact stray-semicolon spans, structural AST parity and formatter cases to use the v0.9.1 grammar. All three full suites now return zero under v34, including the 400-arm block-return diagnostic checks.

418. **Proof reconciliation failed to compile under v34.** Commit `d0f652379`. The intermediate anonymous record lost nonnegative counter refinements and merge-index bounds were incomplete. A typed counter record and explicit bounds restore the public report. A native v34 call with one unmatched emitted check now returns one warning and one issue.

419. **An unfinished single-line interpolation altered indentation and delimiter matching on later REPL lines.** Commit `47b3fd1bb`. At the end of a line the lexer closed the string context but retained its interpolation and nested delimiters. Unwind them together while keeping enclosing code and triple-quoted multiline interpolations. A native v34 cursor fixture returned 1 before and 0 after.

420. **Quick fixes and symbol ranges reported the wrong line after bare carriage returns** Commit `48ed7ce42`. The LSP quick-fix module used an independent byte position converter that ignored standalone CR. Delegate to the shared UTF-16 conversion. A native v34 test on mixed CR and CRLF with an astral scalar failed at the first new line before the fix and passed all four checks afterward.

421. **Checked integer squaring returned one outside a zero-bit result budget** Commit `5c38f26bc`. The exported pow_squaring_checked API bypassed the result width check when the exponent was zero. Added zero- and one-bit result budget controls for this path. The full pinned v34 int_bigint native suite exited 1 before the fix and 0 afterward.

422. **Group INI entries once for section serialization** Commit `64086c0fe`. Section listing allocated a filter result at each entry and the serializer scanned every entry again for each section. Preserve first appearance using a set and group entry lines before emission. The full INI suite passed, and a 1,024-section document took 6.17 ms median v34 user CPU versus 86.25 ms across five runs.

423. **The kernel call-reordering regression did not type-check** Commit `836881b05`. A pair of array reads depended on a length assertion in a separate Boolean value. Move the assertion beside the indexed reads so pinned v34 can prove their bounds. The original test rejected #outOfBounds; all kernel reordering assertions now pass natively.

424. **Chocolatey workflows could publish after a failed package build** Commit `1c83f2b09`. Ran the full-release and single-channel packaging/push blocks in PowerShell with an offline mock Chocolatey executable. Previously a failed pack was followed by a successful push of an existing package, and the step succeeded. Both workflows now check the native pack status and pass the success and failure controls without contacting a registry.

425. **Bulk-loaded B+tree MVCC benchmark failed v34 compilation** Commit `82fe083dd`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

426. **Replay dependency traversal failed to compile with v34.** Commit `aab444c3e`. The carry-unit conditional selected between two loop records. v34 rejected their branch shapes. A single loop guarded by the carry-unit condition now handles both paths. A native three-node graph produced [1,1,0] for ordinary traversal and [1,1,1] for carry propagation.

427. **The adaptive incircle filter returned the opposite sign for finite mixed-scale points** Commit `019c29865`. A cross product rounded to zero before a large lift multiplied it. The computed error bound then omitted the dominant term and certified a wrong sign. Tiny nonzero coordinate differences now select the existing exact dyadic fallback. The exact rational determinant for the fixture is positive (about 5e-18). The sealed v34 geometry suite changed from exit 2 to 0 for both point orderings.

428. **LSM Bloom compaction benchmark failed v34 compilation** Commit `f76d5adab`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

429. **Classified diagnostic notifications skipped bare CR in the line index** Commit `737e20f33`. The diagnostics encoder indexed LF alone and lost lines when clients used bare CR. Record bare CR without counting CRLF twice; the native publishDiagnostics JSON check on a mixed-ending astral string exited 1 before and 0 after.

430. **Diagnose parser spans that divide UTF-8 scalars** Commit `a186e526d`. slice_span returned a successful empty string when either endpoint split a multibyte character. It now reports the offending byte offset and retains valid empty spans. The native v34 combinator suite exercised both halves of é and changed from exit 1 to 0.

431. **Version-chain range-scan benchmark could not report bounded counters** Commit `dd51a4569`. Correct numeric serialization lets v34 build the benchmark. The first native result exposed a second bug: all logical rows and values matched C, but point-lookup version-step counts were lost.

432. **B+tree range-scan benchmark omitted every point-lookup version step** Commit `eb2ff6195`. The packed integer result lost point-lookup step counts. Disabling point-step accumulation in both references produced 165839 for both; restoring the C counter produced 167659, while Zed stayed at 165839. Returning the step count, hit flag and value as a typed tuple makes v34 report 167659 and matches the full C result and checksum with live-zero verification.

433. **Docs deployment fallback selected editor tags instead of compiler releases** Commit `0a9ce65ab`. Ran the workflow tag lookup against a local Git remote containing stable releases, a release candidate, an invalid version, and a vscode-v tag. It previously chose vscode-v99.0.0. The fallback now matches stable compiler release versions before version sorting and selects v0.10.0, consistent with the normal latest-release lookup.

434. **The live-evolution coordinator regression could not run on v34.** Commit `0f1e6e44c`. The eight-slot test indexed the ninth root offset without checking the table length. The test now checks that each slot and the sentinel are present before reading it. The native suite went from E_UNHANDLED_FAILURE to exit zero.

435. **Avoid rescanning every relocation for each live RISC-V atom** Commit `3cf5d2339`. The RISC-V ELF linker marked each reachable atom by scanning its whole relocation table. It now shares the format-neutral linear adjacency traversal. The paired-v34 linker processed a 12,000-atom call chain in 0.03 seconds versus 1.91 seconds in one local run, with both binaries checking the first relocated and final instruction. Tests for cycles, independent live roots, dead atoms and the existing native import/GC suite passed.

436. **Use eligible frames when testing packed Windows ARM64 unwind data** Commit `6fc03600c`. After the upstream checker blocker cleared, the PE integration case still failed because it requested two saved GPRs and two saved FP registers while asserting the simple packed form. It now verifies a packed FP/LR-only frame and a separate full record containing the saved registers. The complete PE integration case in isolation went from native exit 1 to 0.

437. **Avoid quadratic assembly of strftime literal text** Commit `79a04af43`. Collect literal runs from the UTF-8 format and join once. A native v34 oracle with 16,384 accented characters around a year directive produced identical output and dropped from 4.43 seconds to below 0.01 seconds; the date_strftime suite also passed.

438. **Two Llama suites contradicted each other about NaN to power zero** Commit `1f2ebee63`. The older audit expected NaN for this identity, while the implementation and newer scalar suite correctly expect one. Running the original grouped fixture in isolation with sealed v34 changed from exit 12 to 0 when its oracle was corrected, preserving the other checks in that group.

439. **The coverage path classifier could not compile under v34.** Commit `575f703e7`. The reverse basename scan omitted the upper bound on its byte cursor. The public classifier now builds and a native regression passed for an empty name, a UTF-8 directory prefix, a test basename and a trailing slash.

440. **Keep byte-predicate token cursors aligned with the returned text** Commit `e60962ff3`. take_while consumed bytes from an incomplete UTF-8 scalar, then returned an empty string and silently skipped even preceding valid text. It now returns the longest representable prefix, and take_while1 rejects empty tokens and invalid starting cursors. Native v34 regression 1→0.

441. **WASI benchmark claimed parity after a compiler command failed on only one target** Commit `953fc5971`. An offline fixture returned 23 on just the first WASI fmt invocation while all later invocations and all native commands returned 0 with identical stdout. The benchmark incorrectly printed PASS. A shared corpus runner now records fmt/check statuses for each file, and compares those traces independently of stdout for JIT and AOT. The asymmetric fixture fails, the matching fixture passes, and native v34 smoke benchmarking completed.

442. **Restore dot-binding and destructuring parser tests** Commit `40cdd1c91`. Four positive loop snippets used a bare name to refer to an exposed field. Corrected their references without changing the mixed local and exposed declarations, legacy-mode checks or negative controls. The complete v34 native suite now exits 0 instead of 1.

443. **Exercise the permissive grammar through its explicit compatibility entry point** Commit `7bec3fde7`. The bridge regression exited 13 after the default parser became strict. Tests for historical spelling now select permissive parsing explicitly, also verifying both strict rejection codes on the same input. The original formatter migration, idempotence and precise insertion repair checks pass on v34, exit 0.

444. **Preserve errors when destructuring validated runtime archive inputs** Commit `6d79929c2`. v34 rejected the archive builder because a tuple-binding match with an early return discarded #errEmptyArchive. Match the validated tuple at the function boundary and propagate each archive error directly. v34 now checks the module, and rt_archive_rtg_tests.zed runs natively with exit 0. Both previously blocked prelude suites reach a separate error in the stage1 ELF object reader.

445. **Reclaim MVCC versions at the exclusive end timestamp** Commit `dec28584f`. Versions are visible until their end timestamp, exclusively, yet GC retained one extra expired version per key when its end exactly matched the oldest active snapshot. The native snapshot/GC and crash-recovery fixture changed from exit 2 to 0 and verified that the pinned reader still sees the newer version.

446. **The agent API dependency worklist regression failed to build.** Commit `914471021`. The v34 checker could not establish bounds on worklist endpoint reads. The test now checks non-emptiness and indexes the last element by its own length. The native suite passed, including the 40,000-node dependency traversal and 50,000-unit snapshot comparison.

447. **Reject lossy RFC 3339 formatting in both additional date modules** Commit `ec922da67`. The two public formatters silently discarded offset seconds. The proleptic formatter also emitted years outside the grammar its parser accepts. Both now report typed errors; second-precision offsets remain available through %::z. Native v34 suites failed at 75 and 11 before the fix and both passed afterward.

448. **Benchmark result strings could produce invalid JSON** Commit `841386f05`. The shell helper wrote control characters in benchmark names or arguments directly into JSON. A standard JSON decoder rejected a value containing backspace and byte 1. The revised serializer escapes every ASCII control byte representable in a shell argument. Validated round trips for quotes, backslashes, Unicode, newlines and control bytes.

449. **Validate the text returned by balanced byte-delimiter scans** Commit `05ce61c11`. When a byte delimiter ended inside a Unicode scalar, the balanced parser could consume nonempty text and report an empty successful match. The scan and slice_span now share a boundary check that reports the precise offending byte. v34 regression 1→0.

450. **The dense-array classifier lost reverse-declared alias chains after two passes.** Commit `70ce9291b`. Index alias dependencies by their referenced name and propagate classification through a work queue. The native v34 test returned 1 before and 0 after for A -> B -> C -> D -> @dense [bool], with an ordinary array remaining non-dense.

451. **Standalone Wasm compilation failed when a function referenced a later module constant.** Commit `db021d55f`. Function collection captured only constants seen earlier in the file. Resolve pending constant expressions as dependencies become available, then give each function the completed module environment. The v34 native compile regression returned 1 before and 0 after for a two-level forward reference. Node instantiated the emitted standalone module and its zed_main export returned 42n.

452. **Benchmark reports rounded large integer counters while adding thousands separators** Commit `3d5bb12e2`. fmt_int displayed 9007199254740993 as 9,007,199,254,740,992. Grouping the existing decimal text instead of coercing it through awk numeric formatting preserves all digits. Six controls passed, including negative, large and unavailable counters.

453. **GGUF round-trip and scaling fixtures only exercised duplicate-key rejection** Commit `59c9c9ae9`. Both fixtures populated every metadata record with the same key even though valid GGUF metadata requires unique names. Append the decimal index to each key. An isolated sealed-v34 driver for the 96-key round trip and 12-key benchmark exited 3 before and 0 afterward, verifying that the benchmark produced serialized bytes.

454. **The LSP definition link encoder emitted an invalid result shape** Commit `166c5dc11`. LSP 3.17 requires an array when returning LocationLink objects. The encoder returned a bare LocationLink; it now wraps the single link in an array and preserves null for missing definitions. The pinned v34 native regression exited 1 before and 0 afterward. [LSP definition result types](https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#textDocument_definition).

455. **Checked native emitters interpreted missing parameter indices as argument zero** Commit `a36ba0aac`. Both register encoders generated a valid argument-zero move when the parallel immediate table omitted an argument index. Require the table entry on x86-64 and ARM64. The direct v34 regression failed with exit 1 before the change and passed after, also checking that an explicitly supplied zero remains valid.

456. **Correct the Markdown nested-list HTML fixture** Commit `19d5dcbbf`. The fixture closed the parent li before opening the nested ul and therefore expected invalid HTML. The renderer already nests these elements correctly. Correcting the independent expected markup takes the native v34 Markdown suite from exit 30 to 0.

457. **The memo DAG regression treated two traversal failures as successful values.** Commit `81520772f`. Its positive case now explicitly matches FactAddr and fails every error branch. The previous code sent #cycleDetected or #unknownNodeKind to a boolean assertion. The original DAG traversal/value regression passes under the native v34 runtime.

458. **Keep PEG failure diagnostics on a single line** Commit `1978ffe07`. Rules and expected labels containing line breaks violated the public formatter contract. The formatter now escapes CR/LF in its output and joins expectations without copying the growing prefix. Native v34 PEG diagnostic regression 6→0.

459. **The Wheeler bootstrap reporter failed on invalid snapshot fields** Commit `596386c30`. Two separate v34 probes through the public JSON reporter exposed an arithmetic trap on INT64_MIN (status 86) and invalid JSON on quoted or backslashed input bytes (output mismatch, status 9). The reporter now uses existing bootstrap integer and JSON formatters. Both complete JSON records matched an independent encoder byte-for-byte.

460. **The dense ECS showcase called model operations with incompatible live-runtime declarations.** Commit `eb71b149e`. The demo failed capability checking; after correcting the capability it failed to link obsolete exports, and older packed array calls used the wrong ABI. It now imports the typed Stage Z17 model and reads RtkRes fields directly, preserving handles, dense access, value and live-object assertions. The ECS portion passed natively on v34. The full demo passed on the current-main host with the paired v34 archive/CRT; sealed v34 itself computes its constant big divisor incorrectly, already fixed on main.

461. **Preserve streaming Markdown list nesting and continuations** Commit `231ed894f`. Changing the pending line rebuilt the parser without list_cols and in_list_item, so splitting a nested list into chunks produced different HTML from a single feed. Update just pending_line. Added native regression across three chunks, including an unterminated lazy continuation; exit 51 before, full Markdown suite 0 after.

462. **HyperLogLog merged distinct top register ranks when estimating cardinality** Commit `e4d1897cf`. Precision four leaves a 60-bit suffix, whose all-zero value produces register rank 61. A 60-bit fractional accumulator made ranks 60 and 61 contribute the same reciprocal. The revised scale covers the full rank range. A mixed rank-58/rank-61 fixture independently computes 3283215540259577716; native v34 sketch suite changed from exit 1 to 0.

463. **The comprehensive coverage-tool tests failed to compile on v34.** Commit `7aa83ea75`. Updated grammar tests to call the complete-document parser, matched optional executable paths, and guarded a nested argument-vector read. All four exported coverage suites built and passed natively.

464. **Propagate ELF common-symbol placement failures through the object parser** Commit `d71948f2f`. The v34 checker rejected parse_elf64_rel_obj when early returns inside the tuple-binding expression could discard a linker error. Construct the parsed object in the success arm and return errors from the failure arm. The module checks under v34, and the Stage1 zero-shim linker regression suite exited 0 with the companion link-driver fix.

465. **Preserve error results across archive extraction, closure resolution, and executable symbol lookup** Commit `38eef5007`. The static linker destructured fallible tuple-returning operations, and v34 rejected the discarded #forbiddenCShim failure path. Match each result explicitly, forwarding the error or carrying its successful values into executable layout. Both affected prelude suites now type-check under v34. The full Stage1 zero-shim linker regression suite exited 0 with the paired runtime.

466. **Size packrat memo tables to the parsed suffix** Commit `5274fcf76`. peg_parse_from allocated memo columns for bytes before its start offset. Rule and repetition memo lookups now use the relative index, preserving absolute result offsets. A 2,048-byte skipped prefix now allocates the same cell count as its suffix alone. Native v34 PEG regression 10→0.

467. **A generic declaration made its type parameter visible in unrelated functions.** Commit `3110f68d1`. The bootstrap unknown-type checker added generic parameters to its module-wide set. Scope them to their own declaration and its receiver methods. A v34 native fixture returned 1 before and 0 after, verifying Box(Element).get and rejection of Element on an unrelated function.

468. **Semantic token generation rescanned the whole document prefix for every token** Commit `33b5d0e78`. Reuse the existing SourceFile line index and cached bytes at both token endpoints. With 32 KiB of leading whitespace and 128 statements on separate lines, three pinned native wait4 runs measured 0.286–0.303 s user CPU before and 0.003–0.005 s after. A separate functional regression checks UTF-16 token lengths and decoded coordinates through bare CR, CRLF, and an astral string and exited 0.

469. **Verify package manifest keys against the nine specified fields** Commit `9165b3fd7`. The resolver model suite still required seven keys. design/04-type-system-and-verification/03-checking-and-narrowing.md specifies nine, including artifact and dylib_name. The suite now checks the exact names in deterministic order. Its ten-function native batch passed.

470. **Accept interoperable Parquet delta miniblock padding** Commit `966665893`. The DELTA_BINARY_PACKED decoder rejected nonzero tail padding and validated width bytes for miniblocks containing no values. Read only meaningful widths and values, while consuming the complete final miniblock payload. Hand-authored vectors decode to [0, 0, 1] across all padding variants; focused paired-v34 native suite changed from exit 2 to 0. [Apache Parquet encodings](https://parquet.apache.org/docs/file-format/data-pages/encodings/#delta-encoding-delta_binary_packed--5)

471. **Separate sed records when repeated prints use an unterminated input line** Commit `fea9a1d7e`. The lightweight sed concatenated successive prints of the final unterminated input line. GNU sed emits one separator between each pair, including empty outputs. Added four GNU-verified vectors; updated compiler built from main returns 6 before and 0 after on the complete suite. A sealed v34 native focused test passes.

472. **Coverage and artifact JSON mangled paths containing escaped supplementary characters.** Commit `907f3a757`. The shared parser replaced both halves of a valid UTF-16 surrogate pair, changing filenames. It now combines valid pairs while preserving the existing isolated-surrogate policy. An escaped rocket in an executable path failed before the fix and passed afterward in the native v34 suite.

473. **Restore compilation of the collection persistence regression** Commit `b3f7d1b50`. The fixture destructured array.pop without handling #empty. An empty fallback now fails the existing popped-value assertion. Sealed v34 emits and links the suite, which passes five of six predicates. The remaining array predicate reveals a separate discrepancy with the documented key-preserving where operation. An isolated native probe returned keys 0 and 1 containing 2 and 4 instead of keys 1 and 3.

474. **Align UTF-16 span positions with LSP at the midpoint of CRLF** Commit `ccc5235df`. The LineIndex/SourceFile UTF-16 API counted the CR at the LF byte of CRLF, returning a column beyond line text. That contradicted its documented LSP interoperability and the compiler LSP converter. Native span regression checks before, between and after the pair, changing exit 1 to 0. The native SourceFile facade suite also passes.

475. **Win32 path round-trip regressions failed before testing their translations.** Commit `02722256b`. Comparison of the string-or-PortError result with a string could propagate every PortError from a boolean test. A shared positive path predicate explicitly matches successful text. Both native regressions pass, including drive roots, UNC, relative paths and Unicode.

476. **Reservoir sampling favored low indices and could not cover a wide stream count** Commit `a091fc06a`. The old implementation reduced one 64-bit draw modulo the stream length, giving extra probability to low indices, and never selected indices beyond one word. The sampler now accepts only complete sets of indices and extends the remaining interval with further generator words. Seeded fixtures exercise a spurious replacement and a count above 2^64. Native v34 suite exited 1 before and 0 afterward.

477. **CPU tier parsing lost valid names following multibyte whitespace** Commit `62b2fb6ff`. Both trimming and comma splitting computed offsets in UTF-8 bytes and passed them to a scalar-indexed slice. The public single-tier and list entry points now preserve names between ideographic and nonbreaking spaces. A paired native v34 regression previously exited 1 and now exits 0.

478. **Checked register encoders accepted functions without returns** Commit `8aec9d799`. A function containing only a constant produced executable bytes on AArch64 and on x86-64 without callee-saved registers. Both checked encoders now require a return after validating opcode and operand diagnostics. Native checked_missing_return.zed failed before the change and passed after for both targets and valid-return controls.

479. **The coverage JSON parser accepted raw control characters inside strings and non-JSON whitespace between tokens.** Commit `fc05bf5ed`. Use the four JSON whitespace bytes and require escape sequences for all string characters below U+0020. The native grammar regression rejected raw tab, newline, vertical tab and form feed while accepting legal whitespace. It exited 2 before and 0 afterward.

480. **Ten regression filenames blocked mandatory suite discovery** Commit `4e9dec13d`. The public --list-counts command stopped at the mandatory naming check before counting any suite. Ten tracked files ended in _rtg_test.zed, which --run-rtg does not select. Renamed them to _rtg_tests.zed without changing any file contents. The complete public --list-counts command then succeeded in an isolated tracked-source snapshot, reporting 8,632 test and corpus files.

481. **Exercise HPACK’s actual 62-bit integer limit** Commit `ed35521cf`. The static/dynamic regression suite classified legal 57-bit values as overflow despite sharing the 62-bit limit with the encoder and decoder. Test the first value above the limit on both paths and cover 2^56 and 2^62−1 at every prefix width. The complete native suite changed from exit 20 to 0.

482. **Parse ISO durations emitted with more than 15 digits** Commit `75fbde623`. A hard-coded digit count made the duration parser reject its own canonical output. For example, a supported 15-digit week count formats to a 16-digit day count. Parsing now uses the arbitrary-precision integer magnitude and also accepts leading-zero spellings. Native v34 duration suite 1→0.

483. **The simulator shrinker forgot completed minimality checks at its budget boundary** Commit `383cc9d2a`. After testing every single deletion, ddmin ran every check again. A budget ending on the last required check incorrectly returned is_one_minimal=false. A completed full-granularity scan now certifies the result, while a partial scan still reports false. Sealed v34 budget regressions changed from exit 16 to 0, and the independent simulator suite passed.

484. **Preserve line terminators across sed VM output and hold-space commands** Commit `05610e77b`. The VM attached the current input newline to every output, joining repeated prints, append/insert text and substituted empty output; hold-space exchanges also lost the source record terminator. Carry termination with each space and insert missing separators before subsequent output. The native v34 suite changed from exit 3 to 0. All 190 independently generated GNU sed comparisons passed for 19 scripts across five inputs and both print modes.

485. **The coverage parser accepted large u64 integers but stored a truncated count.** Commit `831a0a12a`. Its decimal accumulator stopped at a signed i64 threshold before reading the last digit of a valid u64. Use the unsigned threshold. The maximum u64 now round-trips through JsonVal with its exact value. Native grammar suite exited 2 before and 0 afterward.

486. **Nested test modules were attributed to the wrong suite in coverage reports** Commit `0c6e92c0e`. A six-file repository fixture placed two tests at different depths under one selfhost tests directory. --list-counts reported one selfhost test and one unrelated extended test, although the selfhost runner discovers both. Count outer test directory contents recursively and classify descendant tests consistently. The fixture now reports two selfhost files and zero extended files.

487. **The interner regression suite failed to check its iteration order** Commit `a32e6ecb5`. Tuple destructuring after four manual indexed reads left an unhandled bounds failure. Compare the complete expected sequence directly, preserving both cardinality and order. The pinned v34 build of the original source failed to check; all seven native test functions now pass.

488. **Writing ZIR text repeatedly copied the entire output prefix** Commit `c04ea3617`. Literal, node and section writers now join buffered fragments once, including region and function lists. Three interleaved 30,000-byte hex fixture runs changed median user CPU time from 0.37 to 0.01 seconds. Six native v34 predicates passed, covering literal and node goldens, module roundtrip, and codec errors.

489. **Non-ASCII ZIR string escaping repeatedly scanned the input and decoded each scalar twice** Commit `4be1699c3`. The writer now walks native Unicode scalars and preserves the canonical printable and hexadecimal escape forms. Three native v34 runs on a mixed 15,000-scalar string produced the full expected result. Median user CPU time dropped from 0.76 seconds to 0.01 seconds.

490. **Restore output formatting in the B-tree OLTP benchmark** Commit `1413c97f7`. Sealed v34 rejected interpolation of bounded numeric fields. Explicit text serialization now builds and executes the benchmark. Native C and Zed agree on 48,857 commits, 327 aborts, 911 splits and 266,733 scanned rows. A separate scan sum discrepancy remains: C reports 901205229 and Zed 901237876.

491. **Keep modified-following business-day adjustments in the same calendar month** Commit `b1b1e628d`. The roll rule compared month numbers without years. When a closure lasted until January of the following year, it returned that date instead of rolling backward. The regression covers a 365-day closure and correctly selects the preceding December 31. Native v34 calendar suite 8→0.

492. **Restore serializable transaction benchmark output** Commit `39360ebe8`. v34 rejected direct output interpolation of fixed-width counters. Explicit serialization restores compilation and execution. C and Zed both report 4,096 transactions, 597 write conflicts, 9,944 chain steps and zero transfer drift. SSI abort counts still differ, 121 in C and 116 in Zed; the dependency-edge computation needs a separate correction.

493. **Later modules overwrote named atom payload layouts in earlier modules** Commit `f62a1d5d1`. Two independent modules declaring #some with fields lo/hi and left/right cause the sealed compiler to reject one of its own patterns with E_UNKNOWN_FIELD. Final scope synchronization overwrote all units with one global tag-to-fields table. Preserve each checked scope and apply direct dependencies’ exported field layouts when importing them. The v34-hosted three-module regression passed and confirmed both field orders independently.

494. **LSP rename allowed parameters and locals to capture one another** Commit `f5048fb48`. The collision check treated function parameters and body-local declarations as separate name spaces. Check both collections for a proposed local or parameter name, retaining the existing containing-declaration scope. A v34 native regression checks both collision directions and a free name. It exited 1 before and 0 after.

495. **Avoid allocating a second Hi-Z layout on every occlusion query** Commit `20bdb15ac`. Layout validation built a full expected mip array before comparing dimensions and offsets. Validate them in one traversal and require exactly one final 1×1 mip. The native pyramid suite passed, and 10,000 tile queries decreased from 14.30 to 4.48 ms median v34 user CPU across five runs.

496. **NNUE evaluation benchmark failed v34 compilation** Commit `7dfe10b2e`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

497. **Honor addressless negated sed commands** Commit `813cb3bb9`. The parser accepted !d and !p, but the VM treated a missing address as unconditional even when inverted. Negate the all-lines selection. GNU sed confirms !d retains each line and quiet !p emits none. Full native v34 regression suite exit 2 before, 0 after.

498. **The suite coverage gate reported 100 percent even when discovery omitted a file** Commit `3a58567fd`. The coverage check inferred both expected and discovered sets from the same source tree predicate. Suppressing a tracked test from the real discovery function still yielded a successful 100 percent count. It now compares an independent walk against the six real runner suite lists; the omission identifies the missing path and fails, while the unmodified six-file fixture passes.

499. **Coverage and artifact JSON accepted malformed numbers.** Commit `caca3a50a`. Validate the first integer digit, reject leading zeros and require a fractional digit after a decimal point. The native grammar suite now rejects forms including 00e3, -.5, 1. and 1.e2. It exited 2 before and 0 afterward.

500. **Check line comments in multiline interpolation against the strict outline grammar** Commit `84fdee9af`. The outline deep suite treated a newline in a single-quoted-line interpolation as valid. The positive nested case now uses a triple-quoted enclosing literal, while the equivalent single-line newline is checked for an unterminated-string diagnostic. All thirteen outline batch checks now pass.

501. **Keypath sharding discarded a fallible work-stack step.** Commit `ac685cfc6`. Match the error and successful updated stack pair explicitly. This restores compilation without changing the key digest or shard algorithm. The native family-entry and sorting regression passes with v34.

502. **Imported structs shifted optimizer range facts onto unrelated parameters** Commit `72577143c`. A signature using scalarized imported Span structs recorded the following bool range on an enum tag. Optimized human-numeric sort selected version ordering for 100 and 2K. Removing just the stale Boolean fact in a diagnostic main-source build restored the correct ordering. Index each imported layout under its canonical name at signature creation. Named and qualified import regression compiled by v34 returned 1 before and 0 after.

503. **128-bit integer parameters shifted subsequent optimizer range facts** Commit `d884b8b47`. The bounds planner counted a signed or unsigned 128-bit parameter as one machine word while lowering passed two. A public function taking (u128, int, bool) returned 9 without optimization but took the wrong branch at O2 for n=41. Reserve both ABI slots so the following bool cannot constrain n. Native v34 width regression returned 1 before and 0 after.

504. **Finish resolving the static linker’s symbol queue** Commit `934b48670`. The driver stopped after exactly 8,192 symbol references and reported the next reference as unresolved without checking whether it was already defined. Remove the fixed iteration limit: each step consumes one reference, and each archive member can extend the queue only once. A paired-v34 regression builds and links two ELF objects with 8,192 references plus the entry root. It returned 3 before and 0 after.

505. **Combine global and numbered sed substitution flags** Commit `c6c890044`. The VM discarded the g flag whenever a match number was present, replacing only that one occurrence. Start at the requested number, then replace every eligible match while g is present. Both flag orders and a zero-width example match GNU sed. Native suite exit 1 before, 0 after.

506. **The DES verifier accepted duplicate event IDs and inconsistent dispatch counts** Commit `b17c1d2db`. Counting heap slots allowed two copies of one event to hide another pending event. The verifier also accepted two dispatched events even when a stored state was cancelled. It now tracks visited IDs, checks every pending ID and reconciles the recorded state totals. Native v34 DES suite changed from exit 7 to 0.

507. **Skip complete weeks in holiday-free business-day shifts** Commit `3ed004253`. add_business_days iterated once per business day even without holidays. It now finds the first weekday in the requested direction, skips full weeks, then handles up to four remaining weekdays. Independently calculated positive and negative 10,000-day shifts from a Saturday pass under v34. Seven interleaved native runs of a one-million-day shift had medians of 20.4 ms before and 0.60 ms after.

508. **Compiler build directories blocked test discovery and polluted suite counts** Commit `2b016a168`. A six-source corpus with generated build/zir directories and cached temporary sources failed --list-counts. File walkers, directory accounting, orphan checks, and discovery verification now consistently skip generated build directories. Both the clean and populated-cache fixtures report exactly six source files and two selfhost tests.

509. **Coverage JSON classified overflowing values near the f64 limit as finite.** Commit `010b0a084`. The local exponent check accepted any significand with effective decimal exponent 308, including -2e308. Use the standard library finite f64 converter after validating JSON syntax. Native tests accepted 1.7976931348623157e308 and rejected 1.7976931348623159e308; the suite exited 2 before and 0 after.

510. **Symbol map iteration regression failed before it could check entries and values** Commit `29bc72662`. The original index-based tuple extractions raised an unhandled #outOfBounds at type-checking time. Compare the entire ordered arrays of entries and values, including the previously unchecked middle pair, using structural equality. The pinned native sym_collections_tests suite now exits 0.

511. **Validate sed substitution flags and digit groups** Commit `962b76fa7`. Flags such as 2g3 were interpreted as one 23rd-occurrence selector. Read a whole digit run, permit positive numbers with leading zeroes, and reject duplicate occurrence, print and global flags. GNU sed agrees on the new fixtures. Full v34 suite failed at 7 before the change and passed afterwards.

512. **Report when a month has no business day** Commit `aa14d7e43`. month_end_business_day returned a date in the previous month if every weekday in the requested month was closed. It now returns invalidDate when no result exists in the requested calendar month. Native v34 regression 16→0.

513. **Duplicate wide primitive constants silently replaced their first definition** Commit `2fedc94ee`. Duplicate checking omitted the primitive constant table. Values above signed 64-bit range live only there, so a second declaration replaced the first. Main 0c449b0c4 accepted two u128 definitions of C; the patched module checker produced the duplicate constant diagnostic under the pinned native compiler.

514. **Dense map native tests failed inside hand-written tuple-array comparison helpers** Commit `226bf087b`. Use structural array equality to compare ordered forward and reverse map entries and string values. This removes the unhandled bounds failures from parallel array indexing and 39 lines of duplicate comparison code. The original v34 checker stopped in int_pairs_eq; the updated complete native suite exited 0.

515. **Print the bounded chess position identifier** Commit `785644b4b`. v34 rejected direct interpolation of the bounded position index. Explicit serialization restored compilation and ordinary native execution, exposing a separate correctness failure at scales 1 and 8. At scale 1, C searches 7,907 nodes plus 120,160 quiescence nodes; Zed reports zero for all node and lookup counts, and outputs a1a1 for all four moves.

516. **Print PPM checksum nibbles and bounded counters** Commit `00dbcd0a2`. The bounded nibble and printed summary counters blocked v34 compilation. Explicit serialization restored object emission and paired-runtime linking. The normal unmodified-scale native workload terminated with signal 11 before printing output; C completed and verified its 32,768-byte round trip. Runtime parity remains open.

517. **Constrain the third LSM Bloom probe to its 512-bit partition** Commit `b1df8d6e9`. The masked expression supplied to a shift required an explicit range on v34. The 511 mask guarantees 0..=511. The corrected source emits and links against the paired runtime; the default Zed workload exceeded the initial 120-second comparison limit.

518. **The bootstrap type checker rejected supported integer widths such as u3 and i17.** Commit `e23444031`. The bootstrap name table listed only conventional bit widths. Consult the resolver's canonical numeric type predicate, which supports i1..i128 and u1..u128. The native v34 fixture returned 1 before and 0 after for a struct using u3, i17 and u127, with invalid widths and leading-zero forms rejected.

519. **Keep sed regular-expression case mode across empty-pattern reuse** Commit `07a7d8f6b`. An empty-pattern substitution reset ignore-case on the previous expression and skipped valid matches. Keep the previous compiled mode unless explicitly overridden. GNU sed produces XYaA on aAaA for the added test, and the sealed native suite now exits 0 versus 1 before.

520. **The GGUF positive round-trip fixture declared tensors larger than its payload** Commit `fc0043ebc`. Two 32x32 Q8_0 tensors require 1088 bytes each, while the fixture has 128 total bytes and a second tensor at byte 64. Two 32x1 tensors keep the intended 2D shapes and 64-byte offsets and each consumes 34 bytes. With the compiler fix for typed integer patterns, integrated host d784ef6670a and the v34 runtime built the full Llama suite; native exit changed from 2 to 0.

521. **Keep newline checks constant-time in nested outline interpolation** Commit `8e5dad796`. The outline scanner walked every enclosing string frame for each ordinary byte inside an interpolation. It now tracks the number of open single-line frames on push and pop. With 96 nested triple strings around 327,681 bytes of arithmetic, seven native runs had median 0.652 s before and 0.024 s after. All thirteen native outline batch checks passed, including multiline and invalid newline paths.

522. **Destroyed playground inspectors kept processing pointer and keyboard events.** Commit `39dae5a32`. Removing the tooltip left the container listeners attached, letting the next pointer move reactivate a detached inspector and highlight a real symbol. Destroy now aborts the inspector’s listener group. The focused DOM regression reproduced the stale activation and passed after the fix.

523. **The Llama audit expected a truncated header error after shortening the tensor payload** Commit `6b47e117b`. Removing eight payload bytes preserves the complete GGUF header and leaves the last tensor extending past the available data. The existing span validator returns ggufBadOffset for this case. The integrated v34-built compiler at d784ef6670a and paired v34 runtime changed the full Llama audit suite from exit 6 to 0 after correcting its expected error.

524. **Check that each RISC-V AUIPC relocation has a single target and addend** Commit `28b8ccc43`. Two HI20 records at the same instruction could bind different addresses. The high word was patched using the last record while the paired low word used the first, yielding an address corresponding to neither. Index high relocations once, reject conflicting bindings, and reuse validated pairs while patching. Tests cover out-of-order low relocations, identical duplicates, and conflicting addends (v34 red 1/green 0). The full RISC-V demo ELF remained byte-identical to the preceding implementation.

525. **Percent-encode Unicode literals in URI templates** Commit `0c98d1c04`. RFC 6570 expansion previously copied raw UTF-8 literal bytes into the resulting URI and accepted forbidden literal characters. Encode allowed Unicode runs, validate %HH escapes, and preserve ASCII URI syntax and existing escapes. The complete native suite changed from exit 1 to 0 with accented, CJK, and grammar boundary tests. [RFC 6570, section 3.1](https://www.rfc-editor.org/rfc/rfc6570#section-3.1)

526. **Validate empty-pattern fixed-string search spans** Commit `ed8f13ddb`. The public BMH helper could report offsets beyond the actual text for an empty pattern. Validate the end and available start before returning an empty match. Regression exercises invalid [2,3) and valid EOF [1,1) in one byte. Full native grep/sed suite built by the v34-bootstrapped main host exited 1 before and 0 after.

527. **Radix sorter and SCC regression suite failed inside its comparison helper** Commit `1cec177c7`. Compare complete permutation outputs and stable u32/u64 sort results directly against expected tuple arrays; v34 rejected the previous helper for unchecked tuple bindings. The complete native radix_scc_tests passed.

528. **ZIP compressed-entry materialization discarded spill creation errors.** Commit `b97acbb95`. Match the VFS error and successful spill descriptor, capability and resource tracker explicitly before populating the cache. v34 previously rejected the discarded #ioError. The complete native ZIP view regression now passes its stored, DEFLATE, cache and spill checks.

529. **Pressing Enter in an unfolded playground line retained the selected text.** Commit `d81b1f1f7`. The line splitter used the selection start for both sides of the split. Use the selection end for the suffix. A DOM regression selected part of an indented line, pressed Enter and verified the resulting source and indentation.

530. **Near-capacity M/M/1 queue occupancy was wrong by a third** Commit `be294089f`. For an arrival rate one binary64 step below a service rate of 1.5, subtracting the rounded utilization from one lost part of the remaining capacity. Use the rate difference for mean system and queue lengths. The native v34 DES suite changed from exit 6 to 0 for exact analytic occupancy values.

531. **Require whitespace between streamed JSON values** Commit `fd38d9437`. Valid documents could run together in the whitespace-delimited parser. Native v34 regression for truefalse and adjacent containers exited 6 before the change and 0 after; separated values still parse.

532. **The native test runner silently skipped failing uncalled tests emitted by v34** Commit `6abec453e`. An actual v34 file with main returning zero and an uncalled test_bad returning false passed --run-tests. A standalone passing test_good failed with ZERO_TESTS_EXECUTED. Resolve both plain and namespaced native exports and declare the generated harness’s required foreign-call capability. In real v34 runs, the standalone passing function passed, and standalone and uncalled failures were both executed and rejected. All five existing contract groups passed, including the updated namespaced regression.

533. **Classify parenthesized binding values correctly in source outlines** Commit `b01a79b2e`. The outline for x = run(); and pair_value = (1, 2); classified both as functions because it counted parentheses anywhere in the item. The classifier now honors the assignment immediately following the binding name. Added annotated and tuple-valued fixtures; all thirteen exported native outline tests passed.

534. **Keep equality expressions out of outline binding definitions** Commit `f4e042948`. The outline scanner skipped the first equals sign of a == b, then misread the second as a definition and emitted a binding with a bogus body span. Traced the second byte, added the missing predecessor check and a top-level expression regression. The five-case native excerpt now exits zero.

535. **Returning to a cached showcase tab let a slower inspection replace its code.** Commit `c8378ad90`. Switching back to a cached tab skipped starting a new inspection, leaving the previous request ticket current. Check the active example before displaying a result. A deferred-promise test completed the previous tab after returning to the cached one and verified that the original code stayed visible.

536. **The parallel boolean-fold test passed failed array updates as fixtures.** Commit `557a7b175`. Each update now fails the test explicitly on an out-of-bounds response. This preserves coverage of absorbing and type-error inputs on both sides of a chunk boundary and restores the native full quantifier regression.

537. **The suite runner accepted objects that omitted a declared test** Commit `79531dfb1`. An object containing only a passing test symbol for a source with two public tests previously passed --run-tests, dropping the second failing test. The runner now requires every selected public test symbol and names any missing exports. Added a persistent fixture and verified all five shell integration groups.

538. **Avoid quadratic PNG scanline filtering and reconstruction** Commit `9ca089d04`. Filter output copied its entire byte prefix for each pixel byte, and unfiltering maintained both an array and a repeatedly copied byte buffer. Pack completed rows with the existing codec helper and copy filter-none rows directly. The scanline invariant suite passed, and an exact 32 KiB Paeth round-trip dropped from 976 to 7.38 ms median native v34 user CPU over five runs.

539. **Anonymous record literals accepted duplicate named fields** Commit `99fb50983`. The native compiler accepted { x: 1, x: 2 }.x while the language checker specifies E_DUPLICATE_FIELD. The static traversal now checks interned field names per record, including nested and punned fields. The v34 native checker regression rejects the duplicates and accepts nested records that independently declare x.

540. **Two report regression suites failed to compile in duplicated substring scanners.** Commit `85de2e00f`. Both scanners indexed byte strings using sums v34 could not prove in range. Use Utf8String.contains directly. The agent-review suite passes v34 check, and the live-debug suite advances past substring checking to an independent array-bound issue.

541. **Preserve exact decimals during JSON serialization** Commit `dbf74e131`. Floating-point normalization rounded 9007199254740993.0 and flushed nonzero 1e-400 to zero. Canonical serialization now verifies the exact decimal key before emitting a binary64-derived spelling and otherwise retains the exact lexeme. Native v34 exact round-trip regressions exited 7 before and 0 after.

542. **Verify all min-cost-flow half-edges belong to their source lists** Commit `b8c75e7cf`. Network validation checked bounds and repeated edges, but allowed omitted edges and edges linked under the wrong source. Validate each paired endpoint while walking and require every half-edge to be reachable from a head. Both bad representations now return invalidNetwork. The full native v34 flow suite failed at 1 before and now passes.

543. **B-tree garbage collection erased visible version values when changing their links** Commit `3936dd9a1`. A one-wave comparison on key 2715 narrowed the loss to the garbage collector. The older snapshot retained commit timestamp 21 but changed value from 1365 to zero. The mixed-width bitOr lost the high part of the word under v34. Replace only its low link by subtraction and addition. The ordinary 12,288-wave driver now matches the entire C output with live-zero checking, including scan sum 901205229 and checksum d033d82d3d087328. A standalone two-argument bitOr reproducer was sent to the compiler reviewer.

544. **Folded integer constants ignored their declared width and source bounds** Commit `53c9ab2eb`. Main accepted u8 = 256, i8 = -129 and int[0..=2] = 3. Check exact signed-magnitude values against primitive widths and extracted range unions before recording them. Distinguish overflowing u128 literals, recover primitive constant references from both words, and respect omitted bounds. Native integer_constant_declared_ranges.zed passed signed, unsigned, bounded, open, disjoint, wide-reference, oversized-literal and exact-boundary cases.
