# Zed language review

[Per-file coverage and outstanding lines](audit-evidence/COVERAGE.md) are tracked separately from findings.

Feature branch `codex/language-polish-20261231` starts at `0632822d3`. Each entry names its bugfix commit on this branch.

1. **The playground removed source text from multiline literals and block comments.** Commit `26b77f66b`. The workbench mistook directive-like lines inside a literal or nested comment for standalone input/output declarations. It now checks the lexer’s comment spans before consuming a line. The CRLF regression previously created a phantom input named `inString`. Run `node docs/site/test_workbench.mjs` to verify that the source survives and actual directives still work.
2. **The release packager accepted an Arm-only compiler for the Intel macOS extension.** Commit `ab00195aa`. A fat Mach-O magic number bypassed the target CPU check. The VSIX packager now checks the architecture table and the bounded slice’s own header for the requested CPU. The release-path regression creates actual Arm and Intel binaries with Clang and LLVM. Before the fix, it packaged the Arm-only file for Intel. Afterward, it rejects that file and packages the two-architecture control. Run `bash scripts/tests/test_vsix_macho_target.sh`.
3. **A delayed playground Format response could overwrite newer source.** Commit `8d44a110a`. Formatting now applies results only when the originating editor revision and request are still current. The production UI regression delays the formatter, changes the program from 41 to 42, and checks that the edit survives. It also checks a normal successful format and a late error after switching examples. Run `node docs/site/tests/test_w1_abort_on_nav.mjs` and `node docs/site/tests/test_w10_w11_regressions.mjs`.
4. **The extension release workflow failed its version check before packaging.** Commit `8ebc65efb`. Both editor manifests still declared 0.9.0 while the checkout’s compiler declares 0.9.1. Updating both manifests made the existing VS Code smoke test and TextMate grammar verification pass. The broader extension suite proceeds past this gate and the bundled-binary test, then fails when the installed 0.9.0 language server diagnoses dotted loop-state reads in `check_alloc.zed`. Commands: `node zed/tooling/vscode_ext/test/smoke.test.js`, `node editors/textmate/verify_grammar.mjs`, and `npm --prefix zed/tooling/vscode_ext test`.
5. **The documentation CLI rejected a flag-shaped input filename after the option terminator.** Fix `3845ddbd4`; direct production-parser verification and refactor `c4c0ec850`. The installed CLI reproduced the failure for `zedc doc -- --strict-links`. The doc handler now uses the same parser as the six-case regression. Options that take an argument still consume a literal `--` as their value. The installed compiler checked the unchanged regression and production parser; the native fixture returned 1 with terminator handling disabled and 0 with it enabled. Run `~/.local/bin/zedc check zed/selfhost/zedc_full/tests/doc_operand_termination_tests.zed`. Native linkage used the historical runtime shim at `4094cb8c0`. The full compiler executable was not rebuilt.
6. **Valid signed 64-bit nanosecond timestamps and differences were rejected near both endpoints.** Fix `ee6941892`; obsolete constant removal `8a1da848a`. The old guard checked whole seconds before accounting for the fractional adjustment. The new guard checks the exact combined integer. The focused native test covers the minimum, maximum, one nanosecond outside each, and a difference that borrows across a second. It returned 1 before and 0 after. The installed compiler built the unchanged production declarations through `datetime_diff` plus the committed endpoint test. Linkage used the runtime shim at `4094cb8c0`. Later parser declarations in the full module require newer syntax than the installed compiler accepts.
7. **REPL highlighting split the fractional literal `1.0e8m0` at the exponent.** Commit `a285234e5`. The decimal scanner now recognizes the complete suffix on a fractional literal and keeps ordinary scientific notation intact. The committed regression calls the public renderer. A seven-case native scanner probe returned 11 before and 0 after. That probe adapted loop-state spelling to the installed 0.9.0 compiler; the full renderer fixture required the v34 run recorded below.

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

8. **Playground serialization and evaluation used obsolete nominal struct shapes.** Commit `0074abe74` on `codex/language-polish-20261231`. The native serializer test initially failed to compile with `E_UNREACHABLE_MATCH_ARM` because `#vStruct` now includes declaration-order metadata. After correcting its pattern matches and forwarding the field order through the default-field continuation, the native serializer fixture passed and retained canonical key ordering.
9. **Playground block evaluation still accessed the removed `ExprBlock.tail` field.** Commit `aa77b2eed` on the same branch. The production ABI entry failed checking at `pg_step_mach`. Reading the tail through `arena_block_tail` restored checking across its entire graph (2,669 functions).

10. **The W288 ABI fixture fed the evaluator an obsolete loop expression.** Commit `47b032059` on the same branch. The unchanged embedded program failed v34 checking with `E_SYN_UNDOTTED_FIELD_REF`. The corrected accumulator references pass checking and return 45. The complete `docs/site/wasm/tests/w288_playground_wasm_rtg_tests.zed` now exits zero under v34 with the paired runtime, including the omitted struct-field default case.

All 20 top-level browser-playground Zed modules now pass the release builder’s formatting and type checks. Artifact generation stops at target selection: the host compiler rejects `--target` and `emit-wasm`. The v34 stage-3 directory contains no companion `zedc-cross`. No replacement Wasm was promoted.

### MCP version and transport

The configured Codex server command was `~/.local/bin/zedc mcp`. The executable and its initialize response both identify it as 0.9.0. It stayed connected during 382 external library outline requests, returning 136 successful outlines and 246 parse errors. A parse error on one source did not establish a transport failure.

Direct tests of sealed `/tmp/boot_v34/s3/zedc mcp` with valid JSON-RPC initialize requests returned error −32700 and exit 86 with both newline and Content-Length framing. The separate 0.9.1 host built by v34 from the corrected sources, SHA-256 `f1d7fc943d9114ac262186d5a7a9bc48f009375341da9ef10580f9620a0f087f`, initialized with stdin held open, listed 25 tools and returned symbols for `zed/selfhost/span/lib.zed`. The configured 0.9.0 server listed 20 tools and returned a parse error on the same source. Audit MCP results from the corrected host are in `audit-evidence/mcp-v091-symbols.tsv`, using project tree `adce0187d3260db3def21e4f666b1c665fb21206`.

## Open investigations

- The native IO sweep recorded 233 ordinary entry points. Its initial results were 194 successful runs, 28 compilation failures and 11 nonzero native runs. Individual follow-up fixes are recorded below. The raw first-pass results remain available in `audit-evidence/stdlib-io-native.tsv`.
- Corpus 04's prefix floating-point reduction disagrees with the normative largest-power-of-two split. Corpus 15 computes the correct final spreadsheet but returns no completed frames. Corpus 17 and 29 use a provisional time-window argument that v34 rejects. Corpus 19 initially fails patch-argument type checking.
- The 64-bit dataframe bounds failure involved a borrowed BigInt being released by the runtime. The original application object exited 8 against the sealed runtime and 0 against the separately repaired runtime on `claude/polish-20261231` (commit `32199ccbc`). The same branch's compiler fix `8b4bbd53d` passes the CRC and seeded-shuffle oracles against the sealed runtime. These independent fixes are outside this branch.
- The historical Lean module lock contains 1,085 entries. Two current top-level proofs lack entries. At the coordinator's first byte-level comparison, 169 recorded source hashes disagreed with the files after refreshing the two proof models under review. The JavaScript baseline check verifies the merged theorem and definition data. Full module revalidation remains open.
- The rebuilt v34-based LSP host answered a live initialize/shutdown/exit sequence. The extension integration test then exposed a missing transitive import during diagnostics. The sealed binary still has its earlier initialize failure.

## Repository-wide review

Branch `codex/language-polish-20261231`. The per-file range receipts in `audit-evidence/` document substantive review. Compiler outcomes and test runs are recorded separately.

11. **A stopwatch could count the same interval twice.** Commit `78c76ae4b`. Resuming at a tick before the recorded pause now fails. The same-tick control still succeeds. The complete clock regression changed from exit 16 to 0 with v34 and the paired runtime.

12. **The CSV writer prevented callers from compiling the parser module.** Commit `b47b41bbf`. The writer indexed the row array from a nested column loop beyond the checker’s established bounds. It now binds the row in the guarded outer loop. The complete CSV RFC 4180 regression now checks and runs, including its writer round-trip.

13. **A truncated final source line could be reported as a valid empty diagnostic range.** Commit `679c7e1e5`. The range query now checks that the indexed final line fits the supplied source. The full line-index regression changed from exit 4 to 0.

14. **Median interpolation rounded subnormal samples prematurely.** Commit `b61a03e40`. For the least positive subnormal t, the median of t and 5t was 2t. Scaling the endpoints before interpolation yields 3t. The native statistics suite changed from exit 1 to 0.

15. **The Gregorian calendar module failed v34 checking.** Commit `29ce00ed8`. Month-band tuple access now occurs inside its bounds guard. The existing full calendar fixture previously failed with E_UNHANDLED_FAILURE and now executes successfully, including its 400-year cycle check.

16. **Decimal literals with cancelling exponents could overflow.** Commit `bbb3663db`. An explicit exponent cancelling 1,048,576 leading fractional zeros now produces 1.0 in binary32 and binary64. The v34 regression changed from exit 1 to 0.

17. **Empty byte spans could expand into a Unicode scalar.** Commit `5d564c273`. Check for empty and reversed ranges before snapping to scalar boundaries. The native clamped-span test changed from exit 2 to 0.

18. **Frame header decoding could consume payload bytes.** Commit `b50de7eb4`. The direct helper now reads only the declared width. A two-byte-header regression in both byte orders changed from exit 1 to 0.

19. **The npm publisher accepted incomplete platform bundles.** Commit `3f0ca7ffb`. Validate the declared platform tarballs before publishing. The shell regression rejects a missing ARM64 package and publishes the CLI last for a complete fixture.

20. **CSV grouping failed to compile for callers.** Commit `13fea85f8`. Capture the current row and update its existing bucket under the index guard. The native CSV grouping and CLI regression now passes.

21. **Empty x64 copy edges bypassed operand validation.** Commit `ee0d03556`. Validate source arity and live-through operands before the fast path. The v34 regression covers invalid GPR and XMM plans and a valid empty plan, changing from exit 1 to 0.

22. **Delimited table round trips dropped single-column null rows.** Commit `52c131021`. Quote the empty field for this case so the reader retains the record. CSV and TSV regressions cover headers and mixed null and valid rows. Native suite exit changed from 7 to 0.

23. **USTAR octal validation ignored digits after NUL.** Commit `92ffbb923`. Validate the entire fixed-width field while accepting legal padding. The native tar suite changed from exit 1 to 0.

24. **Markdown block parsing merged lines separated by carriage returns.** Commit `e7d321e1c`. Recognize CR, LF and CRLF as individual terminators. The document-level regression changed from exit 1 to 0.

25. **The UTF-8 diagnostic regression failed static checking.** Commit `cc1324a83`. Replace a fallible test-only substring scan with exact expected diagnostics. The v34 suite changed from exit 1 to 0.

26. **The binary trees benchmarks could not format their counters.** Commit `3bedd63d9`. Serialize counters explicitly. Both native variants matched optimized C on node counts and hash, including a two-thread run.

27. **Unix setup accepted incorrectly nested installation directories.** Commit `08caa93a5`. Make the layout failure explicit in the composite action. Executing its shell body against fixtures now rejects both invalid layouts and accepts the clean one.

28. **Sketchbook reported failed kernel evaluations as successful cells.** Commit `70ec59727`. Display the protocol error, clear the previous digest and propagate failure. The controller smoke test passes. The sealed compiler lacks the kernel command, so the end-to-end kernel path remains unverified.

29. **CSV averages could retain excess decimal places.** Commit `3df12980b`. Scale the divisor when input precision exceeds six digits and round once. The public CLI regression for ties, carry and multiple rows changed from exit 94 to 0.

30. **CI and release gates accepted missing staged tools.** Commit `fa65f4365`. The CI loop previously returned success for an empty bin directory. Independent checks now fail that fixture and accept a complete stage.

31. **Dataframe integer-to-float conversion rounded large values incorrectly.** Commit `8f0a42ddd`. Use native conversion. Regression tests include both signs and sticky bits beyond 100 bits. Suite exit changed from 8 to 0.

32. **Span facade regression tests failed to compile.** Commit `81e36360b`. Destructure registration results explicitly and check complete diagnostics. Both aggregate executables pass, including the dense Unicode reference oracle.

33. **GPU fork lowering lost literal operands and inputs aliasing the result register.** Commit `4ff122e68`. Preserve both operands before assigning the result. The native lowering regression changed from exit 19 to 0. Subsequent hardware checks returned the expected value 9 on an RTX 3050 and via Mesa Lavapipe software Vulkan. The emitted SPIR-V also passed Vulkan 1.2 validation.

34. **The decimal checker accepted repeated exponent signs.** Commit `841d47cbd`. Consume the sign eligibility on the first sign. The native regression rejects all four doubled-sign combinations and accepts valid controls. Malformed token reachability from the source lexer remains unverified.

35. **Forward differentiation overflowed a reciprocal for equal subnormal operands.** Commit `f97450f5f`. For 1e-310 divided by itself with the numerator tangent set to 1e-310, both value and tangent should be one. The native regression changed from exit 1 to 0.

36. **x64 cycle breaking could overwrite an assigned register.** Commit `3f4da8ead`. Reserve all destination registers in scratch selection. The native fixture covering independent GPR and XMM swaps changed from exit 1 to 0.

37. **The binary128 literal parser discarded digits needed to round large negative powers.** Commit `702a4ac71`. Preserve the additional precision required for binary128. The native fixture for an exact midpoint and a value one digit above it changed from exit 1 to 0.

38. **The package removal hook overwrote the shell list when filtering failed.** Commit `5581e6051`. Preserve the old file and propagate grep errors. Injected exit 2 now leaves the file identical, and normal removal still succeeds.

39. **The public unified patch parser failed v34 checking.** Commit `a2796def7`. Match successful tuple shapes and typed parser errors explicitly. Both native unified patch and GNU parity tests pass.

40. **Power-of-two scaling rounded binary64 subnormals at intermediate steps.** Commit `8883ff28e`. Apply the final factor once. Scaling a subnormal with bit pattern 5 by one eighth now yields the minimum subnormal. The native regression changed from exit 1 to 0.

41. **Rounding a binary128 subnormal up to the smallest normal yielded zero.** Commit `e4240ce85`. Preserve the carry into the exponent. The native regression for both sides of the boundary changed from exit 2 to 0.

42. **Binary trees ignored the benchmark scale operand.** Commit `30f8f5e82`. Scale the iteration counts in C and Zed. The 1× and 8× runs now process 14,592,688 and 116,741,504 nodes respectively. Both implementations reject invalid scale operands.

43. **ZDF1 writing silently truncated out-of-range signed cells.** Commit `a300a9376`. Reject unencodable values with the established empty-buffer error result. The native fixture covers both limits and one past each, changing from exit 9 to 0.

44. **The x64 two-move fast path could overwrite a destination during a spill copy.** Commit `c91a10444`. Schedule the copy first when possible and choose another scratch register for dependent moves. The native fixture changed from exit 2 to 0.

45. **An incomplete kernel response contaminated the next Sketchbook session.** Commit `04614a90a`. Keep input buffers and callbacks scoped to their child process. A two-process smoke test previously raised a JSON syntax error and now passes.

46. **ULID encoding lost entropy bits under v34.** Commit `c7dc0fd8d`. Use exact radix-256 accumulation. The maximum timestamp and entropy vector now contains the expected Z digit. The full native test changed from exit 1 to 0.

47. **Both automatic differentiation modes lost a representable atan derivative.** Commit `8f4c9beba`. Factor the denominator to avoid intermediate overflow near ±1e155. The native regression changed from exit 3 to 0.

48. **A user short option could shadow built-in help in combined flags.** Commit `b907ae58c`. Use the same help dispatch for combined and standalone flags. Both native CLI regression suites now pass.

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

## Additional findings on the Zed feature branch


49. **Shipped-asset synchronization replaced valid files after a failed copy** Commit `192ede1f3`. The write helper ran inside an if condition, disabling Bash errexit inside the helper. A failed copy was followed by chmod and rename of the empty temporary file, and the command reported success. Each prerequisite now checks its status before publishing the temporary file. With cp returning 1 in an isolated --installers-only run, the original exited 0 and emptied both installed scripts. The fix exited 1 and preserved both originals. A normal write followed by a parity check passed.

50. **LLVM surface splitting accepted crossed delimiters** Commit `d331a1947`. The splitter counted nesting depth, so ([)] was accepted as a balanced expression. It now stacks expected closing delimiters and diagnoses the first mismatch. An isolated v34 native probe executing the actual splitter body and resolve text helpers returned 1 before and 0 after, including a valid mixed-nesting control. Full-module native compilation currently reports E_BRANCH_SHAPE_MISMATCH before linking.

51. **Integer logarithms returned truncated results on large inputs.** Commit `599c9e180`. The binary-log implementation stopped after 1,024 limb shifts and the general-base loop stopped after 4,096 divisions. Both now terminate when the remaining integer reaches the required range. Native v34 rt_ilog_precision_tests.zed exited 3 before and 0 after for log2(2^33000) and log4(2^8200). The existing rt_int_math_rtg_tests.zed returned 7 in its separate C-runtime parity group both before and after.

52. **Binary128 square root dispatched to integer conversion.** Commit `5227e3845`. The shared builtin lowering function emitted a tagged integer conversion for sqrt(f128). Routing square root through the width-specific arithmetic checker produces its unsupported-format diagnostic. The native v34 dispatch regression returned 1 before the fix and 0 afterward.

53. **Form serialization encoded the wrong punctuation** Commit `a5e4f8656`. codec.url_percent used RFC 3986 unreserved characters for HTML form components. It encoded asterisk and kept tilde, the reverse of URLSearchParams. The shared query-form encoder now preserves asterisk and emits %7E for tilde. Node URLSearchParams returned *%7E+%2B for the sample key; the paired v34 native URL suite failed exit 1 before the fix and passed after.

54. **The flagship HTML parser and its parser regression suite failed to compile under v34.** Commit `37c638385`. Handle the empty pop variant and use total test accessors. The original parser check failed on a non-exhaustive match. After correcting it the historical regression failed on an unhandled index, then linked with the paired runtime and exited 0.

55. **GGUF lost nondefault alignment on readback** Commit `eeef93434`. Serializing a 64-byte-aligned payload without an explicit metadata key allowed the reader to treat padding as tensor data. The writer now emits missing nondefault alignment and rejects conflicting or unrepresentable alignment metadata. The paired v34 native round-trip test exited 1 before the fix and 0 afterward.

56. **Unix installers rejected zero-source libzed releases** Commit `f2e9aedfe`. The universal installer, mise/asdf postinstall and Unix setup action required src/ even when the producer explicitly omits it. They now honor tier_mode=zero-source and enforce absence of src/ in that mode. A local tar.xz release with the canonical layout failed before the change and installed successfully through the full mise/asdf entry point afterward. An inconsistent archive containing src/ failed. The Unix action body passed with the canonical layout and both shipped installer copies passed parity checks.

58. **The Euler verifier failed v34 checking.** Commit `7a93a7cdb`. Unpack the edge tuple inside its guarded branch. The native planar and centroid suite now passes duplicate-ID, wrong-orientation, empty and disconnected cases.

59. **The npm smoke check misread successful early matches on large archives.** Commit `d481b54af`. Read the captured tar listing without a pipe that can fail on SIGPIPE. The large valid fixture passes and a missing compiler still fails.

60. **The LSP JSON parser rejected valid requests with multiple object members.** Commit `d6eaed1a7`. Update parser state explicitly in each unwind branch. A two-member request previously exited 86. The native parser now accepts nested initialize requests and rejects malformed separators. The sealed compiler still contains the old parser.

61. **LSP line lookup treated a negative index as line zero.** Commit `dc9236ec0`. line_span_at now returns its documented missing-line result for negative indices. A native v34 regression changed from exit 1 to 0, with controls for the first line and an index past the final line.

62. **The syntax API and grammar disagreed with the lexer on four-bit float suffixes.** Commit `c16d59ac3`. Recognize f4, fp4 and nf4 in the public splitter, validator and grammars. The native suffix regression changed from exit 1 to 0.

63. **The generic octal tar decoder rejected values supported by its encoder.** Commit `6d78004b9`. Honor the declared field width. A 14-byte field containing 2^36 now round-trips and the native tar suite changed from exit 1 to 0.

64. **UUIDv7 timestamps and ULID entropy reads could lose high bits.** Commit `6910284cd`. Accumulate bytes using exact radix-256 arithmetic in the text implementation. Its native UUID and ULID suite changed from exit 3 to 0.

65. **The straight-line register allocator counted placeholder operands as uses.** Commit `4185ac28f`. Share opcode operand masks between validation and interval construction. A native regression for a one-register function changed from exit 1 to 0.

66. **Kruskal edge access failed v34 bounds checking.** Commit `132fcb224`. Check heap-supplied edge IDs at both tuple reads. The graph algorithms, MST and max-clique native suites pass.

67. **The bridge test oracle dereferenced a reported edge before checking its ID.** Commit `4638f88cc`. Check the ID before indexing. The graph algorithms regression now executes under v34.

68. **Concurrent Lean self-tests deleted each other’s fixtures.** Commit `e89d008e4`. Use a private temporary directory per invocation and clean it up inside that invocation. A concurrent setup and cleanup check verified distinct paths and preservation of the still-running fixture. The script also passes bash syntax checking.

69. **Matrix-chain optimization and its reference oracle shared an incorrect upper bound.** Commit `d3898874f`. Initialize both minima from actual candidates. The native regression checks the expected cost of 2^75 independently and changed from exit 28 to 0.

70. **Named binary128 constants used the scalar binary64 lowering path.** Commit `692e92f9d`. Carry the emitter and external-symbol state through named constants and static mix arguments. The native IR regression changed from exit 1 to 0 and the existing module constant suite checks.

71. **The native register allocator undercounted peak liveness after spills.** Commit `4aa45384c`. Include occupied spill slots. The same add now reports a peak of three across three register budgets. The native regression changed from exit 2 to 0.

72. **Automatic differentiation quadrature overflowed on a representable integral.** Commit `474e6c80b`. Rescale the weights when the original sum overflows. The constant 1e308 integrated from zero to one half now passes. Both the focused and broader native tests passed.

73. **Decimal refinement bounds were rounded twice.** Commit `0d9e60437`. Round to the destination format directly. The native f16 midpoint regression changed from exit 1 to 0.

74. **The npm and wheel builders rejected canonical zero-source library bundles.** Commit `5d56a96f1`. Honor the producer’s tier mode when checking for source. The release regression builds six platforms and verifies six wheels, while rejecting inconsistent source contents.

75. **The graph adjacency parser accepted out-of-range isolated vertices.** Commit `eb0f775cd`. Check the vertex on each row even when it has no edges. Native tests cover a trailing declaration and an in-range isolated row, changing from exit 1 to 0.

76. **The LSP transcript reader accepted lengths above the shared 64 MiB limit.** Commit `9e8ed1604`. Reject the declared length before attempting to read the body. The native boundary regression changed from exit 1 to 0.

77. **The X.509 regression contradicted the established zero-serial parser behavior.** Commit `5738e504a`. Assert successful preservation of the zero byte. The native suite changed from exit 8 to 0.

78. **Sort parity checks could not unpack validated options.** Commit `3a9fb77dd`. v34 rejected verify_sort_case with E_UNHANDLED_FAILURE. Matching parsed option tuples explicitly repairs the parity module and lets its full native suite link. Execution then exposed a GNU sort fixture discrepancy and differing outputs for repeated calls to shuf with the same seed.

79. **Unique sort fixtures selected the wrong representative.** Commit `862e1d691`. LC_ALL=C GNU sort -t: -u -k1,1 retains a:9 when it precedes a:1, and sort -nu retains 1 and 2 when those precede 001 and 02. Updating both fixtures makes the native canonical sort cases pass, independently of the shuffle parity cases.

80. **DOM lookups returned the last element with a duplicate ID.** Commit `1ee047f89`. Keep the first element in tree order as each node enters the ID index. The parser and public ID lookup regression exited 1 before the change and 0 after a v34 build with the paired runtime.

81. **Exponent-only float aliases fell through to untyped conversion.** Commit `096e6cbf7`. The typed conversion dispatcher omitted f8e8m0 and f8e8m0fnu. Both now select the same conversion opcode as e8m0, and the type resolver and scalar-width lookup recognize the FNU spelling. The native v34 alias regression returned 1 before and 0 after.

82. **Channel publication overwrote the user’s global Git identity** Commit `e01f21013`. Both release website synchronization and the standalone Omarchy script wrote release-bot credentials into global Git configuration. These commands now supply the author and committer identity through the publishing process environment, including annotated tags. A local clone-failure fixture with an isolated existing maintainer identity changed the global file on the old script and left it byte-identical on the fixed script.

83. **Long E8M0 scale suffix left part of its name in the decimal stem.** Commit `5296a2c83`. Parsing 1.0f8e8m0 removed only e8m0, leaving 1.0f8 as an invalid mantissa. Match the complete spelling before its tail. The native e8m0_literal_spelling_tests.zed regression changed from exit 1 to exit 0 with v34 and checks the exact bits of 1.0.

84. **Four-bit literal aliases synthesized the wrong carrier.** Commit `a85c4dabe`. An independent suffix list in checker inference omitted f4, fp4 and nf4. Use the canonical syntax suffix classification so the three aliases and f4e2m1 all synthesize f32. Native four_bit_literal_carrier_tests.zed exited 1 before and 0 after, using the v34 compiler.

85. **Removing URI parent segments repeatedly copied the path stack** Commit `96109529e`. The RFC 3986 dot-segment helper rebuilt an array of every preceding path component for each parent segment, giving quadratic copying. It now uses the standard array pop operation. A paired v34 native benchmark resolving 4,096 /a components followed by 4,096 /.. components and /b returned /b in both builds. Across seven runs median user CPU time fell from 101.0 ms to 1.95 ms. The complete URL regression suite passed.

86. **Four CI and release gates accepted identical WASI host and cross compilers** Commit `cbd156414`. The workflows relied on a standalone negated cmp, which Bash exempts from errexit. They now require cmp status 1, rejecting both identical files and comparison errors. Executing the actual cross-OS workflow block on identical nonempty inputs previously returned 0 and now returns 1. Two different inputs still pass.

87. **Typing a closing delimiter on a deeply indented REPL line put the cursor past the delimiter.** Commit `a75b25ff9`. Electric dedent rebuilt the prefix using a 64-space cap, while moving the cursor by the uncapped width. Keeping the existing prefix preserves opener alignment and the text after the cursor. The actual editor key-step regression with a 72-space opener changed from exit 1 to 0 under v34.

88. **Unchecked PageRank score indexing prevented the weighted regression suite from compiling.** Commit `4026a649f`. The test now handles missing scores with a sentinel that fails the weight assertion. The native graph suite returned 0 with the paired runtime.

89. **Matrix corpus consumed standard input twice** Commit `597a37b91`. The v34 native executable emitted no rows for the existing 2×3 and 3×2 fixture. Materializing the standard input lines once lets the header and the operands share the same data. The repaired executable produced the two golden rows byte-for-byte and returned 39 for a separate 1×2 times 2×1 example.

90. **Decimal exponent caps changed numeric and LLVM parser results** Commit `5a6d6b422`. After 1,048,576 fractional zeros, 1e10485760 should overflow, but the LLVM parser reduced the exponent to 1,000,000 and returned zero. Both parsers now bound exponents by literal byte length plus the binary64 range margin. V34 native execution of the isolated production LLVM conversion path exited 1 before and 0 after. The complete numeric-library parse suite passed; its former one-billion-digit cancellation threshold was not exercised at full size.

91. **Binary128 literal low words could expand to BigInt.** Commit `946a08ebb`. The parser assembled the low word with an unbounded left shift. The predecessor of 2 requires the machine word -1 but produced a positive 64-bit magnitude. Reusing the signed machine-word packing helper keeps the result in the signed word domain. Native v34 regression returned 1 before and 0 after.

92. **Archive layout gates rejected valid large releases and accepted invalid paths** Commit `ac6981c94`. The release workflow piped cached archive listings into grep -q under pipefail. An early match closed the pipe and could reject a valid archive with status 141. Standalone negated pipelines also let forbidden paths pass. Release TAR, DEB, RPM, Windows, npm, Arch and wheel listing checks now read directly from the captured listing, with explicit failure for forbidden paths. Tested the actual npm gate with 6,000 trailing entries: valid layout changed from 141 to 0, a nested bin/lib exited 1, and clean paths passed. The workflow parses as YAML.

93. **Resolver grant graph assertions could not run on v34** Commit `affaca979`. The graph tests accessed possibly missing map entries and array elements. They now handle missing nodes as test failures and bind the output array before its size checks. v34 check changed from E_UNHANDLED_FAILURE to success. All four functions returned true in a compiled native harness.

94. **x64 SIMD bundling reordered loads across runtime stores** Commit `0648ac39f`. The SLP memory-barrier check recognized regular scalar stores but allowed runtime byte stores, atomics and bulk operations inside candidate bundles. It now fences those operations and checks runtime loads following participating stores. A v34 native harness compiled from the four-lane regression fixture returned exit 2 before and 0 after. The unmodified alias-free control still produces one bundle.

95. **Simulation reorder regression tested already durable frames** Commit `a2fa33bae`. The test flushed every individual WAL frame before expecting reordering, although only pending frames can be reordered. Queue two frames before the flush and independently check that two separately flushed frames keep their order. The native simulator suite exited 8 before and 0 afterward.

96. **The planned standalone CUDA build had no main function** Commit `14723682f`. The generated CUDA source only exported zed_cuda_launch, while gpu_tool_args asked nvcc to link an executable. The standalone build now defines a macro that enables an entry point, reports the result and propagates device faults. The library API remains available. The old planned nvcc command failed at link time with an undefined reference to main. The new command compiled v34-emitted source with CUDA 13.5 and ran on an RTX 3050 (sm_86), returning the expected integer 9 and exit status 0.

97. **PMU runner awarded scaling passes to fixed workloads** Commit `35385e3bc`. A constant-output C/Zed test case on real hardware received an O(n) PASS at 1.00× instruction growth because the runner blindly passed 1 and 8 without establishing a scale contract. A distinct pair explicitly configured by the benchmark or operator now enables the scaling gate. Otherwise the runner measures one baseline and marks scaling unavailable in JSON and Markdown. The v34 native reproduction now emits the baseline entry, and the B19 suite passed all 76 assertions on rerun. This check records a declaration; it does not establish that arbitrary benchmark code implements it correctly.

98. **Pure runtime bit-count exports ignored high integer limbs.** Commit `f114e3861`. The ctz, clz, popcnt and ilog2 exports only examined 64 bit positions. They now use magnitude limbs for boxed integers, including negative BigInts and positive integers boxed because their bits overlap a reserved tag. v34 native rt_unified_big_bit_counts_tests.zed failed before the fix and passed afterward with live-zero checking. The v34 archive itself was left intact. The broader rt_unified_pure_rtg_tests.zed is blocked by its env capability declaration.

99. **The CSS cascade regression could not execute on v34.** Commit `53827c62f`. Handle DOM lookup failure explicitly. Missing IDs now fail every assertion, including the gap assertion whose expected value is zero. Before the fix v34 rejected an unhandled failure atom. The rebuilt suite exited 0.

100. **Delimited writer could emit values outside the byte range** Commit `386a5e356`. The writer accepted every integer as a separator, including 999, and produced a buffer its corresponding CSV/TSV reader rejected. Both entry points now accept comma and tab. The v34 native dataframe-core suite exited 10 before the fix and 0 afterward.

101. **Markdown table formatting lost backslashes before pipes** Commit `8a0526e1f`. The formatter escaped a pipe without escaping the literal backslashes immediately before it. Pandoc GFM rendered an input backslash followed by a pipe as a bare pipe. Duplicating the preceding backslashes preserves their count through Markdown decoding; verified using Pandoc for runs up to three source backslashes. New native test returned 4 before the change and 0 after. Both CLI suites pass.

102. **LSP edit offsets and document ranges disagreed with the source index on bare carriage returns.** Commit `a14c747d6`. The line span, UTF-16 edit offset, and final position now use the same LF/CRLF/CR scan. A mixed-ending document containing an emoji and a trailing bare CR changed from exit 1 to 0 on v34. The legacy framing suite additionally reports an unrelated discarded #notFound in bench_cmd.

103. **The PEG evaluator failed to compile and mapped missing clause handles to clause zero** Commit `50245a625`. Use checked rule and child table lookups, reject invalid clause IDs, and bound the ANY cursor before indexing. The existing slice-A parity program failed v34 checking before the fix and then ran successfully. The new clause_table_bounds executable verifies a successful ANY rule and rejection of two malformed rule-body tables.

104. **Interval midpoint and radius overflowed for finite endpoints** Commit `b11925933`. For [-1e308, 1e308], subtracting endpoints overflowed before division, so both midpoint and radius were infinite. Handle overflowing intermediate sums or differences by halving endpoints and preserve ordinary arithmetic on subnormals. Native interval suite exited 1 before and 0 afterward.

105. **Combining the Lean baseline and citation flags silently skipped citation checking.** Commit `fa7d3e743`. An otherwise valid Lean file citing a missing Zed source exited zero with both options. It now fails with the missing path. A valid file still passes. With no explicit files the two checks finish without launching the full proof compiler.

106. **Static string equality proof comments overstated the checked guarantees.** Commit `e3c0f294a`. The model uses list length, assigns zero allocation cost by definition, and proves the default for an empty arm list. Corrected all three claims in the standalone and merged proof. The unchanged formal baseline, strict Lean compilation, kernel replay and axiom audit passed.

107. **The Stage-1 bootstrap frontend failed to type-check with v34** Commit `eb26a1e88`. s1_resolve_step projected a pop result without narrowing #empty. The v34 checker rejected its declared return type because both projected fields could be #empty. Explicitly matching the pop result restores the previous scope or reports a resolver error for unbalanced scopes. The same v34 check now passes. A v34 run of the changed frontend accepted a nested block referring to its enclosing local, and correctly rejected a local escaping a nested block.

108. **Unified runtime suite could not type-check its argv regression.** Commit `47dfc1587`. The suite calls s1_argv_get with an explicitly empty capability declaration. Declaring #Env changes v34 check from E_PORT_CAP to success. Native run then reaches a separate linker failure because the suite imports runtime exports and the paired archive also defines them, including s1_map_sort_idx_get. The standalone BigInt regression for f114e3861 links and runs.

109. **Three more corpus examples lost the data following their headers** Commit `94945d5d5`. The clustering, weighted-pick, and heat-stencil native v34 programs each exited successfully with empty stdout on their shipped inputs. They now share one ordered input array between header parsing and subsequent reads. All three compiled, linked against the paired runtime, and matched their existing output files byte-for-byte with live-zero verification enabled.

110. **PPM decoder rejected valid header whitespace** Commit `b346f2398`. Whitespace in a Netpbm P6 header includes vertical tab and form feed; the decoder only recognized four of six whitespace bytes. A new fixture uses both as delimiters and starts its raster with space, LF and tab. ImageMagick independently returned the six expected bytes. The v34 image suite returned 2 before the fix and 0 after.

111. **Benchmark medians overflowed for two equal finite samples** Commit `b0cf1b608`. median_f64([1e308, 1e308]) returned positive infinity. The midpoint now halves the endpoints when their sum overflows and otherwise halves their sum to preserve subnormal precision. A v34 native executable invoking the exported median returned a failure before and 0 after. Both signs are covered by inline tests.

112. **The website split method names after line breaks.** Commit `2cd264d84`. A regex backtracked within .replace(), rendering .replac as a field and only e as the function. Prevent matching a field prefix. The exact public highlighter output failed before and passed after; existing field and primed-field cases remain covered.

113. **Interval subdivision passed infinite endpoints to user callbacks** Commit `cf3bf8a90`. Range bounding the identity over [-1e308,1e308] failed with four subintervals because the step size overflowed. Compute interior boundaries by interpolating endpoints for overflowing widths. The native interval suite exited 5 before the fix and 0 afterward.

114. **x64 FMA fusion could consume an operand after its explicit wipe** Commit `fd3001a9f`. On an ordinary approximate-math function, a multiply may use its input before a wipe and its result after the wipe. The fusion planner tracked instruction results but missed the in-place operand write, moving the multiply to the add and computing with zero. It now tracks the location actually written. The v34 native regression exited 1 before and 0 after for both register and spilled inputs, with an unaffected fusion control.

115. **PPM comments were consumed across carriage returns or rejected after Maxval** Commit `ff06f2a5b`. The decoder only stopped comments at LF and disallowed a comment immediately following Maxval. It now stops before CR or LF, consumes exactly the raster separator, and preserves whitespace-valued pixels. The new reference fixture passes the v34 image suite (red exit 2, green exit 0). [Netpbm PPM format](https://netpbm.sourceforge.net/doc/ppm.html) and its [comment grammar](https://netpbm.sourceforge.net/doc/pbm.html).

116. **Stage-1 branch backpatching did not type-check with v34** Commit `027e5fb0d`. The backend assumed that checking stack length before pop removed its #empty result type. The v34 checker rejected s1_emit_zir_node because its declared arrays could be #empty. Matching both pop outcomes keeps the existing empty-stack sentinel and narrows the backpatch pair. The module now passes v34 check. A v34 execution compiled a nested if/else through the corrected frontend, lowered it to ZIR and evaluated the expected integer 7.

117. **Benchmark suite discovery failed checking before it could report functions without samples.** Commit `6551fcafa`. A map membership test followed by indexing left an unhandled #notFound. One lookup with the existing empty-sample fallback passes v34 checking and native execution. The test collects samples for one of two functions and verifies one pass and one failure.

118. **Daily recurrences could begin one day late.** Commit `9cd120f34`. A DAILY;COUNT=3 rule anchored on 2024-05-10 started on May 11. In this call path v34 evaluated days_from_civil as Unix day 19854 instead of 19853. Calendar conversion now uses the March-based month index and year offset arithmetically. The existing cron_rrule_tests native runner changed from exit 6 to 0, and the datetime_iso8601_tests full-era suite passed with the same paired v34 runtime.

119. **Integer roots lost low-order digits for wide results.** Commit `d48239dcb`. The bisection in iroot returned its best estimate after 128 steps even when the interval still spanned many integers. It now completes when that interval is exhausted. v34 native rt_iroot_precision_tests.zed exited 1 before and 0 after, for the exact cube of (2^160 + 3) and the neighboring value one below it.

120. **Interval Newton reported convergence above the requested tolerance** Commit `f2b3e75d4`. An unchanged pair of endpoints marked a root search converged regardless of bracket width. A sqrt(2) search at tolerance 1e-30 now returns the existing convergence failure once refinement stalls. The native interval suite exited 4 before and 0 after.

121. **Go to Definition discarded LocationLink targets in VS Code.** Commit `3f32034b1`. The extension advertised link support; Zed emits these for documentation links, but the provider accepted only plain locations. Preserve both target ranges, URI and optional origin range. The public provider returned zero targets before the change and its smoke suite passes afterward.

122. **Stage-1 ZIR evaluator invented arguments for a parameterized entry point** Commit `59dc9b886`. The ZIR validator accepted an arbitrary function with parameters as main, although the frontend requires zero arguments. The evaluator then silently supplied zeros. The shared validator now enforces the same entry-point arity. A v34 probe compiles inc(x) alongside a normal main, confirms the normal result is 5, and rejects a module selecting inc as the entry. It failed before the change and passed afterward.

123. **Duration conversion discarded digits before multiplying by the unit.** Commit `e865c6614`. Parsing 0.0000000000000116d returned zero, although the exact value is 1.00224 ns. Multiply decimal digits by the unit from right to left before truncating nanoseconds. The public parser suite changed from exit 21 to 0. A separate native probe matched Python Fraction on 75 generated unit, exponent and boundary combinations.

124. **HSL rounding desaturated dark and near-white RGB colors** Commit `a7af0679f`. Subtracting nearly equal binary64 numbers discarded chroma near black in both directions and near white in the forward conversion. The forward saturation denominator uses the sum of the channels or their distances from white, and the inverse uses twice the distance to the nearest lightness endpoint. The red and near-white controls failed native exit 2 before the fix; the complete color suite passed after.

125. **Large sigma broke benchmark outlier filtering** Commit `57323ef44`. With three identical samples and finite sigma 1.7e308, an intermediate infinity times zero made the filter drop all samples. The same sigma accepted a 1e20 outlier with a 1e-300 MAD. The filter handles zero MAD first and rescales overflowing threshold comparisons. Overflowed deviations now sort at the upper endpoint. A native v34 probe checking both sample arrays failed before and passed after.

126. **GCD and LCM could return incorrect values after 256 Euclidean steps.** Commit `3ee25d718`. Euclidean reduction now ends at a zero remainder. The native v34 regression rt_gcd_precision_tests.zed uses consecutive Fibonacci numbers starting at index 300 and checks both gcd = 1 and lcm = product. It exited 1 before and 0 after.

127. **Interval Newton accepted a point with a nonzero function value** Commit `a290fbe90`. A sufficiently narrow starting domain bypassed function evaluation altogether. For x²−2 the point [3,3] was returned as a converged root bracket. Evaluate the enclosure before returning success, rejecting images that exclude zero. The native interval suite exited 4 before and 0 afterward.

128. **The keypath proof certified dot-separated output while the runtime emits bracketed lists.** Commit `c77fd96be`. The old empty model returned a dot and its two-segment rendering used a dot separator. Both model implementations now emit brackets and comma-space separators, with independent empty and two-segment byte examples. The standalone strict proof, kernel replay, axiom audit and merged baseline passed.

129. **Small hue offsets vanished in RGB interpolation** Commit `86142caef`. The shared HSL/HSV conversion lost the secondary channel near hue zero by subtracting its tiny fractional hue from one twice. Evaluate the ascending and descending half-sectors directly. The new 6e-18 degree test expects 1e-19 green at full HSV saturation and value; the paired v34 color suite went from exit 2 to 0.

130. **POSIX path operations corrupted non-ASCII names.** Commit `e138f0c1d`. Path normalization, dirname, basename, stem and extension located separators in bytes and passed the offsets to character-indexed Utf8String.slice. Use UTF-8 byte slices at the known ASCII boundaries. Cases including é/β/../日 and 名.文 failed before the change and now pass in the native posix_path_tests suite (exit 1 to 0).

131. **Compositing nearly transparent colors overflowed the inverse opacity** Commit `b50e233fc`. For output opacity 1e-310, evaluating its reciprocal overflowed and produced nonfinite channels in straight sRGB or black channels in linear compositing. Dividing each opacity weight by their sum before blending keeps both weights finite and preserves the source color over transparent black. Native color suite exit 5 before, 0 after.

132. **Interval-to-affine conversion could return invalid noise coefficients** Commit `5a84ef8fe`. For endpoints at the finite f64 limits the outward-rounded coefficient overflowed to infinity, violating the finite-coefficient invariant of a successful AffineForm. The constructor now returns #nonFinite. The v34 native interval suite exited 7 before and 0 after.

133. **The editor sent LSP document events before the server finished initialization.** Commit `25b706ddd`. Opening or editing during startup immediately wrote didOpen and didChange to the transport. Queue notifications with their child session and flush in order after initialized. A scripted server observed the premature events before the fix. Six client-session tests and nine lifecycle assertions pass, and a load-sensitive MCP test passed on an isolated retry.

134. **A required PMU benchmark could pass using a wall-clock fallback.** Commit `fac73ec73`. Generic counter-open errors now take the same required-PMU failure path as unavailable counters. The native v34 regression changed from exit 1 to 0 and verifies the optional-PMU path still falls back to wall time.

135. **CUDA structural validation rejected the compiler’s own output** Commit `69959e20a`. The validator required a zed_entry symbol, while the emitter generates compute_program and zed_cuda_launch. Its regression provided the missing text in a comment inside an instruction name. The validator now accepts the emitted entry points and the regression exercises a real program with and without a CUDA toolchain. Its native v34 runner exited 29 before the fix and 0 afterward.

136. **Exact literal parsing rejected the short FP4 aliases.** Commit `f53df5b95`. The extended-format parser maintained a second suffix spelling table, so it did not parse 1.875f4 or 1.875fp4 even after inference recognized their type. Reuse the canonical lexical suffix classification. The native fp4_literal_alias_bits_tests.zed regression changed from exit 1 to exit 0 and verifies both aliases and the canonical spelling round to exactly 2.

137. **Git ignore rules lost Unicode directory and pattern boundaries.** Commit `2b1e266db`. Rule parsing stripped CR, final spaces, and slashes using character-indexed slices with byte offsets. Parent-directory comparisons made the same mistake. Use byte slices at ASCII boundaries. A données/ CRLF rule now ignores its résumé child, and a café.tmp rule ending in unescaped spaces matches correctly. Updated native glob_match_tests failed before and passed after.

138. **Elementary numeric routines returned negative integers for unsigned IEEE bit patterns** Commit `45cdcec72`. The elementary float module materialized its 64-bit sign mask through a signed native constant. f64_to_bits(-1.0) was negative and disagreed with 0xbff0000000000000. The sign and width masks now use the same 32-bit-half construction as the canonical numeric module. A native v34 bit-pattern probe failed before and returned 0 after.

139. **The bootstrap retirement auditor failed v34 type-checking on release tag prefixes** Commit `1752018c0`. The loop inferred the index bounds of prefix but indexed a second byte string, leaving #outOfBounds in a bool accumulator. The guarded slice comparison proves the required length and performs the same byte comparison. The whole module now passes v34 check. A v34 run covered matching, exact, empty, too-long and mismatching prefixes.

140. **The ABI allocation regression suite referenced a removed string type.** Commit `deaf8c90e`. Replacing the undefined String result type with Utf8String lets the unchanged w177_19 regression assertions compile and run. The v34 baseline reported E_RES_UNRESOLVED and the repaired suite exited 0.

141. **Min-cost flow rejected expensive but reachable paths.** Commit `3004a9518`. The solver represented unreachable vertices by 2^61−1. Positive reduced distances at or above that threshold were never enqueued. It now reserves −1 for unreachable, outside the nonnegative Johnson distance domain. A network with two paths beyond the old ceiling verifies limited and unrestricted flow including residual optimality. The v34 native suite changed from exit 1 to 0.

142. **Two ECS suites still called obsolete model exports.** Commit `16ab6acfd`. Generational-pool and dense-array model functions had been renamed from s1_ecs_* to rtk_ecs_* while both suites still used the old names. Baseline v34 checks diagnosed unresolved calls. With the call sites corrected, both s1_ecs_v091_rtg_tests.zed and w177_26_rt_ecs_packed_dense_rc_elision_rtg_tests.zed ran natively and exited 0.

143. **The RFC 4648 Base64 benchmark failed its v34 build** Commit `77f55d942`. v34 rejected direct unsigned-integer interpolation of its scale and payload count. Explicit serialization restores the benchmark. The declared scaling pair now reports byte-for-byte parity with optimized C for 128 and 1,024 payloads, including checksums bd5f2b9f114e7ff6 and 25113c556549a29f, with live-zero verification enabled.

144. **Matrix-chain verification accepted contradictory plan dimensions** Commit `26dfc701b`. Changing the final dimension recorded in an otherwise valid plan still passed verification. Check its dimension vector against the supplied chain before replaying steps. Native planner suite exited 29 before and 0 after.

145. **PEG reports incorrectly described decoded empty literals as consuming input** Commit `d1eeafc77`. A raw Unicode escape which PEG lowering drops could leave zero literal bytes. The verifier had used source length to compute nullability. The v34 decoded_literal_nullable test now checks agreement of parser, verifier and engine, including a NUL scalar and a discarded escape followed by text. Exit changed from 1 to 0.

146. **Longest repeated substring reported the wrong first occurrence.** Commit `3f1738498`. On abaa, the winning substring a occurs at offsets 0, 2 and 3. The old suffix-array implementation only looked at the first adjacent matching pair and reported 2. Search the full contiguous run sharing the winning prefix to find its earliest occurrence, preserving linear time. The suffix_lcp_tests native regression changed from exit 2 to 0.

147. **Compact x64 encoding accepted instructions rejected by normal encoding** Commit `c8f2bf63a`. Eliding a self-copy skipped register validation. Rewriting a move also accepted an out-of-range signed immediate or an EAX-only move targeting another register. The compact forms now require valid original operands. The native regression compares both encoders for invalid XMM/GPR registers and immediate moves, both flags modes, and a valid self-copy. v34 exited 1 before and 0 after.

148. **Benchmark page sync interpreted dollar signs as replacement syntax** Commit `289d18b28`. Passing the generated data as a regular-expression replacement string caused JavaScript to consume sequences such as $$ in benchmark notes. Returning the generated string from a replacement callback preserves all literal text. An isolated real generator run changed a two-dollar fixture before the fix. It now preserves the note and passes both fixture and repository --check.

149. **Seeded shuffle produced different permutations for repeated identical calls.** Commit `9cdcb3d45`. The exact six-item seed-42 Fisher–Yates permutation is [0,1,4,5,2,3]. The sealed v34 binary failed both the exact vector and its original equality test. Compiler fix 8b4bbd53d restores exact mixed-width bitwise results. A v34-built compiler containing that fix passed the entire sort and shuffle suite with the original v34 runtime. Added the independent reference vector to the existing suite.

150. **Join corpus accepted corrupt rejoined orders** Commit `d35646275`. The corpus reported rejoined equal solely from the number of entries. On v34, a mutation adding one to every low-range amount still passed. The check now concatenates and compares the full ordered key/amount pairs. The shipped input matches the golden, and the same mutation reports rejoined different.

151. **Unhandled empty-frame pop blocked compiler bootstrap** Commit `c666328fd`. The caller checked the lexer frame stack but its two mode helpers accepted an arbitrary LexState and destructured potentially empty pop results. Both helpers now return a lexical error for empty input stacks. V34 check on verify/kernel_gate/lean_lex.zed changed from E_UNHANDLED_FAILURE to success; its native maximal-munch, Unicode and interpolation regression executable returned 0.

152. **NDJSON reader rejected the writer’s empty table** Commit `ee9957887`. An empty NDJSON sequence denotes zero records and is emitted by the public writer. With a positive column count the reader now returns that empty table, consistent with the handling of blank lines. Native core suite exited 11 before and 0 after.

153. **PMU runner invented full active time for incomplete counter samples** Commit `b156d7f25`. A v34 native workload measured via real perf, with only the running-percentage field removed after the startup probe, was counted as a verified pair. The runner now requires an explicit 100.00% on every measured event and marks missing coverage as a failure. Identical test data went from measured_pairs=1 and hard_failures=0 to measured_pairs=0 and hard_failures=1. All 78 B19 assertions passed, including the new regression.

154. **QPACK rejected legal 57–62-bit prefixed integers** Commit `0570caf65`. The HTTP/3 QPACK primitive capped values at 56 bits. Encoding and decoding now honor the 62-bit upper bound, and the decoder checks each continuation before shifting. Native tests round-trip the old boundary and 2^62−1 for prefix widths 1 through 8, compare a known maximum wire vector, and reject 2^62. Full suite red exit 1, green exit 0. [RFC 9204 §4.1.1](https://www.rfc-editor.org/rfc/rfc9204.html#section-4.1.1).

155. **Suffix-array matches could return unrelated text or partial characters.** Commit `e3fd4bd17`. The longest repeated substring used character slicing with a byte offset and accepted partial UTF-8 scalar matches. Restrict candidates to whole scalars and extract the original byte range. 日éXéY now reports é at byte offset 3 with length 2, and éê has no repeated substring. The suite exited 2 before and 0 after. An independent brute-force oracle agreed on text, byte length and earliest offset for 120 deterministic mixed-script strings.

156. **Wasm overflow and NaN parity fixtures accepted a broken runner as a guest trap** Commit `e8979d797`. Two test branches classified any nonzero Wasmtime exit with empty stdout as a guest trap. They now require the Wasmtime trap diagnostic, making invocation and configuration errors fail the fixture. Running the actual fixture functions with a failing runner previously passed. Both now reject it, while both pass with the installed Wasmtime executing an unreachable instruction.

157. **The REPL did not compile because its arrays used an unresolved Vec type.** Commit `14333a9c1`. Use current array types for REPL tapes, argument arrays, caches and nested slot tables; update the built-in help. v34 previously rejected imported REPL modules with E_RES_UNRESOLVED. All twelve production modules and the facade then passed v34 check. A native executable linked three existing parser tests for commands, valid forms, and error controls, and exited 0. The pure test evaluator could not run these same cases.

158. **The runtime heap teardown module could not compile under v34.** Commit `93eeabe1e`. Ignored failure diagnostics in two queue loops prevented compilation of the module and its callers. Exhaustive matches now unpack successful transitions and retain the first #rtErr for the caller. v34 check passes and the new iter_drop_queue_tests.zed natively drops an allocated tuple and verifies zero live objects. The older al_iter_drop_2_tests still fail their native assertions and zedc test independently reports unknown constructor RtStats.

159. **The x64 SIMD regression suite failed to compile with v34** Commit `2df9bea4b`. Unchecked indexing and a fallible block-map construction prevented the six-part x64 SIMD suite from reaching its assertions. The tests now pair the per-lane numerical inputs with expected values, handle array and map failures, and guard bundle indexing. With the paired v34 runtime and CRT, the complete simd_avx2_multilane_pmu_tests.zed executable changed from E_UNHANDLED_FAILURE to exit 0, including the new runtime-store alias regression.

160. **The ambiguous-newline quick fix introduced a syntax error** Commit `563fba094`. The warning suggested placing a semicolon immediately after a braced control statement, which the current grammar forbids. The repair now parenthesizes and terminates the preceding expression. The newline_repair_reparse executable applies the real diagnostic and reparses the result for conditionals, loops, calls and subtraction. v34 went from exit 1 to 0.

161. **Branch relaxation left avoidable long jumps in larger cascades** Commit `1aa3bcf9f`. The x64 instruction-stream encoder stopped shortening local branches after 16 rounds, even when its last round had made other jumps eligible for rel8. It now runs until no instruction size changes. Each changing round permanently shortens at least one jump. A native 42-branch cascading regression returned exit 1 before and 0 after, including the existing forward-distance boundary controls.

162. **Three bootstrap fixture modules could not execute their array-comparison regressions on v34** Commit `93298a658`. All three tried to mutate an unchecked index in a returned array. The checker rejected each set with an unhandled #outOfBounds before any test could run. A bounded fixture helper changes the chosen element only when present, so an incorrect fixture length still fails the divergence assertions. All three modules now pass both v34 check and v34 run.

163. **Memo status decoder was rejected for an unreachable failure arm.** Commit `1632e01db`. The numeric bounds already proved both reverse lookups total while a second not-found case remained inside each branch. A single checked reverse lookup now rejects unknown codes. The native v34 memo_wire_status_tests.zed covers all six valid variants and both adjacent invalid codes for each decoder; the baseline reported E_UNREACHABLE_MATCH_ARM.

164. **Markdown AST rejected valid fences of 1,000 or more delimiters.** Commit `e4d9e694d`. The line classifier combined character and length as character × 1000 + length. Lengths of 1,000 or greater changed the decoded character. Store fence kind in the line-kind tag and keep the length separately. The 1,001-tilde fence regression returned exit 1 before the change and 0 after in markdown_ast_tests.

165. **Malformed Lake manifests could pass the Lean toolchain gate.** Commit `969723e9f`. JSON null previously passed as a package-free manifest. Require an object, an array when packages is present, and nonblank textual revisions. Eight fixtures verified rejection and acceptance, including the supported omitted package list. The repository manifest passes.

166. **The LSP handler facade could not load its semantic and navigation modules.** Commit `c8cd17091`. Replace unresolved Vec annotations in signatures, records and accumulators with current array types. v34 went from E_RES_UNRESOLVED to accepting the full handler facade. An executable linked existing hover, inlay, telemetry, go-to-definition and semantic-token tests against the paired runtime and exited 0.

167. **Foreign ABI library inference failed v34 checking** Commit `4c32f0bd1`. A local substring scanner left a fallible byte index in its loop. The resolver now uses standard substring and prefix operations. v34 previously rejected resolve.scope_graph_foreign with E_UNHANDLED_FAILURE. The library_abi_inference executable checks interior WASM, WASI prefix and ordinary native names and returns 0.

168. **Partial SemVer constraints used incorrect interval endpoints** Commit `fec12d724`. The range expander interpreted <=1.2 as <=1.2.0, admitted versions under >*, and allowed prereleases past generated upper bounds when a comparator in the same clause enabled them. The expansion now respects wildcard intervals and their lowest prerelease boundary. Ten examples were checked against the installed npm semver library; the sealed v34 semver/cron suite failed with exit 1 and then passed.

169. **Equivalent Unicode JSON keys bound to different dataframe columns** Commit `31a4741e5`. The object reader stripped the backslash from Unicode escapes, treating an escaped key as literal hexadecimal digits. Decode scalar values (including surrogate pairs) into UTF-8, recognize JSON5 hexadecimal escapes and reject malformed values. Tests cover reordered rows with literal and escaped spellings. Native dataframe suite exited 12 before and 0 after.

170. **Elementary f64 scaling repeated the subnormal double rounding** Commit `2b79c717d`. The elementary math module had its own scaler, which rounded a five-unit subnormal scaled by one eighth to zero. Both numeric entry points now use one single-round implementation. Native v34 reproduction changed from exit 1 to 0; the full Payne–Hanek and canonical float/power regression executables also returned 0.

171. **Non-ASCII text could select the wrong foreign ABI** Commit `295d74961`. Converting each UTF-8 byte to a string discarded every multibyte character, so waéSm became wasm and GπPU became gpu. Fold ASCII uppercase over Unicode scalar values. The native library_abi_inference regression changed from exit 4 to 0.

172. **The reactive playground evaluator used unresolved Vec annotations.** Commit `2993a73f5`. Migrate graph state and helper array types. The public evaluator now passes v34 check, and its negative-divisor, diamond update and batch error regression suite built with the paired runtime and exited 0.

173. **Named-slot diagnostic tests could not compile with v34.** Commit `00d162d50`. The eleven error cases and final explicit error should produce twelve diagnostics, but the indirect length expression did not prove that indices 0, 1, 4 and 7 exist. Assert the fixture’s exact expected count. The suite previously failed with E_UNHANDLED_FAILURE (#outOfBounds); after the fix the four named-slot regression functions all returned true in a native v34 runner.

174. **Hungarian assignment could pick the more expensive column.** Commit `1d9172c6a`. A row priced [2^61+1, 2^61] was assigned to the first column because its finite initial slack capped both costs. Seed each initial slack from the actual first row and choose the first real candidate before comparing subsequent ones. The v34 public-API probe changed from exit 1 to 0 and verifies exact cost and dual feasibility. The complete bipartite suite still exits 139 on v34.

175. **The packed-width ECS interoperability matrix imported retired ABI names.** Commit `9cf08e7dc`. The 1-through-16-bit matrix now imports and calls the current rtk_ecs_dense_* model exports. On v34 its unresolved s1_ecs_dense_alloc_words import prevented execution; the repaired native suite exited 0.

176. **Mutually dependent short x64 jumps remained in long form** Commit `c8ee292b2`. A forward jump and backward jump across 124 NOPs each fit rel8 only if both are short. Starting from long encodings returned 134 bytes even at a fixed point. The encoder now starts eligible local jumps short and widens only out-of-range jumps, following the same monotone rule as MachBuffer relaxation. The 128-byte boundary fixture checks both signed displacements and changed from v34 exit 7 to exit 0. The earlier cascading and forward-boundary cases still pass.

177. **Indented Markdown fences added spaces to code blocks.** Commit `f34336887`. Both the AST and HTML parsers preserved the indentation belonging to the opening fence. Strip up to the opening indentation on each content line while preserving extra spaces. New cases with more, less and zero indentation failed both native suites before the change and pass both after.

178. **The Homebrew formula rejected canonical zero-source releases** Commit `2ede302e5`. Both formula installation and brew test required a physical src directory, and timestamp rewriting discarded the zero-source epoch sentinel. Both now read tier_mode and accept the documented source-free layout. An isolated Ruby fixture executed the actual install method and formula test with Homebrew DSL stand-ins: the original stopped at missing src, and the changed version installed, passed its assertions and retained mtime_src_epoch=0. Ruby syntax check passed. No Homebrew installation was performed.

179. **SemVer parsing imposed an undocumented limit on core component values** Commit `454cf38b9`. The decimal parser rejected valid larger version components once the accumulator exceeded a hard-coded threshold, although Zed int can represent them. The round-trip control uses major 18446744073709551616000000000107 and checks formatting returns the same digits. The sealed v34 SemVer/cron suite returned 1 before and 0 after.

180. **Plain Markdown text repeatedly joined the entire accumulated prefix.** Commit `a8fa2e12e`. parse_inlines_d built a complete text node on every scalar and discarded it on ordinary text. Flush buffered text only before a successfully recognized inline node and once at the end. An identical v34 native driver checking one 12,000-character text node took 1.98 s before and 0.02 s after in this workspace. The full markdown_ast_tests runner passed.

181. **Doc-link hover included the scalar after the closing bracket** Commit `36f96e657`. The scanner records an exclusive Unicode scalar end column, but position lookup treated it as inclusive. The period in “/// é [x].” resolved to x. A v34 native probe now recognizes the closing bracket and excludes the period (exit 1 before, 0 after). The existing regression also checks the two positions and guards its fixture lengths before indexing.

182. **Restore two native control-statement regression suites** Commit `15a3ca44f`. Both suites failed v34 compilation at unchecked diagnostic array accesses. Removing unchecked accesses then exposed stale expectations about braced control statement terminators. Updated fixtures and repair positions to match the normative grammar. Both suites now compile and run with exit 0.

183. **x64 stream relaxation substituted zero for invalid layout metadata** Commit `5e8e9fc06`. An out-of-range local branch target resolved to address zero, and an out-of-range relocated instruction copied zero bytes into the output as if they had existed in the input. The layout pass now rejects invalid spans and target indices before emission. A label exactly at the end of a stream remains valid. The v34 native regression exited 8 before and 0 after for the two invalid cases and existing valid layouts.

184. **The WAL reader lacked a statically provable upper bound in its frame search.** Commit `eaeda8ffd`. The checker could not prove from the computed minimum frame length alone that indexing bytes at the cursor was valid. Adding the cursor bound preserves the existing frame-size check. It resolves E_UNHANDLED_FAILURE and the native WAL replay regression truncated the trailing incomplete frame as expected.

185. **The relational join policy table used an unchecked lookup.** Commit `92dbaa530`. The classifier excluded the degenerate policy but the checker could not prove all remaining keys were present. The reverse translation now handles a missing entry as the defined all-drop policy. Native v34 round-trips all 15 meaningful kinds and the degenerate kind; baseline failed static verification.

186. **Generated Arch recipes could not package prerelease tags** Commit `8557ce13d`. The standalone package builder already converts the hyphen in prerelease versions to an underscore for Arch pkgver. The AUR and Omarchy recipes instead reused the upstream tag verbatim. They now follow the same pkgver rule and keep the original tag in download URLs and archive root paths. Sourcing both rendered recipes for v1.2.3-rc.1 changed the invalid pkgver to 1.2.3_rc.1 and preserved both architecture URLs.

187. **Simplex tableau module failed to compile with v34** Commit `152a7a316`. The solver and its helper put floating coefficients and integer sentinels in the same map, so vector comprehensions inferred [f64 | int] where [f64] was required. Group constants by value type. The existing native simplex tableau suite failed at compilation before the fix and built and exited 0 afterward.

188. **The direct WASM verifier rejected its own WASI modules.** Commit `65d1fe79c`. The generated _start wrapper has five instruction bytes before end; the verifier expected six. Check the emitted calls and conversion at their actual offsets. The existing native direct-WASM suite changed from exit 71 to 0, including the WASI constant and data-bearing module cases.

189. **Editor and compiler file URI helpers corrupted Unicode paths.** Commit `2b504f9f6`. Encoding sliced UTF-8 one byte at a time and decoding preserved percent-escaped non-ASCII bytes as literal percent signs. The URI helpers now use the RFC 3986 codec for well-formed paths and share the existing compatibility handling for malformed escapes. Both editor and host round-trips pass the native v34 fixture for café, an emoji, a space, a hash and a question mark (previous exit 1).

190. **The recursive type growth checker failed to compile with the bootstrap compiler.** Commit `6b9d50d96`. The iterative Tarjan traversal checked only the upper end of its edge cursor before destructuring edges[ei]. v34 lost the nonnegative refinement of the tuple field and reported E_UNHANDLED_FAILURE (#outOfBounds), blocking the compiler self-build and five checker entry points. Adding the lower bound let the native growing_cycle_bounds_tests.zed exercise cycles, disconnected components and invalid targets with exit 0.

191. **The matrix-chain benchmark could not print its dimensions on v34** Commit `032fcc0ce`. The compiler rejected the narrowed u8 dimension constants in the output interpolation. Explicit serialization lets the original matrix-chain workload build and run. Declared 1× and 8× workloads produced 80 and 640 trials with zero verification errors. Both native outputs matched C, including checksums 2c12292d1a80e140 and e957c1ed59d30905.

192. **Doc-link scanner rescanned the remaining block on each line** Commit `c55c7382b`. A contiguous 1,024-line item documentation block triggered quadratic work finding the attachment line. The scanner now caches that boundary until the cursor passes it. A v34 native probe checked all 1,024 spans and distinct subsequent block boundaries. Three runs of the same fixture took 0.277–0.293 CPU seconds before and 0.0031–0.0036 after.

193. **Large Arch packages failed their self-verification with status 141** Commit `3fe068e4b`. The standalone Arch builder piped the full path list to head and grep -q under pipefail. Built a valid 2,100-file fixture through the public local packaging command: the original exited 141 and exposed no artifacts. Feeding the captured listing directly to these readers produced both x86_64 and aarch64 package archives. Repository database creation was omitted because repo-add is unavailable.

194. **Joining many path parts rescanned every growing prefix.** Commit `26f256701`. path_join_all normalized the accumulated path after each component. Keep nonempty pieces since the last absolute replacement, concatenate once and normalize once. The same native 400-component test took 0.49 s before and under 0.01 s after. Existing and new empty-prefix, absolute-reset and Unicode tests pass.

195. **Cost-unit regression tests bubbled #none from string-literal extraction.** Commit `b90c1a014`. The fixture compared two optional strings directly against expected units, propagating #none out of a bool test. Missing values now make either positive assertion false. v34 previously rejected the fixture, and the native units and diagnostic regression functions now both return true.

196. **Arch and Omarchy staging rejected zero-source standard libraries** Commit `62d6af6dc`. Both makepkg recipes and the standalone package builder required and traversed src/ unconditionally. They now read the canonical tier_mode, preserve the zero source epoch, and require src/ only for full packages. The original public local builder rejected the fixture. It now completes zero-source and full builds for both architectures. The actual package() functions in both rendered recipes also staged a prerelease zero-source bundle and retained its metadata. Pacman repository publication was not exercised.

197. **Sparse cube CSR conversion insertion-sorted tile indexes** Commit `37566f6b1`. The converter shifted every earlier index for each tile in reverse coordinate order and then built a second sorted tile array. It now uses sortBy on the (x,y,z) coordinate tuple and directly reuses the sorted tile array. Seven native runs on 2,048 reversed tiles had median user CPU 61.5 ms before and 3.15 ms after; the CSR boundary rows and full native data cube suite passed.

198. **Dataframe square root lost accuracy at the smallest subnormal** Commit `8bde86f12`. The column-specific implementation stopped range reduction after 520 iterations, before the least positive subnormal was ready for Newton refinement. Delegate to the shared full-range math routine. The native dataframe suite exited 15 before and 0 after.

199. **The xtask Lean lexer could not compile its interpolation parser.** Commit `c1accd20b`. Handle frame stack pop results and use the popped frame for closing a string. v34 changed from an unhandled empty atom to a clean module check. A native lexer fixture verified that interpolated code is retained and surrounding string text is stripped. The umbrella xtask still hits independent range-check errors.

200. **Dense x64 switch ranges could wrap from INT64_MAX to INT64_MIN** Commit `ba9b3f91d`. The LUT and indirect jump-table emitters normalized keys with machine subtraction but never checked their last logical key. A two-entry table starting at INT64_MAX therefore selected its second entry for INT64_MIN. Both emitters now require the whole table range to fit signed 64-bit keys. The v34 native regression exited 1 before and 0 after and also accepts tables ending exactly at INT64_MAX and starting at INT64_MIN.

201. **Dense NF4 arrays used incorrect codebook entries and decision thresholds.** Commit `bab66e662`. Repacking the second codebook entry through a dense array changed its value and the native v34 regression exited 2. The compiler now derives widened codewords and adjacent midpoints from exact Q27 coefficients. A v34-compiled check of the new encoder and decoder IR matched all 15 midpoints and all 15 noninitial decoder selections against independently computed binary64 words.

202. **Blocked Strassen matrix multiplication benchmark failed v34 compilation** Commit `fabbb9e48`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

203. **Tiled binary64 matrix multiplication benchmark failed v34 compilation** Commit `c9a790a27`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

204. **Rigid-body impulse solver benchmark failed v34 compilation** Commit `d7b5f541e`. Fixed-width workload parameters are now explicitly serialized in the benchmark summary. The v34 executable and optimized C reference produced byte-identical full output at both declared workload sizes (1 and 8), with live-zero verification enabled for Zed.

205. **NF4 literals retained unquantized binary64 values.** Commit `9089f0206`. The width-literal dispatcher returned raw binary64 for NF4, so 0.01nf4 remained nonzero. It now compares the exact parsed decimal rational against dyadic codebook boundaries, including decimal values that round to the same binary64 midpoint. The native v34 parser regression returned 1 before and 0 after.

206. **CSV and TSV writers silently lost a leading U+FEFF field character.** Commit `512be8c49`. A first field beginning with U+FEFF looked like a stream BOM when read back. The writer now quotes that initial field; subsequent fields retain their existing representation. Both CSV and TSV round-trip regressions in csv_rfc4180_tests failed (exit 32) before the change and pass after.

207. **Open — v34 native simplex LP maximization suite crashes** Commit `b790fda28`. The ordinary simplex_lp_tests binary built but terminated with SIGSEGV. The recorded stack passes through a generated parallel worker, pp_run_slice, s1_par_for_range_rc and lp_solve_max during the first normal minimization/maximization test. A 64 MiB stack did not resolve it. This commit contains execution evidence. The underlying compiler or runtime defect is unresolved.

208. **Winograd benchmark output did not compile** Commit `9ac2943d9`. Explicitly serialize fixed-width dimensions and batch counts. Paired v34 now compiles the workload and computes the same numeric totals as C; testing then exposed a separate hexadecimal rendering failure.

209. **The parallel integer fold proof modeled sequential accumulation in both branches.** Commit `68eac9ff8`. Initialize the second worker independently with zero, combine its result with the first, and prove equality by integer addition associativity. The old proof failed on the independent-worker model. Lean compilation, kernel replay, axiom checking and the refreshed baseline passed.

210. **The sort/uniq key parser rejected explicit end-of-field positions.** Commit `0ecddf68a`. GNU sort -k2,2.0 uses character zero to designate the end of field two, while a starting position of zero is invalid. Pass the position role into the parser. A public flag-parse and sort regression matches GNU output and changed from exit 1 to 0 in native v34. The complete baseline suite separately failed the numeric key modifier case.

211. **Optional subtrees prevented the persistent-map reduction from compiling.** Commit `4dca2a1c8`. Matching the pair of optional reduction results left one operand typed PamVal | #none. The reducer now folds the optional left and right in order, skipping only absent subtrees. v34 native map_reduce_order_tests.zed concatenates three values in key order and verifies the empty-tree identity.

212. **Dataframe quantiles overflowed on opposite finite endpoints** Commit `b0709cc02`. The median of [-1e308, 1e308] was infinite, and asking for the first sample produced NaN. The dataframe now uses the statistics module’s shared interpolation routine, with exact endpoint handling. Native dataframe suite exited 16 before and 0 after, and the statistics suite also passed.

213. **Restore resolved foreign-reference counting on v34** Commit `61b78e945`. The v34 checker rejected record_ref_list with an unhandled possible out-of-bounds symbol access. Guard and update the same local symbol array. The native regression counts both references to a valid foreign definition and skips unresolved graph IDs, exiting zero.

214. **Interval coalescing failed to type-check in both canonicalization and union.** Commit `5d564ded7`. Both implementations updated an array through an index whose bounds the checker could not infer. They now share a helper with a proven index and preserve sorted, non-overlapping output. Native v34 runs both existing interval algebra regression groups through coalesced_interval_native_tests.zed.

215. **The ABI roundtrip harness referenced an unresolved String type.** Commit `9462b2fc7`. Use Utf8String for the record label. v34 now checks the existing ABI test module, and a native public API roundtrip covering arrays, records and strings returned success.

216. **The bootstrap formatting gate treated timeout or compiler failure as successful drift detection** Commit `89730aae1`. Any nonzero status in the second-file fmt --check case was reported as a pass. It now requires the documented drift exit code 1 and a diagnostic identifying the deliberately unformatted file. In the actual gate function, a simulated timeout previously passed and now fails, while the genuine v34 formatter succeeds on the gate.

217. **Markdown table escaping corrupted cells containing multibyte characters** Commit `1a1ab22af`. The scanner located delimiters by byte offset, but string slice accepts codepoint positions. The formatter now extracts byte-aligned runs before escaping each delimiter. A header containing é, a pipe and 猫 and a row containing π followed by a newline were misrendered before the correction. Native regression exit 4 before, 0 after; both CLI suites passed.

218. **Formatting shorthand record updates could fail on the next comment** Commit `71968b7c3`. The formatter expanded r with { x: } into two identifier tokens and rejected the subsequent comment anchor. Recognize the parser-synthesized value span and keep shorthand updates compact. A native exact-anchor and second-pass idempotence regression covering both shorthand forms and an explicit assignment changed from exit 1 to exit 0.

219. **Nested record update lowering failed its bounds check at compile time.** Commit `2e718c811`. The kernel lowering loop destructured an indexed field/update pair after checking only the upper bound on a cursor read from its frame. v34 reported an unhandled #outOfBounds in rebuild_kwith_iter. After checking both bounds the native all-paths fixture passed, including empty, deep, and invalid-node trees.

220. **DLPack descriptors accepted values wider than their C ABI fields** Commit `fd157ef4e`. The constructor and wire verifier accepted nonrepresentable device IDs, singleton strides, empty-tensor extents and byte offsets, and flags. Validation now enforces signed 32-bit device IDs, signed 64-bit dimensions and strides, and unsigned 64-bit offsets and flags before constructing a descriptor. The boundary regression exited 33 before the fix and 0 afterward; all six DLPack module tests passed in a native v34 runner.

221. **Public cron schedule inputs accepted invalid field masks.** Commit `c26db0cc2`. The scheduler validated only nonzero masks. Directly constructed CronExpr values could specify a negative mask, minute 60, weekday 7 or day/month zero. Validate all five mask ranges and the two reserved zero bits before scheduling. The native cron_rrule_tests zero-count checks exercise the public validation contract without searching the schedule. They returned exit 3 before the change and pass after.

222. **x64 interval bitsets matched wrapped signed keys** Commit `92092a173`. The 64-bit mask always compared its normalized index with 64, even if the mask base was INT64_MAX. High mask bits could match keys near INT64_MIN. Compact masks now clamp their guarded width to the representable domain, and explicit bitset and dense-prefix spans that cross the boundary are rejected. v34 regression tests checked the emitted compare widths at INT64_MAX and INT64_MAX-1 and both explicit-span paths, changing from exit 3 to 0.

223. **Release sync-commit reported failure after a successful single-file stamp** Commit `2b3abc70b`. When only --cli-targets-file was supplied, the final test for an absent --cli-parse-flags-file became the command exit status. A public sync-commit run previously wrote the requested hash but returned 1. Independent conditionals now return 0 after the same verified update.

224. **The agent-review authority diff failed v34 type checking.** Commit `69a80e6b9`. Handle empty input in the sorter and represent exhausted merge inputs explicitly when comparing function names and fingerprints. v34 previously rejected unhandled indexing failures in both operations. The production module now checks and a linked native executable of its existing diff regression exited 0.

225. **Formatter emitted invalid semicolons between control statements and dotted continuations** Commit `dd7e6c67d`. A conditional followed by a loop field mutation caused a bare semicolon to be emitted after the closing brace, and the formatter rejected its own output. Both printers now enclose a braced control expression when an explicit terminator is needed in dot-assignment mode. The native parser/formatter reproducer changed from reparse failure to exit 0 across two formatting passes.

226. **Unicode options lost their values or failed inside bundles** Commit `d7070d40e`. The parser searched for an equals sign by byte but sliced keys and values by codepoint, and advanced through short bundles by byte count. It now uses codepoint positions for both. Long --模式=雪 and bundled -é模=雪 controls verify both option matching and the intact value. Native args/table suite exit 1 before and 0 after; bundled help regressions also passed.

227. **Column means and standard deviations inherited intermediate overflow** Commit `6fab169a0`. Two samples of 1e308 had an infinite mean and variance despite their constant value. The population standard deviation of [-1e308,1e308] overflowed despite being representable. Compute squared deviations in power-of-two-scaled coordinates and rescale the mean separately when a sum overflows. Native dataframe suite exited 17 before and 0 after; the stats suite passed.

228. **Householder QR benchmark failed v34 compilation** Commit `8a74f2d75`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

229. **Cloth constraint solver benchmark failed v34 compilation** Commit `8767ced7e`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

230. **Ray-triangle BVH benchmark failed v34 compilation** Commit `8e4722192`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The native fixed workload matched the full C result, including its digest, with live-zero verification enabled.

231. **Stamping release metadata silently removed group and other read permissions** Commit `75e796076`. sync-version and both sync-commit variants renamed a 0600 mktemp file onto the source. A shared replacement helper now copies the original file mode before the atomic rename. A 0640 source became 0600 on the original version stamper. Current public command tests preserve 0640 for version, CLI target commit and full-driver commit sources.

232. **Foreign ABI manifests could contain invalid JSON control bytes** Commit `5c615e241`. The local serializer copied NUL, backspace, form feed, and other control bytes into JSON strings. Reused the shared RFC 8259 encoder for fields and parameter elements. The native test with four distinct controls returned 3 before the fix and 0 after.

233. **Run plan constructors accepted incompatible verified-only and pure-runtime modes.** Commit `994321bf4`. The CLI rejected this combination but both plan constructors returned a contradictory plan without a pure-runtime link step. Both now return the conflict and preserve same-named arguments after the option terminator. The native v34 regression changed from exit 1 to 0.

234. **Preserve consecutive tab stops during unexpand** Commit `449aa752e`. A single space reaching a stop immediately followed by a tab lost one complete tab advance. GNU unexpand emits two tabs in that case. The expanded native expand_tabs_tests suite exited 40 on v34 before the fix and 0 afterward.

235. **The release builder stamped invalid semantic versions** Commit `1cc7a1d5a`. The old tag pattern accepted leading zeros in core and numeric prerelease identifiers, and empty dotted identifiers. Source stamping and GitHub release-ref recognition now share the full identifier rules, preserving valid leading zeros in build metadata and alphanumeric prereleases. A public sync-version matrix of six valid and eight invalid versions passed after the change. The original accepted 01.2.3.

236. **CSV round trips dropped a leading U+FEFF from field data** Commit `87753ff46`. The default reader strips a document BOM, but minimal quoting let the writer place a literal field BOM at byte zero. The writer now quotes such a field only at the beginning of the document. A two-row test preserves both occurrences and verifies the second row remains minimally quoted. Native CSV suite exit 5 before, 0 after.

237. **An infinite value poisoned later full-weight moving averages** Commit `c8bc0b968`. At alpha=1 the old value should contribute nothing, but multiplying its infinity by zero yielded NaN across all subsequent outputs. Return the current observation directly at full weight and carry it across nulls. Native dataframe suite exited 5 before and 0 after.

238. **E8M0 literals retained arbitrary binary64 values** Commit `8a0c267af`. The literal parser returned binary64 encodings for all three E8M0 aliases. A typed literal of 3 kept the value 3 while run-time conversion gave 4. Compare exact decimal rationals against adjacent power-of-two midpoints and apply the run-time tie and saturation rules. The pinned v34 compiler ran tests/e8m0_literal_rounding.zed with exit 1 before the fix and exit 0 afterward, including neighboring decimals, negative zero, extreme exponents, and all three spellings.

239. **Validate empty UTF-8 slices at character boundaries** Commit `e9ec6cab6`. The checked slicing helper accepted empty ranges inside a multibyte scalar despite its documented boundary guarantee. Added a continuation-byte check and probes at the interior and end of é. Full v34 expand_tabs_tests exited 70 before the fix and 0 afterward.

240. **AArch64 and Wasm switch and membership emitters also wrapped signed key windows** Commit `78cdbfa15`. Both targets had the signed-key wrap verified in x64. All three now share the exact 64-bit span checks and clipped mask width. A v34 cross-target fixture changed from exit 1 to 0, checking ARM64 MOVZ and Wasm compare operands plus LUT, jump-table and hybrid failures. I also linked and executed the emitted x64 object and instantiated the emitted Wasm module in Node. Both returned 1, 0, 0 for INT64_MAX, INT64_MIN and INT64_MAX-1. ARM64 machine execution was not available.

241. **The patch interpreter reused the same symbol for distinct atoms** Commit `bfa85334b`. With module symbol 4294967295 present, the saturating allocator assigned that symbol to the overflow atom and every subsequent fresh VM atom. Reverse lookups then returned the last external atom even for earlier values. Private VM IDs now grow past the maximum existing module symbol. A native v34 regression with two distinct external atoms and a maximal module symbol exited 41 before and 0 after the change.

242. **Correct the fold fixture for double-width Japanese characters** Commit `f1c4e2834`. The four-column fixture expected seven display columns on its first line. Updated the oracle to break after 日本, then 語ab, then c. The entire native v34 line_wrap_tests suite changed from exit 3 to exit 0.

243. **Native string case conversion only transformed ASCII letters.** Commit `39ab8ce84`. The runtime now keeps its ASCII fast path and uses the existing Unicode 18 tables on non-ASCII input. This handles simple mappings, multi-scalar expansions and contextual lowercase sigma. Native v34 regression rt_unified_unicode_case_tests.zed failed on the old runtime exports and passed with the replacements through both the ABI and ordinary .upper()/.lower() calls, using strict and live-zero settings. The installed archive was left intact.

244. **Unicode case table probes blocked dependent native builds** Commit `d2b92be1a`. V34 reported E_UNHANDLED_FAILURE in lower_run_count and lowercase_with because the tuple lookup indices lacked a provable lower bound. Both loops now check the same named index against zero and the table length. The module checks and the complete native rolling Unicode test executable returned 0.

245. **Parentheses inside backtick commands changed when the REPL submitted input.** Commit `4fa5e6e8c`. The completeness scanner counted parentheses inside a backtick command as code. It now handles backticks with the existing single-line escape and interpolation rules. Native v34 submission, pending-input and matching outer-parenthesis controls changed from exit 1 to 0.

246. **The JavaScript baseline check ignored the lockfile’s module table.** Commit `b55dad08a`. It previously accepted duplicated, missing and changed module records. It now checks key uniqueness, count and the aggregate digest, matching the existing Zed gate. Five CLI cases passed after the fix, including the unmodified lockfile. Source-to-record verification for pre-existing stale entries remains open.

247. **Relative change overflowed for opposite extreme observations** Commit `f6ebc261e`. Changing from −1e308 to +1e308 produced negative infinity instead of −2 because the intermediate difference overflowed. Use the ratio form when the difference is nonfinite. Native dataframe suite exited 5 before and 0 after.

248. **Three diagnostic suites could not check their expected results under v34** Commit `35aefa7ae`. Source-window, ANSI-rendering and verified-fix-plan tests accessed byte offsets and nested arrays without proving both bounds, so checking stopped with E_UNHANDLED_FAILURE. The tests now check lookup outcomes and array lengths, and the ANSI helper bounds its scan. All three files pass v34 check. The native parity and Issue 19 executables returned 0.

249. **CUDA and SPIR-V returned different incorrect atoms for integer overflow** Commit `1bf675b97`. For signed minimum divided by minus one, CUDA returned unassigned atom 0 and SPIR-V returned the division-by-zero atom. Both emitters now use the configured integer-overflow atom for checked addition, subtraction, negation, multiplication and division overflow. On an RTX 3050 and on Vulkan Lavapipe the v34-generated test programs went from different payloads (0 versus 1) to the expected payload 2, with exit status 1 correctly reporting the device fault.

250. **Preserve a first field beginning with U+FEFF in three CSV/TSV encoders** Commit `67bc41cc2`. A decoder interpreted a leading data marker as the optional document marker. The string writers now quote the affected first field and the byte writer emits a document marker before such raw field bytes. Native v34 format, text, and binary regression drivers failed with exits 1, 6, and 32 before the fixes and all passed afterward, including strict TSV, escaped TSV, and quoted CSV.

251. **Preserve exact paragraph layout costs** Commit `77ee94670`. The optimizer and public cost evaluator silently clamped valid cubic penalties at 10^15. Seed each suffix optimum from its first legal line break and retain full integer costs. The 100001-column slack regression checked the exact cube through both public entry points. The full v34 fixture exited 4 before the fix and 0 afterward.

252. **Formatting adjacent conditionals before a dotted mutation changed their parse** Commit `395a7d176`. The parser treats a direct loop field mutation as a fresh statement. The formatter classified the dot as a continuation and introduced parentheses that could attach to an earlier conditional. Mirrored the parser rule for direct mutable method receivers. A v34 native driver now formats all five previously failing stage1 source files with AST and comment verification enabled.

253. **PyPI prereleases generated wheel filenames the Python packaging parser rejects** Commit `548ba7747`. Both wheel tools accepted names like zedpl-1.2.3-rc.1-py3-none-win_amd64.whl. Python interpreted rc.1 as an invalid build number. Wheel construction and verification now share a PEP 440 version conversion, including metadata and directory names; changelog URLs retain the upstream tag. Release gates reuse the wheel verifier for the expected set, binary modes, plugins, stdlib and RECORD. All six v1.2.3-rc.1 wheels now pass the Python packaging filename parser, match metadata 1.2.3rc1, and preserve the changelog URL. Stable zero-source wheel fixtures also pass. No registry publication was performed.

254. **CSV rebuilt multibyte fields one codepoint at a time** Commit `2d2a7fad3`. A field in a non-ASCII document was decoded by appending each codepoint to an ever-growing string. The parser and writer can extract the already validated UTF-8 byte span directly because their separators are ASCII. A native round trip of a 24,576-codepoint field took median user CPU 990 ms before and 1.05 ms after across five runs. A 4,096-field ASCII control measured 121 ms in both builds. The full CSV suite passed.

255. **Out-of-domain interval endpoints were accepted by all three machine emitters** Commit `684aa5fac`. The x64, AArch64 and Wasm interval validators checked ordering and disjointness but accepted Zed integers outside the 64-bit operand domain. Serialized bounds could no longer represent the source interval. The three emitters share one check for representability, ordering, gaps and the existing pair limit. The v34 regression exited 2 before and 0 after, testing both invalid extremes and the full valid signed interval.

256. **Low sampling temperatures erased finite logit rankings** Commit `6563f0e1c`. At temperature 0.25, distinct large finite logits both overflowed before softmax and became tied. Center finite logits before amplification; follow-up commit 623e5a4aa preserves already-infinite winners without manufacturing ties from finite neighbors. Native sampler regression exited 1 before centering and 3 before the infinite-winner case was handled, then 0 with both fixes.

257. **Rank-48 fast matrix multiplication benchmark failed v34 compilation** Commit `0b86f024c`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

258. **CLI isolation import graph construction failed v34 type checking.** Commit `3d9f3b158`. Read line and import delimiters using total byte lookups to keep index failure out of inferred subsystem types. v34 changed from E_TYPE_MISMATCH to a successful build. A native fixture verified two edges including a braced import at EOF. The larger CLI suite builds but returns 2 in its separate host flag test.

259. **Reject trailing input after a single CSV record** Commit `e0215e39b`. parse_csv_record returned a successful first row and silently discarded all following input. It now reports the exact starting location of the second record via multiple_records. A quoted multiline single-record regression with trailing data changed the v34 native runner from exit 2 to 0.

260. **Three cycle and capability resolution suites failed to build** Commit `bc9fe26d1`. Nested cycle access and fixture array replacement could propagate an out-of-bounds result. Fail the relevant assertion when a fixture index is missing. All three previously rejected modules now execute all six exported tests successfully in one v34 native harness.

261. **Integer literal match arms always missed fixed-width values** Commit `b234ac454`. Ranged integers and bytes fell through every numeric match arm. Two-word integer matches failed to compile. Check the literal against the actual carrier and compare both words for 128-bit scrutinees. With the patched compiler built by v34, the ranged GGUF layout fixture, Bytes.get pattern, u64 and u128 cases returned 0. A checksum formatting fixture changed from digits=ffff word=ffffffff to digits=01af word=07ff3ca0.

262. **Or-patterns rejected list element and tail bindings** Commit `0c73e98a0`. The dispatch that chooses the binding join path omitted lists. Reuse the binding collector shared with the binder so each list alternative extracts its own values. v34 rejected the test source with E_UNSUPPORTED_OR_PATTERN. Compiling the same list and tail alternatives through the patched compiler produced a native program that returned 0.

263. **Measure formatted paragraphs using display columns** Commit `37d774343`. The layout optimizer, independent break evaluator, and maximum width report counted Unicode scalars. Double-width words crossed the margin and a zero-width combining mark could force an extra line. Shared column tracking now measures the same width as folding. Both Unicode layouts pass in the full v34 suite, previously exit 4.

264. **CSV table parsing compared every pair of column names** Commit `04cc979fa`. Header validation used a nested linear search for each column. A seen-name set now identifies the same first duplicate in input order. On 4,096 distinct column names the sealed v34 native parser took median user CPU 119 ms before and 7.47 ms after across seven runs. Full CSV suite passed.

265. **GGX path tracer failed before generating its benchmark report** Commit `d784ef667`. Explicit serialization of fixed-width output parameters repairs the v34 build. Native verification still found two unresolved correctness failures: narrow-integer material matching changes the image, and even with equivalent material comparisons the primitive-test count varies across runs while C returns 222329. The image checksum in that diagnostic copy exactly matches C (12309e7479b882de). This benchmark does not yet establish C/Zed parity.

266. **Apply Porter suffixes at UTF-8 byte boundaries** Commit `20ddee01a`. The suffix length and offset were measured in bytes then passed to a scalar-indexed string slice. English suffixes on multibyte roots could remain unchanged or be replaced at the wrong position. Two native porter2_stem vectors for cafés and caféing now reduce to café. The complete stemmer driver changed from exit 4 to 0.

267. **Sparse switch emitters accepted keys that cannot be machine operands** Commit `9efd50467`. The native binary-search emitters truncated out-of-domain Zed integers and the Wasm emitter could serialize an invalid i64 literal. The six binary-search and equality-scan entry points now check representability. Ordered binary search still requires increasing keys; direct scans preserve first-match semantics for duplicates. The v34 cross-target regression exited 3 before and 0 after.

268. **Heap diagnostic formatting discarded an inferred runtime failure.** Commit `73b0ca364`. The formatter now matches success and failure explicitly while updating its work stack. The baseline checker rejected format_word_diag_bytes; native v34 keypath_diag_bytes_tests.zed verifies both byte and text output for a signed integer.

269. **Prefixed unit spellings lost non-ASCII capitalized names** Commit `052acad4e`. The unit registry used a partial hand-written uppercase map. Words starting with č or Deseret 𐐨 retained their lowercase initials. Prefix generation now reuses the shared Unicode uppercase table for non-ASCII heads and preserves the rest of each word. A native probe covering both characters and prior å/ß behavior changed from failure to 0, and both existing unit-prefix test functions passed using the sealed v34 compiler and paired archive.

270. **Preserve a single empty field in standalone CSV records** Commit `64baf5e6b`. encode_csv_record emitted an empty wire string for both [] and [""]. The standalone writer now quotes a single empty field so the standalone reader distinguishes their arities. Regression driver v34 exit 2 before and 0 after.

271. **Canonical flat-map iteration failed to compile in its merge sort.** Commit `7344961b9`. The sort now merges ascending runs with independently checked cursors and appends the remaining tail. The original element accesses triggered an unhandled bounds failure at check time. The existing sorted-entries and invariant tests passed natively through flat_map_sorted_native_tests.zed.

272. **The Unix installer replaced active tools with a mixed-version release** Commit `02a490edc`. Every staged binary only had to return success from --version. A correctly checksummed v1.0.0 fixture containing zedi 0.9.9 replaced the existing installation. Preflight now compares each staged banner version with the requested release before backup or swap. The original accepted the fixture; the fix rejected it and preserved the prior executable. A matching bundle installed successfully and the distribution script parity check passed.

273. **Repair byte-exact od fixtures** Commit `f9ee3e0c2`. Formatting had already gained GNU-compatible final newlines, aligned stacked formats, and four-byte unsized types. The old fixture rejected those results. Compared decimal/hex/no-address stacked -t output against GNU od, updated expected bytes and unsized-o tag, and ran all v34 fixture groups (exit 10 before, 0 after).

274. **Winograd workload lacked a declared scaling pair** Commit `ef6316112`. After fixed-width literal matching was repaired in b234ac454, the rebuilt compiler passed the unchanged Winograd benchmark at workload sizes 1 and 8. Both native outputs compared byte-for-byte against their C reference, including the digest. Declare the verified workload pair so it participates in PMU scaling checks.

275. **Closing ZIR call guards failed to compile on v34.** Commit `69caab84f`. close_zir_pre_guards calculated a reverse index into an array of guard tuples, then supplied zero region/value identifiers as a fallback. v34 still reported unhandled #outOfBounds in the tuple destructure. Consume the worklist with pop under its nonempty guard. The native guard-and-close test passed, including empty and nested guards.

276. **Keep quoted empty TOML tables distinct from the document root** Commit `4df983942`. An empty string represented both the root and an explicitly empty table name. Parsing a root key and the same key under the empty quoted table incorrectly produced a duplicate-key error. The parser now tracks the qualified section prefix. The format driver changed from exit 1 to 0.

277. **Staged npm publication overwrote the user’s npm configuration** Commit `ccd80a781`. The token-based publisher truncated ~/.npmrc before staging. It now copies existing settings into a private temporary npm configuration, appends the environment-variable reference and cleans it up on exit. An isolated fake registry CLI reproduced the overwrite with real platform and CLI tarballs. With the fix it found the auth setting, staged both packages and left the original configuration byte-identical. The publication dry-run regression also passed.

278. **Control-continuation warnings missed carriage-return line endings** Commit `e41264be7`. The lexer recognizes both CR and LF, while the warning recognized only LF, including inside line and block comments. Reused the lexer line-break predicate and added repair/reparse cases for a bare CR and both comment forms. Native v34 regression returned 4 before and 0 after.

279. **Hermite constructors returned splines with infinite tangents** Commit `d475310e1`. Two finite neighboring knots separated by the least subnormal produced an infinite slope from a unit change in value. Natural, clamped and Catmull–Rom constructors now validate computed tangents before publishing a spline. Native spline suite exited 7 before and 0 after.

280. **Repository gates ran binaries compiled from another worktree** Commit `1b6ee9f0c`. The launcher cached gate executables by basename in one shared temporary directory. A recent build from one checkout could therefore pass the timestamp checks in another. The cache path now includes the canonical source worktree path. Exercised the normal --zero-python entry point with two distinct checkout fixtures compiled with v34 and its paired runtime. The original returned 3 for both repositories, while the fix returned the expected 3 and 4.

281. **Reject unordered permutations before Kasai LCP construction** Commit `f3c1ec18b`. The public constructor accepted an arbitrary permutation whose order violates the Kasai reuse invariant. Validate adjacent first bytes and successor ranks in linear time. The v34 suffix_array_lcp_tests suite exited 5 on a swapped same-prefix pair before the fix and 0 afterward. An independent enumeration of all 50,363 binary strings and permutations through length six agreed with direct suffix sorting.

282. **Preserve ZIR facts when refining integer intervals** Commit `2f3a770c5`. Integer interval propagation discarded congruences and finite sets, made unreachable edges reachable, and reported identical refinements as changes. Preserve independent domain fields, keep bottom intact and compare the updated interval. The native v34 regression changed from exit 1 to 0. The existing intersection and primitive-tightening tests also passed.

283. **Declared map and set key types accepted dense float arrays** Commit `0f3993fc8`. The type resolver skipped the element of @dense arrays when checking key types, although value lowering already rejected keys that may contain NaN. The sealed compiler accepted a function with a Map(@dense [f32], int) parameter. The v34-hosted resolver regression returned 0 after the fix for dense f32 map keys, dense f16 set elements, integer keys, and float map values.

284. **Preserve XML whitespace during serialization** Commit `b289f040f`. Literal tab, carriage return, and line feed attribute values became spaces when read by an XML processor, and text carriage returns became line feeds. Emit numeric references for the affected characters. Python ElementTree confirmed the interoperability case and the paired v34 XML suite changed from exit 3 to 0.

285. **Hermite batch evaluation bypassed the scalar segment checks** Commit `ae9044ffa`. Public spline structs with valid array sizes but a NaN tangent yielded successful NaN outputs in the batched value, derivative and integral calls. Validate segment invariants before traversing the spline. Native spline suite exited 7 before and 0 afterward.

286. **The PEG seal regression suite could not run under v34** Commit `29bd3eda7`. Unchecked nested rule and SCC array accesses, and layer comparisons that propagated missing values, prevented compiling the suite. Check the rule lookup, match layer values, and compare expected SCC and layer vectors directly. All six native test groups passed after the change.

287. **Repository gates reused stale code after an imported module changed** Commit `b2cbf3b1d`. The launcher checked the entry source timestamp and, for one gate, one named import. It now checks source files, manifests and source directories under zed before reuse, excluding generated build caches. Running the public --zero-python command twice in one isolated v34 fixture, changing only an imported helper, previously returned 3 both times; it now returns the updated 4. The two-worktree regression remained green. Edits to unrelated Zed sources can conservatively trigger a rebuild.

288. **Range-check the exact result of checked ISO date addition and subtraction** Commit `be5149ce2`. The signed helpers allowed an out-of-range left operand through when adding zero, and subtraction rejected an in-range result when its right operand fell below the symmetric range. They now test the computed arbitrary-precision result against the documented bounds. The native v34 regression returned 95 before and 0 after, including the existing 400-year calendar suite.

289. **The flagship table query and its regression suites failed to compile on v34.** Commit `fa87a08b7`. Validate the operator range after tuple destructuring, where v34 loses the existing refinement. Use the string contains primitive instead of a manual fallible byte scan in the bundled assertions. Both flagship table regression binaries built with the paired runtime and exited 0.

290. **Documentation links could not compile for fallback page URLs** Commit `ab61acab7`. The backwards URI scan indexed bytes without proving the upper bound. The end-to-end test also redeclared its result six times and lost its span-length check through a Boolean alias. The native module and regression now build; the existing v34 executable covering resolution, hover, generated HTML and fallback behavior returned 0.

291. **Manifest validation accepted a closing brace for an open array.** Commit `28197dd77`. The validator counted nesting depth and accepted a mismatched closing delimiter, including across lines. Carrying the expected closers preserves quoted braces and enforces the matching type. The v34 native regression returned 1 before the fix and 0 afterward for single-line and nested multiline mismatches and a valid quoted control.

292. **Full corpus runner skipped all multi-file program goldens** Commit `5b4085998`. The --all-run loop discovered fewer programs than the checker and silently skipped missing fixture pairs. A paired-v34 run accepted intentionally wrong output for the real stats package. The runner now executes the same program list that passed checking, maps package entry points to their fixtures, and fails on a missing input or output. A regression with the real word-count and stats programs verifies correct output, mismatched package output and missing package output.

293. **The VFS DEFLATE reader could not compile with its declared error outcomes.** Commit `adce0187d`. Bit input and Huffman decoding produce #decompressFailed. Declaring and matching that result directly preserves the distinct errors from output budgeting. The aligned u16 reader now requests 16 bits from the little-endian reader. v34 previously rejected the module; native deflate_native_stream_tests.zed now decodes an independently generated raw zlib stream to banana.

294. **Two user-grammar test suites failed to compile on optional values and diagnostic array accesses** Commit `42a285297`. Replaced partial lookups with whole-list comparisons for singleton diagnostics and used pattern tests for optional stack and layout results. All nine exported binary parser, serializer, and grammar verification tests now execute successfully under v34.

295. **Reject unrepresentable unary i64 interval endpoints** Commit `6dcefd7e3`. The IR range query advertised 9223372036854775808 as a signed 64-bit endpoint for abs and neg of an interval including INT64_MIN. Return the unknown interval in that case. An existing builder-based regression extended with both operations failed before and passed after under native v34.

296. **Verify each rollback union-find component cardinality** Commit `e33c11073`. Two different roots could exchange recorded sizes and pass the invariant verifier while public size queries returned the wrong values. Accumulate membership counts by roots already traversed and compare each root individually. Native disjoint_set_rollback_tests exited 1 before the fix and 0 afterward.

297. **Hermite derivatives overflowed or underflowed their knot spacing** Commit `87c4c3772`. Squaring or cubing the span in a denominator made the derivative of a flat short segment NaN and the finite curvature of a long segment zero. Divide by each span factor in turn. The native spline suite exited 2 before and 0 afterward.

298. **Avoid reconstructing XML tokens codepoint by codepoint** Commit `ca1323ce9`. The byte-slice helper decoded individual scalar values into an intermediate array and re-encoded them even though the tokenizer already tracks UTF-8 boundaries. A 24,576-codepoint mixed-script token preserved its full content and median v34 native user CPU fell from 4.79 ms to 0.94 ms across five runs. The complete XML suite passed.

299. **Typechecker corpus could not infer its symbol fold accumulator** Commit `e1277032f`. A bare #none seed inferred a singleton type, so the compiler rejected the callback that adds declarations and collisions. Give the initial value the full SymEntry union type. The package now emits and links with v34, and its diagnostics and report match the shipped golden byte-for-byte with live-zero verification.

300. **Memo DAG traversal indexed its stack without a checker-visible bound.** Commit `909de31eb`. A single nonempty pop replaces a separate top-index read and prefix slice. The module now type-checks and the native memo_dag_traversal_tests.zed confirms identical keys for shared versus separately stored equal child values.

301. **A multiline dependency table created a dependency named path.** Commit `7195deee7`. Manifest validation accepted the table, but resolution parsed its field assignment as a new package and lost the declared name. Assemble each complete logical value before extracting the dependency root. A v34 native test returned 1 before and 0 after with a commented multiline table and an adjacent scalar dependency.

302. **Reject unaligned AArch64 branch destinations even through a veneer** Commit `18a0280ea`. A direct branch accepted equally misaligned instruction and target addresses because only the displacement was checked. Veneers also accepted a misaligned final destination. Check instruction virtual addresses for all ARM64 instruction fixups and check the veneer destination before generating its indirect branch. Unaligned absolute data pointers remain supported. The direct relocation and veneer suites both failed before the fix (combined exit 3) and passed under v34 (exit 0).

303. **Handle both exact Unix nanosecond endpoints** Commit `f6c18d10c`. Two timestamp modules checked whole seconds before applying the fractional part, rejecting representable instants near the signed 64-bit boundaries. Both now check the final nanosecond value and the inverse time API rejects inputs outside its declared int64 domain. Native v34 time and parse regression suites changed from exits 42 and 1 to 0, exercising the minimum, maximum and their out-of-range neighbors.

304. **Diagnostics and code actions reported locations on the wrong line after a bare carriage return.** Commit `b9ec64d29`. Three byte-to-position implementations discarded carriage returns and disagreed with the document index. Share one UTF-16 conversion for diagnostics, edits and the standalone server. The v34 native fixture returned 1 before and 0 after, checking bare CR, the midpoint and end of CRLF, and a supplementary-plane character.

305. **Verify each ordinary union-find component cardinality** Commit `c99f712e8`. The independent collections union-find verifier accepted two two-member groups whose stored sizes were one and three. Check each cardinality after validating and flattening the forest. Native disjoint_set_uf_tests exited 4 before the fix and 0 afterward.

306. **Chess retrograde endgame tablebase benchmark failed v34 compilation** Commit `82b7da36d`. Its bounded integer parameters or counters used unsupported direct string interpolation. Explicit numeric serialization restores the build. The paired v34 binary matched the full C result at both declared workload sizes, with live-zero verification enabled.

307. **npm retained previous release binaries when rebuilding a package directory** Commit `43150a4f3`. Two public builder invocations staged v1 with zedc-cross then v2 without it. Previously the v2 package contained the v1 binary. The builder now stages the seven packages afresh, verifies ownership of existing output directories, and replaces their contents. The two-version regression and zero-source release suite passed.

308. **Normalize XML source whitespace without changing reader offsets** Commit `72152d163`. The reader returned literal CR and CRLF in text, CDATA, comments, and processing instructions, and literal tab/newline values in attributes. Normalize literal source segments before reference expansion while retaining byte offsets into the source. Expat supplied independent expected values for each event. The full v34 native suite changed from exit 10 to 0.

309. **Accept the most negative signed nanosecond duration** Commit `77f0e3b79`. Fixed duration conversion bounded the magnitude before applying the sign. It rejected −9223372036854775808, whose positive magnitude lies one above INT64_MAX. It now checks the signed result, with tests for both valid limits and their immediate invalid neighbors. Native v34 parse driver changed from 1 to 0.

310. **The od parity module could not compile its attached-argument decoder.** Commit `f3c78f55a`. Decode one UTF-8 byte slice instead of building one string per byte with a fallible subscript. The v34 closure check that failed before now succeeds, and the complete od formatting/CLI regression binary exited 0.

311. **Keep linker import order independent of import ID magnitude** Commit `c6c2aaa68`. At import ID 1,048,576 a live import of library zero and import zero of library one had equal sort keys. The linker could group IAT or GOT symbols under the wrong library. Sorting only by library uses the existing stable argsort to preserve increasing ID within each library. A native v34 regression at the exact collision returned 1 before and 0 after.

312. **Global gradient clipping erased a representable update** Commit `4f1e1758c`. Clipping a gradient of 1e308 to a norm of 1e-100 yielded zero because the shared scale underflowed before multiplication. Normalize each component first for subnormal scale factors in both the clipping API and AdamW updates. The native optimizer suite exited 5 before and 0 afterward.

313. **Elaboration stored narrow decimal literals at binary64 precision.** Commit `1c59bd1f9`. The kernel expression and pattern emitters discarded the declared precision after parsing the stem as f64. Use the checker’s exact single-rounding parser before widening f16, bf16 and f32 literals. Native literal_precision_tests.zed changed from exit 1 to exit 0 for all three formats using decimals just above midpoints, including a negative bf16.

314. **SPIR-V validation rejected valid exports from large objects** Commit `228778c89`. An assembled object with 9,001 exported symbols reproduced false symbol-not-found for the first symbol. The resolver now directs the symbol table into grep without a pipefail/SIGPIPE race. The real nm extraction and resolver returned the expected export on the same object.

315. **Zero-shim hygiene regression failed before reaching its checks** Commit `6604be8e7`. Nested loops referred to found and dups as ordinary variables instead of loop fields. Qualifying those updates and reads fixed E_SYN_UNDOTTED_FIELD_REF. The complete test executable compiled and ran with paired v34, returning zero with live-zero verification enabled.

316. **Import line-number calculation repeatedly scanned the source prefix** Commit `fc8ffd29d`. Every import scanned from byte zero to its declaration to report a source line. On 1,000 equally spaced declarations this repeats work over roughly 170 million bytes in a 340 KB source. Carry the previous offset and line forward; ordered imports now visit each prefix byte once. A pinned v34 regression verified all 400 line numbers across repeated LF, CRLF, and bare-CR separators.

317. **Skip initial UTF-8 signatures in XML event streams** Commit `8fb982c73`. A UTF-8 document signature was returned as a text event before the root element. Skip its three bytes on reader construction, preserving interior U+FEFF as content. ElementTree confirmed the expected event data and the v34 native suite changed from exit 11 to 0.

318. **Keypath traversal discarded collection index failures.** Commit `a671707f1`. A separately decremented reverse cursor left #outOfBounds unhandled on both map and set entries. Removing entries from the nonempty tail preserves reverse push order and restores v34 checking. The existing collection-and-range regression passes through a native test entry point.

319. **LSP symbol lookup returned offsets inside UTF-8 characters** Commit `c673301c5`. The scalar column conversion stopped after the leading byte of a multibyte scalar, and out-of-range columns mapped to the end of the line. The new native test checks offsets after é and 🌿 on the second line, resolves x::ref immediately afterward, and rejects a cursor beyond the line. The pinned v34 build exited 1 before the fix and 0 afterward.

320. **Switch lookup optimization hoisted unrelated reference-count operations** Commit `52f7d38b9`. The table builder compared only the number of retain/release operations across arms and then emitted the default arm operations for all keys. Compare the ordered operations and their operands. The targeted v34 native regression changed from exit 1 to 0; identical nonempty prefixes and suffixes remain eligible.

321. **Check civil day limits after applying the Unix epoch shift** Commit `1a9e444e6`. Converting the civil date of the last representable Unix day back to days incorrectly returned overflow. The pre-shift absolute era count exceeded the limit while the final epoch-relative day was representable. Native 400-year-calendar driver changed from exit 3 to 0, verifying INT64_MAX days and rejecting the following day.

322. **OCI builds rejected canonical zero-source libraries** Commit `aa7c6c433`. Ran the exact Dockerfile staging RUN shell under /bin/sh with temporary path prefixes. Originally a valid payload without src failed; the corrected command passes full and zero-source layouts, preserves mtime_src_epoch=0, and rejects both incompatible source-directory/mode pairs. No container build was required to test this command.

323. **The Lean header scanner could not compile its keyword boundary checks.** Commit `d33eee5e1`. Use total byte lookups for the neighbors of let and letI, representing a missing neighbor as a non-word byte. v34 changed from E_UNHANDLED_FAILURE to a clean check; a native public scanner test confirmed correct assignment offsets for both let and outlet.

324. **The native compiler closure demo omitted its filesystem and host capabilities.** Commit `4508170ce`. v34 rejected fileExists with E_PORT_CAP. The entry point now declares the filesystem, console, environment and clock effects used throughout its end-to-end probe. The v34 native executable passed argv, environment, filesystem, math and clock checks in a fresh temporary directory.

325. **Formatting a chain of independent control statements could turn it into a call** Commit `44dc649e7`. When a later conditional had to be parenthesized, the preceding bare conditional could consume that opening parenthesis. Both printers now calculate control statement terminators in a single backward pass. A native two-conditional case followed by unary minus failed its structural formatting check before and passes two formatting passes after the fix.

326. **An oversized cache GC limit wrapped to zero.** Commit `6b787960a`. The cache command accepted --max-bytes 18446744073709551616 as zero, and the shared signed and unsigned parsers also wrapped values outside their result type. Use one checked decimal parser and handle the full signed range. The native v34 fixture returned 1 before and 0 after, including the signed minimum, maximum, one-past-bound values and cache CLI status 2 for the invalid limit.

327. **AdamW warmup overflowed for finite base learning rates** Commit `5a03a4474`. A four-step warmup at 1e308 returned infinity instead of 5e307 at step one and 1e308 at step three. Multiply the base by the bounded warmup fraction. The native v34 AdamW suite exited 4 before the fix and 0 afterward.

328. **Include the time of day before range-checking Unix seconds** Commit `a6ca08e55`. The earliest representable UTC instant occurs partway through a day whose midnight is outside the supported symmetric range. The converter rejected the entire day before adding the time. The new regression round-trips that instant and changed the native v34 suite exit from 43 to 0.

329. **A built-in name collision disabled core scaling regressions** Commit `d18fe2400`. The local gcd helper and the language built-in made the recursive call ambiguous. Naming the local Euclidean routine explicitly preserves the intended workload. Paired v34 now builds and its native runner returned the expected nine successful checks.

330. **COPR failed to build zero-source RPMs** Commit `250a6d6b9`. rpmbuild -bb failed in %install for the canonical layout without src. The spec now recognizes tier_mode, preserves the zero source epoch, and validates source presence. Built real full and zero-source RPMs from local mock release archives; both mismatched mode/directory controls were rejected.

331. **The directory mount discarded failures when unpacking scan results.** Commit `362565404`. v34 rejected ordinary directory mounting with E_UNHANDLED_FAILURE on #ioError. Typed match arms propagate errors from adding a child, scanning a directory, and opening a file descriptor. The native regression mounts a single file with its correct size and observes #budgetExceeded when the entry budget is zero.

332. **Honor the unused Zstandard frame-header bit** Commit `0a7fc199f`. The decoder rejected bit 4 together with the reserved bit 3. RFC 8878 section 3.1.1.1.1.3 requires decoders to ignore bit 4. A raw five-byte frame decoded to hello with the installed zstd command. The same native v34 fixture changed the Zed suite from exit 5 to 0. [RFC 8878](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.1.3)

333. **Fixed-width cast dispatch intercepted the Unicode char32 constructor.** Commit `7b0e53364`. v34 rejected a #invalid arm on char32(int) as unreachable (it inferred u32) and refused char32("é") because the argument was a string. Reserve char32(...) for the existing Unicode lowering while retaining the type name. The native char32_constructor_dispatch_tests.zed fixture passed for integer and string operands through both dispatch functions. A rebuilt-driver test of the full corpus is still pending.

334. **COPR prerelease version fields produced unparseable RPM specs** Commit `06823bff1`. The rendered v1.2.3-rc.1 spec failed rpmspec with illegal character in Version. Render RPM prerelease versions with a tilde and normalize identifier hyphens while keeping literal upstream archive URLs and directory names. rpmspec parsed stable, RC, and prerelease-plus-build fixtures and returned the expected package versions.

335. **Large finite gradients failed AdamW updates with representable moments** Commit `4ed02ab83`. With gradients ±2e155 and beta2 just below one, squaring the gradients overflowed before multiplication by the second-moment weight. The unweighted bias-corrected variance also overflowed before a representable square root. Weight before squaring and take the ratio of square roots for overflowing corrected variance. The sealed v34 suite exited 2 before the fix and 0 afterward, with the expected signed parameter updates and second moment.

336. **Accept explicit zero Zstandard dictionary identifiers** Commit `3c8765f11`. The frame reader rejected every dictionary ID field, including the 1-, 2-, and 4-byte encodings of zero. Decode dictionary-free frames with each encoding, while preserving the unsupported-dictionary error for nonzero IDs. The reference zstd CLI decoded all three five-byte fixtures. Paired v34 native suite changed from exit 3 to 0.

337. **Persistent B-tree bulk load and right-biased merge discarded out-of-bounds failures.** Commit `90e6a5238`. Guard both cursor bounds before unpacking each key/value entry and copy the appropriate suffix after one cursor finishes. v34 reported E_UNHANDLED_FAILURE before the change. Both existing native suites for asymmetric splits, bulk load, range scan and merge pass.

338. **The coverage JSON schema reader failed to compile on v34.** Commit `4082514c8`. Check the full-document cursor in the JSON parser and use total reverse object lookups. The old schema reader lost the cursor refinement across the module boundary and propagated a possible index failure. The updated public parser accepts an empty data array with trailing whitespace and rejects extra content in a native executable.

339. **Document symbol lookup disagreed with LSP line boundaries on CR and CRLF** Commit `150ab4d61`. Symbol extraction and its byte offset calculation each implemented different LF-only line splitting. Sharing LSP framing line bounds excludes the carriage return from CRLF columns and finds symbols after standalone CR. The pinned v34 native regression exited 7 before the change and 0 after.

340. **Large projection indices could substitute a different field or tuple element** Commit `a8b121bdd`. Packed CSE keys for different bases overlapped when an index crossed the positional stride. Both optimizer implementations now assign disjoint keys outside the compact range. The dedicated native v34 projection check changed from exit 1 to 0. The pure kernel suite also covers its smaller stride.

341. **Canonical formatting rebuilt its entire offset array for every punned argument** Commit `e966025d5`. The default comment verifier insertion-sorted its byte offsets, repeatedly allocating and copying the prefix. Both formatter entry points now reuse native integer array sorting. On 9,000 descending offsets, three v34 native runs gave median wall time 1.59 s before and 0.0058 s after, including process startup. The benchmark checked both output order and original-array preservation; ordering coverage also checks duplicates.

342. **Build artifact extraction accepted trailing junk after a JSON object.** Commit `30bc1de69`. Use the whole-document parser for machine-readable artifact lines. An otherwise valid executable record followed by extra tokens is now ignored, while trailing whitespace is accepted. The v34 native regression changed from exit 1 to 0.

343. **The standalone language server reported missing imports from unopened dependencies.** Commit `7352e6196`. The host loaded only the current document's direct imports. Walk the reachable imports once per URI and retain open editor overlays. On identical live initialize/didOpen/diagnostic messages for a three-module workspace, the prior v34-built host returned missing module c imported from b, and the fixed host returned an empty diagnostic list.

344. **Restore compilation of the typed CLIF lookup emitter** Commit `ec562c8e9`. A discarded bidirectional map lookup raised an unhandled #notFound during v34 compilation. Eliminate the unused lookup and map. The new native regression imports the real emitter, generates a scalar table and verifies its register, rodata and instructions.

345. **Affine unit identity conversions lost small Celsius and Fahrenheit readings** Commit `e541ea976`. The units regression now requires 1e-20 Celsius and -1e-20 Fahrenheit to round-trip exactly to their own units. Combining the source and destination offsets first removes cancellation and permits equal offsets to take the linear path. The sealed v34 units suite changed from exit 30 to 0, and the independent coreutils units suite passed.

346. **Generate unwind codes for the actual Windows ARM64 stack frame** Commit `ca74fd7dd`. The simple PE linker forced every frame through the stack-probing-call encoder and discarded the frame-pointer flag. Leaf functions restored a frame register they never saved; the Windows demo had unwind instructions for calls absent from its prologue. Encode the optional saved FP/LR pair, frame allocation and shared epilogue precisely. A paired-v34 native regression went from exit 7 to 0, and the PE unwind validation suite passed. LLVM assembled independent small, medium and large frame records matching the new regression bytes; llvm-readobj decoded both unwind records in a v34-generated Windows demo. The broader cross-target suite currently stops in the separate zedc_full.target_emit plan_parallel_copies checker diagnostic.

347. **Mock-store replay tests used the wrong read failure arity.** Commit `ab5bbc3c0`. A store get returns #err(faults, error) while commit returns three fields. The old three-field get arm was unreachable and rejected by v34. The native suite now asserts injected commit/read failures, missing and existing keys, and all seven mock replay checks.

348. **Remove redundant B+ tree node-copy loops** Commit `12ff0fcba`. Splits, borrows, and merges traversed bounded arrays in custom element-copy loops. Use native array slicing and concatenation. The v34 object for an 8,192-key build/delete workload decreased from 195,448 to 176,280 bytes. Five alternating native runs had median user CPU of 158 and 154 ms respectively. The full snapshot and invariant suite passed.

349. **Reactive differential probes still used the previous memo API.** Commit `d5b1c4ca7`. The smoke probe omitted the ordered input vector on both memo operations, and the engine suite unpacked unresolved wave errors. Updated both callers, asserted a miss with different inputs, and matched successful wave tuples explicitly. The evaluator and the ten-field incremental-wave probe passed natively under v34.

350. **Avoid repeatedly copying escaped INI and dotenv values** Commit `daf51c639`. The quoted-value parser appended each escape and newline to the entire decoded prefix. It now retains fragments and joins once at the closing quote. Three-run medians for an ordinary 32,000-escape native v34 parse and exact-content check were 5.16 s before and 0.0325 s after on this shared host. The native INI/dotenv suite also passes with a 2,048-escape assertion.

351. **Descent checking skipped callables inside indexed keys and bounds** Commit `890e443a9`. Top-level and statement indexed definitions exposed only their right-hand side to callable discovery. Both now reuse the indexed-expression visitor for key, boundary key, boundary value and body. A pinned v34 native regression exited 1 before the fix and 0 after it, covering both syntactic forms.

352. **Primitive scalar type annotations silently discarded type arguments** Commit `f967e7d79`. The sealed compiler accepted int(bool) on a function parameter. The resolver now diagnoses type arguments on non-generic scalar types, preserving pointer and container applications, named generic definitions and parameterized decimal aliases. Native resolver regression returned 0 for int, bool, f64, Ptr and Set cases; the final resolver passed v34 check.

353. **The x86-64/AArch64 parallel copy planner failed v34 checking** Commit `6a04d2f9f`. The planner indexed pending moves with an index found by a nested loop, but only restated its lower bound. The sealed compiler rejected target_emit.zed and transitive users with E_UNHANDLED_FAILURE. Restating the upper bound on the ready-copy branch lets the checker verify indexing. The same v34 check now succeeds across 968 functions in the emitter and its imports.

354. **Four Windows installation paths rejected canonical zero-source libraries** Commit `5de26f3a8`. Executed the exact Universal installer validator, Windows setup action validator, Scoop post_install, and Chocolatey extracted-library logic in PowerShell 7.4.19 on Linux. Valid source-free payloads failed previously. All 16 combinations across those four validators now correctly handle full and zero-source libraries and reject both inconsistent layouts, with source epoch zero preserved. Updated the shipped installer too.

355. **Motif generation introduced a failure variant into a byte array** Commit `ea26eb93f`. An unchecked byte_at in the Zstandard parsing benchmark changed the generated block from [int] to [int | #outOfBounds], preventing v34 compilation. The guarded access now handles the bounds result at the read. Its v34 native workload matched optimized C at scale 1, including the decode roundtrip and output checksum.

356. **Honor the result register representation when packing switch constants** Commit `d9fe1c501`. Three switch-table builders chose a single scalar register whenever all arms had the same kind, even when the result required a two-register boxed word or a different scalar type. Require a matching scalar type, use full tag/payload pairs for boxed outputs, and reject incompatible scalar requests. The native v34 regression changes from exit 1 to 0 across all three builders.

357. **Two tests accepted zero joules for a positive electronvolt reading** Commit `3111f4a89`. The absolute tolerances exceeded the expected results. With the expected result deliberately changed to zero in temporary copies, both sealed v34 test suites incorrectly passed. Tightening the tolerances to the scales of the expected readings gave native exits 21 and 20 for the wrong answers and 0 for both original reference values.

358. **Reject SSTable sequence numbers too wide for their on-disk field** Commit `ab7750b5e`. The block, batch, and streaming writers accepted 2^64, silently storing zero in the two 32-bit sequence words and changing merge precedence. All three now check the uint64 limit and continue to accept 2^64−1. A focused v34 native suite changed from exit 2 to 0. The existing package suite separately exited 1 with the sealed image before this change.

359. **Emit each PE base adjustment once per pointer slot** Commit `c312f0635`. A duplicate absolute fixup at the same address produced duplicate DIR64 records. The loader would add its image-base difference twice to that pointer. Deduplicate sorted RVAs while preserving page grouping and padding. A two-page native v34 regression checks exact entries and block sizes, returning 1 before and 0 after.

360. **PMU split-cache sampling silently discarded failed perf runs** Commit `89a171eab`. When the two cache events could not be scheduled together, failure of a previously probed single cache event silently produced a successful measurement. With a real v34 executable, forcing an L1 counter failure changed measured_pairs from one to zero and hard_failures from zero to one after the fix. Added controls for independent L1 and LLC failure; all 82 harness assertions passed.

361. **Windows installer rollback deleted existing binaries following a partial backup failure** Commit `b94840f94`. In PowerShell, a simulated failure backing up the second of three existing executables left only the first executable installed. Cleanup now distinguishes backup from activation, only touches the active library after a complete backup, and retains its recovery directory if restoration fails. Verified all three prior executables survive both backup-phase and activation-phase failures.

362. **Avoid quadratic copies in the stable key sorter** Commit `5e6c908a4`. Each emitted line copied the entire current merge and each completed run copied the preceding output again. Thread one destination array across adjacent runs and push each item once per pass. A checked 8,192-line alternating-key v34 benchmark took 2.12–3.23 s before and 0.03 s after across three paired runs. The separate v34 human-key compiler failure remains reproducible at fixture exit 81.

363. **Valid ZIP central directories could not pass v34 checking.** Commit `cff67e82e`. The ZIP64 extra-field helper only returns #corruptContainer on error but exposed the whole VFS error set, leaving failures unhandled during record extraction. The narrower result and a single UTF-8 validation per name retain the original format handling. A native stored-file central directory test verified the name and size.

364. **Windows installer accepted mixed-version release binaries** Commit `2ae068ca5`. Both staged executables returned exit 0 but the second reported 1.0.0 for the requested 1.2.0 package. The PowerShell preflight accepted it previously. It now validates each native command’s version and passes the matching control while rejecting the mixed pair before any swap.

365. **The guarded build and object dispatch API called the emitter for help requests.** Commit `5ff75419c`. The resolver correctly identified --help, but the dispatcher still invoked its normal compiler and writer callbacks. Return the corresponding usage text immediately. A v34 native regression with rejecting callbacks returned 1 before and 0 after for build --help and emit-obj -h.

366. **Strict formatter suite checked obsolete control-statement syntax** Commit `68dfa7cad`. Valid-input fixtures used forbidden bare semicolons after braced if and for. Updated ordinary statements, explicitly terminated expression forms and expected canonical output, preserving independent tail and continuation checks. All formatter suite groups now pass under v34 (original exit 2, final exit 0).

367. **Llama pow_f64 lost the sign of negative bases for odd powers** Commit `a50efce0d`. The parity shortcut started at 2^52, one bit before all representable binary64 exponents become even. Signed zero and infinity also lost their sign for odd powers above 64. The sealed v34 regression exited 1 before the fix and 0 afterward on powers near 2^52 and 2^53, signed zero, infinity, and a noninteger control.

368. **Tar and PAX traversal discarded failure atoms while unpacking successful entries.** Commit `d7c05bdcd`. Narrow the PAX tuple parser to #corruptContainer, propagate step failures explicitly, and handle zero blocks before advancing. v34 now compiles the mounted view and its native regression reads the path override and size of a valid two-byte file.

369. **The collection and UTF-8 parity suite matched obsolete failure atoms.** Commit `d4fdbcb24`. Array first and last return #none on empty input; str_from_bytes returns #badEncoding. Correct the tests and cover empty endpoints explicitly. The old match arms failed v34 checking, and the complete rebuilt suite exited 0.

370. **Reject TOML scalar/table conflicts and explicit table redefinitions** Commit `57d426c9c`. The flattened table and value maps independently accepted documents such as a=1 followed by [a.b]. The parser now tracks scalar, dotted, implicit and explicitly declared table paths by original components. It admits parent tables declared after their children and preserves quoted-dot identity. Native v34 regression 1→0. Acceptance matched Python tomllib over 512 generated three-statement documents after accounting for the 28 valid documents with colliding flat output keys, which the existing API rejects.

371. **Use shared Unicode display widths in both wc counters** Commit `55baca2bd`. Two partial copies of width tables counted a Hebrew combining point as a separate display column and treated U+231A WATCH as narrow. GNU wc -L confirmed one column for the base-plus-point and two for the watch. The v34 fast and streaming suites changed from exits 24 and 60 to 0. The shared wc/head/tail fixture also passed.

372. **The reciprocal power fast path rounded a representable subnormal result to zero** Commit `d146331fb`. Computing 1e155 raised to -2 first overflowed its positive square, then took the reciprocal of infinity. When the positive power overflows, exponentiate the reciprocal base. The native v34 regression now returns 1e-310 exactly and its suite changed from exit 7 to 0.

373. **Formatting the minimum signed integer trapped in span and resolver diagnostics** Commit `f463fc32a`. Both separate decimal conversion loops attempted to negate the full minimum magnitude. The shared span formatter now decomposes the negative value without overflow, and the resolver reuses it. Native v34 formatting of −9223372036854775808 changed from process exit 86 to 0; both existing suites pass with exact minimum-value coverage.

374. **BWT/MTF roundtrip benchmark failed during v34 output lowering** Commit `895e40952`. Explicitly serialize bounded counts in the benchmark summary. This restored the build and exposed an independent inverse-transform error; the unmodified C oracle recorded zero differing bytes, whereas the initially compiling Zed path reported 1,032,457 differences.

375. **Inverse Burrows-Wheeler traversal corrupted reconstructed blocks** Commit `c772638b4`. The benchmark stored an LF index and a byte in one shifted integer. Keeping the complete index in the LF table and reading the byte from the existing transformed array restored the exact roundtrip. On 64 blocks, mismatches fell from 1,032,457 to zero and the reconstructed checksum matched both the original input and C (b10f81607dfa6d44). The live-zero native run matched the entire C report.

376. **Preserve the identity of live Windows and macOS import names** Commit `e348f2f25`. The linkers accepted a nonempty import containing an embedded NUL. Both binary formats use NUL-terminated symbol names, so the serialized import referred to the shorter prefix. Reject embedded NULs for live native imports. A v34 test through both public linkers went from exit 1 to 0, including controls for discarded imports and valid names.

377. **The ZIR else-handle proof verified a brace format the writer never emits** Commit `e362d8bc7`. The proof now models the body region, ordered escaped arm fragments and optional default in the real S-expression. Both production output goldens execute as Lean examples. The strict Lean gate passed with kernel replay and the axiom audit.

378. **Write the documented MVCC WAL signature and read earlier signatures** Commit `6a83fa9ac`. The public magic number encoded ASCII MVDC despite documenting MVCC. Emit the documented four bytes and continue to accept historic MVDC records, including a mixed stream across upgrade. The native compatibility regression changed from exit 1 to 0.
