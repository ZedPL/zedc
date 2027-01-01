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

## Additional findings on the Zed feature branch


49. **Shipped-asset synchronization replaced valid files after a failed copy** Commit `192ede1f3`. The write helper ran inside an if condition, disabling Bash errexit inside the helper. A failed copy was followed by chmod and rename of the empty temporary file, and the command reported success. Each prerequisite now checks its status before publishing the temporary file. With cp returning 1 in an isolated --installers-only run, the original exited 0 and emptied both installed scripts. The fix exited 1 and preserved both originals. A normal write followed by a parity check passed.

50. **LLVM surface splitting accepted crossed delimiters** Commit `d331a1947`. The splitter counted nesting depth, so ([)] was accepted as a balanced expression. It now stacks expected closing delimiters and diagnoses the first mismatch. An isolated v34 native probe executing the actual splitter body and resolve text helpers returned 1 before and 0 after, including a valid mixed-nesting control. Full-module native compilation currently reports E_BRANCH_SHAPE_MISMATCH before linking.

51. **Integer logarithms returned truncated results on large inputs.** Commit `599c9e180`. The binary-log implementation stopped after 1,024 limb shifts and the general-base loop stopped after 4,096 divisions. Both now terminate when the remaining integer reaches the required range. Native v34 rt_ilog_precision_tests.zed exited 3 before and 0 after for log2(2^33000) and log4(2^8200). The existing rt_int_math_rtg_tests.zed returned 7 in its separate C-runtime parity group both before and after.

52. **Binary128 square root dispatched to integer conversion.** Commit `5227e3845`. The shared builtin lowering function emitted a tagged integer conversion for sqrt(f128). Routing square root through the width-specific arithmetic checker produces its unsupported-format diagnostic. The native v34 dispatch regression returned 1 before the fix and 0 afterward.

53. **Form serialization encoded the wrong punctuation** Commit `a5e4f8656`. codec.url_percent used RFC 3986 unreserved characters for HTML form components. It encoded asterisk and kept tilde, the reverse of URLSearchParams. The shared query-form encoder now preserves asterisk and emits %7E for tilde. Node URLSearchParams returned *%7E+%2B for the sample key; the paired v34 native URL suite failed exit 1 before the fix and passed after.

54. **The flagship HTML parser and its parser regression suite failed to compile under v34.** Commit `37c638385`. Handle the empty pop variant and use total test accessors. The original parser check failed on a non-exhaustive match. After correcting it the historical regression failed on an unhandled index, then linked with the paired runtime and exited 0.

55. **GGUF lost nondefault alignment on readback** Commit `eeef93434`. Serializing a 64-byte-aligned payload without an explicit metadata key allowed the reader to treat padding as tensor data. The writer now emits missing nondefault alignment and rejects conflicting or unrepresentable alignment metadata. The paired v34 native round-trip test exited 1 before the fix and 0 afterward.

56. **Unix installers rejected zero-source libzed releases** Commit `f2e9aedfe`. The universal installer, mise/asdf postinstall and Unix setup action required src/ even when the producer explicitly omits it. They now honor tier_mode=zero-source and enforce absence of src/ in that mode. A local tar.xz release with the canonical layout failed before the change and installed successfully through the full mise/asdf entry point afterward. An inconsistent archive containing src/ failed. The Unix action body passed with the canonical layout and both shipped installer copies passed parity checks.

57. **Grant scanning failed to compile on v34** Commit `6abc1fa5c`. collect_decl_subtree indexed the pop result before handling its empty case. It now matches the optional work item. The focused grants_scan_worklist executable checks that a function using pmu_open receives the capability and a second function stays clear. v34 went from E_UNHANDLED_FAILURE to exit 0.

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

78. **Sort parity checks could not unpack validated options.** Commit `3a9fb77dd`. v34 rejected verify_sort_case with E_UNHANDLED_FAILURE. Matching parsed option tuples explicitly repairs the parity module and lets its full native suite link. Execution then exposed independent fixture and string comparison defects.

79. **Unique sort fixtures selected the wrong representative.** Commit `862e1d691`. LC_ALL=C GNU sort -t: -u -k1,1 retains a:9 when it precedes a:1, and sort -nu retains 1 and 2 when those precede 001 and 02. Updating both fixtures makes the native canonical sort cases pass, independently of the shuffle parity cases.

80. **DOM lookups returned the last element with a duplicate ID.** Commit `1ee047f89`. Keep the first element in tree order as each node enters the ID index. The parser and public ID lookup regression exited 1 before the change and 0 after a v34 build with the paired runtime.

81. **Exponent-only float aliases fell through to untyped conversion.** Commit `096e6cbf7`. The typed conversion dispatcher omitted f8e8m0 and f8e8m0fnu. Both now select the same conversion opcode as e8m0, and the type resolver and scalar-width lookup recognize the FNU spelling. The native v34 alias regression returned 1 before and 0 after.

82. **Channel publication overwrote the user’s global Git identity** Commit `e01f21013`. Both release website synchronization and the standalone Omarchy script wrote release-bot credentials into global Git configuration. These commands now supply the author and committer identity through the publishing process environment, including annotated tags. A local clone-failure fixture with an isolated existing maintainer identity changed the global file on the old script and left it byte-identical on the fixed script.

83. **Long E8M0 scale suffix left part of its name in the decimal stem.** Commit `5296a2c83`. Parsing 1.0f8e8m0 removed only e8m0, leaving 1.0f8 as an invalid mantissa. Match the complete spelling before its tail. The native e8m0_literal_spelling_tests.zed regression changed from exit 1 to exit 0 with v34 and checks the exact bits of 1.0.

84. **Four-bit literal aliases synthesized the wrong carrier.** Commit `a85c4dabe`. An independent suffix list in checker inference omitted f4, fp4 and nf4. Use the canonical syntax suffix classification so the three aliases and f4e2m1 all synthesize f32. Native four_bit_literal_carrier_tests.zed exited 1 before and 0 after, using the v34 compiler.

85. **Removing URI parent segments repeatedly copied the path stack** Commit `96109529e`. The RFC 3986 dot-segment helper rebuilt an array of every preceding path component for each parent segment, giving quadratic copying. It now uses the standard array pop operation. A paired v34 native benchmark resolving 4,096 /a components followed by 4,096 /.. components and /b returned /b in both builds. Across seven runs median user CPU time fell from 101.0 ms to 1.95 ms. The complete URL regression suite passed.

86. **Four CI and release gates accepted identical WASI host and cross compilers** Commit `cbd156414`. The workflows relied on a standalone negated cmp, which Bash exempts from errexit. They now require cmp status 1, rejecting both identical files and comparison errors. Executing the actual cross-OS workflow block on identical nonempty inputs previously returned 0 and now returns 1. Two different inputs still pass.

87. **Typing a closing delimiter on a deeply indented REPL line put the cursor past the delimiter.** Commit `a75b25ff9`. Electric dedent rebuilt the prefix using a 64-space cap, while moving the cursor by the uncapped width. Keeping the existing prefix preserves opener alignment and the text after the cursor. The actual editor key-step regression with a 72-space opener changed from exit 1 to 0 under v34.

88. **The flagship graph engine and weighted regression suite failed v34 checks.** Commit `4026a649f`. Complete the heap and DFS stack pop cases, and read weighted PageRank test scores with fallbacks that fail the assertions. Dijkstra and Tarjan originally failed exhaustiveness checks, then the test failed with an unhandled index. The rebuilt graph suite exited 0 with the paired runtime.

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
