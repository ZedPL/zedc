# Zed repository audit

Snapshot of `ca4faa12bc7dc7fbc454c2bbec09ef543be50f5b` plus the working tree on 2026-12-25. Includes modified `zed/selfhost/stage1_driver/{compiler,main}.zed` and the four untracked RISC-V implementation files and their test in that directory. Findings refer to the snapshot, with one-based line numbers. No implementation changes are part of this report.

## Main conclusions

**Hold the release.** Neither local bootstrap reached the stage comparison. The unified pipeline can report verification for bytes it did not emit. A later ARM64 optimization reverses a dependent load and store in a compiled regression probe. Those problems affect the meaning of a passing build.

I recorded **82 findings** (19 P0, 43 P1, 19 P2 and one P3) plus two observations about the MCP transport and the working tree. The later scan covered **4,712,429 text lines** by automated checks. Zed MCP parsed **12,315 files** across a 12,311-file AST query and a final four-file batch. Manual tracing and separate type diagnostics covered a subset. This is an interim audit, with no claim of exhaustive human-style semantic review. See the [coverage record](#coverage-and-verification-record) for the two inventories and the tests that actually ran.

| What to address first | Evidence | Completion test |
| --- | --- | --- |
| Restore a reproducible seed and bootstrap | R1–R3, M6–M7 | Build in a clean tree with a pinned seed, compare stage objects and run the staged tools |
| Bind verification to the emitted artifact | C1–C3, C8, F1–F4 | A rejected transformation cannot emit an artifact or a success report |
| Protect user configuration and restore interactive MCP | M2–M5, M8, M12 | Two live requests complete before EOF, cancellation and read errors leave configs intact |
| Correct code generation and target claims | B1–B7, B9, B11–B12 | Execute target artifacts and compare their observable behavior with a baseline |
| Check concrete library and runtime contracts | T1–T12, L1–L8 | Run the counterexamples under sanitizers or as executable semantic tests |
| Make CI coverage measurable | Q1–Q5, D1–D3 | Compare discovered and executed test IDs, fail on missing suites and test the regenerated site |

**MCP incident.** The connected client returned one diagnostic response and then reported a closed transport. Direct runs of the installed server completed 200 requests on a small file. Some other direct runs were killed. The sender of the signal and the cause of the connected session loss remain unknown. The checkout's EOF and session-state problems are independent source findings. See [M1](#m1--observed-transport-incident-cause-unresolved) and the [reproduction commands](#mcp-reproduction-notes).

## Reading the report

**P0** blocks trusting a build, result or release. **P1** is a significant defect in a supported path. **P2** is narrower or affects efficiency, maintainability or usability. **P3** is editorial. Reproduction notes describe local observations. Other entries are based on tracing source paths. A diagnostic alone, particularly from a different compiler generation or a negative fixture, is not a confirmed product defect.

## Release and bootstrap

### R1 · P0 · The bootstrap contract differs from the documented seed

`scripts/build_pure_zed_release.sh:16,117–150,193–213,286–289`, `BOOTSTRAP.md:5`. The script accepts a compiler if it prints a version and then calls the top-level `emit-obj` command. Running `build-native --target x86_64-linux --tag v0.9.1 --bootstrap-bin "$(command -v zedc)" --fixpoint` with the installed `zedc 0.9.0` compiled the shim and failed at stage 2 with “unrecognized subcommand 'emit-obj'”. This installation exposes `build --emit-obj`. This reproduces an incompatibility with the local seed. The contents of remote release assets were not verified.

Pin a known-capable seed per host. Check that it can emit a small object with the required ABI before the expensive build. For the Genesis CLI implement and test an explicit bootstrap adapter, including its workspace layout. Run a clean-machine CI job with the documented seed.

### R2 · P0 · The default seed is mutable and is executed before verification

`scripts/build_pure_zed_release.sh:109–150,299–306`. A cached executable that responds to `--version` wins even if a different tag is explicitly requested. Otherwise the default is latest, with a fallback. Neither path checks the expected identity before execution. The later comparison covers two generated objects and cannot establish which compiler produced them. Pin host, tag and expected digest in reviewed metadata, verify a temporary download before running it, cache by identity, and record the seed with the output. Test a stale cache, a mismatched digest and an offline pinned build.

### R3 · P0 · CI tests a different directory from the one it builds

`.github/workflows/ci.yml:30–38`, `scripts/build_pure_zed_release.sh:266–268,311–335`. The binaries and multicall links are staged under `dist/stage/zedpl-v0.9.1-x86_64-linux/bin`. Only the target-suffixed artifact goes to `dist/out`. CI passes the latter to a runner that requires plain `zedc`, `zedi` and `zedsh`. Even a successful fixpoint then fails before the first smoke test. Pass the staged bin directory as in `.github/workflows/cross-os-isa-syscalls.yml:74–75`, or have the builder return it. Test from empty `dist` and enable routine PR execution. The primary workflow currently only runs on manual dispatch.

## Compiler command behavior

### C1 · P0 · The self-hosted cover command reports success without collecting coverage

`zed/selfhost/zedc_full/main.zed:219–271,348–351`. Dispatch selects `"cover"`. The last branch checks the workspace, discards an `info --json` result and prints “cover passed” with function and package counts. There is no instrumentation or execution here. Wire this branch to the coverage runner and expose unvisited functions, branch outcomes and failure exits, or return an explicit unsupported status. A fixture with one never-called function and one untaken arm should prove that coverage changes when tests exercise them. Keep this test separate from coverage returned by the installed 0.9.0 MCP server.

### C2 · P0 · A verified build can write different code from the code it checked

`zed/selfhost/zedc_full/main.zed:136–190`, `native_build.zed:198–274,282–327` in the same directory. Verified object emission uses the returned ELF. Verified **build** first verifies a workspace, then calls `run_compile_cmd` which reloads it and runs an independent lowering pipeline. Its bytes are paired with the first pipeline's report. This loses the guarantee even for a stable filesystem. On a changing filesystem it can also check revision A and write B. Link the actual verified object from the same immutable source snapshot. Include its digest and the linked output identity in the report. Test with a bridge returning different contents on successive reads and with an unsupported lowering under `--verified-only`.

### C3 · P0 · Proof audit creates its own evidence

`zed/selfhost/zedc_full/cli_tools_trust.zed:116–168,225–236`, `zed/selfhost/verify/proof_audit/trust_closure.zed:243–260`. A failed workspace load becomes an empty function list. Functions are deduplicated by bare name, unknown callees disappear, and every retained function is assigned `#propTrue`, empty obligations and a freshly constructed verified node. Even a nonexistent requested symbol gets such a node. The graph also loses manifest grants. A successful traversal cannot attest to the requested source. Consume qualified, resolved call edges and actual checked propositions, evidence, grants and waivers. Reject unreadable, ambiguous, unresolved or absent targets. Test a missing file, a misspelled name, two modules with equally named functions, and a reachable waiver. Verify that changing the proposition invalidates the old evidence.

### C4 · P1 · Cache GC reports evictions that are never persisted

`zed/selfhost/zedc_full/cli_tools_trust.zed:250–257,308–314`, `zed/selfhost/zedc/cli_tools_wire/trust_and_cache_dispatch.zed:200–251`. A corrupt or unreadable index looks empty. The CLI sends an empty artifact map and takes only the report from a dispatcher that discards the updated index. There is no file deletion or index commit. Distinguish absence from an invalid index, load artifacts for lookups, use the stateful API, and commit the new index and evictions with recoverable error handling. Test GC followed by status in a fresh process, also under a failed write.

### C5 · P1 · Warning policy and command flags lose their meaning

`zed/selfhost/zedc_full/cli_parse.zed:343–344,452–457,474–480`, `main.zed:192–203,219–250`. Build skips `--deny-warnings`. Check parses it but never applies the field. `--no-cache` sets dot assignment, already true. The release test runner relies on these switches. Pass a shared policy into checking, fail on warnings when requested, and explicitly implement or reject cache bypass. Exercise a warning-only fixture with and without each flag, including JSON mode.

### C6 · P1 · Script arguments disappear and JIT mode only changes the label

`zed/selfhost/zedc_full/multicall.zed:50–58,211–218,245–276,292–305,350–364,381–393`, `ws_eval.zed:278–292`. The parser collects `script_args`, but the script call passes only path, presentation flags and filesystem. The evaluator invokes a parameterless body. Both modes use the workspace evaluator, with `interp` controlling rendered mode text. Forward the script's argument vector to a supported entry signature, select an actual execution engine, and report the engine that ran. Until available, expose interpreter-only operation. Verify arguments containing spaces, `--`, and an empty string.

### C7 · P1 · JSON output breaks for ordinary quoted paths

`zed/selfhost/zedc_full/main.zed:74–90`, `native_build.zed:111–152`, `zed/selfhost/zedc/protocol_commands.zed:186,227`. Dynamic filenames and queries are concatenated between quotes. Quotes, backslashes and newlines can produce invalid JSON or change the decoded string. Use the existing JSON writer for every value, including inner payloads. Decode both RPC layers in tests and compare the original paths byte-for-byte.

## Zed MCP, LSP and installer

### M1 · Observed transport incident, cause unresolved

The connected Zed MCP tool returned diagnostics for `zed/selfhost/stage1_driver/riscv64_bridge.zed` including unresolved flat imports. The next `dev` call returned **Transport closed** and subsequent calls on the same connection failed. This error is at the transport boundary. It does not identify a source line or the component that terminated.

With the installed `zedc 0.9.0`, a direct stdio replay in one process returned matching response IDs for `lsp_diagnostics`, `dev` and `ports` on that file and then diagnostics for `zed/selfhost/span/types.zed`. The ports request for the bridge returned a compilation diagnostic. Multiple longer runs ended with status 137. In a traced replay both the Python client and the server were killed by SIGKILL after seven replies. With `ZED_COMPILE_JOBS=1`, the same termination occurred after nine replies, with no worker clones in that trace. The session cgroup recorded zero OOM kills. There was no server panic on stderr. The evidence does not establish who sent the signal or that the original transport loss had the same cause. The installed CLI and the following self-hosted implementation differ.

For regression testing, keep the client's write end open, send one newline-delimited JSON-RPC request at a time, and wait for the matching ID before the next. Log process exit reason, last method/ID and server stderr independently of stdout. Capture the supervisor's termination reason if it recurs. Check repeated queries, an error followed by a valid query, client disconnect and clean shutdown.

### M2 · P0 · Interactive protocols wait for the end of input

`zed/selfhost/zedc_full/boot_main.zed:29–35,107–126`, `multicall.zed:417–430`, `cli_tools.zed:261–267,377–399`, `zed/selfhost/stage1_driver/rt_shim.c:7612–7645,13275–13277`. The runtime reads stdin to EOF, splits lines, strips CR, then the CLI rejoins them with LF before dispatch. A live client waits for initialization while the server waits for EOF. LSP framing can also lose CRLF and the final newline. `--once` limits processing only after all input has been consumed. Use a streaming byte reader, one framed LSP message or MCP line per iteration, with a per-response flush. Retain transcript helpers for tests. Exercise split headers, UTF-8 payload byte lengths, and a second request with stdin still open.

### M3 · P0 · Each MCP request starts with an empty workspace and a new session

`zed/selfhost/zedc_full/cli_tools.zed:349–399`, `zed/selfhost/zedc/protocol_commands.zed:162–175,288–335`. Both stdio branches pass `Map()` even when an OS bridge is available. The wrappers also discard the updated session and file map. Existing files can yield “file not loaded”, and patches cannot be observed on later reads. Initialize a confined workspace once, load requested units using the bridge, thread the stateful result through the loop, and persist successful checked edits atomically. Test read, preview, update, read and stale-version rejection in one session against a temporary workspace.

### M4 · P0 · Advertised tools return unrelated or empty data

`zed/selfhost/zedc/protocol_commands.zed:177–230,273–282`. Workspace symbols always returns an empty list. The other LSP tools share a dev snapshot regardless of operation, position or supplied content. Ports and cover return only schema and filename. The prompt handler returns the skills list for every topic. Route to the actual typed handlers, validate each result schema and advertise only implemented tools. A test should check a known definition's span, a nonempty workspace symbol result, changed diagnostics for an unsaved overlay, reachable grants, and an uncovered arm. A successful JSON-RPC envelope alone is insufficient.

### M5 · P0 · Installer can replace an unreadable existing configuration without a backup

`zed/selfhost/zedc_full/mcp_install_ops.zed:82–94,121–139,148–156,180–201`, `mcp_install_fmt.zed:84–96,201–236`, `mcp_install.zed:170–194`. An existing file's read failure becomes an empty string. The JSON merger initializes an empty object and the backup helper skips empty input. A subsequent successful write can replace unrelated settings. A previously existing backup is accepted without checking that it protects this revision. Even a failed write is a skipped record under a successful CLI outcome. Preserve read failures, distinguish absent files, write and verify a backup of this revision before atomic replacement, and return failure for unsuccessful requested changes. Inject a read error with a working writer and assert zero writes. Also test a partial write, stale backup and mixed successes.

### M6 · P1 · Unified bootstrap imports the installer helper from the wrong unit

`zed/selfhost/zedc_full/boot_main.zed:16,101–104`, `main.zed:39,404–407`, `mcp_install.zed:21–31`, `mcp_install_types.zed:70–83,156`. A second native build using the local pure-Zed seed named by `scripts/build_api_docs.sh` (`/tmp/stage2_full`, reporting `zed-stage1 0.1.0`) stopped at stage 2 with “unknown imported symbol `mcp_install_env_from_os` in module `zedc_full.mcp_install`”. That unit only imports the helper. Import it directly from `mcp_install_types` as `mcp_install_main.zed:11` does. Check the nominal bridge and outcome types too, using explicit adapters where required. Build both entry points in CI. No fixpoint was reached on either seed.

## Backends, artifacts and release targets

Paths in B1–B6 are relative to `zed/selfhost/zedc_full/` unless qualified.

### B1 · P0 · The Linux cross linker discards the compiled program

`target_dispatch.zed:127–149,244–255`, `target_types.zed:225`. On both Linux arms the linker builds an empty write plan and uses the options' exit code, default zero. The generated instructions go only into an object for a subsequent check. This affects the generic path, including ARM Linux. Normal native x64 also has a separate implementation. Link the emitted text, data, relocations and entry point. Test two programs with different observable results on each target. Check each process’s output and exit code in addition to validating its header.

### B2 · P0 · Cross-platform objects and images are incomplete

`target_emit.zed:257–321`, `target_dispatch.zed:199–214`. The generic ELF object has only null, text and section-name headers, with no symbols for the caller to link. The Mach-O path declares an executable with zero load commands and appends signature markers. The PE path declares one section, fills the optional header after the magic with zeros and appends code without a section table. Object requests on macOS and Windows also go through these image writers. This cannot supply the cross-platform `.o` contract in `scripts/build_pure_zed_release.sh:193–213,286–289`. Route each kind to a full object writer or linker, reject unavailable pairs, and require a real link against the CLI entry followed by a native smoke test.

### B3 · P0 · The scalar encoders silently change operations and constants

`target_emit.zed:77,204–249`, `target_dispatch.zed:228–246`. Both encoders use fixed operand registers without reading the bridge values' register assignments. AArch64 masks a constant to 16 bits and emits one MOVZ, so 65536 becomes zero and −1 becomes 65535. Unrecognized operations fall through to NOP or RET. Use the target backend's instruction selection and register allocation, emit all required constant pieces, and return an explicit lowering error for every unsupported opcode. Test negative and wide constants, distinct live operands and an unsupported operation through the actual command path.

### B4 · P1 · Failed validation results are discarded

`target_dispatch.zed:113–123,142–149,203–210,307`, `native_build.zed:61–88`. Several validators' results are assigned to `_` and success continues. The generic validation helper also falls through to a WASI audit for unrelated targets. Conversely the native x64 DWARF check searches every byte for `.debug_`, so ordinary read-only data with that text can trigger a false positive. Return a target-specific error on each mandatory validation failure and inspect section metadata for debug sections. Inject an invalid section and a valid string constant containing the marker as opposite controls.

### B5 · P0 · RISC-V release dispatch does not reach the new RV64 emitter

`target_types.zed:99–103,170,190,210,290–299`, `target_dispatch.zed:395–402,419–425`, `target_emit_hw.zed:49–63`, `boot_main.zed:80–89`. The unified CLI accepts RV64, labels it ELF64, maps it to the MCU family, selects RV32 and returns a target blocker. The new emitter is wired to `zed/selfhost/stage1_driver/main.zed:152–199,308–320`. The release builds **boot_main** and invokes **emit-obj --target riscv64-linux**, a different path. Route that exact command to the RV64 workspace emitter, use a distinct backend descriptor and test the generated object with the cross linker and QEMU. The other HDL and MCU branches at `target_emit_hw.zed:29–63` deliberately reject valid inputs too. Mark those targets as unavailable in the catalog until connected.

### B6 · P0 · The WASI release recipe disagrees with both parser and emitter

`scripts/build_pure_zed_release.sh:443–462,469–479`, `target_types.zed:104–106,211`, `cli_parse.zed:338–374`, `target_emit.zed:329–377`. The host command requests `wasm32-wasip1 --wasi`. The parser recognizes `wasm32-wasi` and `wasm`, and has no `--wasi` branch. Correcting spelling alone is insufficient. The binary writer serializes only function zero, assumes i64 locals, defaults unrecognized operators to XOR and emits no WASI imports or command wrapper. The script expects output on stdout and runs its final suite on the host. Share target parsing with the release script, use the complete WASI emitter, validate imports, exports and entry signature, then run a multi-function program and the intended guest tests under Wasmtime.

### B7 · P1 · RISC-V parameter placement and validation use conflicting ABI rules

`zed/selfhost/stage1_driver/riscv64_bridge.zed:142–152,182,259–265`, `riscv64_bridge_helpers.zed:151–169,205–232`, `riscv64_elf64_emit.zed:123–129`, `zed/backend/x64_full/ir_validate.zed:94–123`. The caller, callee and frame counter all send floating arguments after the eighth directly to the stack, even when integer argument registers remain. The shared IR validator applies SysV x64 tail-call limits. Internally matching caller and callee can conceal disagreement with native code. Use one LP64D location planner with integer-register fallback and a target-specific tail-call check. Test a C caller and callee in both directions with nine doubles, mixed integer arguments and a seven-integer tail call. Reconcile the 27-GPR comment with the 24 allocatable slots and three scratch registers.

### B8 · P2 · Each conditional branch walks the entire function's block list

`zed/selfhost/stage1_driver/riscv64_bridge.zed:411–428`. Each `br_if` allocates a fresh array of all block offsets although it only queries the successor offsets. A chain of B conditional blocks does quadratic work. Pass the two resolved offsets to the branch helper or maintain one block-offset array. Compare emitted bytes and elapsed time on 1k, 2k and 4k block chains.

### B9 · P1 · Lowering errors can be hidden by compiling the evaluator's answer

`zed/selfhost/zedc_full/native_build.zed:198–208,252–261,282–307,323–327`. Native lowering failures can select an evaluated value. The cross path even handles elaboration and backend errors by synthesizing a fresh constant-returning `main`. This can hide failures, erase callable symbols in object builds and attribute the replacement's telemetry to the original workspace. Limit constant specialization to proven pure, closed expressions whose complete observable behavior and export contract are preserved. Preserve the original error and report the fallback explicitly. Test a module with another exported function and a caller that links to it.

## Runtime and measurement

The following C observations refer to `zed/selfhost/stage1_driver/rt_shim.c`. I compiled the shim with Clang at `-O1 -fno-strict-aliasing -fsanitize=undefined,float-cast-overflow` and linked a separate comparison harness to host libm. The reference library was used only for testing.

| ID | Location and input | Observed result | Proposed fix and regression |
| --- | --- | --- | --- |
| T1 · P1 | 9111–9147, `exp(709.5)` | Infinity, while the reference is about 1.3549863193146328e308 | The rounded scaling exponent reaches 1024. Split the upper scaling step as well as the lower one. Sweep adjacent representable inputs around the finite limit. |
| T2 · P1 | 9148–9162, `log(0x1p-1074)` | −709.08956571282408, expected −744.44007192138122 | Normalize subnormals and compensate their exponents before restoring the implicit leading bit. Check powers of two through the normal boundary. |
| T3 · P1 | 9163–9173, `pow(-1,1e20)` | UBSan reported an out-of-range float-to-long conversion at 9171 even though the displayed answer happened to be 1 | Test exponent parity using the floating representation, handling nonfinite values and integers beyond the exact odd range before any cast. Run both signs under UBSan. |
| T4 · P1 | 9175–9180,9201–9232, `sin(1e20)` | Zero, expected about −0.6452512853. `sin(1e100)` was also zero | Subtracting a rounded multiple of 2π loses the residual. Use high-precision range reduction for large arguments and compare quadrants and magnitudes across the exponent range. |
| T5 · P2 | 9248–9256, `atan2(-0.0,-1.0)` | +π instead of −π | Branch on the sign bit for signed zero. Test the signed-zero and infinity combinations. |
| T6 · P1 | 9108–9110, `round(4503599627370497.0)` | 4503599627370498 | The half-unit addition rounds first. Return already integral values unchanged and handle ties using the fractional part. Check odd and even neighbors at 2^52. |

### T7 · P1 · PMU operations measure elapsed time instead of the selected event

Lines 10035–10045. Open ignores the event kind and returns the clock. Start, stop and reset do not change the handle. Read subtracts the opening timestamp. Consumers cannot distinguish cycles, instructions and elapsed time, and reset does not reset the count. Use actual event handles or return an explicit unavailable result. Label any timing fallback with its unit. Test two event kinds, pause, reset, resume and a disabled PMU.

### T8 · P1 · The CLI profiler generates a synthetic trace from source length

`zed/selfhost/zedc_full/cli_tools_sim_opt.zed:104–127`, `zed/selfhost/zedc/cli_tools_wire/profile_dispatch.zed:57–84,145–148`. The CLI supplies only source. The dispatcher synthesizes a fixed two-worker pipeline scaled by byte count when no trace is supplied. Equal-length programs receive the same timings regardless of executed work. Feed real trace events into this handler and isolate the synthetic fixture behind an explicitly marked demo option. Test that a recorded trace, including worker IDs and duration, survives export unchanged.

### T9 · P1 · Line and file I/O can silently misrepresent inputs

Lines 7612–7645 and 12245–12271. A non-EINTR read error ends the stdin loop and returns a partial transcript. The alternative line reader uses one 4096-byte buffer, splits long logical lines and maps EOF and blank lines to the same string. File read maps all error tags to empty content, flush ignores failure, and file writes ignore close status. Preserve error tags at the API boundary, accumulate full lines or signal a limit and check finalization errors. Test a 4096-byte line, a multibyte scalar straddling the buffer, blank input, EOF and an injected late I/O error.

### T10 · P1 · Float dispatch loses small values and signed zeros

`rt_shim.c:12063,12073–12074,12108–12109`, `zed/selfhost/rt/par_fold.zed:81–93`, `zed/selfhost/stage1_driver/lower_builtins_rt.zed:174–179`. A second harness against the release script's GCC-built object returned zero for both `expm1(1e-20)` and `log1p(1e-20)`. The wrappers add or subtract 1 before the small residual can be recovered. Use stable small-argument kernels. Absolute value preserved −0. Both min and max on opposite zeros returned the **second** operand, unlike the parallel fold's explicit tie rules. The binary helpers also select the other argument for a single NaN where the parallel fold propagates it. Share the numerical contract, clear the sign bit for absolute value, and compare both operand orders by bits including the NaN policy.

### T11 · P1 · Window aggregation scales quadratically and mishandles allocation failure

`rt_shim.c:10737–10749,10760–10788`. Each bucket insertion linearly scans all existing starts. Finalization then sorts the parallel arrays by nested pairwise comparisons. With one distinct bucket per event both phases are quadratic. Growth assigns two reallocations directly to the live pointers and advances capacity without checking success. Use one array of bucket records with checked capacity arithmetic, a start-to-index map, and one final ordered traversal or O(B log B) sort. Preserve the runtime's allocation-failure policy and RC ownership. Test reverse-ordered unique starts, repeated starts and failed growth. Measure 1×, 2× and 4× cardinalities.

## Libraries and applications

### L1 · P0 · Bounded set and map joins depend on arrival order

`zed/lib/lattices/calm_lattices.zed:164–191,220–232,252–267,314–340`. With capacity one, joining {1} and {2} retains {1}, while swapping the operands retains {2}. Neither result is an upper bound for both inputs under the implemented subset order. Maps have the same behavior for different keys. This defeats deterministic merging even when all participants agree on capacity. I compiled a scratch copy of the library with a main that added 1 when `check_set_union_laws` failed and 2 when `check_map_union_laws` failed. For disjoint singleton sets and singleton maps (values 3 and 4, bounds 0–10), with bottom as the third operand, the executable returned **3**.

Choose a carrier closed under union, such as a bounded universe of keys, or add an explicit overflow top and update ordering, height and reads accordingly. Reject mismatched carrier parameters. Add exhaustive small-domain law tests that include unions exceeding capacity. Sorting the first retained keys alone would still violate the existing subset order.

### L2 · P1 · The ML library's full-range sine can return the wrong sign

`zed/lib/ml/llama/num.zed:219–241`, `num_consts.zed:84`. A compiled probe confirmed `sin_f64(1.0e20) > 0.9` while the host reference is approximately −0.6452512853. Replaying the doubling and halving loop gives a residual of 1.8955899103166374 because it reduces against one rounded value of 2π. Share a high-precision reduction kernel with the runtime and test large positive and negative inputs. If the intended ML domain is smaller, specify and enforce that domain instead of claiming full range.

### L3 · P2 · Dirty layout repeatedly searches the ancestor chain

`zed/apps/layout_engine.zed:303–324,384–404`. The upward traversal records the changed chain, then each candidate child checks `ch.any(...)`. On deep narrow trees with unchanged positions this repeatedly scans an increasingly long array. Build a set or a node-indexed dirty bitmap during the upward pass. Compare both geometry and work counts against `lay_full_batch` for a deep chain and a wide tree.

## Frontend, evaluation and diagnostics

### F1 · P0 · Checked module boundaries vanish before type checking

`zed/selfhost/zedc_full/workspace_link.zed:47–69,93–129,136–149,153–210`, `full_pipeline.zed:325–346`. The linker checks selected export names and then deletes import spans and concatenates the remaining source. It retains modules' local declarations in the shared text and does not rewrite qualified names or aliases. This loses module identity and can produce false duplicate declarations, unresolved aliases or visibility leaks. Preserve each module's scope and resolved symbol IDs through elaboration. Include tests for same-named private helpers, importing only one of two public names, and qualified calls. Preserve original source spans for diagnostics.

### F2 · P1 · Workspace metadata silently drops import and manifest information

`zed/selfhost/zedc_full/workspace_loader.zed:168–180,282–303,344–356,381–391`. The fallback for a nested `a.b` probes literal `a.b/lib.zed` after `a/b.zed`. The graph uses `pin: -1`, pin sites use `#none`, and loaded units are always tagged local with the entry package root. A failed read of a detected manifest becomes an absent manifest. This leaves downstream code without the original pin and dependency provenance. Carry parsed pin sites and true roots into the workspace, distinguish missing and unreadable manifests, and derive both path variants from normalized segments. Test nested directory modules, dependency roots, pinned imports and a failed manifest read.

### F3 · P1 · An unrelated generation can change how elaboration failure is reported

`zed/selfhost/zedc_full/pipeline_bridge.zed:223–245`, `full_pipeline.zed:204–231`. A file-wide flag is set by any loop, for or match. A subsequent `#unsupportedExpr` anywhere in the file can produce a successful check with no elaborated unit, counting declarations as functions. The second checker result at line 212 is discarded. Tie any tolerated diagnostic to the exact failed expression, report incomplete elaboration separately, and propagate intended post-check diagnostics. Compare the same unsupported expression with and without an unrelated match.

### F4 · P1 · Run verifies a constant and reports an assumed zero live count

`zed/selfhost/zedc_full/full_pipeline.zed:348–386`, `main.zed:227–238`. After interpreting main, the code builds a new one-node constant graph containing the answer and explicitly passes 0 as the post-run live count. Different programs returning the same value therefore lose their distinguishing computation in this check. Use the actual optimized graph and measured heap state, or label the execution as interpreted and omit unavailable verification fields. A test should distinguish two different computations yielding 42 and reject a nonzero measured live count.

### F5 · P1 · UTF-8 literals and query patterns lose characters

`zed/selfhost/zedc_full/ws_eval_ops.zed:163–190`, `ws_eval_step.zed:224–228`, `cli_tools.zed:73–114`, `zed/selfhost/span/source_file.zed:76–82`. Both routines slice one byte at a time and replace invalid scalar boundaries with empty text. For “café”, both bytes of é are lost. The string decoder also strips the slash on unrecognized escapes instead of parsing the complete escape. Pattern shorthand processing can rewrite text inside quoted literals. Copy intact byte runs up to ASCII delimiters and reuse the language lexer and escape decoder. Round-trip accented text, an emoji, Unicode escapes and a string containing literal pattern syntax.

### F6 · P1 · Integer division and real division collapse into one evaluator operation

`zed/selfhost/zedc_full/ws_eval_ops.zed:34–42,230–245`, `design/02-lexical-and-syntax/02-grammar-and-surface.md:130`. Both division variants return integer `div` on two integers. The value domain has no rational or floating variant. Enforce the checker’s operand rules and dispatch typed operations to the shared evaluator. Test integer `div`, illegal integer slash, a fractional result and failure handling. Do not silently truncate in a fallback.

## MCP follow-up and editor integration

### M7 · P1 · Two more type checks block bootstrap behind M6

In an isolated source copy I redirected both M6 imports and ran `/tmp/stage2_full emit-obj "$PWD/zed/selfhost/zedc_full/boot_main.zed" out.o`. It stopped at `zed/selfhost/zedc_full/mcp_install.zed:224–232,290–295`, argument 6, “expected fn(..), got fn(..)”. Substituting named functions for the EOF and no-op callbacks let that seed advance to `zed/selfhost/check/elab/kernel_unit_rw.zed:180–208`, “expected int, got num_int::Int” in `eval_unit_rw_int`. Neither change was made to the working tree. These are successive seed compatibility failures. They do not identify which side of each type check is wrong.

Reduce the lambda case to a nullary callback passed both ways, print callback arities, argument types and effects in type errors, and explicitly check the payload representation of `#int(n)` before pushing to `[int]`. Use checked conversion if required, including a test outside machine range. Repeat to a complete build before treating the import repair as sufficient.

### M8 · P1 · The unified installer bypasses target selection

`zed/selfhost/zedc_full/{boot_main.zed:101–104,main.zed:404–407,mcp_install.zed:170–194,214–249,290–295,mcp_install_main.zed:233–268}`. The standalone path supplies a terminal reader and writer. The unified CLI hardcodes a non-terminal call. A bare install in a terminal can therefore update every detected harness without displaying the selector. Share the live terminal adapter across entry points and require a deliberate batch choice for broad writes. Exercise an interactive cancel, a one-item selection and a headless dry run against two detected harnesses with a recording filesystem.

### M9 · P2 · The AST matcher schema leaves the client guessing

The installed `tools/list` gives `lsp_ast_match.where` type `array` with no item schema. The connected tool binding exposed string items. Direct stdio rejected `["same_ast($x,$y)"]` with `E_PAT_SYNTAX` and accepted `[{"same_ast":["$x","$y"]}]`. The corresponding definition at `zed/selfhost/zedc/mcp_schemas.zed:210–216` also only says array. Emit an explicit object item schema, describe each relation's operands and include a complete example. Round-trip a generated client against the live handler. This is independent of the lost connection.

### E1 · P1 · Stale child events can terminate a replacement editor session

`zed/tooling/vscode_ext/src/lspClient.js:165–225,255–263,453–552`. An old process can emit exit or data after close or a parse failure and affect the current process's pending map. Parse failure drops the process reference without shutting it down. MCP retains the partial text buffer. Stderr is discarded, exits lose the code and signal, and write errors are ignored on LSP or unhandled on MCP. Pending requests and LSP shutdown have no deadlines. Scope buffers, listeners and promises to one child. On failure detach it, settle its requests exactly once, close it with a bounded grace period, and retain bounded error diagnostics. Test a late exit after restart, invalid JSON followed by reconnect, a broken pipe, and a child that never answers shutdown.

### E2 · P2 · Concurrent editor requests initialize MCP twice

`zed/tooling/vscode_ext/src/lspClient.js:530–545`. With a recording request stub, concurrent `callTool("dev", {file})` and `listTools()` emitted two empty initialize requests. The tool request flattened the file beside the name. The local CLI tolerates this form. Share an in-flight initialization promise as the LSP client does, negotiate version and capabilities, send the initialized notification and use `{name, arguments: args}`. Test the wire messages with a strict fake peer and verify one initialization per child, including retry after failure.

## Packaging and documentation

### PK1 · P1 · The flake cannot obtain its bootstrap tool or install the result

`flake.nix:34–58`, `scripts/build_pure_zed_release.sh:271,311–314`. The derivation requires an ambient `ZED_BOOTSTRAP_BIN` during build without declaring it as an input. A normal isolated builder has no such variable or host path. Even with a supplied seed, install reads `dist/out/zedc` where the build places the target-suffixed file. Supply a pinned executable store input by host and copy from the staged bin directory. Test a sandboxed flake build and execute all three installed personas. This was a source review, with no Nix build.

### PK2 · P1 · A failed mise/asdf download reports success

`packaging/mise-asdf/bin/install:3–6`. The inner shell returns the status of the last pipeline command. With a local stub `curl` returning 22 and an empty temporary installation path, the plugin exited 0 with no installation. The streamed installer also runs before its complete contents are available. Download to a private temporary file, check success and the expected release identity, then execute it and verify the resulting commands. Test a failed and a truncated download.

### PK3 · P2 · Updating the CLI can leave mixed versions

`packaging/install.sh:69–83`. The installer copies each binary before checking the next one and suppresses failure from the final version check. A valid archive checksum alone does not ensure the required files or working host binaries. Verify all three and run the staged version checks first. Install as a unit using a versioned directory and switch the active path atomically, or roll back failed updates. Test a missing third file with an existing working installation.

### D1 · P1 · Playground release checks accept an incomplete runtime

`scripts/update_docs_site_release.sh:55–85`, `docs/site/runtime/playground_wasm.js:21–44,67–76`. The shell checks four export names without kinds. The JS loader also omits `check_zed` and `format_zed` from initialization checks even though it exposes both operations. A release can pass validation and fail on first check or format. Share a validator, instantiate the candidate, check memory and all five functions, then perform a small evaluate, check and format round trip before promotion. The checked-in module passed validation and the workbench tests.

### D2 · P1 · Site regeneration can erase the previous API before failing

`scripts/update_docs_site_release.sh:75–80,88–110`, `zed/selfhost/zedc_full/{target_types.zed:104–106,main.zed:352–355,cli_parse.zed:435–468}`. The build fallback requests `wasm32-unknown-unknown`, outside this CLI's target set. The docs branch deletes the API tree and invokes `doc --out DIR SOURCE_DIR` against a single-file parser that rejects `--out`. Implement and smoke-test the directory generator and browser target or choose an explicitly compatible producer. Build both into temporary destinations, validate all indexes, links and the ABI, then replace the site. Assert the old site survives a generator error.

### D3 · P2 · The runtime regression suite stops at a design document

`docs/site/runtime/test_audit_regressions.mjs:251–278`. Node failed at line 271 on `design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md` (541 lines against 500). A separate scratch run changed only that assertion to a log. It reported this single file and reached `AUDIT_JS_REGRESSIONS_OK`. The original standalone suite remains red. Include it in `docs/site/package.json` and separate documentation checks so later widget cases run independently. Split the long chapter if the limit is current. Use `fileURLToPath` and normalized relative paths. The adjacent “393” check only excludes two older counts. Compare declared counts with the diagnostic catalog.

## Dispatch and test quality

### C8 · P0 · Unsupported targets silently drop verification requirements

`zed/selfhost/zedc_full/main.zed:304–329`, `boot_main.zed:77–89,114–126`. Both build and emit remove the wire flags before parsing. Only x64 Linux routes them to a verifying function. Other targets can proceed normally under `--verified-only` or omit a requested report. Even explicitly spelling the default target changes which dispatch path handles a positional emit. Parse once, route by normalized target and mode, and reject unsatisfied verification or reporting requests before writing output. Test implicit and explicit x64 parity and each unsupported target with both flags.

### Q1 · P1 · The release suite omits whole families of tests

`scripts/build_pure_zed_release.sh:358–413`. Expanding the checks and test loops against this tree yields 224 distinct roots, including two check-only files, and 236 files after a static import walk. A lexical search identified 4,863 Zed files with a zero-argument `test_*` declaration or `test {` pattern. Of these, 4,641 lie outside that estimated closure, including 3,771 under selfhost, 295 under tests, 276 under backend and 202 under lib. This estimate counts candidate files. It cannot establish how many tests ran. Strings, fixtures and workspace-specific resolution can change the estimate. The script has no direct selection for `zed/lib/lattices/tests/calm_lattices_tests.zed` or `zed/selfhost/stage1_driver/tests/riscv64_emit_obj_tests.zed` for example.

Generate a test manifest from parsed declarations and declared fixture workspaces. Classify compile-fail cases with expected diagnostics. Compare discovered and executed IDs by package and target. Give exclusions owners and reasons, and label the present subset as smoke tests until execution is reconciled.

### Q2 · P1 · A test command with zero tests can pass

`zed/selfhost/zedc_full/{ws_eval.zed:345–415,full_pipeline.zed:406–415,main.zed:240–249}`. The counters start at zero. Only evaluation failures set an error. The zero summary is a success and the release shell checks only exit status. A renamed test or wrong workspace can go green. Require a nonzero count in test jobs unless explicitly marked compile-only. Test empty, renamed, imported-only and failing modules. Record which module contributed each test so an imported test cannot hide an empty intended suite.

### Q3 · P1 · Backend regression tests can pass when production behavior changes

`zed/tests/part23_six_target_wasi_release_audit_test.zed:21–40` implements another path checker. `zed/tests/part19_backend_adversarial_audit_test.zed:118–127` asserts constant expressions about integer bounds and byte values without invoking the codec. Import the production functions. Use the independent model as an oracle, feed boundary cases to both, and compare actual bytes and rejected inputs. Confirm the suite fails after a deliberate incorrect return in a scratch build.

### Q4 · P1 · Unknown rewrite safety is treated as secret-safe

`zed/selfhost/opt/egraph/cert/policy.zed:49–58,84–99`, `tests/eg_al_cert_core_tests.zed:234–235,269–270` under the same egraph directory. The helper maps an invalid tag to the strongest safety claim. The test compares each result to itself, so it cannot detect any policy change. Reject unknown tags at construction and propagate that error before emitting a certificate. Assert all valid mappings and errors for −99 and 3. This concerns the constructor. It does not establish that a separate replay checker accepts such a certificate.

### Q5 · P2 · Float special-value tests accept the fallback

`zed/backend/gpu_full/tests/quant_tests.zed:144–157`. The NaN and infinity cases each accept either self-equality or its negation. Even the error sentinel 9.0 satisfies those conditions and the negative-zero self-comparison. Require successful decoding, then check the format's specified NaN class, saturation or signed infinities and the zero sign bit. Run an unsupported-format case separately. Ordinary NaN self-inequality tests elsewhere are intentional.

### Q6 · P2 · Benchmark failure reads a value that may never have been assigned

`benchmarks/c_vs_zed/ecdsa_p256_verify/ecdsa_p256_verify.c:458–468`. Clang reports `-Wsometimes-uninitialized`. A failed prerequisite short-circuits the call that sets `s_got`, then line 466 copies it unconditionally. Return a failed self-test immediately before consuming any unset output. Test the failure path and keep it out of timing measurements.

## Further correctness checks

### T12 · P1 · Computing window boundaries overflows before aggregation

`zed/selfhost/stage1_driver/rt_shim.c:10720–10725,10808,10839–10844`. With a single boxed four-word event `[INT64_MIN,0,0,1]`, width 3 and lateness 0, Clang UBSan stopped on `-3074457345618258603 * 3` at line 10808. Floor division is correct. The corresponding window starts outside the signed time domain. Sliding windows also compute `ts - wsize + 1`, `j * slide` and `bstart + wsize` without range checks, then increment an inclusive index even at its maximum. Compute bounds in a checked wider domain and define whether an unrepresentable boundary is rejected or clipped. Break after the final index before incrementing. Test both time extremes, widths 1 and 3, and nondivisible slides under UBSan. Later local edits to end-time and watermark handling still contain the start multiplication.

### L4 · P1 · LVar reads can disagree across schedules despite successful proofs

`verify/lean/MonotoneFixCalmBarrierSound.lean:70–90,1062–1085,1102–1114`, `zed/lib/lattices/calm_lattices.zed:335–359`, `zed/lib/lattices/tests/calm_lattices_tests.zed:163–196`. The Lean join theorem requires both upper-bound laws violated by L1. Independently the Lean read returns the **threshold witness** t whenever t ≤ s. The library accepts any predicate and returns the **current state**. For threshold ≥50, one successful read can return 65 and another 90. The allowed predicate “exactly 65” can even go back to pending at 90. Both behaviors fall outside the proven contract.

Expose a comparable threshold and return its stable witness. For user predicates require a monotonicity argument and a stable projection, or label the API as a snapshot read and reserve exact final reads for frozen cells. Cross-test several permutations and compare successful values, including two different states above threshold. Prove or check the concrete carrier laws before using the abstract theorem.

### L5 · P1 · JSON round trips can silently change numbers into null

`zed/lib/codec/json_csv.zed:96–100,177–210,360–365` and `json_stream.zed:209–241,450–455` in that directory. A compiled probe parsed `1e400` as a number and serialized it as `null`. Scaling overflows the finite f64 domain and formatting substitutes a different JSON type. Return an explicit range error at parse time or retain the decimal lexeme for exact output. Define formatting errors for nonfinite values constructed directly. Test the largest finite value, barely larger exponents, tiny nonzero numbers, negative zero and both signs through both parsers.

### L6 · P2 · Both JSON serializers rebuild every sorted prefix

`zed/lib/codec/json_csv.zed:344–358`, `zed/lib/codec/json_stream.zed:428–442`. Each new member scans for an insertion point, then copies the entire previous collection into a new array even for already ordered input. This copies n(n−1)/2 old entries. Share a stable sort over member indices or slices with O(n log n) comparisons. Retain the declared duplicate-key order. Compare output and total allocations for ascending, descending and repeated keys.

### R4 · P2 · A malformed bootstrap index compares equal

`zed/bootstrap/fixpoint.zed:73,247–248,267–282`. A compiled probe constructed a `FixpointDigestIndex` with count 1 and all five arrays empty. Comparing it to itself at slot 0 returned match. Counts pass the initial guard and every missing field becomes zero. Validate lengths at construction and reject invalid indices before lookup. Add cases with each individual array truncated, missing slots on both sides and unequal counts. The release script uses a separate object comparison, so this result applies to the helper.

### B10 · P2 · Flat RISC-V imports depend on staging order

`zed/backend/riscv64_full/liveness.zed:8,21` and `tests/liveness_tests.zed:14,17` import x64 helper names from unqualified `if_convert` and `lower_bigint`. The same-directory units do not define these exports. They exist at `zed/backend/x64_full/if_convert.zed:142,337` and `lower_bigint.zed:27,118` under x64. Flat staging may intentionally substitute those files. Qualify shared imports or move target-independent analysis to a shared namespace. Check both source and staged layouts with an import resolution trace. This is a portability risk inferred from the source layout.

## Idioms, maintenance and diagnostic quality

### S1 · P2 · Benchmark helpers hide failed writes

`benchmarks/c_vs_zed/cnn_backprop_im2col/cnn_backprop_im2col.zed:23–29`. A failed indexed update returns an empty array. Subsequent reads can then return zero indefinitely, yielding plausible numeric output after a single indexing defect. Validate shapes at entry, use proven in-range indexing in the kernel and make unexpected write failure invalidate the measurement. Keep intentional padding reads distinct from failed state updates. Include a deliberate bad shape in the harness.

### S2 · P3 · Carry-forward assignments obscure the updates that matter

`benchmarks/c_vs_zed/algorithms/suffix_arr.zed:191–192,298–301`. Remove unchanged primed state assignments. In the last arm retain the real reset of h. Clang also flags `state = state` at `benchmarks/c_vs_zed/nn_train/viterbi_hmm.c:230`. Express the stay branch with an explanatory comment or invert the guard while keeping random draws identical. Compare the generated data and final checksums before and after cleanup.

Formatting across Zed sources was consistent overall. The line scan found 55 lines longer than 110 characters and two nonblank lines with trailing whitespace. Both are split `else` handlers in `zed/selfhost/intern/interner.zed:264` and `zed/backend/wasm_full/simd128_lower_test.zed:142`. Keep the comments and remove the spaces at the line ends. Treat line length as a review aid and preserve literal test inputs.

### S3 · P2 · Diagnostic cleanup needs semantic confirmation

The installed MCP flags `mw` at `benchmarks/c_vs_zed/clevernet_pipeline/clevernet_pipeline.zed:340` as unused even though lines 341–343 reference it in both method classifiers and pass their result to the router. Resolve preceding type errors under the intended compiler, then minimize this case and test liveness through chained conditionals before applying any auto-removal. Distinguish primary errors from recovery warnings in machine-readable output.

### S4 · P2 · Shipped copies need a single update path

Byte comparisons show identical shell and PowerShell installers in `packaging/` and `docs/site/`, and identical grammar and snippet JSON under `editors/textmate/` and `zed/tooling/vscode_ext/`. Apply PK3 to both copies of the Unix installer. The PowerShell installer at lines 47–63 also copies before checking the complete set, uses a substring test for PATH membership and omits a native exit-code check. Preflight the complete set, compare normalized path entries individually and check the version command's exit code. Generate distribution copies from canonical sources. Keep the installer comparisons in `scripts/update_docs_site_release.sh:147–148` and check both extension assets during publishing.

## Release identity and evidence

### R5 · P1 · The package version and installed tools disagree

`scripts/build_pure_zed_release.sh:245–267,286–314`, `zed/selfhost/zedc/commands.zed:60`, `zed/selfhost/zedc_full/{main.zed:66–67,276–284,multicall.zed:43–65,328,385}`. A tag such as CI's v0.9.1 names the package but the tools and protocol responses still report 0.9.0. The Homebrew template at `packaging/homebrew/zedpl.rb.tmpl:35–39` checks the actual version on all three commands. Generate version data from one validated release input before both compilation stages, use it for all personas and protocol responses, then compare each against the staged archive metadata.

### R6 · P2 · Version listing hides network errors and omits older releases

`packaging/mise-asdf/bin/list-all:3–6`. The failing local curl stub from PK2 produced an empty list with success here too. The script fetches one response without pagination and uses a line regex to interpret JSON. Check transfer status before parsing, follow pagination, parse structured tags and test multi-page and failed results.

### C9 · P2 · The package linkage count is a constant

`zed/selfhost/zedc_full/full_pipeline.zed:155–175`, `main.zed:244–249,276–284`, `tests/main_and_pipeline_tests.zed:42`. The function discards probe results, including the nested CLI exit status, and returns the length of the static package list. The test compares that list and the derived number with 22. Separate the intended package inventory from evaluated probe results. Report each failure with its package name. Inject a failing package probe and check that the status and count change.

## Changes seen during review

### B11 · P0 · ARM64 fusion moves a load across a write to the same address

In the later ARM64 code committed as `5a041299`, see `zed/backend/arm64_full/{arm64_direct_regs_ext.zed:63–90,350–371,377–382,lower_alu.zed:352–375,lower.zed:292–299,349–351,374–381}`. Matching a single-use load feeding an integer-to-f64 bitcast checks same-block membership and register availability. It marks the original load skipped and emits the memory operation at the bitcast. Register availability says nothing about intervening writes to that memory.

I reused the single-block builder in `tests/p1_rea_arm64_direct_regs_fuse_ext_tests.zed:28–51`, compiled the backend probe with the pure-Zed seed and decoded both emitted word arrays. The input in order was two parameters (pointer p and integer v), `old = load_off(p,16)`, `store_off(p,v,16)`, `x = bitcast_i2f(old)`, `ftoi(x)`, return. Both variants returned success. Ignoring stack traffic, baseline emitted **LDR then STR**. Optimized emitted **STR then LDR D**. With initial bits for 1.0 and replacement bits for 2.0, the latter reads 2.0. This was an instruction-order test on the host, without executing the ARM binary.

Require adjacency for the initial fix, or keep the load at its original position with a proven-safe destination lifetime. Allow movement only with a memory dependence proof covering stores, opaque calls and ordering barriers. Test both indexed and offset loads, an aliasing store, a disjoint store, and an intervening call. Compare returned values as well as instruction counts.

### B12 · P1 · GPU address checks cover the displacement only

In the GPU lowering added in `523b7cc7`, `zed/backend/gpu_full/zir_to_gpu_helpers.zed:136–180,183–205,243–258` tracks which buffer an address comes from. It permits adding a scalar offset, then checks the memory instruction's immediate displacement for divisibility by eight. That leaves the alignment of the computed address unproven. An offset of four added to an aligned base followed by a displacement of zero reaches the displacement check as aligned. `zir_to_ptx_lower.zed:222–230` uses byte addresses. `zir_to_spirv_lower.zed:394–407` shifts the byte offset right by three to obtain an element index, discarding those low bits.

Propagate guaranteed alignment through arithmetic, selection and block arguments, and require the complete effective address to be aligned or explicitly handle unaligned access. Extend `tests/zir_to_gpu_empirical_rtg_tests.zed:155–178,327–345` to compare the same total offset expressed in the address and in the displacement. Require agreement across both targets. This finding is based on source tracing. I did not run a GPU.

## Additional library and integration findings

### L7 · P1 · Sparse matrix validation accepts input that breaks lookup

`zed/lib/math/sparse_csr.zed:24–28,62–84,282–319`. The public formats require strictly sorted minor indices in each row or column. The validator checks pointer order and index bounds only. A compiled probe used one row, two columns, row pointers [0,2], indices [1,0] and values [7,5]. Validation returned true, but binary search returned 0 at (0,1) where the matrix-vector product uses 7. Duplicate indices also allow lookup and multiplication to disagree. Require strictly increasing indices within each slice, or normalize by sorting and combining duplicates in the constructor. Test reversed and duplicate indices in both orientations, including an empty row between nonempty rows.

### L8 · P2 · A diagonal matrix takes quadratic work to precondition

`zed/lib/math/sparse_csr.zed:62–81,282–305,357–369`. Jacobi validates the full matrix then calls the validating public lookup once per row. With n entries and n rows this repeats a linear traversal n times. Use a validated view with an internal lookup or scan the diagonal directly in a single pass. Keep structural errors distinct from an actual zero diagonal. Test missing and near-zero entries, and measure a doubled diagonal matrix for linear scaling.

### M10 · P1 · The separate workspace index can drop documents and cache a partial result

`zed/selfhost/zedc/mcp_lsp_queries.zed:91–143`, `mcp_lsp_bridge.zed:189–264`. With even one successful virtual-file URI, the index builder skips the entire fallback collection of cached document URIs. A document existing only in a content override can vanish. Synchronization and snapshot errors are skipped before setting `workspace_syms_valid = true`. Syncing the virtual text can also replace an unsaved version for a shared path. Define override lifetime explicitly, index the union of effective document URIs and expose partial failures without marking the cache complete. Test a virtual A, an unsaved B, an edited A and a transient indexing error followed by retry. This is the bridge that could serve M4, separate from the current unified stub.

### M11 · P2 · The new navigation tests bypass the command path

In the later working tree, `zed/selfhost/lsp/tests/doc_links_f12_hover_html_rtg_tests.zed` calls the new helpers in `zed/selfhost/zedc/lsp_rp_watcher/doc_links_query.zed:16–74` and `zed/selfhost/zedc/mcp_lsp_queries_util.zed:248–300` directly. The independent MCP bridge at `mcp_lsp_queries.zed:467–479` dispatches through `mcp_lsp_bridge_rpc.zed:130–158`. The session in `lsp_session_rpc.zed:375–405,455–456` uses `lookup_symbol_at_pos_with_docs` from `lsp_session_rpc_index.zed:346–378`. The unified CLI has the separate path described in M4. A passing helper test cannot establish transport behavior.

Consolidate resolution behind a single entry point. Round-trip the same source and documentation positions through the actual stdio handlers. Use an imported name, a non-BMP character before it, a path containing a space or #, and a changed dependency overlay. The new model helper also synthesizes `file:///ws/` URIs and rebuilds the entire document map per lookup. Resolve URIs against the real workspace with proper encoding and maintain the effective map incrementally.

### W1 · Snapshot observation · A concurrent merge was incomplete

During the later scan the Git index had three stages for `zed/selfhost/stage1_driver/mod_topo.zed` with conflict markers at lines 250, 290 and 337. This was a transient working-tree observation, separate from the original build failures. One side uses sibling-aware dependency lookup while the other adds a fast path for a single import with direct name lookup. Preserve sibling-first resolution in both paths. Test a single import when both a sibling and a root unit exist, several imports, duplicate dependencies, missing units and self-cycles. Recheck the resolved file before building. The AST scan counted the file as parsed even with markers present, illustrating the limits of that counter.

**Follow-up on W1.** The later file I checked had no markers and called `resolve_dep_in_id_map` in both branches at lines 252 and 271. Git still listed the path as unmerged at that check. Git no longer listed the file as unmerged by the final comparison at `da68f4ac`. I did not stage or alter it.

### M12 · P1 · Request parsing confuses envelope fields with arguments

`zed/selfhost/zedc/protocol_commands.zed:96–129,195–206,293–316`. The general field extractor searches the root, params and nested arguments. Consequently a request with an ID and a method only inside params can be dispatched as if the envelope contained the method. Unsupported IDs, including explicit null, are rewritten to the string "0". A legitimate request with that string ID can receive an unrelated response. The handler also parses the entire line separately for validation, method, ID presence, ID value, tool and arguments. Parse once, validate the envelope and version, preserve the ID type or reject invalid requests with a null ID, and restrict tool inputs to the argument object. Keep any legacy flattened input in an explicit compatibility adapter. Test absent vs null IDs, string vs numeric IDs, nested-only methods, conflicting keys and a large document override.

## MCP reproduction notes

These probes use the installed CLI in a source snapshot. They isolate the transport investigation in M1 from the self-hosted code in M2–M4. The first command completed 200 consecutive requests with matching outer IDs, no MCP error flags and exit code 0 in one process. This tests a buffered workload on one file. It supplements the earlier request-by-request replay with the write end open.

```bash
python3 - <<'PY' | ZED_COMPILE_JOBS=1 zedc mcp --root .
import json
for i in range(1, 201):
    args = {"file": "zed/selfhost/span/types.zed"}
    params = {"name": "lsp_diagnostics", "arguments": args}
    print(json.dumps({"jsonrpc": "2.0", "id": i, "method": "tools/call", "params": params}))
PY
```

A single request in a fresh process also reproduced exit 137 here, even with one compilation job. In a trace, the server opened hundreds of Zed files while traversing imports and stopped before replying. There was no JSON-RPC error. That makes the size and shape of the loaded workspace worth measuring, but it does not establish an out-of-memory event, a compiler panic or the origin of the signal. Keep process supervision logs outside the child process group during diagnosis.

```bash
ZED_COMPILE_JOBS=1 zedc mcp --root . --once <<'RPC'
{"jsonrpc":"2.0","id":265,"method":"tools/call","params":{"name":"lsp_diagnostics","arguments":{"file":"zed/selfhost/check/tests/mz_shd_shard45b_tests.zed"}}}
RPC
```

The broad AST query below completed on the initial 12,246 files and later on 12,311 files. I used the same pattern on the four added GPU files in their own directory. Attempts to rerun all 12,315 at once ended with status 137. The result of interest is inside the first text content block. Inspect the parsed, typechecked and truncation fields separately.

```bash
ZED_COMPILE_JOBS=1 zedc mcp --root . --once <<'RPC'
{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"lsp_ast_match","arguments":{"pattern":"$x == $y","where":[{"same_ast":["$x","$y"]}],"max_files":14000,"max_matches":1500}}}
RPC
```

## Coverage and verification record

The primary review used a copy of tracked and nonignored untracked paths at the start. The working tree changed substantially while the audit ran. I checked additional batches and took a second full inventory at `dca9c60e5bee0be5b735c298e5c9ca5ae58e1f71` including staged, unstaged and untracked sources. Four newly added GPU files were then checked separately. The combined second inventory matched the working tree byte for byte at `da68f4aca25d3687bf560adc96eceaf0f8b801c4` plus local modifications and untracked sources. It excludes the two audit reports themselves and deduplicates unmerged index entries. Both inventories exclude Git internals, ignored build outputs and external dependencies. A commit ID alone cannot reconstruct the uncommitted inputs.

| Measure | Initial snapshot | Later snapshot |
| --- | ---: | ---: |
| Unique files including binary assets | 13,705 | 13,792 |
| UTF-8 text files | 13,701 | 13,788 |
| Text lines including blank lines | 4,670,761 | 4,712,429 |
| Zed files | 12,246 | 12,315 |
| Zed lines | 3,706,366 | 3,737,959 |
| C files | 294 | 300 |
| Lean files | 453 | 459 |
| MCP AST files parsed | 12,246 | 12,315 |
| Files typechecked by that AST request | 0 | 0 |
| Identical-operand equality matches, untruncated | 149 | 152 |
| Import declarations recognized by the independent scan | 102,428 | 103,128 |
| Estimated bootstrap dependency files | 2,830 | 2,873 |
| Release script check or test roots | 224 | 224 |
| Test-shaped files outside the estimated release closure | 4,641 | 4,667 |

**Line coverage.** Automated passes visited every text line, including later changed and newly added files. They checked file identity and style, suspicious fallback values, ignored failures, constant results, repeated operands, allocation and I/O sites, loop concatenation, stubs, proof markers and packaging placeholders. A separate import and declaration scan resolved candidate modules by path and checked exported names. I manually followed selected control and data paths, reviewed candidate findings and wrote focused probes. This is **partial semantic coverage**. I did not individually read and verify all 4.7 million lines, audit binary internals or execute every target and test. Counts of pattern hits, import candidates and parser successes cannot be used as counts of defects or as proof that remaining code is correct.

**Diagnostics.** Separate direct MCP `lsp_diagnostics` calls returned usable item lists for 2,564 distinct paths from the initial inventory. Of these, 1,711 had no items, 75 had warnings without errors and 778 had errors. The sample favors smaller import graphs because of repeated transport termination. It includes negative test cases, incomplete staging layouts and code using a different language generation. I did not infer an error rate for the repository. The installed server reported 647 silent-sentinel warnings, 166 unused-value warnings, 104 unreachable handlers and 87 redundant next-state assignments. See S1–S3 for how to triage them.

| Diagnostic sample | No items | Warnings only | At least one error |
| --- | ---: | ---: | ---: |
| Benchmarks | 89 | 17 | 192 |
| Selfhost | 576 | 4 | 19 |
| Libraries | 173 | 35 | 222 |
| Tests | 438 | 2 | 247 |
| Backends | 174 | 4 | 27 |
| Other Zed sources and docs | 261 | 13 | 71 |

**Checks performed.**

- The native Linux bootstrap failed with each of two seeds as recorded in R1 and M6. No complete stage comparison, native suite, platform signing or deployment ran. The full formatter check was also interrupted. No formatter changes were applied.
- Lean 4.36.0 passed `scripts/check_lean_proofs.sh` with `--trust=0` and warnings as errors for 453 files and a separate batch of six added proofs. This verifies the submitted formal models subject to their stated assumptions. See L1 and L4.
- Clang syntax and warning checks covered 294 original C files, six additions and the changed runtime. The two initial warnings are Q6 and S2. Focused host programs exercised the runtime under UBSan and compared numerical results with libm. Small Zed probes used the local pure-Zed seed, a scratch entry point and the release script's C entry and runtime objects. These probes do not require a functioning unified CLI.
- `bash -n` covered 13 shell scripts and two extensionless plugin commands. YAML parsing identified seven workflows and 54 shell steps checked for Bash syntax after substituting expressions. These checks do not evaluate GitHub conditions, runner images or action outputs.
- Node syntax checks covered 27 JS and 15 MJS files. All 38 JSON files parsed. The channel renderer completed with synthetic checksums for six archive names. The generated Homebrew Ruby, two PKGBUILDs, Scoop and Omarchy JSON, and Chocolatey XML passed syntax or parsing checks. No packages were published.
- TextMate verification passed 39 corpus files and 18,327 tokens with zero unscoped tokens. Both VS Code extension test scripts passed. The checked-in Wasm passed `wasm-validate`. The site `npm test` passed verification, workbench, reactive and visualizer tests. The standalone regression in D3 is absent from that npm script. A separate path check found no missing files among 53,341 relative href/src references in 211 HTML files. It excluded root-relative links, external URLs and fragment-only references.
- The three PNGs are identical copies. I did not regenerate the checked-in Wasm from the current sources. Passing browser tests on this artifact cannot establish the result of a fresh release build.
