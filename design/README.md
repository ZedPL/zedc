# The Zed Language Specification & Architecture

This directory contains the authoritative specification and implementation architecture for the **Zed** programming language. It defines the language from its founding dataflow premise through its lexical and syntactic grammar, core 7-generator semantics, set-theoretic type and domain system, facets and verification kernel, compilation and runtime model, and tooling and self-hosting architecture.

Every document in this specification is synchronized with the executable artifacts in this repository:

- **LLM & Quick-Reference Authoring Prompt (Canonical `DotAssign` Idiomatic Zed, also served verbatim via `zedc skill --full`):** [`ZED_AUTHORING_PROMPT.md`](ZED_AUTHORING_PROMPT.md)
- **Normative PEG Grammars:** [`../zed/grammar/lexical.peg`](../zed/grammar/lexical.peg), [`../zed/grammar/syntax.peg`](../zed/grammar/syntax.peg), and [`../zed/grammar/notation.peg`](../zed/grammar/notation.peg)
- **Pure-Zed Runtime (`zed/prelude/rt_*`) & Standard Prelude (`ZedPL/libzed`):** [`../zed/prelude/`](../zed/prelude/) builds `libzed_rt_pure.a`; user-facing standard prelude modules (`core/prelude.zed`, `math/{prelude,algebras}.zed`, `linalg/structured.zed`, `codec/{layer,bin_layers,text_layers}.zed`, `text/text.zed`, `collections/{search,bimap_dyn,btree,btree_scan,deque,interval_set}.zed`, `sys/cli/{args,args_parse}.zed`) ship in [`ZedPL/libzed`](https://github.com/ZedPL/libzed) and resolve automatically by default
- **Reference Corpus (31 End-to-End Programs):** [`../zed/corpus/`](../zed/corpus/)
- **Workspace Engineering & Style Standards:** [`../docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md)
- **Repository Overview:** [`../README.md`](../README.md)

---

## Normative Conventions

Throughout `design/`, normative requirements and informative explanations are explicitly separated:

- The key words **MUST**, **MUST NOT**, **REQUIRED**, **SHALL**, **SHALL NOT**, **SHOULD**, **SHOULD NOT**, and **MAY** denote normative conformance requirements (following RFC 2119). A conforming Zed compiler, interpreter, verifier, or formatter obeys every **MUST** / **SHALL** rule in the chapters covering its supported language profile and target backend.
- Callout blocks labeled **Note (informative)**, **Rationale (informative)**, and **Example (informative)** provide motivation, comparisons, or illustrations; they do not add requirements beyond the normative rules.
- Where prose in Part II and a grammar production in `../zed/grammar/{lexical,syntax,notation}.peg` appear to disagree on token acceptance, the PEG file defines the syntactic acceptance boundary and the prose defines the static-semantic rejection and repair rules applied after parsing.
- Typing judgments in prose use spaced colons (`e : T`); valid Zed source text writes colons flush against names (`x: T = e;`). Lines marked `// ✗` inside code blocks denote programs that a conforming compiler **MUST** reject.

---

## Specification Map (7 Parts, 36 Chapters)

### [Part I — Philosophy and Overview](01-philosophy-and-overview/README.md)

Foundational goals, the acyclic dataflow premise, an example-driven tour of the surface language, and tracked open design questions.

| Chapter | Title | Scope |
|---|---|---|
| [I.1](01-philosophy-and-overview/01-design-philosophy.md) | Design Philosophy, Goals & Pillars | Fundamental Principle, `G1`–`G10`, formal limits, structural consequences, query-iteration duality, Universal Partial Evaluation, `P1`–`P13`, conceptual language strata, non-goals |
| [I.2](01-philosophy-and-overview/02-language-overview.md) | Language Overview & Power Gallery | End-to-end tour of Zed's surface constructs and 20 representative programs illustrating core mechanisms |
| [I.3](01-philosophy-and-overview/03-open-design-questions.md) | Open Design Questions & Surface Ratifications | Tracked open language-design items and ecosystem API ratifications with working defaults |

### [Part II — Lexical and Syntactic Structure](02-lexical-and-syntax/README.md)

Exact tokenization, PEG surface grammar, disambiguation, kernel desugaring, and canonical round-trip formatting.

| Chapter | Title | Scope |
|---|---|---|
| [II.1](02-lexical-and-syntax/01-lexical-structure.md) | Lexical Structure | UTF-8 NFC & BOM checks, 12-codepoint `Bidi_Control` ban, ASCII identifiers, 36 keywords, numbers, strings & interpolation, atoms, annotations, infix tokens, comments |
| [II.2](02-lexical-and-syntax/02-grammar-and-surface.md) | Surface Grammar & Desugaring | PEG notation, `HEAD` flag, mandatory `.acc`/`.acc'` (`E_SYN_UNDOTTED_FIELD_REF`), strict non-bound `if`/`for` semicolon hygiene (`E_SYN_EMPTY_STMT`), `@unboxed` flat structs, monomorphized `Handle(T)`/`Assets(T)` generics, `@borrowed` FFI, 15-tier expression ladder, type & pattern ladders, remap/join calculus, embedded grammars, `DocFence`, kernel desugaring |
| [II.3](02-lexical-and-syntax/03-canonical-formatting.md) | Canonical Minimal-Parentheses Formatting | Round-trip fixed-point laws, AST-only formatter purity, precedence constants, head-safety & block-start guards, layout & trivia rules |

### [Part III — Core Calculus and Operational Semantics](03-core-calculus-and-semantics/README.md)

The 7-generator pure semantic kernel, values, keypaths, collections, generations, streams, DBSP incrementality, and capability ports.

| Chapter | Title | Scope |
|---|---|---|
| [III.1](03-core-calculus-and-semantics/01-kernel-calculus.md) | The 7-Generator Kernel Calculus | `fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, `port`; evaluation order independence; algebraic kernel laws |
| [III.2](03-core-calculus-and-semantics/02-values-and-equality.md) | Values, Morphisms & Equality | Universal morphism model, structural records & tuples, IEEE `totalOrder`, failure atoms, extensional equality |
| [III.3](03-core-calculus-and-semantics/03-collections-and-remapping.md) | Collections, Keypaths, Remapping, Joins & Spreads | Keypath provenance, remap collision law, witness catalog, BiMap `K <-> V`/`.inv` (`#143`), direct-array `first`/`last`/`fold`/`flatMap`/`StrJoin` (`#138`, `#144`), grouping, ordering, scans, 3-region joins, collection spreads (`...`, atom-aware `...?`, literal `if`/`for`) |
| [III.4](03-core-calculus-and-semantics/04-generations-and-recursion.md) | Generations, Loops & Recursion | Time-ordered frames (`-1` sentinel, `t`), `while`/`until`/`break;` checkpoints (`U_k`), `#skippedByBreak`, definedness & lattice `fix` |
| [III.5](03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md) | Streams, Waves & DBSP Incrementality | Ordered streams, bounded epoch waves, `Z^-1` delay, differential delta operators, arrangement sharing, push-pull fusion |
| [III.5b](03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md) | Default-Local & Dot-Exposed Blocks | Default-local `x = e` vs dot-exposed `.x = e`, block-level `local` retirement, outer-scope `x' = f(x)` bare-return exception, single-mutation loop lattice, nested `if..else` three-form trichotomy, `.x` lifting & union return typing |
| [III.6](03-core-calculus-and-semantics/06-ports-capabilities-and-units.md) | Ports, Capabilities, Codecs & Units | Pure-by-default I/O via `MainArgs`, capability grants, Windows Unix-structured paths (`/c/...`, `//server/share/...`), replay determinism, lossless codecs, unit/module system & `@hash` pinning |
| [III.7](03-core-calculus-and-semantics/07-event-loops-and-multiplexed-io.md) | Event Loops & Multiplexed I/O *(Planned)* | Multi-port/stream `EventLoop` reactor, `WaitMode` (`#registered`/`#poll`/`#blocking`), chronological sequencing, keep-alive, reopen backoff supervision, port liveness FSM, `#serial`/`#concurrent`/`#keyed` dispatch, two-tier backpressure |

### [Part IV — Type System, Domains, Facets and Verification](04-type-system-and-verification/README.md)

Set-theoretic semantic subtyping, polynomial abstract domains, bidirectional checking, facets, numerics, proofs, and diagnostics.

| Chapter | Title | Scope |
|---|---|---|
| [IV.1](04-type-system-and-verification/01-set-theoretic-types.md) | Set-Theoretic Types & Subtyping | Carriers, unions/intersections/complements/differences, DNF, open/closed records, coinductive subtyping, emptiness |
| [IV.2](04-type-system-and-verification/02-domains-and-solvers.md) | Domains & Tractable Relational Solvers | Exact intervals, finite sets, congruences, IEEE float intervals, `O(n log n)` difference/UTVPI/acyclic-linear core, WTO solver, deterministic structural refusal |
| [IV.3](04-type-system-and-verification/03-checking-and-narrowing.md) | Type Checking, Narrowing & Overloads | Bidirectional Rules 1–6, occurrence narrowing, failure-atom bubbling (`else #atom -> d`), exhaustive `match`, UFCS & overload dispatch |
| [IV.4](04-type-system-and-verification/04-facets-units-and-security.md) | Facets, Physical Units & Security | Unified facet mechanism, dimensional analysis (`Q^n`), affine/log units, taint tracking, sanitizers, `@cryptosafe` constant-time guarantees |
| [IV.5](04-type-system-and-verification/05-numerics-and-approx.md) | Numerics, Linear Algebra & Opt-In Approximation | Strict IEEE `f64`/`f32` default, precision lattice, `@approx`, `Fixed(m, n)`, `Quant(...)`, seeded stochastic rounding, Option A byte-packed primitives + Hurwitz `[Complex]`/`[Quat]`/`[Oct]` + opt-in `@dense` word-granularity arrays, tensors, forward/reverse AD |
| [IV.6](04-type-system-and-verification/06-contracts-and-proofs.md) | Contracts, Laws, Cost Bounds & Proof Kernel | `@ensure`/`@invariant`, discharge ladder, symbolic Taylor error bounds, `@cost` assertions, sealed `zed-verify` certificate kernel |
| [IV.7](04-type-system-and-verification/07-diagnostics-and-repairs.md) | Diagnostics & Verified Repair Menus | 4-part rejection contract (witness, span/rule-hash, verified closed repair menu, causal derivation), root-cause cascade suppression, `OptFallback` (`--opt-notes`), stable `--suppress` hashes |

### [Part V — Compilation, Staging, Optimization and Runtime](05-compilation-and-runtime/README.md)

ZIR representation, interleaved checking and partial evaluation, certificate-verified optimization, codegen targets, runtime, and C FFI.

| Chapter | Title | Scope |
|---|---|---|
| [V.1](05-compilation-and-runtime/01-zir-and-memory.md) | ZIR Representation & Perceus Memory Planning | RVSDG graph arena, typed `EdgeFact`s, alpha-invariant BLAKE3 addressing, borrow inference, exact RC, Perceus reuse, contification |
| [V.2](05-compilation-and-runtime/02-interleaved-check-pe-dag.md) | Interleaved Check/PE DAG & Multi-Stage `mix` | Fact-level `CompileDag`, `pe_dirty` zero-duplication barrier, binding-time specialization, `::zir` introspection, `ends()` |
| [V.3](05-compilation-and-runtime/03-optimization-and-certs.md) | Algebraic Optimization, Fusion & Certificates | 28 algebraic laws, Weld builder fusion, congruence-closure e-graphs, cost models, independent `zed-verify` certificates |
| [V.4](05-compilation-and-runtime/04-codegen-and-targets.md) | Code Generation & Execution Targets | SSA JIT/AOT (`< 1 MB` static binary, DWARF5), SIMD, opt-in quantization lowering, Wasm, direct pure-Zed Kintex-7 `.bit` FPGA backend (`--target=kintex7 --part=xc7k70t --emit=bit\|fasm\|sv`, bit-exact `int[0..=N]` / `int[lo..=hi]` hardware synthesis & bounded CDCL SAT LUT6/miter), GPU/MLIR, four standalone `main` binaries (`zedc`/`zedc.wasm`, `zedc-cross`/`zedc-cross.wasm` + `12` orthogonal `libzed_be_*` × `libzed_os_*` `ZABI v1` plugins in `<prefix>/lib[64]/zed/backends/`, `zedi`, `zedsh`; `@export("c")` isolation, shared `ZedRtContext`, W^X `.zed_got` + `Zed-RELRO`), and Zero-C-Shim pure-Zed runtime (`libzed_rt_pure.a`, Wave-0 `__rt_*`, CRT-free `_start`, `444`-symbol C-shim elimination) |
| [V.5](05-compilation-and-runtime/05-runtime-and-parallelism.md) | Runtime, Work-Stealing Parallelism & Arenas | 16-byte `Word` ABI, Zero-C-Shim pure-Zed runtime (`libzed_rt_pure.a`, `--zero-c-shim`), `FlatMap`/`PMap`/`PVec`/`PAM` `RC == 1` fast paths (`#142`), share-analyzed RC, heartbeat work-stealing scheduler, typed value-returning `par_map` / `par [...]`, bit-identical parallel folds, `@memoized` arenas |
| [V.6](05-compilation-and-runtime/06-ffi-and-interoperability.md) | Foreign Function Interface & Interoperability | `@foreign`, `@borrowed` zero-copy `(const T *, len)` slice FFI (primitives, Hurwitz, `@unboxed [T]`, raw-byte `@dense [T]`) + unique `RC == 1` out-buffers, `@export("c")`, symmetric `O(n)` DAG-preserving arena marshaling, handle safety (`#lost`), isolation boundaries |
| [V.7](05-compilation-and-runtime/07-reactivity-and-staging-theory.md) | Unified Theory of Reactivity, Hoisting & Multi-Axis PE | Five-tier `ChangeStratum` lattice, hot-path transitive closure, soft-reactive hoisting, four-axis `ReactivityProfile`, closed-form memo/LUT admission, live playground workbench |
| [V.8](05-compilation-and-runtime/08-inverse-futamura-and-live-evolution.md) | Inverse-Futamura Compiler & Live Evolution | Compiler-as-interpreter projections, W^X `LiveCodeTable` dynamic splicing, reactive single-function early-cutoff swapping, leak-free Perceus state reconciliation, 4-tier `LivePatchEngine` |
| [V.9](05-compilation-and-runtime/09-perceus-resources-and-idempotency.md) | Perceus Resources, `idempotentWrite` & Auto Swap-Out | Universal `ResourceSpec` (`init`/`onError`/`close` owned by Perceus `rc == 0` with `close_once`), `idempotentWrite` effect trait ($`0 \not\equiv 1`$ vs. $`1 \equiv 2`$) certifying `retry`/`hedge`/rewind/coalescing, and nested container auto swap-out (`cs[c]*.method(...)`, `RC == 1` preservation) |
| [V.9b](05-compilation-and-runtime/09-dense-bitpacked-word-abi.md) | Word-Granularity `@dense` Bit-Packed Array ABI | Opt-in `@dense [bool]`/`@dense [f4]`/`@dense [int[0..=7]]` LSB-first `W`-bit packing, owned word-multiple rounding (`+1` zero guard word for non-pow2 `W`), canonical tail-zero invariant, per-ISA lowering, and raw-byte FFI (`E_DENSE_ELEM_PTR_BORROW`) |
| [V.10](05-compilation-and-runtime/10-unified-memory-plan.md) | The Unified Memory Plan (UMP) | Allocation-as-residualized-demand framework combining algebraic Map/Set/Array elision, state-machine fusion, inter-procedural SROA, region arenas, polyvariant Perceus specialization, and post-Perceus PE |

### [Part VI — Tooling, Self-Hosting and System Architecture](06-tooling-and-architecture/README.md)

Developer and agent tooling, 3-stage bootstrap, compiler workspace architecture, and cross-cutting consistency invariants.

| Chapter | Title | Scope |
|---|---|---|
| [VI.1](06-tooling-and-architecture/01-tooling-and-ide.md) | Tooling, CLI, LSP & Debugging | Four standalone `main` binaries (`zedc` host-only static / `zedc.wasm`, `zedc-cross` / `zedc-cross.wasm` `libzed_be_*` × `libzed_os_*` `ZABI v1` dynlibs, `zedi`, `zedsh`, each with its own CLI option set + PE/tree-shaken closure), `--ast-match`, `proof --audit --no-cache`, `--opt-notes` (`OptFallback`), `ZED_COMPILE_JOBS` / `ZED_PROFILE_PHASES=1`, RP-DAG incremental LSP watcher & dirty-cone AST splicing, Quartz critical-path tracer, post-hoc DWARF5 `"ZDW5"` sidecar, structured JSON Agent API, mutation testing, doc-fence checks |
| [VI.2](06-tooling-and-architecture/02-self-hosting-and-bootstrap.md) | Self-Hosting & Bootstrap Architecture | 3-stage `Zed_0` bootstrap (`stage1 -> stage2 -> stage3` byte identity), diverse double-compiling (DDC), pure-Zed migration path |
| [VI.3](06-tooling-and-architecture/03-compiler-architecture.md) | Compiler Architecture & Verification | 6-layer 22-package acyclic DAG (mirrored in legacy Rust bootstrap crates), single global LRU `global_cache` + `.zedi` interface cutoff, deterministic parallel compilation (`ZED_COMPILE_JOBS`), `OptFallback` zero-silent-degradation ledger, anti-cheating Lean `kernel_gate` + `proof_audit`, 31-program falsification corpus, 4-way differential oracle, hardware-PMU `O(n log n)` scaling discipline |
| [VI.4](06-tooling-and-architecture/04-consistency-and-invariants.md) | Cross-Cutting Consistency & Invariants | End-to-end language invariants, corner-case resolutions, cross-chapter coherence rules |
| [VI.5](06-tooling-and-architecture/05-zed-executor-zedsh-and-shell-semantics.md) | `zedi` ("Jedi") Executor, `zedsh` Shell, Shell Semantics, Stdio & Playground `show` | `zedpl` CLI personas (`zedc`/`zedc-cross`, `zedi`, `zedsh`): standalone `zedi` ("Jedi") `.zir`/shebang `.zed` interpreter+JIT+REPL; `zedsh` shell; backtick `` `cmd`[args] ``, `\|`, `with stderr:` / `with prop: val`, `=>`, command concurrency/idempotency annotations, `print*`, and `rowspan`-grouped `show(...)` |
| [VI.6](06-tooling-and-architecture/06-ast-pattern-and-type-signature-matching.md) | Typed AST Pattern & Type-Signature Matching | Conflict-free `${...}` metavariable micro-grammar, strict unique `$` symbols (`E_PAT_DUPLICATE_SYMBOL`) + explicit `where` cross-slot relations, exhaustive grammar-to-AST fragment compilation across all 11 roots / 10 host categories / 22 containers / 15 optional clauses, `$symbol -> CaptureRecord` JSON map output, and two-phase `O(N log N)` `zed/astSearch` / `lsp_ast_match` / `zedc query` |

### [Part VII — References](07-references/README.md)

| Chapter | Title | Scope |
|---|---|---|
| [VII.1](07-references/bibliography.md) | Bibliography & Theoretical Foundations | Primary research citations across dataflow, set-theoretic types, abstract interpretation, Perceus RC, DBSP, e-graphs, and numerical error analysis |

---

## Suggested Reading Orders

- **Authoring idiomatic Zed (human or LLM system prompt):** [`ZED_AUTHORING_PROMPT.md`](ZED_AUTHORING_PROMPT.md) → drill down into linked chapters as needed.
- **Learning Zed as a programmer:** [I.1](01-philosophy-and-overview/01-design-philosophy.md) → [I.2](01-philosophy-and-overview/02-language-overview.md) → [II.1](02-lexical-and-syntax/01-lexical-structure.md) → [II.2](02-lexical-and-syntax/02-grammar-and-surface.md) → [III.3](03-core-calculus-and-semantics/03-collections-and-remapping.md) → [IV.3](04-type-system-and-verification/03-checking-and-narrowing.md).
- **Understanding the compiler architecture:** [VI.3](06-tooling-and-architecture/03-compiler-architecture.md) → [`../docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md) → the target Part (II, III, IV, or V) → [VI.4](06-tooling-and-architecture/04-consistency-and-invariants.md).
- **Auditing semantics, safety, and verification:** [I.1](01-philosophy-and-overview/01-design-philosophy.md) → [III.1](03-core-calculus-and-semantics/01-kernel-calculus.md) → [IV.1](04-type-system-and-verification/01-set-theoretic-types.md)–[IV.6](04-type-system-and-verification/06-contracts-and-proofs.md) → [V.3](05-compilation-and-runtime/03-optimization-and-certs.md).

---

## Core Architectural Invariants (At a Glance)

1. **Acyclic Value Dependency Graph:** No mutable places; every binding writes once and evaluation order is solely data dependency.
2. **Seven-Generator Kernel:** All surface constructs lower to `fam`, `reindex`, `discard`, `fold`, `fix`, `gen`, and `port`, checked by a 4-way differential oracle (`zed-kernel` == pre-PE JIT == post-PE JIT == standalone AOT ELF).
3. **Explicit Failure Handling & Zero Silent Swallowers:** Loose failure atoms propagate through expressions and **MUST** be handled by explicit atom patterns in a single `else` clause — either rewriting to a disjoint domain failure atom (`user = users[uid] else #notFound -> #userNotFound`, zero warning) or marking an intentional in-domain default with `@sentinel` (`x = xs[i] else #outOfBounds -> @sentinel -1`, including double-ended `if`/`else`; unannotated swallowers emit `W_SILENT_SENTINEL`). Statically bounded indexing (`while i < s.len` -> direct `s.byte_at(i)` / `s.char_at(i)`) is total with zero `#outOfBounds`, and `OutcomeDisjointRestitution` preserves `RC == 1` reuse across fallible arms. Bare `else` (`E_SYN_BARE_ELSE`) and chained `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`) are rejected.
4. **Strict IEEE Default, Opt-In Approximation:** Floating-point arithmetic uses strict IEEE 754 `f64`/`f32` and bit-identical canonical tree reductions by default; `@approx`, `Fixed(m, n)`, and `Quant(...)` are strictly opt-in and statically error-bound tracked.
5. **Tractable Polynomial Verification Core:** Core domain analysis runs in deterministic polynomial time (`O(n log n)` relational core) with deterministic structural refusal instead of wall-clock timeouts.
6. **Strictly Acyclic 6-Layer Architecture & Conservative Layering:** Every workspace dependency points strictly downward across 6 acyclic layers (Layers 0–4 compiler/runtime + Layer 5 tooling), and every optional verification, staging, or target stratum strictly extends the core language without reinterpreting valid core programs.
