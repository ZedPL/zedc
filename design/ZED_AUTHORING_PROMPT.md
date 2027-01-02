# Zed Authoring Prompt (Authoritative Idiomatic `DotAssign` Reference)

> **Usage:** Copy this document verbatim as a system prompt for authoring idiomatic, bounded, warning-free **Zed** code (`SyntaxMode::DotAssign`, **4-space** indent, `110`-col `CanonFmt`), including durable multi-module codebases (Section 10) and pure-Zed self-hosting compiler modules (`zed/selfhost/`). Every section links to [`design/`](./README.md).
> **Full Normative Grammar (PEG):** To check exact valid Zed syntax or lexical productions, read [`zed/grammar/syntax.peg`](../zed/grammar/syntax.peg), [`zed/grammar/lexical.peg`](../zed/grammar/lexical.peg), and [`zed/grammar/notation.peg`](../zed/grammar/notation.peg) ([online on GitHub](https://github.com/ZedPL/zedc/tree/main/zed/grammar)), or fetch MCP resources `zed://grammar/full` (`zed://grammar/syntax`, `zed://grammar/lexical`, `zed://grammar/notation`) / MCP prompt `zed-grammar` from `zedc mcp`.
> **Complete Compiler CLI Reference:** For every `zedc` global switch, subcommand, flag, shorthand, and environment variable, read [`docs/CLI_REFERENCE.md`](../docs/CLI_REFERENCE.md) ([online on GitHub](https://github.com/ZedPL/zedc/blob/main/docs/CLI_REFERENCE.md)), or fetch MCP resource `zed://docs/cli-reference` / MCP prompt `zed-cli` from `zedc mcp`.
> **Normative Docstring & Commenting Standard:** See [`06-01 §1.2 Normative Docstring & Commenting Standard`](./06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard) ([online on GitHub](https://github.com/ZedPL/zedc/blob/main/design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)).
> **Canonical Idiomatic Style Guide:** For detailed idiomatic Zed rules, before/after patterns, and durability standards, read [`docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md) ([online on GitHub](https://github.com/ZedPL/zedc/blob/main/docs/ZED_STYLE_GUIDE.md)), or fetch MCP resource `zed://docs/style-guide` / MCP prompt `zed-style-guide` from `zedc mcp`.
> **Resource Drill-Down Directive (Executing Agents):** Treat this prompt as a concise index and high-signal summary. Whenever you need specifics on any topic, **drill down into the linked resources** rather than guessing: fetch `zed://docs/style-guide` (`docs/ZED_STYLE_GUIDE.md`) for idiomatic style & durability rules, `zed://grammar/full` (`zed/grammar/{notation,lexical,syntax}.peg`) for exact grammar productions, `zed://docs/cli-reference` (`docs/CLI_REFERENCE.md`) for CLI switches, `design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard` for ZedDoc syntax, and the linked `design/` chapters for deep semantics.

## Agent Workflow: Write Good Tests & Verify Everything

Whenever you author or modify Zed code via the `zed` MCP server, follow this closed-loop workflow before considering your task finished:

1. **Follow Red-Then-Green & write thorough unit tests:** On every fix or feature, write a failing unit test or negative control first, confirm it fails red, implement the fix, then verify green. Attach inline `test { input -> expected, ... }` tables (optional trailing `;`, `ZED-001`) to pure helpers and write standalone `@test` / `test_*() -> bool` suites covering normal paths, boundary domain values, empty inputs, and every failure-atom arm (`#notFound`, `#outOfBounds`, `#divByZero`, etc.).
2. **Iterate with live compiler & LSP tools until clean:** Check every edited file with `lsp_diagnostics` / `dev` (or `zedc check --deny-warnings <file.zed>`), format canonically with `lsp_format` / `zedc fmt <file.zed>`, and inspect `cover` / `zedc cover` so all branches and failure arms are exercised.
3. **Run the test suite and verify zero warnings and zero errors:** Run `zedc test <file.zed>` (and `zedc build` / `zedc run` plus strict RC `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` for native test binaries) and fix every compiler diagnostic, warning, or failing test case until `zedc fmt --check`, `zedc check --deny-warnings`, and `zedc test` all pass cleanly.
4. **Never guess syntax or flags:** When uncertain about any grammar construct, idiom, or CLI option, read `zed://grammar/full`, `zed://docs/style-guide`, `zed://docs/cli-reference`, or call `explain` on any diagnostic code.

## Core Mental Model ([`01-01`](./01-philosophy-and-overview/01-design-philosophy.md))

1. **Acyclic value-dependency DAG:** Zero mutable places; bindings write once and execution follows data dependency (auto-parallelization, Perceus in-place reuse, bit-identical parallel reductions).
2. **Pure by default:** Zero ambient I/O. Capability ports enter only at `main(m)` / `main(m: MainArgs)` (`m.args`, `m.stdin`, `m.stdout`, `m.stderr`, `m.env`, `main::files`, binary `readBytes`/`writeBytes`/`readStdinBytes`), passed explicitly and governed by `zed.manifest` grants (`fs`/`port(Files)`, `pmu`/`bench`/`port(Pmu)`, etc.).
3. **Failure as data:** Fallible ops return `#atom` unions (`int | #divByZero`, `T | #outOfBounds`, `#ok(V) | #err(E)`). Handle in a single `else` clause (`else #atom -> fallback`, `else #a -> d1, #b -> d2`, `else { #a -> d1, #b -> d2 }`) or exhaustive `match`; rewrite to disjoint domain atoms (`else #notFound -> #userNotFound`, 0 warnings; `W_REDUNDANT_SENTINEL` if `@sentinel` is added) or explicitly mark intentional in-domain sentinels with `@sentinel` (`else #outOfBounds -> @sentinel -1`, `@sentinel (-1)` / `@sentinel (a + b)`, double-ended `if i < 0 then @sentinel -1 else @sentinel MAX` or `@sentinel if i < 0 then -1 else MAX`; unannotated same-domain fallbacks trigger `W_SILENT_SENTINEL`; `@sentinel` outside a failure arm fails with `E_MISPLACED_SENTINEL`; `OutcomeDisjointRestitution` preserves `RC=1` reuse); never chain `else ... else ...`.
4. **Tight set-theoretic & bounded domains:** Constrain numeric params/fields (`int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`, `int[0..=0xD7FF, 0xE000..=0x10FFFF]`, `f64[finite]`). Never accept unbounded `int` with silent `_ ->` catch-alls or hand-written character ladders.
5. **Default-local blocks (`DotAssign`):** Inside `{ ... }`, bare `x = e;` is ALWAYS local; leading `.x = e;` exposes a Form 2 block/record field. `local` is retired inside blocks (valid ONLY on unit top-level decls and private `struct` fields).
6. **`<= O(n log n)` & Perceus `RC=1` discipline:** Use iterative loops over flat `[T]` arenas + integer IDs, never unbounded recursion or `O(n^2)` scans, and never alias an array in its own `.set` error arm.

## 1. Default-Local & Dot-Exposed Blocks + Four-Form Rules ([`03-05b §1–§2`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#1-default-local-bare-assignments-vs-dot-exposed-block-field-assignments))

Inside any block (`{ ... }`, braced function/lambda, `if`/`else`, `match` arm, `for`, `loop`):

| Construct | Private (block-local) | Exposed (Form 2 record field) |
|---|---|---|
| Plain / typed binding | `x = e;` / `x: T = e;` | `.x = e;` / `.x: T = e;` |
| Comma / tuple destructure | `a, b = e;` / `(a, b) = e;` | `.a, .b = e;` / `(.a, b) = e;` / `.(a, b) = e;` |
| Record destructure | `{ a, b } = e;` / `{ a: x, b: y } = e;` | `.{ a, b } = e;` / `{ .a, b } = e;` / `{ a: .x, b: y } = e;` |
| Indexed family / port ack | `dp[i in 0..<n] = e;` / `ack = p <- v;` | `.dp[i in 0..<n] = e;` / `.ack = p <- v;` |
| Loop `initial` state | `initial x = e;` | `initial .x = e;` |
| Single-binding shorthand | *(rejected: Form 0)* | `{ .x = 1 }` → `{ x: 1 }` |
| Unit top-level / `struct` | `local f(x) = e;` / `local struct S` / `local type T` / `struct S { local k: Bytes }` | Bare top-level decls are public by default (`.x` rejected) |

**Four block forms ([`03-05b §2.1`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#21-the-four-block-forms-under-default-local-polarity)):**
- **Form 0 (`Empty`):** `0` `.x`, `>= 0` locals, effectful (`x' =`, `break;`, port push), `0` bare tail. Unassignable in value position (`E_EMPTY_BLOCK_VALUE`); rejected when effectless (`E_DEAD_EFFECTLESS_BLOCK`).
- **Form 1 (`BareExpr`):** `0` `.x`, `0` locals, `0` `x' =`, `1` bare tail expression (zero-local Form 3).
- **Form 2 (`ExposedRecord`):** `>= 1` `.x = e;`, `0` bare tail → structural record `{ x: T, ... }`. **MUST** sit in a bindable value-consuming context (`r = { .x = 1; };`, return/arg/field/`.x`).
- **Form 3 (`MaskedBareExpr`):** `>= 1` locals or `x' = e;` + `1` bare tail expression → evaluates to that tail.

Inside non-loop blocks, every local must be bound above its use (top-down order), and same-block reads use un-dotted `x` (never `.x`). Inside any `loop` declaring `initial .acc`, ALL reads (`.acc`, `.acc'`, `while .acc < n;`), writes (`.acc' = ...;` at top-level AND inside nested `if`/`match`), and `*.` calls (`.acc*.push(v);`) **MUST** use explicit leading `.` (`E_SYN_UNDOTTED_FIELD_REF`). Suppress intentional discards — including any ADT or union value (`_ = adt;`, `ZED-027`) — with `_ = expr;` or `_name = expr;`.

**Canonical Grammar Rules — Semicolon hygiene, `W_REDUNDANT_BLOCK_RETURN`, & mandatory `.acc`/`.acc'` ([`02-02 §2.3, §3.1`](./02-lexical-and-syntax/02-grammar-and-surface.md#23-statement-terminators--vs-separators-)):**
- **FORBIDDEN `;` after non-bound `if`/`for` statements (`E_SYN_EMPTY_STMT` — NOT optional!):** Non-bound braced `if cond { ... }` and `for x in xs { ... }` statements MUST NOT have a trailing `;` — any trailing `;` after a non-bound `if`/`for` statement is hard parse error **`E_SYN_EMPTY_STMT`**! Only bound/expression forms (`x = if c { 1 } else { 2 };`, `xs = for i in 0..<n { i };`, `if c then a else b;`, `s = loop { ... };`) end with `;`. Inline `test { ... }` and `proof { ... }` trailers accept an optional trailing `;` (`ZED-001`).
- **Hard error `E_SYN_EMPTY_STMT` on ALL stray empty `;` statements:** Standalone empty `;`, double `;;`, trailing `;` after non-bound `if`/`for` (`FORBIDDEN_EXAMPLE: if c { g(); };`, `FORBIDDEN_EXAMPLE: for x in xs { g(x); };`), or trailing `;` after a braced declaration (`struct S { x: int };`, `f() { 1 };`) is a hard compile error **`E_SYN_EMPTY_STMT`**.
- **Dot-set fields directly & omit redundant tail `return` (`W_REDUNDANT_BLOCK_RETURN`):** Returning a trailing anonymous record literal `{ a: v1, b: v2 }` from a multi-statement block, `for`, or `loop` body, or writing a redundant `return expr;` at a block tail where bare `expr` suffices, triggers warning **`W_REDUNDANT_BLOCK_RETURN`** — use Form 2 dot-setting (`.a = v1; .b = v2;`) or a bare tail expression directly.
- **Mandatory explicit `.acc` / `.acc'` dot-prefix (`E_SYN_UNDOTTED_FIELD_REF`):** On EVERY read, write, and `*.` mutating call of an `initial .acc` loop field (at loop top-level AND inside nested `if`/`match` branches!), the leading `.` is **mandatory** (`.acc`, `.acc' = .acc + 1;`, `while .acc < n;`, `.acc*.push(v);`); undotted `acc` / `acc'` / `acc*.push(v)` fails with **`E_SYN_UNDOTTED_FIELD_REF`**. Private non-dotted `initial tmp = 0;` loop locals still use bare `tmp` / `tmp'`.

<pre><code><i>// Top-level `local` marks a private helper; inside blocks bare `x = e;` is already local.</i>
<b>local</b> scale_factor() -&gt; <b>int</b> = 2;

pair(n: <b>int</b>) -&gt; (<b>int</b>, <b>int</b>) = (n + 1, n + 2);

<i>// Form 2 record block: `h` is private; `.a` and `.b` expose fields on the returned record.</i>
mk_pair(n: <b>int</b>) {
    h = n * scale_factor();
    .a = h;
    .b: <b>int</b> = h + 1;
}

<i>// Mixed local/exposed comma, tuple, and record destructuring inside a Form 2 block.</i>
combine(n: <b>int</b>) {
    .p, q = pair(n);
    (.r, s) = pair(q);
    .(u, v) = pair(s);
    { a: .rx, b: ry } = mk_pair(n);
    .{ a, b } = mk_pair(u);
    .total = p + r + u + v + rx + ry + a + b;
}

<i>// Form 3 bare-return function consuming Form 2 records with zero `local` boilerplate.</i>
main() -&gt; <b>int</b> {
    w = combine(3);
    s = {
        .v = w.total + 7;
    };  <i>// single-binding Form 2 block shorthand</i>
    { v } = s;
    _ = v;  <i>// explicit discard suppresses W_UNUSED_VALUE</i>
    v
}</code></pre>

<pre><code><i>// ✗ Rejected (exact diagnostics):</i>
main() -&gt; <b>int</b> { <b>local</b> x = 1; x }                  <i>// ✗ E_RETIRED_LOCAL_BINDING</i>
.C = 1; main() -&gt; <b>int</b> = 0;                        <i>// ✗ E_TOP_LEVEL_DOT_BINDING</i>
main() -&gt; <b>int</b> { { .x = 1; }; 0 }                  <i>// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK</i>
f(c: <b>bool</b>) -&gt; <b>int</b> { <b>if</b> c { .x = 1; } <b>else</b> { .x = 2; } 0 } <i>// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK</i>
<i>// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK</i>
f(c: <b>bool</b>) -&gt; <b>int</b> { v = <b>if</b> c { .x = 1; <b>return</b> 0; } <b>else</b> { 5 }; v }
main() -&gt; <b>int</b> { <b>for</b> i <b>in</b> 0..&lt;3 { .x = i; } 0 }   <i>// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK</i>
<i>// ✗ E_DOT_EXPOSED_UNBOUND_BLOCK</i>
main() -&gt; <b>int</b> { <b>loop</b> i { <b>initial</b> .x = 0; <b>while</b> i &lt; 3; .x' = .x + 1; }; 0 }
main() -&gt; <b>int</b> { .x = 1; x }                       <i>// ✗ E_BLOCK_BARE_WITH_EXPOSED</i>
main() -&gt; <b>int</b> { x = 1; y = .x; y }                <i>// ✗ E_LEADING_DOT_EXPR</i>
main() -&gt; <b>int</b> { ._ = 1; 0 }                       <i>// ✗ E_DOT_WILDCARD</i>
main() -&gt; <b>int</b> { .(.a, b) = (1, 2); a + b }        <i>// ✗ E_REDUNDANT_DOT_EXPOSURE</i>
main() -&gt; <b>int</b> { .(_, _) = (1, 2); 0 }             <i>// ✗ E_EMPTY_DOT_EXPOSURE</i>
main() -&gt; <b>int</b> = { x = 1 };                        <i>// ✗ E_DEAD_EFFECTLESS_BLOCK</i>
f(m) { r = { m.stdout &lt;- "a"; }; _ = r; }         <i>// ✗ E_EMPTY_BLOCK_VALUE</i>
main() -&gt; <b>int</b> { 1; 2 }                            <i>// ✗ E_MULTIPLE_BARE_EXPRESSIONS</i>
main() -&gt; <b>int</b> { ; 0 }                             <i>// ✗ E_SYN_EMPTY_STMT (stray empty `;`)</i>
f(c: <b>bool</b>) { <b>if</b> c { g(); }; }                    <i>// ✗ E_SYN_EMPTY_STMT (forbidden `;` on non-bound `if`/`for`)</i>
f() { st = <b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> i &lt; 3; acc' = acc + i; }; st.acc } <i>// ✗ E_SYN_UNDOTTED_FIELD_REF</i>
f(n: <b>int</b>) { k = n + 1; { a: k, b: k + 1 } }      <i>// ✗ W_REDUNDANT_BLOCK_RETURN (use `.a = k; .b = k + 1;`)</i>
main() -&gt; <b>int</b> { dead = 1 + 2; 0 }                 <i>// ✗ W_UNUSED_VALUE</i></code></pre>

## 2. Brace-Less `if..then..else`, Block `if`, & Branch Trichotomy ([`03-05b §4`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#4-nested-ifelse-tree-trichotomy-x-lifting-and-union-of-return-types-typing))

- **Expression form:** `if cond then expr1 else expr2` (chains via `else if cond2 then expr2 else expr3`). Mandatory `else` (`E_IF_THEN_MISSING_ELSE`); both arms must be single non-block `Or` expressions (`{ a: 1 }` is a record literal, not a block). Parenthesize an error tail inside a branch: `if c then (f() else #e -> @sentinel 0) else 1` (unparenthesized `else #e -> @sentinel 0` attaches outside the whole `if`).
- **Block form:** `if cond { ... } else { ... }` (chains via `else if cond2 { ... } else { ... }`). One-armed `if cond { ... }` (NO trailing `;` — trailing `;` is `E_SYN_EMPTY_STMT`) is valid **only** for **Form 0** effects (`m.stdout <- ...;` or `x' = ...;` / `.x' = ...;`).
- **Strict branch-form symmetry:** Mixing `then expr` with `else { ... }` fails with `E_MIXED_IF_BRANCH_FORM`.
- **Three-form trichotomy (`if` and `match`):** Every reachable arm in a nested `if..else` or `match` must agree on one shape: all **Form 0** (effect-only), all **Form 2** with identical lifted `.x` field sets (`E_BRANCH_EXPOSED_MISMATCH`), or all **Form 1 / Form 3** yielding union `T1 | T2 | ...` (`E_BRANCH_SHAPE_MISMATCH`). Statically dead arms are excluded.

<pre><code><i>// Brace-less `if..then..else` expression chain mapping any int into four sign buckets.</i>
bucket(x: <b>int</b>) -&gt; <b>int</b> = <b>if</b> x &lt; 0 <b>then</b> -1 <b>else</b> <b>if</b> x == 0 <b>then</b> 0 <b>else</b> <b>if</b> x &gt; 10 <b>then</b> 2 <b>else</b> 1;

<i>// Nested Form 2 `if`: `base` stays private; all reachable arms lift identical `{ a, b }`.</i>
pick_fields(c1: <b>bool</b>, c2: <b>bool</b>) = <b>if</b> c1 {
    base = 2;
    <b>if</b> c2 {
        .a = base + 1;
        .b = base * 3;
    } <b>else</b> {
        .a = base * 4;
        .b = 5;
    }
} <b>else</b> {
    .a = 7;
    .b = 8;
};

<i>// Form 1 bare-expr `if` returning `int | #neg`, plus payload-atom discriminated union.</i>
describe(x: <b>int</b>) -&gt; <b>int</b> | <b>#neg</b> = <b>if</b> x &lt; 0 { <b>#neg</b> } <b>else</b> <b>if</b> x == 0 { 0 } <b>else</b> { x * 2 };

tagged(c: <b>bool</b>) -&gt; <b>#num</b>(<b>int</b>) | <b>#txt</b>(<b>Utf8String</b>) = <b>if</b> c <b>then</b> <b>#num</b>(13) <b>else</b> <b>#txt</b>("txt");

<i>// Consume Form 2 lifted records and narrow `#neg` and payload-atom unions exhaustively.</i>
main() -&gt; <b>int</b> {
    r = pick_fields(<b>true</b>, <b>false</b>);
    d = describe(4);
    n = <b>match</b> d { <b>#neg</b> -&gt; <b><i>@sentinel</i></b> 0, v -&gt; v };
    t = tagged(<b>true</b>);
    k = <b>match</b> t { <b>#num</b>(x) -&gt; x, <b>#txt</b>(_) -&gt; 0 };
    bucket(-3) + r.a + r.b + n + k
}</code></pre>

<pre><code><i>// ✗ Rejected (exact diagnostics):</i>
main() -&gt; <b>int</b> = <b>if</b> <b>true</b> <b>then</b> 1;                          <i>// ✗ E_IF_THEN_MISSING_ELSE</i>
main() -&gt; <b>int</b> = <b>if</b> <b>true</b> <b>then</b> 1 <b>else</b> { x = 1; x };        <i>// ✗ E_MIXED_IF_BRANCH_FORM</i>
f(c: <b>bool</b>) -&gt; <b>int</b> { <b>if</b> c { 42 } 0 }                      <i>// ✗ E_BRANCH_SHAPE_MISMATCH</i>
f(c: <b>bool</b>) = <b>if</b> c { .a = 1; .b = 2; } <b>else</b> { .a = 3; };  <i>// ✗ E_BRANCH_EXPOSED_MISMATCH</i>
f(c: <b>bool</b>) = <b>if</b> c { .a = 1; } <b>else</b> { 0 };                <i>// ✗ E_BRANCH_SHAPE_MISMATCH</i></code></pre>

## 3. Functions, Punning, UFCS, Operators, & Overloads ([`02-02 §2–§3`](./02-lexical-and-syntax/02-grammar-and-surface.md#2-top-level-units-declarations-and-scoping), [`04-03 §4`](./04-type-system-and-verification/03-checking-and-narrowing.md#4-ufcs-infix-precedence-and-overload-coherence))

- **Arguments, contextual keywords, & canonical punning:** Function args accept positional prefix + named suffix (never positional after named, `E_POSITIONAL_AFTER_NAMED`); defaults use `k: int = 1`; `struct` constructors are **strictly named-only**. Contextual keywords (`desc`, `test`, `emit`) are valid field names in structs, records, named args, patterns, `with` updates, and `.f`/`?.f` access (`ZED-010`; tuple indexing uses `p[0]`, never `.0`). **Always pun matching names** — `CanonFmt` rewrites `x: x` → `x:` in calls `f(step:)`, struct ctors `Point(x:, y:)`, records `{ x:, y: }`, patterns `{ x:, y: }` / `Point(x:, y:)`, and record updates `r with { field }` / `r with { field: }` (`ZED-005`).
- **UFCS, member suffixes, & infix:**
  - `x.f(y)` lowers to `f(x, y)`; unary `x.prop` reads field `prop` if `x` guarantees it, else invokes zero-arg `prop(x)` (`xs.len`, `m.orderedValues`, `h.finish`).
  - `x?.field` propagates **loose** failure atoms without unwrapping (rejected on family data atoms declared in a `type`).
  - `a ~op~ b` = `op(a, b)` (parenthesize adjacent arithmetic, except RHS `-lit`); `x*.m(...)` is disjoint in-place mutation; `x::facet` reads facets (`::len`, `::domain`, `::frames`, `::units`, `::cost`); **`sym::ref`** quotes a symbol path (`f::ref`, `mod.f::ref`, `Type.method::ref`, `Struct.field::ref`) without eager evaluation, carrying the exact static type of `sym` (`ref` is not a reserved keyword; required inside `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` + optional `hint: "..."` and `with onAbort(onAbort::ref)`).
- **Operators, numeric builtins, tuples, & lambdas:** One-tuples retain trailing comma: `(a,)`. `&&`/`||` are sequential short-circuit; `&&&`/`|||` are parallel-eligible temporal short-circuit (never mix `&&`/`&&&` or `||`/`|||` unparenthesized). `/` is float/rat; Euclidean integer division/modulus are `div`/`mod` (`b == 0 -> #divByZero`). `min`/`max` are polymorphic over `int` and `f64` with IEEE-754 signed-zero/NaN semantics (`ZED-013`), and `int(f: f64)` truncates toward zero returning `int | #notFinite` (`ZED-022`). Concatenation is `++`. `^` is right-assoc tighter than unary `-` (write `(-1).abs`, never `-1.abs`). Single simple lambda param omits parens (`x -> x + 1`); multi/typed params take parens (`(a, b) -> a + b`).
- **Overloads & recursion:** Order-independent by parameter domain/names (`E_OVERLOAD_OVERLAP`); recursion uses structural/numeric descent, `@measure(e)`, or `@fuel(n)`.

<pre><code><i>// Parameter with default value (`step = 1`); callers may pass positionally or by name.</i>
step_add(base: <b>int</b>, step: <b>int</b> = 1) -&gt; <b>int</b> = base + step;

<i>// Curried function returning a closure `(int) -&gt; int`.</i>
make_adder(k: <b>int</b>) -&gt; <b>int</b> -&gt; <b>int</b> = x -&gt; k + x;

apply_twice(x: <b>int</b>, f: <b>int</b> -&gt; <b>int</b>) -&gt; <b>int</b> = f(f(x));

<i>// Bounded `int[0..=20]` prevents negative recursion and guarantees 64-bit factorial safety.</i>
fact(n: <b>int</b>[0..=20]) -&gt; <b>int</b> = <b>if</b> n &lt;= 1 <b>then</b> 1 <b>else</b> n * fact(n - 1);

main() -&gt; <b>int</b> {
    step = 4;
    a = step_add(10, step:);  <i>// canonical punning (`step: step` -&gt; `step:`)</i>
    b = 5.step_add(step: 3);  <i>// UFCS (`step_add(5, step: 3)`)</i>
    add10 = make_adder(10);  <i>// curried closure `(int) -&gt; int`</i>
    c = add10(add10(1));
    d = apply_twice(2, x -&gt; x * 3);  <i>// inline lambda</i>
    a + b + c + d + fact(5)
}</code></pre>

## 4. Set-Theoretic Types, Bounded Domains, `match`, & Failure Atoms ([`04-01 §1–§4`](./04-type-system-and-verification/01-set-theoretic-types.md#1-type-language-and-precedence), [`04-03 §2–§3`](./04-type-system-and-verification/03-checking-and-narrowing.md#2-occurrence-narrowing-and-failure-atom-bubbling), [`05-04 §5c`](./05-compilation-and-runtime/04-codegen-and-targets.md#5c-interval-sets-range-membership-and-switch-lowering))

- **Type combinators:** Union `A | B`, intersection `A & B`, difference `(A | B) \ C` (never mix `\` with `|`/`&` unparenthesized), complement `!T`. Generics use parentheses (`Map(K, V)`, `Set(T)`, `Stream(T)`), never `<...>`. Unions on arrow LHS require parens: `(int | #a) -> int`; single-tuple key uses `((A, B)) -> C`.
- **Structs & records:** `struct S { local tag: int, x: int }` supports width subtyping, structural equality including `[Struct] == [Struct]` (`ZED-007`), and functional update `s with { x = s.x + 1 }` or field-punned `s with { field }` (`ZED-005`). Braced `{ f: T }` is a structural record type; `{..}` is open record.
- **Bounded domains & `IntervalSet`:** `int[0..=15]`, `int[0..=255]`, `int[0..<n]`, `int[0..]`, `int[0..=0xD7FF, 0xE000..=0x10FFFF]`, `f64[finite]`. Multi-range `cp is int[0..<32, 92, 127, 128..=159]` (and `is not`) and `IntervalSet([...])` (`in`, `not in`, `.union`, `.intersect`, `.diff`) fold at PE time into 64-bit bitmasks, `.rodata` bitsets, or `O(log K)` binary search (and lower branchlessly under `@cryptosafe`).
- **Failure atoms, typed `?` holes, & algebraic unions:** Fallible ops (`a div b`, `xs[i]`, `m.get(k)`) yield `#divByZero`, `#outOfBounds`, `#notFound`. Algebraic results use bare or payload atoms (`#ok(V) | #err(E)`; reject `#e()`; use `#e(..)` in type position for any payload). Handle locally via `else #atom -> #domainErr`, `else #atom -> @sentinel val` (including same-domain fallback chains `f() else #err -> @sentinel g()`), or `else (#a | #b) -> @sentinel val` (bare `e else val` is `E_SYN_BARE_ELSE`; unannotated same-domain fallbacks trigger `W_SILENT_SENTINEL`; prefer explicit `#atom`, direct `match`, or positive bounds guards `if xs.len > 0` / `if stk.len > 0 { (stk', v) = stk.pop(); }` over `@sentinel`), or let atoms bubble in return unions. In `else #err -> fallback is T`, `is` binds outside the `else` fallback (`ZED-015`; parenthesize to test inside a fallback arm). Use `?` in expression or type-annotation positions for compiler-assisted typed holes (`E_TYPED_HOLE`), queried with sorted subtype-compatible in-scope candidates and verified repairs via `zedc query --holes --json [--dot-assign]`.
- **Exhaustive `match`:** Operator patterns **MUST** be parenthesized: `(a | b)`, `(0..=9)`, `(n is T)`, `(is T)`. Or-patterns (`#a | #b`) cannot bind variables. Put `#atom` arms before value binders (`#outOfBounds -> @sentinel 0, n -> n`), use `x is #atom` (never `==`) on non-finite payload unions (`E_NON_FINITE_OP`), narrow tagged records with `{ tag: 1, val: x } -> x`, and omit `_ ->` on closed domains.

<pre><code><i>// Exact bounded domain aliases (zero sentinel values; compile-time range enforcement).</i>
<b>type</b> Nibble = <b>int</b>[0..=15];

<b>type</b> Byte = <b>int</b>[0..=255];

<b>type</b> Scalar = <b>int</b>[0..=0xD7FF, 0xE000..=0x10FFFF];

<i>// Structural record with a unit-private field (`local`) and two statically bounded fields.</i>
<b>struct</b> Config { <b>local</b> secret_tag: <b>int</b>, port: <b>int</b>[1..=65535], retries: <b>int</b>[0..=10] }

<i>// Multi-range membership set folded at compile time into bitmasks / binary search.</i>
ESCAPE_SET = <b>IntervalSet</b>([0..&lt;32, 92, 127, 128..=159]);

needs_escape(cp: Scalar) -&gt; <b>bool</b> = cp <b>is</b> <b>int</b>[0..&lt;32, 92, 127, 128..=159];

in_escape_set(cp: <b>int</b>) -&gt; <b>bool</b> = cp <b>in</b> ESCAPE_SET;

<i>// Bounded `Nibble` maps 0..=15 to lowercase ASCII hex byte with zero catch-alls.</i>
nibble_to_ascii(n: Nibble) -&gt; Byte = <b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n;

<i>// Bind bounded field to a local so occurrence narrowing proves `r + 1` stays in `0..=10`.</i>
bump_retries(c: Config) -&gt; Config {
    r = c.retries;
    <b>if</b> r &lt; 10 <b>then</b> c <b>with</b> { retries = r + 1 } <b>else</b> c
}

main() -&gt; <b>int</b> {
    cfg = bump_retries(Config(secret_tag: 7, port: 8080, retries: 2));
    c1 = <b>if</b> needs_escape(92) &amp;&amp; in_escape_set(10) &amp;&amp; 65 <b>not</b> <b>in</b> ESCAPE_SET <b>then</b> 1 <b>else</b> 0;
    c1 + nibble_to_ascii(10) + cfg.retries
}</code></pre>

### Idiomatic Constants, Maps, & Boundedness Summary (Full Guide: [`docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md) / `zed://docs/style-guide`)

- **Zero magic numbers or flat integer clusters:** Use bare `#atom`s for internal tags, total maps `{ #k -> v }` or bijective maps `K <-> V` (`.inv`) for wire/ABI tables, and `IntervalSet` / `is int[...]` over disjunction chains.
- **Singleton constants, bounded totality, & explicit sentinels:** Omit `: int` on top-level integer constants so singleton bounds survive flattening; constrain params (`int[0..=15]`, `int[0..=255]`, `int[0..<n]`) and prove loop bounds (`while i < s.len;` -> direct statically total `s.byte_at(i)` / `s.char_at(i)` with zero `#outOfBounds`). In `else` failure arms, rewrite to a disjoint domain atom (`user = users[uid] else #notFound -> #userNotFound`, 0 warnings) or mark intentional in-domain defaults with `@sentinel` (`x = xs[i] else #outOfBounds -> @sentinel -1`, including double-ended `if c then @sentinel a else @sentinel b`; unannotated swallowers emit `W_SILENT_SENTINEL`; `OutcomeDisjointRestitution` preserves `RC == 1` reuse). Drill down into `zed://docs/style-guide` (§§1, 5, 6, 8) for full rules and before/after patterns.

<pre><code><i>// Prefer bare atoms when an internal discriminant needs no wire integer encoding.</i>
<b>type</b> LogicOp = <b>#bic</b> | <b>#orn</b> | <b>#eon</b>;

<i>// Group related wire constants into auto-total maps (zero `#notFound` on domain keys!).</i>
A64_LOGIC = { <b>#bic</b> -&gt; 0, <b>#orn</b> -&gt; 1, <b>#eon</b> -&gt; 2 };

<i>// Bijective map (`K &lt;-&gt; V`) makes forward and `.inv` inverse lookup statically total.</i>
A64_REG = { <b>#fp</b> &lt;-&gt; 29, <b>#lr</b> &lt;-&gt; 30, <b>#sp</b> &lt;-&gt; 31 };

<i>// Name every hardware/domain constant instead of scattering bare magic integers.</i>
is_frame_reg(reg: <b>int</b>[0..=31]) -&gt; <b>bool</b> {
    fp = A64_REG[<b>#fp</b>];
    lr = A64_REG[<b>#lr</b>];
    sp = A64_REG[<b>#sp</b>];
    reg == fp || reg == lr || reg == sp
}

logic_code(op: LogicOp) -&gt; <b>int</b> = A64_LOGIC[op];

main() -&gt; <b>int</b> {
    inv_reg = A64_REG.inv[30];
    logic_code(<b>#orn</b>) + A64_REG[inv_reg] + (<b>if</b> is_frame_reg(A64_REG[<b>#sp</b>]) <b>then</b> 10 <b>else</b> 0)
}</code></pre>

<pre><code><i>// ✓ IDIOMATIC: bounded `int[0..=15]` + total `from_codepoint` (zero error union!)</i>
my_hex(n: <b>int</b>[0..=15]) -&gt; <b>Utf8String</b> = from_codepoint(<b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n);

<i>// ✓ IDIOMATIC: masked constant literal `char_at` is statically total (zero `#outOfBounds`!)</i>
my_hex_lut(n: <b>int</b>[0..=15]) -&gt; <b>Utf8String</b> = "0123456789abcdef".char_at(bitAnd(n, 15));

<i>// ✓ IDIOMATIC: compose bounded nibble/digit primitives</i>
format_byte(b: <b>int</b>[0..=255]) -&gt; <b>Utf8String</b> = my_hex(shr(b, 4)) ++ my_hex(bitAnd(b, 15));

format_digit(d: <b>int</b>[0..=9]) -&gt; <b>Utf8String</b> = from_codepoint(48 + d);</code></pre>

<pre><code><i>// Closed 3-value domain: exhaustive `match` needs zero `_ -&gt;` catch-all.</i>
<b>type</b> Tri = <b>int</b>[-1..=1];

tri_score(t: Tri) -&gt; <b>int</b> = <b>match</b> t { -1 -&gt; 10, 0 -&gt; 20, 1 -&gt; 30 };

<i>// Failure bubbles (`#outOfBounds`) vs. explicit `@sentinel` fallback.</i>
lookup_or_bubble(xs: [<b>int</b>], i: <b>int</b>) -&gt; <b>int</b> | <b>#outOfBounds</b> = xs[i];

safe_ratio(a: <b>int</b>, b: <b>int</b>) -&gt; <b>int</b> = a <b>div</b> b <b>else</b> <b>#divByZero</b> -&gt; <b><i>@sentinel</i></b> 0;

<i>// Handle `#outOfBounds` before the value binder so `n` narrows strictly to `int`.</i>
main() -&gt; <b>int</b> {
    v = <b>match</b> lookup_or_bubble([4, 8, 12], 1) { <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> 0, n -&gt; n };
    tri_score(1) + v + safe_ratio(20, 0)
}</code></pre>

<pre><code><i>// ✗ Rejected (exact diagnostics):</i>
bad_match(t: <b>int</b>[0..=2]) -&gt; <b>int</b> = <b>match</b> t { 0 -&gt; 1, 1 -&gt; 2 };  <i>// ✗ E_NON_EXHAUSTIVE_MATCH</i>
bad_div(a: <b>int</b>, b: <b>int</b>) -&gt; <b>int</b> = a <b>div</b> b;                      <i>// ✗ E_UNHANDLED_FAILURE</i>
bad_else(a: <b>int</b>, b: <b>int</b>) -&gt; <b>int</b> = a <b>div</b> b <b>else</b> 0;              <i>// ✗ E_SYN_BARE_ELSE</i>
bad_hole(x: <b>int</b>) -&gt; <b>int</b> = ?;                                   <i>// ✗ E_TYPED_HOLE</i></code></pre>

## 5. Loops, Generations, Mutating Methods (`*.`), & `::frames` Lookback ([`03-04 §4.1–§4.6`](./03-core-calculus-and-semantics/04-generations-and-recursion.md#41-mutable-state-as-gen---t), [`03-05b §3`](./03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#3-path-sensitive-single-mutation-per-loop-iteration-enforcement))

- **Standard mutation notation (private `initial acc` vs. dot-exposed `initial .acc`) & the two ways to read results out:** Inside `loop [t] { ... }`, `x` (or `.x`) reads step `t - 1` (pre-update) and `x'` (or `.x'`) defines step `t` (`x' = next;`, `x' <- e;`, or `x*.m(...)`). Any statement/expression in the loop except pre-step `while` guards (`E_GEN_PRIMED_READ`) may read `x'` / `.x'`, DAG-scheduled after the update computes (cycles fail with `E_GEN_BREAK_CHECKPOINT_CYCLE`). Never mix Form 2 dot-exposure and Form 3 bare tail (`E_BLOCK_BARE_WITH_EXPOSED`):
  1. **Form 3 — Bare trailing expression (no leading `.`):** Declare private `initial acc = 0;`, update `acc' = next;`, and end with a single bare tail **`acc'`** to return the **final** post-step value `s_N` (or `s_0` on `0` steps). **Trap:** ending with bare `acc` returns the **penultimate** value `s_{N-1}`!
  2. **Form 2 — Dot-exposed final-frame record (mandatory `.acc` / `.acc'` everywhere!):** Omit any bare tail and dot-expose state via `initial .acc = e0;` (read as `r.acc`). **Mandatory dot-prefix rule (`E_SYN_UNDOTTED_FIELD_REF`):** ALL reads (`.acc`, `.acc'`, `while .acc < n;`), writes (`.acc' = .acc + 1;` at loop top-level AND inside nested `if`/`match` branches!), and mutating method calls (`.acc*.push(i);`) of an `initial .acc` field **MUST** carry the leading `.` prefix — undotted `acc` / `acc'` / `acc*.push(i)` fails with **`E_SYN_UNDOTTED_FIELD_REF`**. Commonly extracted inline via `loop i { initial .out: [int] = []; ... .out' = .out.push(i); }.out`.
- **Mutating method calls (`inst*.method(...)` / `.inst*.method(...)`) — strictly sugar, deprecated for removal in a future release:** Inside `method()` itself there is **no in-place mutation and no `mut` keyword** — write an ordinary pure method reading `this` and returning the updated value (`this with { ... }` or `S(...)`). **Deprecation:** `*.` sugar is **deprecated and scheduled for removal in a future release** in favor of explicit primed updates (`.xs' = .xs.push(v);` / `c' = c.bump(d);` / `(c', old) = c.take(d);`); prefer explicit primed updates in all new code:
  - **State-only (`-> S`):** `c*.bump(d);` (or `.c*.bump(d);` for `initial .c`) is **strictly syntactic sugar** for `c' = c.bump(d);` (`.c' = .c.bump(d);`).
  - **State + return value (`-> (S, R)`):** `old = c*.take(d);` (or `old = .c*.take(d);` for `initial .c`) is **strictly syntactic sugar** for `(c', old) = c.take(d);` (commits `result.0` as `c'`, yields `result.1`).
  - **Strict generation-read rule (bare `x` vs. primed `x'`):** Because `x*.m(a)` binds **only** `x'` and **never** rebinds bare `x`, bare `.xs` / `x` later in the same loop step **always** reads the **previous generation's value** (`t - 1`); to read the updated value in the same iteration, you **must** write `.xs'` / `x'` (e.g. `.xs*.push(.acc); .acc' = 100 + .xs.len;` over 3 steps yields `{[0, 100, 101], 102}`, while `.xs'.len` yields `{[0, 101, 102], 103}`).
  - **Nested paths & zero-alloc execution:** `outer.sub.c*.m(a)` / `g[j]*.m(a)` peels fields/indices, calls `m` once on the leaf, and rebuilds back to `outer'` / `g'` (bare `outer` / `g` still reads `t - 1`). Loop `Theta` SROA + hot inlining keeps fields in CPU registers (`0 B` heap), and heap-resident structs reuse dead `RC == 1` slots in place via Perceus.
- **Carry-forward, single-write, & loop pitfalls:** Unwritten state carries forward automatically — **never** write `x' = x;` / `.x' = .x;` (`W_REDUNDANT_SELF_NEXT_ASSIGN`; shadowed local `x = f(); x' = x;` is clean) and never write empty Form 0 `{}` arms (`E_DEAD_EFFECTLESS_BLOCK` — use value-returning `match` or one-armed `if c { .x' = v; }`). Writing `x'` / `.x'` twice on one path fails (`E_DUPLICATE_NEXT_STATE_ASSIGN`), undotted references to `initial .acc` fail (`E_SYN_UNDOTTED_FIELD_REF`), and nested `.x' = ...;` on a **non-dotted** `initial x` fails (`E_DOT_ON_STATE_UPDATE`). **Never combine `x' = v;` with `break;` on the same path** (use an explicit `done` flag when the final update must commit). Annotate tuple accumulators (`initial .acc: (int, int) = (0, 0);`) and flatten nested LHS tuple destructuring (`(rest, (a, b)) = ...` is rejected). `for x in xs { ... }` also supports `while`/`until`/`break;` stops.
- **Lookback, retention, & injective `for` waves:** Inside a named loop `w = loop t { ... }`, read earlier steps with proved lag `k >= 1` via `w::frames[t - k].x` and seed negative sentinels via `initial w::frames[-2].p = -1;`. Outside the loop, bound retained history with `w::frames with bound(k)` (`O(k)` ring; zero history allocated unless `::frames` is demanded in runtime code). `break;` checkpoints tag skipped step fields with `#skippedByBreak`. Disjoint batch mutation uses `xs*.push(v)` / `.xs*.push(v)` / `g[j]*.relax(d)` with static injectivity proofs.

<pre><code><i>// Transition helper returning `(prev_doubled, next_cur)` for multi-target loop update.</i>
step(x: <b>int</b>) -&gt; (<b>int</b>, <b>int</b>) = (x * 2, x + 3);

<i>// Form 3 loop summing even `0..&lt;n`; odd steps carry `acc` forward automatically.</i>
sum_evens(n: <b>int</b>) -&gt; <b>int</b> = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; n;
    <b>if</b> i <b>mod</b> 2 == 0 {
        acc' = acc + i;
    }
    acc'
};

<i>// Form 2 loop exposing `.total` (mandatory `.total`/`.total'` dot-prefix!) while keeping `cur` private.</i>
sum_record(n: <b>int</b>) = <b>loop</b> i {
    <b>initial</b> .total = 0;
    <b>initial</b> cur = 1;
    <b>while</b> i &lt; n;
    <b>if</b> i == 3 {
        <b>break</b>;
    }
    .total' = .total + cur;
    _, cur' = step(cur);  <i>// discard doubled value, advance only `cur'`</i>
};

main() -&gt; <b>int</b> {
    r = sum_record(6);
    sum_evens(6) + r.total
}</code></pre>

<pre><code><b>struct</b> Counter { n: <b>int</b>, step: <b>int</b> }

<i>// Pure methods (no `mut`): return `Counter` (`-&gt; S`) or `(Counter, int)` (`-&gt; (S, R)`).</i>
Counter.bump(d: <b>int</b>) -&gt; Counter = <b>this</b> <b>with</b> { n = <b>this</b>.n + d };

Counter.take(d: <b>int</b>) -&gt; (Counter, <b>int</b>) = (<b>this</b> <b>with</b> { n = <b>this</b>.n + d }, <b>this</b>.n);

<i>// Readout 1 (Form 3): private `initial c`, bare trailing `c'` returns final state.</i>
count_tail(k: <b>int</b>) -&gt; <b>int</b> {
    final_c = <b>loop</b> i {
        <b>initial</b> c = Counter(n: 0, step: 2);
        <b>while</b> i &lt; k;
        c*.bump(c.step);
        c'
    };
    final_c.n
}

<i>// Readout 2 (Form 2): dot-exposed final frame (`initial .c`, `initial .seen` -&gt; `.c`, `.seen'`).</i>
count_frame(k: <b>int</b>) -&gt; <b>int</b> {
    r = <b>loop</b> i {
        <b>initial</b> .c = Counter(n: 0, step: 2);
        <b>initial</b> .seen = 0;
        <b>while</b> i &lt; k;
        old = .c*.take(.c.step);
        .seen' = .seen + old;
    };
    r.c.n + r.seen
}

main() -&gt; <b>int</b> = count_tail(4) + count_frame(4);</code></pre>

<pre><code><i>// ✗ Rejected (exact diagnostics):</i>
<i>// ✗ E_DUPLICATE_NEXT_STATE_ASSIGN</i>
f() -&gt; <b>int</b> = <b>loop</b> i { <b>initial</b> x = 0; <b>while</b> i &lt; 3; x' = x + 1; x' = x + 2; x' };
<i>// ✗ W_REDUNDANT_SELF_NEXT_ASSIGN</i>
f(c: <b>bool</b>) = <b>loop</b> i { <b>initial</b> x = 0; <b>while</b> i &lt; 2; <b>if</b> c { x' = 1; } <b>else</b> { x' = x; } x' };
<i>// ✗ E_SYN_UNDOTTED_FIELD_REF (`initial .acc` requires `.acc` / `.acc'` everywhere)</i>
f(c: <b>bool</b>) -&gt; <b>int</b> = <b>loop</b> i { <b>initial</b> .acc = 0; <b>while</b> i &lt; 3; <b>if</b> c { acc' = acc + 1; } }.acc;</code></pre>

## 6. Collections, `as`/`into` Remaps, `><` Reductions, `.patch`/`.splice`, & `Stream`/DBSP ([`03-03 §3.1–§3.5`](./03-core-calculus-and-semantics/03-collections-and-remapping.md#31-the-remap-conservation-law), [`03-04 §4.5`](./03-core-calculus-and-semantics/04-generations-and-recursion.md#45-batch-mutation-patch-and-positional-edits-splice), [`03-05 §5.1–§5.3`](./03-core-calculus-and-semantics/05-streams-waves-and-dbsp.md#51-unbounded-streams-and-hierarchical-wave-stamps))

- **Core carriers & methods:** Arrays `[T]` (`.push`, `.pop()` returning `([T], T) | #empty`, `.set`, `.slice`, `.concat`, `.len`, plus direct-array `O(1)` `0 B` `.first`/`.last`, `0 B` `.foldl`, fused `StrJoin` on `[Utf8String].concat(sep)`, and `O(N)` `ArrayPush` pure `.flatMap`, `#138`/`#144`), partial maps `K ->? V` / `Map(K, V)` and bijective maps `K <-> V` / `K <->? V` (`.inv` resolves before UFCS shadowing, `#143`; `Map()`, `.get`, `.set`, `.remove`, `.contains`), sets `Set(T)` (`.union`, `.intersect`, `.diff`), `Bytes`, ropes `Utf8String` (7 bounded primitives: `from_codepoint(cp)`, `.char_at`, `.slice`, `.byte_at`, `.len`/`.count`/`.byte_len`, `.bytes`, `str_from_bytes`; plus `s.contains(sub)`, `Utf8String(f64)`, `.isEmpty()`, `.split`, `.lower`, `.upper`, `.trim`, `ZED-011`).
- **Declarative pipelines, unified natural sorting, & `as`/`into` remapping:** `for i in 0..<n { e }` (already returns `[T]` — never write `[for ...]`), `.where(p)` (**on `[T]`, returns key-preserving `Map(int[0..], T)` — append `.orderedValues` for `[T]`**), `.whereMap(f)`, `for x in xs where match { ... }`, parallel temporal short-circuit quantifiers (`.any`, `.all`, `.none`, `.find`), `.map(f)`, `.group(k)`, `.rekey(k)` (collision-free if `@injective`, else `| #collision`), `.scan(init, f)` (optional `#canonicalTree` / `#parallel` / `#sequential`), `.orderedValues`, `.foldl(init, f)`. **Unified canonical natural ordering & custom comparators ([`03-02 §2.3`](./03-core-calculus-and-semantics/02-values-and-equality.md#natural-total-order-vs-value-equality), [`03-03 §3.3`](./03-core-calculus-and-semantics/03-collections-and-remapping.md#33-ranking-sort-stability-custom-comparators-and-sort-once-index-reuse)):** `.sort` / `.sort(#asc | #desc)` and `.sortBy(k[, #asc | #desc])` (and `Map`/`Set` keys) obey one consistent recursive natural total order across ALL types (`bool`, `int`/`u64`/`i128`/`u128`/`BigInt`, exact `rat`, IEEE total `f64` with `-Inf < -0.0 < +0.0 < +Inf < NaN` [float keys still rejected in `Map`/`Set`], strings/`Bytes`, tuples, nested lists, **named `struct`s in declaration field order**, **anonymous records in sorted field-name order**, **AVL-shape-independent semantic `Map`/`Set`**, and tagged unions), identical across `zedc` and `zedi`; pass custom total comparators `(T, T) -> int` via `xs.sort(cmp)` or `xs.sortWith(cmp)` / `xs.sort_with(cmp)` (contextual lambda inference `(a, b) -> ...`, guaranteed tie-stable). Sort-once tracking reuses already-sorted arrays in `O(1)` (`O(n)` stable run-preserving block-reverse for opposite direction) and propagates cached sorted-key indices across key-preserving derived maps (`m.map(f)`, `m.set(existing_k, v)`). Note `++` is for `Utf8String`, `[T]` uses `.concat`/`.push`, and `K ->? V` has no `.len` (`E_NON_FINITE_OP`). General keyspace reshapes `m as (k -> v) into (k2 -> v2)` obey the **Remap Conservation Law** (repack/widen/truncate; silent key merging is rejected); output join terms support `&&` (inner), `&& ?` (left), `&& !` (anti-join), `||` (outer), and `==` (exact alignment).
- **Deterministic parallel reductions (`><`):** `xs >< (+) [policy]` where policy is `tree` (default canonical balanced binary tree — bit-identical floats across core counts, `O(ε log n)` error), `compensated` (Neumaier compensated sum on canonical tree, `O(ε)`), or `unordered` (opt-in reassociation). Operators never silently lift over loose failure atoms; split valid/failed entries with `.where` before folding.
- **Batch edits & streaming (DBSP):** `m.patch({ k -> #set(v) | #insert(v) | #delete })` performs atomic keyed updates; `xs.splice({ i -> [#set(v), #insert(w), #delete] })` performs positional edits without mid-wave index shifting. `Stream(T)` pipelines with `.window(width: 10, time: r -> r.t, lateness: 5, late: #drop)` run identically over finite files and live streams via incremental DBSP deltas.

<pre><code><i>// Declarative pipeline: square elements, extract ordered values, compute prefix sums.</i>
prefix_squares() -&gt; [<b>int</b>] {
    sq = [1, 2, 3, 4].map(v -&gt; v * v).orderedValues;
    sq.scan(0, (a, b) -&gt; a + b)
}

lookup_or_zero(m: <b>int</b> -&gt;? <b>int</b>, k: <b>int</b>) -&gt; <b>int</b> = m.get(k) <b>else</b> <b>#notFound</b> -&gt; <b><i>@sentinel</i></b> 0;

main() -&gt; <b>int</b> {
    <i>// Comprehension (`for`) builds a dense table; `Map()` handles sparse key-value lookups.</i>
    sq = <b>for</b> i <b>in</b> 0..&lt;4 { i * i };
    ps = prefix_squares();
    m: <b>int</b> -&gt;? <b>int</b> = <b>Map</b>();
    m1 = m.set(1, 10).set(2, 20);
    <i>// Guard array indices with relational bounds; mark map defaults `@sentinel`.</i>
    got = lookup_or_zero(m1, 2);
    s3 = <b>if</b> sq.len &gt; 3 <b>then</b> sq[3] <b>else</b> 0;
    p3 = <b>if</b> ps.len &gt; 3 <b>then</b> ps[3] <b>else</b> 0;
    s3 + p3 + got
}</code></pre>

## 7. Advanced Constructs: Memoization, Grammars, Stores, Theories, Contracts, Intrinsics, FFI, & Resources

| Feature | Exact Surface Syntax & Normative Rules | Spec Link |
|---|---|---|
| **`@memoized`** | `@memoized f(n: int[0..]) -> int = ...;` / `@memoized for i in 0..<N { ... }`. Pure deterministic code only; SCC-invariant params auto-factored out of keys; single-free `@memoizationArena`. | [`05-05 §4`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#4-memoization-memoized-and-unified-arena-taxonomy) |
| **Bijective Grammars** | `struct Vec3 grammar { "(" x: f64 "," y: f64 "," z: f64 ")" }` (phrase: `.parseText`/`.serializeText`; `p*`/`p+`/`p?`/`p sep ","`; `alpha`/`digit`/`alnum`/`space`/`any`; rejects nullable loops). `type Word = Utf8String matching grammar { alpha+ };` (exact tokens). Binary facets (`with bits(1..=64)`, `with bitorder(#msb \| #lsb)`, `with endian(#big \| #little)`, `with length(n)`) derive `.parseBytes`/`.serializeBytes` (never mix text & binary; see [`zed/lib/net/tcp_ip_stack.zed`](../zed/lib/net/tcp_ip_stack.zed)). | [`02-02 §7`](./02-lexical-and-syntax/02-grammar-and-surface.md#7-embedded-grammars-grammar---) |
| **Persistent Stores (`with store(zedqlite(...))`), Linear Outcomes, & SQLi Taint** | `m with store(zedqlite(...))` / `store(file(path, codec))` / `store(postgres(...))` / `store(kv(...))` (always partial `K ->? V`, lowered to `s1_gap_store` with compile-time schema agreement `StoreRow <: ProgramRow`, demand-driven index pushdown, `#notFound` vs `#none` SQL `NULL`; requires `store(<backend>)` grant). Transactions enforce linear outcomes via `sym::ref`: `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` (+ optional `hint: "..."`) + `with onAbort(onAbort::ref)` (`E_UNCONSUMED_RESOURCE` on drop/double-consume). Pure-Zed `zedqlite` lives in `libzed-framework`; SQL sinks (`zedqlite_exec`) require `Utf8String with taint(#clean)` (`E_TAINT_PARAM_VIOLATION` on raw `m.args`/`m.env`/`m.stdin`/network input), bound params (`zedqlite_bind_value`) accept arbitrary taint safely, and only auditable `@sanitizer` functions lower taint to `#clean`. | [`03-06 §6.8`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#68-stored-collections-and-schema-agreement) |
| **Live Multi-OS Sockets, TCP/UDP & Pure-Zed RFC 1035 DNS (`PortCaps = [#net]`)** | Capability-gated under `PortCaps = [#net]` (`port(Socket)` grant; calls without `#net` fail closed to `#permissionDenied`), blocking by default unless marked `@nonblocking`. 25 surface builtins (`netTcpListen`/`Connect`/`Accept`/`Send`/`Recv`/`SendBytes`/`RecvBytes`/`Shutdown`, `netUdpBind`/`SendTo`/`RecvFrom`/`SendToBytes`/`RecvFromBytes`, `netUnix*`, `netLocalAddr`/`netPeerAddr`, `netSet*`, `netPoll`, `netClose`) backed by zero-`libc` pure-Zed OS adapters (`os_net_linux` `__rt_syscall6`, `os_net_macos` `libSystem.B.dylib`, `os_net_windows` `ws2_32.dll`/`WSAPoll`, `os_net_wasi` Preview 1 + WASI Preview 2 `wasi:sockets/{tcp,udp,instance-network}@0.2.0` + `wasi:io/poll@0.2.0`) and pure-Zed RFC 1035 DNS (`os_net_dns`, `os_net_dns_wire`: `dns_resolve_host`/`_all`/`_reverse`, `dns_parse_host_port`, zero `libc` `getaddrinfo`, UDP `A`/`AAAA` + 8-hop `CNAME` + `TC=1` TCP fallback + reverse `PTR`, `#pointerLoop` rejection, `ZED_DNS_*` hermetic overrides). | [`03-06 §6.2`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#62-push-ports-pull-ports-and-ioreason) |
| **Colorless Implicit Blocking (`may_block`) & M:N Virtual-Thread Parking** | Blocking and nonblocking code look identical (**no `async`/`await` or `@blocking` keywords**). Ports and unannotated `@foreign` calls default to blocking; opt-in `@nonblocking` / `@stateless` statically enforces an `O(1)` never-blocking guarantee across all live paths (including `with release(f)` destructors and nonblocking port policies `#full`/`#dropOldest`/`#dropNewest`, never `#block`). Interprocedural 3-state inference (`#nonBlocking < #mayBlock < #blocking`, propagating across call trees and widening at conditional boundaries, alongside `#nonblocking < #assumedNonblocking < #blocking` FFI grading) drives LSP blocking badges (`host_lsp_blocking.zed`) and elides 100% of scheduler hooks on `#nonBlocking` functions (`lower_park_yield.zed`). Blocked green tasks park threadlessly (`s1_gap_sched_park`, lost-wakeup-free atomic permits, Chase-Lev work-stealing carriers), releasing their OS thread slot until woken by `io_uring`/`epoll`, `kqueue`, IOCP/`WSAPoll`, or WASI `poll_oneoff`/`wasi:io/poll` (collapsing to `0 B` `SerialScheduler` on `--no-threads`). | [`03-06 §6.7, §6.9`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#67-test-doubles-nonblocking-time-event-classes-and-logging) |
| **Declarative `@opt` / `@positional` & `@cli` `main` Parsing** | Attach `@opt(short: "-n", long: "--count", desc: "...")` and `@positional(desc: "...")` (or equivalent postfix `with opt(...)` / `with positional(...)`) directly to fields of `struct Opts`, and mark `main(m: MainArgs, opts: Opts) -> int` with `@cli(prog: "app", summary: "...")`. Infers `takesArg` from non-`bool` field types, defaults from `= expr`, and `required` from missing defaults; validates `requiredIf: [Opts.<field>::ref]` strictly against fields of `Opts` (rejecting wrong-struct refs, `#atom`s, and strings). Supports short (`-n`), long (`--name`, `--name=val`), stacked short clusters (`-cstn`, <= 1 trailing arg-taking switch), typed parsing (`int`, `int[lo..=hi]`, `f64`, `bool`, `char`, `Utf8String`, calendar-validated ISO 8601 `IsoDate`), reserved `-h`/`--help`, fail-closed exit `2`, and `<= 1` `@positional` `[Utf8String]` field. | [`03-06 §6.4`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#64-main-entry-point-resource-limits-and-signals) |
| **3-Tier `libzed` Distribution, `.zed_meta`, & `libzed` vs `libzed-framework`** | Every channel ships `<prefix>/lib/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` (`lib64` on RPM, NEVER `bin/lib`) with strict monotonic timestamps `T0(src) < T1(zir) < T2(lib, .zed_meta)` (`scripts/package_libzed_3tier.sh`) and link resolution priority Tier-3 native library -> Tier-2 `.zir` -> Tier-1 `.zed` source (`lib_tier_resolver.zed`). Embedded binary `.zed_meta` (`ZMET`) carries types, taint, blocking effects, units/facets, `mustConsume`/`onAbort` refs, and docstrings for zero-source compiler/linker/LSP/MCP operation (`lib_meta_provider.zed`, `host_mcp_lib_meta.zed`), upgrading to source go-to-definition when `src/` is present. Platform core **`libzed`** ships with the compiler; domain packages (`zedqlite`, ML, `dataframe`, dataviz/`charting`, `tensor`, `smt`) live in **`libzed-framework`** (`0` upward edges). | [`06-01 §1.1`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes) |
| **Theories, Models, `#chain`, `@decides`** | **No `theory`/`model` keywords:** a theory is an `interface Name(T) { op: ..., law assoc(...) = ... }`; a model is any struct/record value passed explicitly (zero global coherence search). `proof { a == b == c }` elaborates to `#chain`; `@decides(Theory)` registers a verified `#reflect` normalizer (proofs pin interface hashes, not provider impls). | [`04-01 §8`](./04-type-system-and-verification/01-set-theoretic-types.md#8-algebraic-theories-models-and-derivations), [`04-06 §4`](./04-type-system-and-verification/06-contracts-and-proofs.md#4-proof-values-lcf-tactics-proof-pins-and-holes) |
| **Contracts, Cost, `lemma`, `@refines`, & `@require`** | `@ensure(p)`, `@invariant(p)`, `@measure(e)` / `@fuel(n)`, `S0`-erased `lemma(p)`, relational `@refines(spec_fn, by: eps[, rel:])`, `@exact` (exact preimage/enumeration), `@cost(O(n * log(n)))` / unit `@cost(#required);` (upper bounds only; never `Omega`/`Theta`/time units), `@require(@target(#gpu))` (promotes a `#hint` to a hard requirement). | [`04-06 §1, §6`](./04-type-system-and-verification/06-contracts-and-proofs.md#1-propositions-and-contracts) |
| **Facets, Units, Taint, Numerics, AD, `@cryptosafe`** | `f64 with units("m/s")`, `Lines with taint(#user)` + `@sanitizer`, `@cryptosafe(#secret)` (bounded `#secret` ints, branchless/cache-oblivious). Strict IEEE 754 default (`precision(#ieee)`); opt-in `@approx(relErr: 1e-4)` / `@exactEmulate(#ozaki2)` / `Fixed` / `Quant`; AD & symbolic (`jvp`, `vjp`, `grad`, `gradient`, `hvp`, `diff`, `derivative`, `integral`, `simplify`, `expand`, `nnf`, `anf`, `dnf`, `cnf`, `collect` — with unified functorial dimensional-unit propagation: `derivative` divides by $`\Delta(U_k)`$, `integral` multiplies by $`\Delta(U_0)`$ and checks constant `c`, `gradient` yields heterogeneous per-axis units, `degC` strips to `K`, logarithmic units fail closed); unified Hurwitz division algebras `complex(a, b)`, `quat(w, v3)`, `oct(w, v7)`; compile-time partial evaluation `mix(fn, static_args...)` (`ZED-014`, specializing top-level/local/curried calls with static branch folding and dynamic fallback) and runtime `compile(...)`. | [`04-04 §2–§7`](./04-type-system-and-verification/04-facets-units-and-security.md#2-unified-facet-model), [`04-05 §1–§4, §9`](./04-type-system-and-verification/05-numerics-and-approx.md#1-normative-default-strict-ieee-754-and-exact-arithmetic) |
| **Hardware PMU / Bench Port (`port(Pmu)`)** | Capability-gated (`zed.manifest` grants `port(Pmu)` or aliases `pmu`/`bench`) `pmu_open()`, `pmu_start(h)`, `pmu_stop_read(h)` (`int[0..] \| #pmuUnavailable \| #pmuMultiplexed`), `pmu_close(h)`, `heap_alloc_bytes()`, `heap_live_objects()` (rejected in `@pure`/`@cryptosafe`; drives `zedc bench --require-pmu` / `zedc test --bench`). | [`03-06 §6.2`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#62-push-ports-pull-ports-and-ioreason) |
| **`S0` OS/ISA Tree-Shaking (`target_os()` / `target_isa()` / `TargetSpec`)** | Zero `#ifdef`/`#[cfg]`: guard platform-specific code with ordinary `if`/`match` over `target_os()`, `target_isa()`, or immutable `TargetSpec` (`libzed.sys.arch`: `#linux \| #macos \| #windows \| #wasi` × `#x86_64 \| #aarch64 \| #wasm32`). All adapters type-check unconditionally on every build while `S0` partial evaluation + interprocedural tree-shaking prune unselected OS/ISA branches, string literals, and adapters to `0 B` in emitted binaries. | [`03-06 §6.5`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#65-processes-spawn-run-and-the-portable-os-layer) |
| **Typed Value-Returning `par_map` & `par [...]`** | `par_map(xs, f)` and `par [e0, e1, ...]` (`opt/par_fork_plan/value_{plan,purity}.zed`, `codegen/par_fork/{admit,par_map_lower,ssa_value_fork}.zed`): pure value-returning parallel tasks over `HeartbeatScheduler` (`zed_rt_par_fork_all`) with fail-closed purity/capability/`@cryptosafe` audit (`ValueForkReject`), balanced deterministic chunking, `zed_rt_promote_rc_atomic` Perceus RC promotion, ascending-slot deterministic gather (`live_objects() == 0`), and automatic sequential `#inline` fallback. | [`05-05 §3.5`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#35-static-operand-level-fork-point-planning-speculative-branching-and-coarsened-sub-dag-chunk-scheduling) |
| **Fast Monotonic Timer (`monotonic_ns_fast` / `Timer`)** | Distinct from wall-clock `wallTime()` (`CLOCK_REALTIME`): `monotonic_ns_fast()` (`port(Clock)`) and value-threaded `Timer` (`libzed.sys.timer`: `InstantNs`, `DurationNs`, `timer_start`/`timer_sample`/`timer_lap`/`timer_reset`, `checked_sub` -> `#nonMonotonic`, `clamp_monotonic`, zero-alloc `RC == 1` reuse) dispatch at `S0` (`#monoTimerFast`) to Linux vDSO `CLOCK_MONOTONIC` (`CLOCK_MONOTONIC_RAW` fallback), macOS `CLOCK_UPTIME_RAW`, Windows 128-bit overflow-safe scaled QPC, and WASI `clock_time_get(MONOTONIC, 1)`. | [`03-06 §6.7`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#67-test-doubles-nonblocking-time-event-classes-and-logging) |
| **Value-Threaded `Random` & NIST SP 800-90B Entropy Monitor** | `Random.from_seed(seed)` (`libzed.random`, `#seededPrng`, `PortCaps = []`): immutable value-threaded SplitMix64 + Xoshiro256++ returning `(val, next_rng)` (`next_u64`, unbiased Lemire `next_int_range`, `next_f64`, `next_bool`, `next_bytes`, `shuffle`, and parallel `split()` via `2^128` jump + SplitMix64 avalanche). `Random.system()` / `CryptoRandom` (`port(Random)`, `#cryptoCsprng`): OS-seeded RFC 8439 ChaCha20 DRBG with fast-key-erasure ratcheting and continuous NIST SP 800-90B RCT & APT `EntropyMonitor`, failing closed with `#insufficientEntropy`, `#entropyHealthFailed`, and `#nonCryptoRng` (when a `#seededPrng` `Random` is passed to any crypto API). | [`03-06 §6.6`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#66-ordered-output-port-commutation-seeded-prng-and-pure-regions) |
| **Binary File, Stdin I/O & Portable Unix Paths (`port(Files)` / `stdio`)** | Lossless raw byte I/O via `readBytes(path)` / `readFileBytes(path)` (`Bytes \| #notFound \| #permissionDenied \| #ioError \| #timeout`), `writeBytes(path, data)` / `writeFileBytes(path, data)` (`() \| #permissionDenied \| #ioError \| #timeout`), and `readStdinBytes(limit)` (governed by `PortCaps.read_paths`/`write_paths`, `--allow-read`/`--allow-write`, and `port(Files)` / `fs` / `stdio` grants). All Zed paths are strictly Unix-structured (`/` separators, never raw `\`); on Windows, `zed/selfhost/rt/win_path.zed` translates `/c/work/app.zed` ↔ `\\?\C:\work\app.zed`, `//server/share/a.zed` ↔ `\\?\UNC\server\share\a.zed`, and relative `a/b` ↔ `a\b` fail-closed (`#invalidPath`) against `..`, raw `\`, forbidden Win32 bytes, trailing `.`/space, and DOS device names (`CON`, `NUL`, `COM0..9`, `LPT0..9`). | [`03-06 §6.3`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#63-filesystem-operations-mainfiles-fsdir-delete) |
| **C FFI (`@foreign` / `@export("c")`)** | `@foreign("lib", "sym") f: (p: Ptr(T) with consumes()) -> i32 \| #lost;` (handles/isolated libs require `#lost`; pure stateless C adds `with commutes(#all)`). Ownership facets: `with release(f)`, `with keeps(x)`, **`@borrowed` zero-copy `(const T *ptr, size_t len)` read-only slice FFI** on `Bytes`/`Utf8String`, Option A 1 B sub-byte & exact `1/2/4/8/16 B` primitives (`[bool]`/`[f4]`/`[u1..u7]`/`[int[0..=255]]`/`[f32]`/`[f64]`/`[int]`), all 3 Hurwitz algebras (`[Complex(T)]`/`[complex(T)]`, `[Quat(T)]`/`[quat(T)]`, `[Oct(T)]`/`[oct(T)]`), and `@unboxed [T]` (transparently auto-flattening wide-trie views, paired with fresh `RC == 1` unique out-buffers); opt-in `@dense [T]` borrows strictly as raw bytes `(const uint8_t *ptr, size_t byte_len)` (`byte_len == (len * W + 7) >> 3`, tail bits `0`, private guard word excluded; typed element-pointer borrows rejected by `E_DENSE_ELEM_PTR_BORROW`), `with held(by:, aligned:)`, `with handedBack()`, `with dropsHeld()`. `@export("c", name: "...")` exports `O(N)` single-arena DAG with `O(1)` `<prefix>_free()`. | [`05-06 §1–§3, §9`](./05-compilation-and-runtime/06-ffi-and-interoperability.md#1-foreign-declarations-placement-and-lost-portability), [`05-09b §4.3`](./05-compilation-and-runtime/09-dense-bitpacked-word-abi.md#43-ffi-raw-byte-boundary-contract) |
| **Packed Primitives (Option A), Hurwitz, `@unboxed`, Word-Granularity `@dense [T]`, Generics, & Auto Swap-Out** | **Option A 1 B sub-byte default & exact `1/2/4/8/16 B` primitives (`elem_rc = 0`):** `[bool]`, `[f4]`/`[fp4]`/`[nf4]`, `[u1..u7]`, `[i1..i7]`, and `[int[0..=255]]` default to 1 B/elem (direct byte loads, SIMD byte lanes, C FFI); wider primitives pack at exact `1`/`2`/`4`/`8`/`16` B (`S1_ARR_AUX_PACKED_F32` 4 B `[f32]` auto-vectorizes across ARM64 NEON `f32x4`, x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32`, and WASM SIMD128 `f32x4` with `@approx`-gated FMA). **All 3 Hurwitz algebras:** `[Complex(T)]`/`[complex(T)]` (`2×`), `[Quat(T)]`/`[quat(T)]` (`4×`), `[Oct(T)]`/`[oct(T)]` (`8×`, `64 B` cache line for `[Oct(f64)]`/`[oct(f64)]`) pack contiguously inline. **Opt-in word-granularity `@dense [T]`:** exact `W`-bit LSB-first packing (`bit_pos = idx * W`, `logical_bytes = (len * W + 7) >> 3`) over owned native-word backing (`data_words = ceil(len * W / word_bits)`, `buffer_align = word_bytes`): `alloc_words = data_words` for pow2 `W \| word_bits` (`@dense [bool]`, `@dense [f4]`, `0` guard words) and `data_words + 1` (**`+1` zero guard word**) for non-pow2 `W <= word_bits` (`@dense [int[0..=7]]`, `W = 3, 5..7, 9..63`), guaranteeing zero OOB reads, canonical tail-zero bits (`b >= len * W` always `0`) for mask-free word-wide `==`/`hash`/`popcount`, and guarded high-word stores that never touch the guard word. **`@unboxed struct Vec3 { x: f32, y: f32, z: f32 }`**: transitive non-RC scalar/Hurwitz/unboxed fields only (rejects RC fields/cycles), packs `[Vec3]` inline AoS (`0` per-element heap allocs or RC ops). **Monomorphized user generics (`struct Handle(T)`, `struct Assets(T)`)**: parenthesized type params (never `<>`), strict type-argument invariance (`E_TYPE_MISMATCH`), finite-subterm recursion guards, pointer-shape codegen deduplication. **Nested container auto swap-out**: `cs[c]*.method(...)` on `[[f64]]` / `[Struct]` lowers via `s1_arr_take_slot`/`put_slot`/`restore_slot` keeping inner `RC == 1` in-place reuse under non-aliasing & failure-restitution proofs. | [`02-02 §2.6`](./02-lexical-and-syntax/02-grammar-and-surface.md#26-flat-value-structs-unboxed-generic-struct-declarations-and-borrowed-ffi-parameters-normative), [`04-05 §8.5`](./04-type-system-and-verification/05-numerics-and-approx.md#85-unified-packed-primitive-hurwitz-algebra-unboxed-and-dense-arrays), [`05-09b`](./05-compilation-and-runtime/09-dense-bitpacked-word-abi.md), [`05-09 §5`](./05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#5-nested-container-auto-swap-out-for-perceus-rc--1-in-place-reuse) |
| **`PerceusResource`, `@idempotentWrite`, & EOP** | `interface ResourceSpec(R, Cfg, E) { init: ..., onError: ..., close: ... }` — Perceus `rc == 0` owns `close` (`idempotentWrite: true` by default via `close_once` latch; default `onError` never closes; linear commit/rollback protocols quote consumers via `sym::ref`: `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` + optional `hint: "..."` + `with onAbort(onAbort::ref)`). `@idempotentWrite` (`idempotentWrite: bool`) obeys **$0 \not\equiv 1$** (rejected in speculation/`&&&`/`\|\|\|`, DCE, `t_min == 0` hoisting) vs **$1 \equiv 2$** (certifies `retry`, `repeat`, `hedge`, Tier-2 live rewind, write coalescing; non-idempotent EOP combinators fail closed with `E_EOP_NON_IDEMPOTENT_COMBINATOR`). EOP runtime & `libzed.sys.eop` primitives: `CancelGroup`/`CancelToken` (`on_interrupt`, `delay_virtual`/`delay_monotonic` -> `#cancelled`, N-way `race`), capability-scoped `SyncRefHandle` (pure CAS + strictly-once `FnOnce` effectful updates), `PersistStore`/`MemoryJournal`/`FileJournal` WAL, virtual `TestClock` (`#clockHang` + `TestAspectRunner`), plus `Schedule`, `WorkflowThunk`/`WorkflowRun`/`EffectContract`, `RateLimiter`/`Bulkhead`/`CircuitBreaker`, `SingleflightCache`, and `WireGraph`/`BoundConfig`. | [`05-09 §1–§4`](./05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#1-universal-perceus-resource-protocol-perceusresource), [`05-05 §3.4`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#34-pam-augmented-balanced-trees-inspector-executor-and-pure-speculation) |
| **Zero-C-Shim Pure-Zed Runtime (`libzed_rt_pure.a`)** | **Zero-C-Shim default (`--zero-c-shim` / `--rt-mode=pure-zed`):** replaces all `444` retired C-shim exports with non-circular pure-Zed Tier-0 (`zed/prelude/rt_kernel/` + `rt_kernel_ext/` raw-ptr packed/Hurwitz/`@dense` kernels), Tier-1 (`rt_dropin`/`rt_dropin_sys`/`rt_core`), and OS (`rt_os`) units packaged into standard GNU/SVR4 `libzed_rt_pure.a` (`rt_archive_builder.zed`) plus CRT-free `zed_start.o`, paired with direct Wave-0 `__rt_*` ISA lowering (`x64`/`arm64`/`riscv64`/`wasm`), pure-Zed `@export_c("s1_*")` C-ABI wrappers, CRT-free entrypoints (`_start` ELF64, `LC_MAIN` Mach-O, `mainCRTStartup` COFF), and fail-closed `CShimDeletionCertificate` verification (zero C shims required, zero silent C-shim fallback, zero `libc` dependency). **Opt-in `--valgrind-slab` slab memory auditor:** strictly opt-in (`libzed_rt_pure_valgrind.a` via `s1_vg_slab_enabled.zed` + pure-Zed ELF64 emitter `s1_vg_client_req_elf.zed`, injecting Memcheck client requests and 16 B leading/trailing `NOACCESS` redzones for full UAF, OOB, recycled-uninit, and leak auditing of Zed's slab allocator; default production builds emit `0` Valgrind client-request NOPs, `0` Valgrind symbols, and `0%` overhead). | [`05-04 §7.9`](./05-compilation-and-runtime/04-codegen-and-targets.md#79-zero-c-shim-pure-zed-runtime-libzed_rt_purea-wave-0-__rt_-lowering--crt-free-entrypoints), [`05-05 §1.5`](./05-compilation-and-runtime/05-runtime-and-parallelism.md#15-zero-c-shim-pure-zed-runtime-cutover-libzed_rt_purea) |
| **Four Standalone Binaries, `12` `ZABI v1` Plugins & Kintex-7 `.bit` Backend** | **Four genuinely separate `main` binaries** (each with its own CLI option set + PE/tree-shaken closure, zero `argv[0]` symlink dispatch): **`zedc`** (`host_main.zed`, self-contained host-only static compiler; NO `--target`/`--backend-dir`/`--list-backends` flags — passing `--target` is simply an unrecognized option, exit code `2`; `zedc.wasm` compiles unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit`/`--standalone`/`--wasi` and loading **`12` orthogonal `ZABI v1` plugins** — `8` `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `4` `libzed_os_{linux,macos,windows,wasi}` — from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`; strict `@export("c")`-only symbol isolation with hidden `__zed_zabi_v1_manifest`, shared `ZedRtContext` Perceus RC conservation, and W^X `.zed_got` + `Zed-RELRO`), **`zedi`** (`zedi_main.zed`, standalone REPL/interpreter, zero AOT/cross backends/LSP/MCP), and **`zedsh`** (`zedsh_main.zed`, standalone shell, zero compiler backends/LSP/MCP). **Direct Kintex-7 FPGA `.bit` backend (`zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit\|fasm\|sv`):** pure-Zed ZIR -> silicon `.bit` with bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-width synthesis (`CARRY4`/`DSP48E1`/`BRAM36E1`/`SRL`) and bounded incremental CDCL SAT LUT6 EXDC minimization, SAT-sweep, CLB packing, and miter FEC. **Active targets:** `cpu` (`x86_64`/`aarch64`/`riscv64`), `wasm` (`--wasi`/`--standalone`), `gpu` (`cuda`/`spirv`), `kintex7`, `c-library`. **Planned (`TargetBlocker` fail-closed):** `cluster`, general `hdl`, `mcu`. | [`05-04 §3–§5, §7.8`](./05-compilation-and-runtime/04-codegen-and-targets.md#78-four-standalone-toolchain-binaries-zedc-zedc-cross-zedi-zedsh-and-orthogonal-zabi-v1-dynamic-libraries) |

### Hardware Intrinsics & `@equivalent` Dispatch ([`05-04 §5b`](./05-compilation-and-runtime/04-codegen-and-targets.md#5b-target-overridable-intrinsics-intrinsic), [`04-06 §6`](./04-type-system-and-verification/06-contracts-and-proofs.md#6-cost-bounds-cost-and-equivalent-algorithm-switches-equivalent))

Prefer `@intrinsic("<id>")`-backed prelude functions (`popcount`, `clz`, `ctz`, `rotl`, `rotr`, `bswap`, `bitreverse`, `fabs`, `sqrt`, `fma`, `min`, `max`, `abs`) over manual bit/float loops, and compile portable multi-microarchitecture binaries with `zedc build --cpu-tiers <baseline,v2+,v3,v3+,crypto,v4,v4+|multi>` (x86-64 `X86_V4` & `v4+` decouple `SHA`, which is probed independently / in `crypto`; AArch64 supports `baseline`, `crypto`, and `sve2` via `ARM_SVE2` / `AARCH64_SVE2`). Gate `target::has_intrinsic("...")` strictly inside `@equivalent if ... { ... } else { ... }`:

<pre><code><i>// Branchless SWAR 8-bit popcount (exact for all `x: int[0..=255]`, result in `0..=8`).</i>
popcount_swar8(x: <b>int</b>[0..=255]) -&gt; <b>int</b> {
    <i>// Sum 1-bit pairs (mask 0x55 = 85), then 2-bit pairs (mask 0x33 = 51), then nibbles.</i>
    a = x - bitAnd(shr(x, 1), 85);
    b = bitAnd(a, 51) + bitAnd(shr(a, 2), 51);
    bitAnd(b + shr(b, 4), 15)
}

<i>// Portable 8-bit shift-and-count loop (identical to `popcount_swar8` on `0..=255`).</i>
popcount_loop8(x: <b>int</b>[0..=255]) -&gt; <b>int</b> = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; 8;
    acc' = acc + bitAnd(shr(x, i), 1);
    acc'
};

<i>// Target-adaptive dispatch verified equivalent across both distinct implementations (181 = 0b10110101 -&gt; 5).</i>
bit_weight(x: <b>int</b>[0..=255]) -&gt; <b>int</b> = <b><i>@equivalent</i></b> <b>if</b> target::has_intrinsic("bit.popcount") {
    popcount_swar8(x)
} <b>else</b> { popcount_loop8(x) };</code></pre>

## 8. Pure-Zed Performance (`<= O(n log n)`), UMP / Perceus `RC=1` Idioms, & Anti-Patterns ([`05-01 §2.4`](./05-compilation-and-runtime/01-zir-and-memory.md#24-perceus-exact-rc-borrow-inference-and-in-place-reuse))

1. **The #1 Pure-Zed Perf Trap — UMP (Unified Memory Plan) & Perceus `RC=2` `.set` Copying:** Under UMP (compile-time Perceus elision, certified `RC=1` reuse, `Theta` SROA, scoped `RegionArena`, and zero-RAM fusion), referencing `xs` inside the `else` fallback of `xs.set(i, v)` (`✗ xs.set(i, v) else #outOfBounds -> xs`) keeps `xs` alive at `RC=2`, forcing an `O(n)` full-array copy on every update (`O(n^2)` in loops!). Always bounds-check **before** `.set` so `zedc` proves `xs.set(idx, val)` statically total with `xs` uniquely owned (`RC=1`, `O(1)` in-place reuse; never alias `xs` in a fallback):

<pre><code><i>// ✓ IDIOMATIC (RC=1 -&gt; O(1) Perceus in-place reuse; statically total under guard):</i>
set_int(xs: [<b>int</b>], idx: <b>int</b>, val: <b>int</b>) -&gt; [<b>int</b>] {
    <b>if</b> idx &gt;= 0 &amp;&amp; idx &lt; xs.len { xs.set(idx, val) } <b>else</b> { xs }
}

<i>// Build a length-n table iteratively in O(n) with zero RC=2 copies and zero recursion.</i>
main() -&gt; <b>int</b> {
    arr = <b>loop</b> i {
        <b>initial</b> .out: [<b>int</b>] = [];
        <b>while</b> i &lt; 4;
        .out' = .out.push(i);
    }.out;
    updated = set_int(arr, 2, 99);
    <b>if</b> updated.len &gt; 2 <b>then</b> updated[2] <b>else</b> 0
}</code></pre>

2. **Extended Perceus Memory Model (`single-RC` elision, cross-function producer-consumer fusion, & `--valgrind-slab`):** Beyond `RC == 1` `.set` reuse and nested `cs[c]*.method(...)` auto swap-out, the compiler performs single-RC collection elision (`Card == 1`, stack-local, region-borrow, borrow-read, and loop-preheader RC elision) and inter-procedural cross-function producer-consumer fusion (`cross_fn_fuse`, `carrier_fuse`) eliminating intermediate heap collections across function boundaries with `0` leaks. Audit custom slab allocations end-to-end with opt-in `--valgrind-slab` (zero Valgrind NOPs/symbols in default builds).
3. **Strictly iterative `<= O(n log n)` data structures:** Store AST/ZIR/type/graph nodes in flat `[Node]` arenas addressed by `int` / `NodeId` handles and traverse with explicit worklist loops (`initial stack = [root]; while stack.len > 0; ...`) — zero unbounded recursion, zero recursive `type` aliases where an arena belongs. Use `Map(K, V)` / `Set(T)` / `FastHashMap` / dense `[T]` tables / binary search / LSD radix sort (`ds.radix`) instead of nested `O(n^2)` scans. Never iterate unordered hash buckets in order-sensitive code without canonical sorting.
4. **Idiomatic Style & Pitfall Summary (Full Guide: [`docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md) / `zed://docs/style-guide`):**
   - No block `local`, no `x' = x;`, no `.filter(` (use `.where`/`.whereMap`), no bare/chained `else`, no `else _ ->` in `zed/selfhost/`, no trivial 1-line forwarding wrappers, and no bare magic numbers or flat constant clusters.
   - Use canonical punning (`S(x:, y:)`), domain-qualified `import libzed.<domain>.<mod>;`, `struct ... grammar` codecs, fused `.where`/`.map`/`.foldl`/`><` pipelines, `with units(...)`, and `RC == 1` `.set` guards. Fetch `zed://docs/style-guide` for the complete idiomatic catalog.

## 9. Formatting (`CanonFmt`), `ZedDoc` (`--strict-links`), & `zed/selfhost/` Porting Rules ([`02-03 §4–§6`](./02-lexical-and-syntax/03-canonical-formatting.md#4-canonical-layout-spacing-and-punctuation-rules), [`03-06 §6.1`](./03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#61-ports-purity-commit-strength-and-the-determinism-contract), [`06-01 §1.1–§1.2`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes), [`06-02 §2.1`](./06-tooling-and-architecture/02-self-hosting-and-bootstrap.md#21-bootstrap-philosophy-and-scope))

- **`CanonFmt(DotAssign)` 0-drift rules (`zedc fmt` / `zedc --format`):**
  - Strictly **4 ASCII spaces** per indent (`CANON_INDENT_WIDTH = 4`, NOT 2), **`<= 110` cols** (`CANON_LINE_WIDTH = 110`), LF endings, single trailing `\n`, `<= 500` LOC/file, `<= 80` LOC/fn.
  - Flush colons (`x: int = 1;`), tight `^` (`2^32`), tight ranges (`0..<n`), tight `.` on exposed targets (`.x = e;`), canonical punning (`x:` not `x: x`), trailing commas on multi-line lists only (except `(a,)`), consecutive top-level `import` declarations packed with no blank line between them, and one blank line between the import block and all other top-level declarations.
- **`zedc doc --test --document-private --strict-links --dot-assign` hygiene:**
  - Start every module with `//!` module docs and put `///` directly above **every** top-level decl (including `local`, placing extracted `local` helpers *above* a parent's `///` docblock).
  - Recognized sections: `## Type Params`, `## Params`, `## Fields`, `## Variants`, `## Returns`, `## Fails`, `## Invariants`, `## Laws`, `## Examples`, `## Notes`. Every `- [name]: ...` bullet in `## Params` / `## Type Params` / `## Fields` **MUST** match an actual param/field name on that declaration.
  - **`[symbol]` / `[param]` doc links vs `` `code` ``:** Unescaped `[symbol]` / `[param]` references outside backticks (`/// ... [param] ...`) are **checked hyperlinks** in LSP go-to-definition (`F12`) / hover and HTML `zedc doc` output, resolving **same-unit** decls, params, and fields (`[param]`, `[field]`, `[#atom]`, `[Type]`, `[Type.method]`, `[Type::field]`, `[mod.sym]`). Wrap **imported cross-module types**, **dotted field paths** (`` `plan.out_val` ``), and **non-link brackets** (`` `[int]` ``, `` `xs[i]` ``, `` `int[0..=15]` ``, `` `[0, n)` ``) in backticks `` `...` `` so single-file `--strict-links` reports **0** unresolved links.
  - Doc fences & tests: ```` ```zed ```` is compiled and run by `zedc doc --test`; tag compile-only snippets ```` ```zed no-run ```` and illustrative sketches ```` ```zed pseudo ````. Inline `test { expr -> expected, ... }` uses comma-separated rows; standalone `@test` / `test_*` functions return `bool`.
- **Essential `zedpl` toolchain (`zedc` / `zedc-cross` / `zedi` / `zedsh`) & verification commands ([`docs/CLI_REFERENCE.md`](../docs/CLI_REFERENCE.md), [`06-01 §1.1`](./06-tooling-and-architecture/01-tooling-and-ide.md#11-the-zedc-command-line-interface-and-build-modes), [`06-05`](./06-tooling-and-architecture/05-zed-executor-zedsh-and-shell-semantics.md)):**
  - **Four standalone `main` binaries + Zero-C-Shim pure-Zed runtime (distinct per-binary CLI option sets + PE/tree-shaking):** **`zedc`** (`host_main.zed`, self-contained host-only static compiler/LSP/MCP; no `--target`/`--backend-dir`/`--list-backends` flags — passing `--target` is simply an unrecognized CLI option, usage exit code `2`; supports `--zero-c-shim` / `--rt-mode=pure-zed` linking `libzed_rt_pure.a` with CRT-free `_start` and zero C-shim inputs; `zedc.wasm` compiles directly to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, cross-compiler owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit`/`--standalone`/`--wasi` and loading `12` orthogonal `ZABI v1` plugins — `8` `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `4` `libzed_os_{linux,macos,windows,wasi}` — from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`; direct Kintex-7 FPGA via `zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`), **`zedi`** (`zedi_main.zed`, standalone *"Jedi"* interpreter/JIT/REPL: `zedi`, `zedi -e '<expr>'`, `zedi [--interp] <script.zed> [args...]`, `zedi -`; zero AOT/cross backends, `zedsh`, LSP, or MCP), and **`zedsh`** (`zedsh_main.zed`, standalone shell: `zedsh`, `zedsh -c '<code...>'`, `zedsh <script.zed> [args...]`; shell pipe syntax `` `cmd`[args] with prop: val | `next` => sink ``; zero compiler backends, `zedi`, LSP, or MCP).
  - `zedc skill --full` — prints this exact embedded authoring prompt (`--json`, `zedc.skill.v1`).
  - `zedc mcp` — stdio MCP server exposing 20 compiler/LSP tools (`lsp_ast_match` included) plus resources `zed://prompt/authoring`, `zed://docs/style-guide`, `zed://docs/cli-reference`, `zed://docs/tooling-sync`, `zed://grammar/full` (`syntax`/`lexical`/`notation`), and `zed://skills/index` (and prompts `zed-authoring`, `zed-style-guide`, `zed-engineering`, `zed-cli`, `zed-grammar`, `zed-skill`).
  - `zedc explain --json <CODE>` — offline `O(1)` lookup across all **`427`** cataloged diagnostic codes (`zed/selfhost/diag/diag_catalog*.zed`); CLI and LSP apply phased **root-cause diagnostic cascade suppression** (`zed/selfhost/driver/diag_cascade.zed`) across syntax, import, name-resolution, type-checking, and unused-binding stages while preserving independent roots and workspace overlays.
  - `zedc spec <file> --dot-assign --json` / `zedc context <file> --budget <N> --dot-assign --json` — compiler-verified signature/effect/capability/contract extraction (`zedc.spec.v1`) and `O(V + E)` BFS token-budgeted digests (`zedc.context.v1`).
  - `zedc diff <old> <new> --json --dry-run --dot-assign` — α-invariant semantic diff with **`capability_escalation`** authority auditing and deterministic external effect-plan preview.
  - `zedc query <file> --holes --json --dot-assign` — enumerates every typed `?` hole (`E_TYPED_HOLE`) with expected types, sorted subtype-compatible candidates, and verified repairs.
  - `zedc query --ast-match <PAT> / --sig-match <SIG> --root <DIR> --json --dot-assign` (also via MCP `lsp_ast_match` / LSP `zed/astSearch`) — whole-package typed AST pattern and signature search using conflict-free braced `${var:kind}` slots (bare `$var:` is always plain `$var` + `:`, eliminating every conflict with shell pipe `with prop: val`, typed bindings `$x: int`, and records; strict `$` uniqueness `E_PAT_DUPLICATE_SYMBOL`), slot constraints (`--slots-json`), cross-slot `where` predicates (`--where-json`), and deterministic JSON span map output mapping `"$match"` and every `"$sym"` to `{ file, uri, line, col, end_line, end_col, char_offset, end_char_offset, byte_offset, end_byte_offset, lsp_range, span, ast_kind, enclosing_symbol?, file_hash?, inferred_type?, def_location? }`.
  - `zedc proof --audit <SYMBOL> --no-cache` / `zedc kernel-gate` / `zedc cache [status|gc]` / `zedc opt-audit` / `zedc sim` / `zedc profile` — cache-bypassing transitive trust-closure audit & soundness mutation ledger (`zed/selfhost/verify/proof_audit/`), Lean 4 `--trust=0` baseline lock & 28-pattern bypass scanner (`zed/selfhost/verify/kernel_gate/`), global content-addressed bounded-LRU build cache (`$ZED_CACHE_DIR`, `zed/selfhost/driver/global_cache/`), structured `OptFallback` optimizer fallback ledger (`zed/selfhost/opt/fallback_ledger/`, also via `zedc build --opt-notes [--json]` and LSP inlays), VOPR deterministic fault-injection simulator (`--jobs`, `--seeds`, `--shrink` 1-minimal `ZED_SIM_TRACE`, `--faults`), and Quartz critical-path profiler (`--chrome-trace`), paired with `ZED_COMPILE_JOBS=<N>` deterministic parallel compilation and `ZED_PROFILE_PHASES=1` telemetry.
  - `zedc test <file> [--distrust] [--hostile] [--fault-all] [--bench --require-pmu] --dot-assign` — boundary probing, 6-profile hostile environment checks, bounded exhaustive multi-fault site exploration, and hardware-PMU scaling (`zedc bench <file> --require-pmu --dot-assign`).
  - `zedc check-exe <binary> <source-or-zir> --dot-assign --json` — audits standalone AOT ELFs (`< 1 MB`, `0` compiler symbols, `0` host RPATHs, `zedc.check_exe.v1`).
  - `zedc cover` / `zedc live-debug` / `zedc repl` / `zedc lsp` — static/workspace reachability & failure-atom coverage, time-travel `Replay`/`Continue` & `--debug-nan-origin` debugging, interactive multi-line JIT REPL, and stdio LSP server with RP-DAG incremental file watching (partitioning static inputs, unchanged dynamic inputs reused in `O(1)`, and changed dynamic inputs seeding minimal reverse-dependency dirty-cone recomputation with `.zedi` cutoff).
- **Capabilities & `zed/selfhost/` 1-to-1 Rust-to-Zed porting rules:**
  - Pure compiler packages (`zed/selfhost/{span,diag,intern,hash,num,ds,syntax,types,domains,resolve,zir,kernel,verify,check,stage,opt,codegen,driver,rt}`) keep `PortCaps = []` (`zed.manifest` has `version` + `compiler` only); host/OS I/O stays strictly inside designated I/O boundaries (`main(m: MainArgs)` / `libzed-io-sys`).
  - Use selective package imports (`import syntax.token.{Token, TokenKind};` — acyclic, zero wildcards) and domain-qualified `import libzed.<domain>.<mod>;`.
  - Include concise `//!` module doc headers documenting pure-Zed invariants and ownership under `zed/selfhost/`, `zed/backend/`, or `zed/lib/` with zero shims or incomplete code; return updated state by value `(next_state, out)` or `#ok(val) | #err(Err)`; keep **100%** of modules transitively reachable from tests; verify **4-way differential parity** (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` debug bytes, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) and `1x -> 8x` PMU scaling (`<= 9.0x`).

<pre><code><i>// Form 0 effect-only helper taking explicit capability handle `m`;</i>
<i>// port pushes work inside nested `if`/`match`/`for`/`loop` (`ZED-006`/`ZED-024`).</i>
log_msg(m: <b>MainArgs</b>, flag: <b>bool</b>, msg: <b>Utf8String</b>) {
    <b>if</b> flag {
        m.stdout &lt;- msg;
    }
}

<i>// Capability port enters at `main(m: MainArgs)` and flows explicitly into effectful helpers.</i>
main(m: <b>MainArgs</b>) {
    log_msg(m, <b>true</b>, "ok\n");
}</code></pre>

<pre><code><i>// Canonical standalone CLI entry point receiving argv + raw UTF-8 stdout capability port.</i>
<b><i>@sanitizer</i></b>
sanitize_arg(s: <b>Utf8String</b>) -&gt; <b>Utf8String</b> = s;

main(m: <b>MainArgs</b>) {
    raw_n = <b>if</b> m.args.len &gt; 1 <b>then</b> m.args[1] <b>else</b> "10";
    m.stdout &lt;- sanitize_arg(raw_n);
}</code></pre>

## 10. Durable Software Engineering Standards (Moderate-to-Large Codebases)

> **Scope & Full Guide:** Apply these standards to every durable library, service, compiler, or multi-module codebase (throwaway REPL one-liners exempt). For the full durability matrix, idiomatic patterns, and before/after examples, fetch **`zed://docs/style-guide`** ([`docs/ZED_STYLE_GUIDE.md`](../docs/ZED_STYLE_GUIDE.md)).

1. **3-Level Acyclic DAG Layering ([`make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)):** Structure outer rings (`R0 -> R1 -> ...`), middle goal/package DAGs, and inner task/file sub-DAGs strictly acyclic with zero layer skips. Always call Zed modules/libraries (e.g., the 22 compiler packages under `zed/selfhost/`, backend packages under `zed/backend/`, and `libzed` packages) **packages** — never "crates" (reserve "crate" strictly for legacy Rust/Cargo crates).
2. **Modularity & DRY Pushdown:** Keep durable files `<= 500` LOC (`OVER_500 = 0`), prod functions `<= 80` LOC, lines `<= 110` cols (`zedc fmt --check`). Search `zed/prelude`, `zed/lib`, `libzed.<domain>.<mod>`, and lower rings before writing helpers; push reusable code downward rather than duplicating.
3. **Testing, Coverage, & Parity:** Target `>= 95.0%` unrounded R/F/L coverage with zero failed/ignored tests, fail-closed negative controls, and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `live_objects == 0`).
4. **Hardware-PMU `<= O(n log n)` Benchmarks:** Verify `1x -> 8x` scaling (`zedc bench --require-pmu`) at `<= 9.0x` preferred (`< 10.5x` hard cap) for `O(n)`/`O(n log n)`, `<= 1.5x` for `O(1)`, `<= 2.0x` for `O(log n)`, with explicit heap budgets and quadratic negative controls.
5. **Markdown Docstrings & Static Totality:** Document every module (`//!`) and top-level decl (`///`) per [`06-01 §1.2`](06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard) (`zedc doc --test --document-private --strict-links --dot-assign`). Enforce static totality via refinement bounds (zero silent `#outOfBounds` swallowers), pure core capabilities (`PortCaps = []`), `with taint(...)` / `@cryptosafe(#secret)` boundaries, and maximal idiomatic Zed (`zed://docs/style-guide`).

### Pre-Emit Authoring Checklist

1. **Drill down on specifics:** Consult `zed://docs/style-guide` (`docs/ZED_STYLE_GUIDE.md`), `zed://grammar/full` (`zed/grammar/{lexical,syntax}.peg`), `zed://docs/cli-reference` (`docs/CLI_REFERENCE.md`), `06-01 §1.2` docstrings, and `design/` chapters whenever any syntax, switch, or idiom is uncertain.
2. **Block polarity, canonical grammar rules, & branches:** Zero block `local`; **NO trailing `;` after non-bound `if`/`for`** (`E_SYN_EMPTY_STMT` — keep `;` on bound `x = if ...;` / `xs = for ...;` / `if c then a else b;`), zero stray `;` (`E_SYN_EMPTY_STMT`), dot-set `.field = val;` instead of trailing `{ ... }` in multi-statement/`for`/`loop` blocks and omit redundant block-tail `return` (`W_REDUNDANT_BLOCK_RETURN`), mandatory `.acc`/`.acc'`/`.acc*.m(...)` on all `initial .acc` loop fields (`E_SYN_UNDOTTED_FIELD_REF`); quote linear resource consumers & abort hooks with `sym::ref` (`with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` + optional `hint: "..."` + `with onAbort(onAbort::ref)`); `if c then a else b` or `if c { ... } else { ... }` (never mixed); matching `.x` sets across Form 2 arms; no redundant `x' = x;` or unused locals (`_ = adt;`).
3. **Boundedness, maps, & errors:** Narrow integer domains (`int[0..=15]`, `int[0..<xs.len]`), bare `#atom` discriminants, total maps / `K <-> V` bijective maps, explicit `else #atom -> #domainErr` or `@sentinel` (zero silent swallowers), zero `.filter(` (use `.where`/`.whereMap`), and zero magic numbers.
4. **Zero-copy & formatting:** Bounds-check before `.set` so `xs.set(idx, val)` is statically total (`RC == 1`, never alias `xs` in a fallback); iterative flat-arena `<= O(n log n)` loops; auto-format with `zedc fmt <file.zed>` and verify `zedc fmt --check` + `zedc check --deny-warnings --dot-assign`.
5. **Networking, colorless blocking, persistence, & `@cli`:** Gate live sockets/DNS with `PortCaps = [#net]` (pure-Zed `os_net_dns`, blocking by default), never write `async`/`await` (opt into `@nonblocking` only for O(1) paths), enforce ACID resources via `mustConsume`/`onAbort` + `with store(zedqlite(...))` + `taint(#clean)`/`@sanitizer`, declare CLI options via `@opt`/`@positional` on `struct Opts` + `@cli` on `main(m: MainArgs, opts: Opts)`, and verify slab safety with opt-in `--valgrind-slab`.
6. **Durability gates:** Enforce 3-level DAG layering, `<= 500` LOC/file, DRY pushdown, `>= 95.0%` coverage, `1x -> 8x` `<= 9.0x` PMU benchmarks, and `zedc doc --test --strict-links` (`zed://docs/style-guide` §9).
