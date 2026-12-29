# Zed Canonical Style Guide (`zedpl`)

> **Purpose:** Authoritative guidelines for writing clean, elegant, idiomatic **Zed** code
> across Zed **packages** (canonical `.field = val;` `DotAssign` syntax, **4-space** indent, `110`-column `CanonFmt` formatter,
> `<= 500` LOC/file, `<= 80` LOC/fn). Served as MCP resource `zed://docs/style-guide` and
> prompt `zed-style-guide` by `zedc mcp` (four standalone `main` binaries: host-only static `zedc` / `zedc.wasm`, `zedc-cross` / `zedc-cross.wasm` `ZABI v1` dynlibs, `zedi` "Jedi", and `zedsh`, each with its own CLI option set + PE/tree-shaken closure; auto-configured across 46 AI coding agent harnesses via `zedc mcp install`).
> **Companion References:** Normative PEG grammar (`zed://grammar/full`,
> [`zed/grammar/`](../zed/grammar/)), full CLI switches (`zed://docs/cli-reference`,
> [`docs/CLI_REFERENCE.md`](./CLI_REFERENCE.md)), tooling sync (`zed://docs/tooling-sync`),
> ZedDoc standard
> ([`06-01 §1.2`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)),
> and language chapters ([`design/`](../design/README.md)).

## 1. Bare `#atom` Discriminants, Total Constant Maps, & Bijective Maps (`K <-> V`)

1. **Zero bare magic numbers:** Never scatter raw integer opcodes, registers, flags, or wire
   codes in conditions (`op == 34 && rn == 31`). Every domain constant must carry a name.
2. **Bare `#atom`s for internal tags:** When a discriminant never crosses a numeric ABI/wire
   boundary, use bare atoms (`type LogicOp = #bic | #orn | #eon;`) — never integer enums.
3. **Total singleton-key maps (`K -> V`) over flat constant clusters:** Never write flat
   `OP_BIC = 0; OP_ORN = 1; OP_EON = 2;` clusters. Group wire/ABI constants in a map literal
   `{ #bic -> 0, #orn -> 1, #eon -> 2 }`. Indexing by an in-domain key is statically total
   (zero `#notFound`, zero `else` boilerplate) and constant-folds at compile time (stage 0, `S0`).
4. **First-class bijective maps (`K <-> V` + `.inv`):** Use `{ #fp <-> 29, #lr <-> 30 }` for
   invertible tables. Both `REG[#lr]` and `REG.inv[30]` are statically total and fold to
   immediates without uniform function call syntax (UFCS) shadowing. Reserve `K <-> V` for tables whose `.inv` is actually
   queried; use one-way `K -> V` when only forward lookup is needed (especially for
   string-valued tables).
5. **Preserve singleton types on scalar constants:** Omit `: int` on top-level integer
   constants (`WORD_BYTES = 4;`, never `WORD_BYTES: int = 4;`) so `zed-check` keeps exact
   singleton bounds (`int[4..=4]`).

Before (avoid — flat integer cluster, magic numbers, redundant `else #notFound`):

<pre><code>REG_FP = 29; REG_LR = 30; REG_SP = 31;
is_frame(r: <b>int</b>) -&gt; <b>bool</b> = r == 29 || r == 30 || r == 31;</code></pre>

After (idiomatic — `#atom` union, total map, bijective `K <-> V` with `.inv`):

<pre><code><i>/// Internal ALU logic operation (no wire integers needed).</i>
<b>type</b> LogicOp = <b>#bic</b> | <b>#orn</b> | <b>#eon</b>;

<i>/// Grouped ABI opcode table: statically total on [LogicOp].</i>
ALU_OP = { <b>#bic</b> -&gt; 0, <b>#orn</b> -&gt; 1, <b>#eon</b> -&gt; 2 };

<i>/// First-class bijective register map: forward and `.inv` are statically total.</i>
FRAME_REG = { <b>#fp</b> &lt;-&gt; 29, <b>#lr</b> &lt;-&gt; 30, <b>#sp</b> &lt;-&gt; 31 };

is_frame_reg(reg: <b>int</b>[0..=31]) -&gt; <b>bool</b> {
    reg == FRAME_REG[<b>#fp</b>] || reg == FRAME_REG[<b>#lr</b>] || reg == FRAME_REG[<b>#sp</b>]
}

main() -&gt; <b>int</b> {
    inv_sym = FRAME_REG.inv[30];
    bonus = <b>if</b> is_frame_reg(FRAME_REG[<b>#sp</b>]) <b>then</b> 10 <b>else</b> 0;
    ALU_OP[<b>#orn</b>] + FRAME_REG[inv_sym] + bonus
}</code></pre>

## 2. Dot-Assignment (`x*.method()`), Block Polarity, & Loop Read-Out Forms

1. **Default-local blocks & `.field = val;` dot-setting:** Inside `{ ... }`, bare `x = e;` is
   private; prefer leading `.field = val;` dot-setting in Form 2 blocks (`{ t = n * 2; .a = t;
   .b = t + 1; }`), `for` comprehensions (`for i in 0..<n { .idx = i; .sq = i * i; }`), and
   `loop` frames (`initial .c = ...;` / `.c' = ...;`) over manual record/tuple plumbing. Never
   return a trailing anonymous record literal `{ a: v1, b: v2 }` from a multi-statement block,
   `for`, or `loop` body, and never write a redundant `return expr;` at a block tail where bare
   `expr` suffices (`W_REDUNDANT_BLOCK_RETURN`) — dot-set fields or return the bare tail directly.
   Never write `local x = e;` inside blocks (top-level only).
2. **Pure methods + `x*.method()` / `.x*.method()`:** Never look for a `mut` keyword. Write
   pure methods returning `S` (`c*.bump(d);` desugars to `c' = c.bump(d);`, and `.c*.bump(d);`
   desugars to `.c' = .c.bump(d);`) or `(S, R)` (`old = .c*.take(.c.step);` desugars to
   `(.c', old) = .c.take(.c.step);`). Loop-state scalar replacement of aggregates (`Theta`
   SROA) keeps fields in registers (`0 B`).
3. **Two canonical loop read-out styles (never mix them):**
   - **Form 3 (last-expression, no leading `.`):** Declare private `initial c = ...;`, update
     via `c*.bump(d);` or `c' = ...;`, and end with bare trailing **`c'`** (final post-step
     state; bare `c` returns the penultimate state!).
   - **Form 2 (`.` last-frame record, mandatory `.acc` / `.acc'` everywhere):** Omit any bare
     tail and dot-expose state via `initial .c = ...;` / `initial .seen = ...;` (accessed as
     `r.c` / `r.seen` outside the loop). **Mandatory dot-prefix rule (`E_SYN_UNDOTTED_FIELD_REF`):**
     EVERY read (`.c`, `.seen`, `while .c.n < k;`), next-state write (`.c' = ...;`, `.seen' = ...;`
     at loop top level and inside nested `if`/`match` branches), and mutating method call
     (`.c*.take(.c.step);`) of an `initial .acc` loop field **MUST** carry the leading `.`
     prefix. Conversely, never place a leading `.` on a next-state update of a non-dotted
     `initial x` (`E_DOT_ON_STATE_UPDATE`).
4. **Automatic carry-forward, zero dead Form 0 `{}` arms, & canonical punning:** Omit
   `x' = x;` / `.x' = .x;` on unchanged branches (`W_REDUNDANT_SELF_NEXT_ASSIGN`), write `x'`
   / `.x'` at most once per path, and pun matching names (`Counter(n:, step:)`, never
   `Counter(n: n, step: step)`). Never write empty `#none -> {}` / `_ -> {}` arms
   (`E_DEAD_EFFECTLESS_BLOCK`) — use a value-returning `match` (`acc' = match opt { #none ->
   acc, v -> f(acc, v) };`) or one-armed `if cond { acc' = v; }`. Never combine primed updates
   (`x' = v;`) with `break;` on the same path (use an explicit `done` flag when the final step
   must commit). Annotate tuple loop accumulators (`initial .acc: (int, int) = (0, 0);`) and
   avoid nested LHS tuple destructuring (`(rest, (a, b)) = ...`) — flatten or use a named struct.
5. **Functional struct update (`s with { ... }`), branch symmetry, & strict semicolon hygiene:**
   Prefer `s with { x = v }` over manual 6+ field reconstructors. Never mix `if c then a` with
   `else { b }` (`{ b }` parses as a `Set(T)` literal or `E_MIXED_IF_BRANCH_FORM`); inside
   indented `match` arms or long lines, prefer braced `if c { a } else { b }` to avoid deep
   `CanonFmt` wrapping. **Trailing `;` after non-bound `if { ... }` and `for ... { ... }`
   statements is forbidden (`E_SYN_EMPTY_STMT`)** — write `if cond { acc' = v; }` and
   `for x in xs { ... }` with NO trailing `;`, keeping `;` ONLY on bound expressions (`v = if
   ...;`, `xs = for ...;`, `if c then a else b;`, `r = loop { ... };`). Never write stray empty
   `;` statements (`;;`, `;`, or `;` after braced declarations).
6. **Typed symbol quoting (`sym::ref`) for linear resource facets:** Quote symbol paths without
   eager evaluation via `sym::ref` (`f::ref`, `mod.f::ref`, `Type.method::ref`,
   `Struct.field::ref`; exact static type of `sym`, `ref` is not a reserved keyword). Always
   write `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` (with
   optional `hint: "..."`) and `with onAbort(onAbort::ref)` — never bare unquoted names or
   stringly-typed consumer names — so type checking, LSP hover, go-to-definition,
   find-references, and rename resolve cleanly through the symbol graph. Pair linear `mustConsume`/`onAbort` transactions with DB-backed `Map` collections (`with store(zedqlite(...))` in `libzed-framework`) and SQLi taint noninterference: `m.args`/`m.env`/`m.stdin`/network ingress carry `taint(#user)`/`taint(#untrusted)`, SQL sinks (`zedqlite_exec`) require `Utf8String with taint(#clean)` (`E_TAINT_PARAM_VIOLATION` on raw untrusted strings), bound parameters (`zedqlite_bind_value`) accept arbitrary taint safely, and only auditable `@sanitizer` functions may lower taint to `#clean`.

Before (avoid — redundant `x' = x;`, forbidden trailing `;` on non-bound `if`, manual field rebuild):

<pre><code>c_next = Counter(n: c.n + d, step: c.step);
<b>if</b> keep { c' = c_next; } <b>else</b> { c' = c; };  <i>// ✗ E_SYN_EMPTY_STMT + W_REDUNDANT_SELF_NEXT_ASSIGN</i></code></pre>

After (idiomatic — pure methods, `.c*.method()`, `.field = val;` in blocks/`for`/`loop`, explicit `.c`/`.seen`, no `;` after non-bound `if`):

<pre><code><b>struct</b> Counter { n: <b>int</b>, step: <b>int</b> }

Counter.bump(d: <b>int</b>) -&gt; Counter = <b>this</b> <b>with</b> { n = <b>this</b>.n + d };

Counter.take(d: <b>int</b>) -&gt; (Counter, <b>int</b>) = (<b>this</b> <b>with</b> { n = <b>this</b>.n + d }, <b>this</b>.n);

<i>/// Form 2 dot-setting in a block and `for` comprehension.</i>
mk_grid(n: <b>int</b>[0..=16]) {
    .rows = <b>for</b> i <b>in</b> 0..&lt;n {
        .idx = i;
        .sq = i * i;
    };
    .count = rows.len;
}

<i>/// Form 3: private `initial c`, `c*.bump(...)`, trailing `c'` returns final state.</i>
run_tail(k: <b>int</b>[0..=100]) -&gt; <b>int</b> {
    end_c = <b>loop</b> i {
        <b>initial</b> c = Counter(n: 0, step: 3);
        <b>while</b> i &lt; k;
        <b>if</b> i <b>mod</b> 2 == 0 {
            c*.bump(c.step);
        }
        c'
    };
    end_c.n
}

<i>/// Form 2: dot-exposed final frame (`initial .c` + `initial .seen` -&gt; `.c`, `.seen'`).</i>
run_frame(k: <b>int</b>[0..=100]) -&gt; <b>int</b> {
    r = <b>loop</b> i {
        <b>initial</b> .c = Counter(n: 0, step: 3);
        <b>initial</b> .seen = 0;
        <b>while</b> i &lt; k;
        old = .c*.take(.c.step);
        .seen' = .seen + old;
    };
    r.c.n + r.seen
}

main() -&gt; <b>int</b> = run_tail(5) + run_frame(4) + mk_grid(3).count;</code></pre>

## 3. Declarative Pipelines: `.where(...)` / `.whereMap(...)`, Ranges, & `><` Reductions

1. **Use `.where(...)` / `.whereMap(...)` — NEVER `.filter(`:** `.filter(` is banned in Zed
   source. Use `.where(p)` to keep matching elements and `.whereMap(f)` to transform and drop
   `#none` in one fused pass. **Important:** `xs.where(p)` on `[T]` returns key-preserving
   `Map(int[0..], T)`, NOT `[T]` — append `.orderedValues` when you need a dense `[T]`.
2. **Comprehensions & fused pipelines:** Prefer `for i in 0..<n { expr }` (never wrap in
   `[for ...]`, as `for` already yields `[T]`), `.where`, `.map`, `.any`/`.all`, `.scan`,
   `.foldl`, `Set(int)` + `.orderedValues` (for `O(n log n)` deduplication), and `.orderedValues`
   over hand-allocated `loop`/`.push` fillers — the Unified Memory Plan (UMP) fuses them in registers with zero
   intermediate heap allocations. Note `++` concatenates `Utf8String`, while `[T]` uses
   `.concat(...)` / `.push(...)`; partial maps `K ->? V` have no `.len` (`E_NON_FINITE_OP`).
3. **Deterministic parallel reductions (`><`):** Use `xs >< (+) tree` (default canonical
   balanced tree — bit-identical floats across core counts) or `compensated` (Neumaier `O(eps)`).
   Filter failure atoms with `.where` before reducing.
4. **Typed value-returning `par_map` & `par [...]`:** Use `par_map(xs, f)` or `par [e0, e1, ...]`
   for pure, non-`@cryptosafe` compute fan-out. The compiler audits purity fail-closed, promotes
   shared captures atomically (`zed_rt_promote_rc_atomic`), gathers results in deterministic
   ascending slot order (`live_objects() == 0`), and falls back sequentially below the work quantum.

Before (avoid — `.filter(` and manual temporary accumulator loops):

<pre><code>evens = xs.filter(x -&gt; x <b>mod</b> 2 == 0);</code></pre>

After (idiomatic — `for` range comprehension, `.where`, `.map`, `.foldl`, `><`):

<pre><code><i>/// Keep positive even numbers and square them via `.where` + `.map` + `.foldl`.</i>
sum_even_squares(n: <b>int</b>[0..=100]) -&gt; <b>int</b> {
    nums = <b>for</b> i <b>in</b> 0..&lt;n { i + 1 };
    evens = nums.where(x -&gt; x <b>mod</b> 2 == 0).orderedValues;
    evens.map(x -&gt; x * x).orderedValues.foldl(0, (a, b) -&gt; a + b)
}

main() -&gt; <b>int</b> {
    total = [1, 2, 3, 4] &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0;
    sum_even_squares(6) + total
}</code></pre>

## 4. Declarative Bijective Codecs (`struct ... grammar`)

Prefer `struct ... grammar { ... }` over hand-written byte or text scanners. One grammar
declaration generates both `.parseBytes`/`.serializeBytes` (binary, with `endian`, `bits`,
`bitorder`, `at`) or `.parseText`/`.serializeText` (phrase, with `alpha`/`digit`/`sep`),
automatically enforcing round-trip fidelity and failing with `#syntaxError(...)` on malformed
input. Never mix binary and text grammar items in the same struct.

Before (avoid — manual byte offset slicing, bit-shifting, and ad-hoc magic checks):

<pre><code><b>if</b> raw[0] != 0x5A || raw[1] != 0x45 { <b>#err</b>(<b>#badMagic</b>) } <b>else</b> { ... }</code></pre>

After (idiomatic — declarative binary `struct ... grammar` with explicit `#syntaxError`):

<pre><code><b>struct</b> FrameHdr <b>grammar</b> { bytes(0x5A, 0x45) kind: <b>u8</b> seq: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>) }

decode_sum(raw: <b>Bytes</b>) -&gt; <b>int</b> | <b>#badFrame</b> {
    decoded = FrameHdr.parseBytes(raw) <b>else</b> <b>#syntaxError</b>(_) -&gt; <b>#badFrame</b>;
    <b>match</b> decoded { <b>#badFrame</b> -&gt; <b>#badFrame</b>, h -&gt; h.kind + h.seq }
}

main() -&gt; <b>int</b> | <b>#badFrame</b> {
    wire = <b>Bytes</b>(0x5A, 0x45, 7, 2, 0);
    decode_sum(wire)
}</code></pre>

## 5. Algebraic Error Atoms, `@sentinel`, & Explicit `else #err -> ...`

1. **Failure as data, never silent sentinels:** Return `#ok(V) | #err(E)` or loose failure
   unions (`int | #divByZero`, `T | #outOfBounds`). Returning an unannotated same-domain
   fallback silently swallows failure (`W_SILENT_SENTINEL`).
2. **Explicit `@sentinel` vs. direct `match` & `.contains(k)`:** Prefer direct continuation
   `match m.get(k) { #notFound -> ..., v -> ... }` (or `match xs.pop()`) over `@sentinel -1` /
   `@sentinel ""` + follow-up `if idx >= 0` checks. For pure boolean membership maps storing
   only `true`, use `m.contains(k)` or `Set(K)` instead of `m.get(k) else #notFound ->
   @sentinel false` *(note: if a `Map(K, bool)` stores both `true` and `false`, `.contains(k)`
   is NOT equivalent)*. When an API boundary genuinely needs an in-band sentinel — including
   parenthesized `@sentinel (-1)` / `@sentinel (a + b)`, double-ended conditionals (`if i < 0
   then @sentinel -1 else @sentinel MAX` or `@sentinel if i < 0 then -1 else MAX`), or
   same-domain fallback chains (`try_a() else #err -> @sentinel try_b()`) — mark it explicitly
   with `@sentinel` (`OutcomeDisjointRestitution` preserves `RC == 1` reuse on disjoint arms).
   When rewriting a failure atom to a disjoint domain atom (`else #notFound -> #userNotFound`),
   omit `@sentinel` (`W_REDUNDANT_SENTINEL`). Using `@sentinel` outside an `else` failure arm
   or degenerate identity-unwrap `match` failure arm is an error (`E_MISPLACED_SENTINEL`).
3. **Single explicit `else` clause:** Handle failures with `else #atom -> val`,
   `else #a -> v1, #b -> v2`, or `else { #a -> v1, #b -> v2 }`. Never write bare `e else v`
   (`E_SYN_BARE_ELSE`), never chain `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`), and never
   use wildcard `else _ ->` in `zed/selfhost/`.
4. **Exhaustive `match` ordering & `is` predicates:** Place `#atom` arms before value binders
   (`#notFound -> @sentinel 0, v -> v`), parenthesize operator patterns (`(a | b)`, `(0..=9)`),
   omit `_ ->` on closed domains, and remember or-patterns (`#a | #b`) cannot bind variables.
   Use `x is #atom` (never `x == #atom`) on sum types containing non-finite/payload variants
   (`E_NON_FINITE_OP`), and `(v is T) -> ...` for concise union-forwarding arms.

<pre><code><b>type</b> Err = <b>#empty</b> | <b>#big</b>;

checked_half(n: <b>int</b>) -&gt; <b>#ok</b>(<b>int</b>) | <b>#err</b>(Err) {
    <b>if</b> n &lt;= 0 { <b>#err</b>(<b>#empty</b>) } <b>else</b> <b>if</b> n &gt; 1000 { <b>#err</b>(<b>#big</b>) } <b>else</b> { <b>#ok</b>(n <b>div</b> 2) }
}

safe_div(a: <b>int</b>, b: <b>int</b>) -&gt; <b>int</b> | <b>#zeroDivisor</b> = a <b>div</b> b <b>else</b> <b>#divByZero</b> -&gt; <b>#zeroDivisor</b>;

find_or_sentinel(xs: [<b>int</b>], i: <b>int</b>) -&gt; <b>int</b> = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> -1;

clamp_sentinel(xs: [<b>int</b>], i: <b>int</b>) -&gt; <b>int</b> = xs[i]
    <b>else</b> <b>#outOfBounds</b> -&gt; <b>if</b> i &lt; 0 <b>then</b> <b><i>@sentinel</i></b> -1 <b>else</b> <b><i>@sentinel</i></b> 999;

lookup_user(m: <b>int</b> -&gt;? <b>int</b>, uid: <b>int</b>) -&gt; <b>int</b> | <b>#userNotFound</b> {
    m.get(uid) <b>else</b> <b>#notFound</b> -&gt; <b>#userNotFound</b>
}

main() -&gt; <b>int</b> | <b>#zeroDivisor</b> | <b>#userNotFound</b> {
    a = <b>match</b> checked_half(42) { <b>#ok</b>(v) -&gt; v, <b>#err</b>(<b>#empty</b>) -&gt; 0, <b>#err</b>(<b>#big</b>) -&gt; 1000 };
    s = find_or_sentinel([10, 20], 5);
    m: <b>int</b> -&gt;? <b>int</b> = <b>Map</b>();
    u = lookup_user(m.set(1, 7), 1);
    <b>match</b> u {
        <b>#userNotFound</b> -&gt; <b>#userNotFound</b>,
        uv -&gt; <b>match</b> safe_div(20, 4) { <b>#zeroDivisor</b> -&gt; <b>#zeroDivisor</b>, dv -&gt; a + dv + s + uv },
    }
}</code></pre>

## 6. Relational Bounds, Static Totality, & Zero Silent `#outOfBounds` Swallowers

1. **Tight domain types:** Constrain parameters and struct fields (`int[0..=15]`,
   `int[0..=255]`, `int[0..<xs.len]`, `int[1..]`, `f64[finite]`). Never accept unbounded `int`
   with silent `_ ->` catch-alls or 10–97-arm character `match` ladders.
2. **Prove safety statically via positive guards & pre-bound locals:**
   - Prefer **positive length guards** (`if xs.len > 0 { ... xs[0] ... } else { ... }`, and
     `if xs.len > 1` for `xs[0]` + `xs.pop()`) over negated `if xs.len == 0 ... else` so
     `zed-check` narrows `0 < xs.len` directly.
   - Guard `.pop()` with `while stk.len > 0` or `if stk.len > 0 { (stk', top) = stk.pop(); }`
     (statically total, `RC == 1`; hoist struct-field stacks to a local `stk = st.stk;` first
     and never wrap `.pop()` in a 1-line helper across a `while stk.len > 0` loop).
   - Guard `s.byte_at(i)` / `s.char_at(i)` with `while i < s.len;` (or `i >= 0 && i < s.byte_len`)
     or index constant literals with bounded domains (`"0123456789abcdef".char_at(n)` for
     `n: int[0..=15]`) so `s.byte_at(i) : int[0..=255]` and `s.char_at(i) : Utf8String` are
     **statically total** (zero `#outOfBounds`, zero `else`/`@sentinel`); guard `m.get(k)` with
     `if m.contains(k)`, `a div d` / `a mod d` with `d: int[1..]` or `if d > 0` (preserving
     `int[0..<d]` intervals!), and `shl`/`shr` shift counts with `int[0..]` (bind differences
     like `rem = a - b;` BEFORE `if rem > 0` so narrowing tracks `rem` directly).
   - Never mask real indexing bugs behind silent `else #outOfBounds -> 0` swallowers; use
     cursor-indexed loops (`initial head = 0; while head < q.len;`) for total `O(n)` BFS queues.
3. **Use prelude bounded helpers:** Use `from_codepoint`, constant `.char_at(n)`, and
   `libzed.text.text` (`hex_nibble`, `dec_digit`, `byte_to_hex`, `int_to_dec`, `sanitize`).

Before (avoid — unbounded `int` + silent `#outOfBounds` swallower + 16-arm hex ladder):

<pre><code>bad_hex(n: <b>int</b>) -&gt; <b>Utf8String</b> = <b>match</b> n { 0 -&gt; "0", ..., 14 -&gt; "e", _ -&gt; "f" };
bad_get(xs: [<b>int</b>], i: <b>int</b>) -&gt; <b>int</b> = xs[i] <b>else</b> <b>#outOfBounds</b> -&gt; 0;</code></pre>

After (idiomatic — relational loop bound `while i < xs.len` & total bounded arithmetic):

<pre><code><i>/// Statically total indexing inside a relational loop bound (zero `#outOfBounds`).</i>
sum_proven(xs: [<b>int</b>]) -&gt; <b>int</b> = <b>loop</b> i {
    <b>initial</b> acc = 0;
    <b>while</b> i &lt; xs.len;
    acc' = acc + xs[i];
    acc'
};

<i>/// Statically total nibble-to-ASCII byte (zero catch-alls, zero match ladders).</i>
nibble_ascii(n: <b>int</b>[0..=15]) -&gt; <b>int</b>[0..=255] = <b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n;

<i>/// Statically total Euclidean quotient: `d` excludes zero (`int[1..]`).</i>
pos_div(n: <b>int</b>, d: <b>int</b>[1..]) -&gt; <b>int</b> = n <b>div</b> d;

main() -&gt; <b>int</b> {
    xs = [10, 20, 30];
    sum_proven(xs) + nibble_ascii(10) + pos_div(27, 3)
}</code></pre>

## 7. Perceus `RC == 1` Zero-Copy Idioms & Arena Discipline

1. **Avoid the `RC == 2` `.set` copy trap:** Referencing `xs` in `xs.set(i, v) else
   #outOfBounds -> xs` keeps `xs` live at `RC == 2`, forcing an `O(n)` copy per update
   (`O(n^2)` in loops). Always guard bounds **before** `.set` (`if idx >= 0 && idx < xs.len
   { xs.set(idx, val) } else { xs }`) so `zedc` proves `.set` statically total with `xs`
   uniquely owned (`RC == 1`, `O(1)` in-place reuse) — omit any redundant `else #outOfBounds`
   arm (`W_UNREACHABLE_HANDLER`).
2. **Flat arenas + iterative worklists:** Store graphs, ASTs, and IRs in flat `[Node]` arenas
   indexed by integer IDs and traverse with explicit `loop` worklists (`<= O(n log n)`).
   Never use unbounded recursion or `O(n^2)` nested scans.
3. **Extended Perceus (`single-RC` elision, cross-function producer-consumer fusion) & opt-in `--valgrind-slab`:** Keep collections uniquely owned so the compiler applies single-RC collection elision (`Card == 1`, stack-local, region-borrow, borrow-read, loop-preheader) and cross-function producer-consumer fusion (`cross_fn_fuse`) to deforest intermediate collections across call boundaries with `0` leaks. For deep slab memory auditing (UAF, OOB, recycled-uninit, leaks), opt into `--valgrind-slab` (`libzed_rt_pure_valgrind.a`, 16 B `NOACCESS` redzones + Memcheck client requests; default builds carry `0` Valgrind NOPs or symbols and `0%` overhead).
4. **Clean splits & zero forwarding wrappers:** Split large passes along `match_* -> Plan` /
   `emit_*` or loop-state struct + step-helper boundaries to stay `<= 500` LOC/file and `<= 80`
   LOC/fn. Never write trivial 1-line forwarding wrappers (`foo_new(x) = Foo(x:)`). Alias union
   map values (`type V = A | B; K ->? V`), avoid reserved keywords as identifiers (`desc`,
   `law`, `emit`), and note `import m.{Sym}` does not re-export `Sym` (use `import a.b as ab;`
   for module aliases).

Before (avoid — aliases `xs` in `else`, forcing `RC == 2` full-array copy on every step):

<pre><code>bad_set(xs: [<b>int</b>], i: <b>int</b>, v: <b>int</b>) -&gt; [<b>int</b>] = xs.set(i, v) <b>else</b> <b>#outOfBounds</b> -&gt; xs;</code></pre>

After (idiomatic — `RC == 1` in-place reuse with bounds check before `.set`):

<pre><code><i>/// Updates [xs] at [idx] in O(1) via Perceus `RC == 1` in-place reuse (statically total).</i>
set_unique(xs: [<b>int</b>], idx: <b>int</b>, val: <b>int</b>) -&gt; [<b>int</b>] {
    <b>if</b> idx &gt;= 0 &amp;&amp; idx &lt; xs.len { xs.set(idx, val) } <b>else</b> { xs }
}

main() -&gt; <b>int</b> {
    base = <b>for</b> i <b>in</b> 0..&lt;4 { i * 10 };
    out = set_unique(base, 2, 99);
    <b>if</b> out.len &gt; 2 <b>then</b> out[2] <b>else</b> 0
}</code></pre>

## 8. `IntervalSet`, Exact Numerics, & Physical Units

1. **`IntervalSet` & multi-range `is int[...]`:** Replace long numeric disjunction chains
   (`cp == 34 || cp == 92 || ...`) with named `IntervalSet([...])` or `cp is int[...]`. PE
   folds them into 64-bit bitmasks, `.rodata` bitsets, or `O(log K)` binary search.
2. **Exact numerics & dimensional units:** Use `div`/`mod` for Euclidean integers, `/` for
   `f64`/`Rat`, `f64[finite]` to ban NaN/Inf at boundaries, and `with units("...")` so unit
   mismatches fail at compile time with zero runtime overhead.
3. **Shaped 2D arrays, unified `quat`/`oct`, `parse_pos_int`, & chunked-50 matrix-chain DP:**
   Use shaped multi-dimensional array syntax (`[int; n, m]` / `[f64; 2, 3]`), unified prelude
   constructors `complex(...)` / `quat(...)` / `oct(...)` (`libzed.math.algebras`), stdlib
   `parse_pos_int` (`zed/lib/text/parse_num.zed`) instead of ad-hoc ASCII loops, and
   `zed/lib/linalg/matrix_chain_dp.zed` for exact $O(n^3)$ (up to 50 matrices) + $O(n)$
   chunked-50 hierarchical matrix-chain DP.
4. **Zero-copy `@borrowed` slice FFI, Option A packed primitives & Hurwitz `[Complex]`/`[Quat]`/`[Oct]`, word-granularity `@dense [T]`, nested auto swap-out `RC == 1`, monomorphized generics, & `@unboxed` flat structs:**
   - **Zero-copy `@borrowed` `(ptr, len)` slice FFI + unique out-buffers:** Mark read-only
     `@foreign("c", ...)` buffer params `@borrowed` to pass flat `Bytes`, `Utf8String`, Option A
     1 B sub-byte & exact `1/2/4/8/16 B` primitives (`[bool]`, `[f4]`, `[f32]`, `[f64]`,
     `[int]`), all 3 Hurwitz algebras (`[Complex(T)]`/`[complex(T)]`, `[Quat(T)]`/`[quat(T)]`,
     `[Oct(T)]`/`[oct(T)]` — `[oct(f64)]` = 64 B cache line), and `@unboxed [T]` as zero-copy
     `(const T *, len)` slices with invariant RC (`rc_after == rc_before`; wide-tries
     auto-flatten transparently); opt-in `@dense [T]` borrows strictly as raw bytes
     `(const uint8_t *, byte_len)` (`byte_len == (len * W + 7) >> 3`, tail bits `0`, guard word
     excluded; typed element-pointer borrows fail closed with `E_DENSE_ELEM_PTR_BORROW`). Pair
     read-only `@borrowed` inputs with freshly owned `RC == 1` unique out-buffers for C writes.
   - **Packed `[f32]` 4-ISA SIMD & opt-in word-granularity `@dense [T]`:** Contiguous 4-byte
     `[f32]` (`S1_ARR_AUX_PACKED_F32`, `elem_rc = 0`) auto-vectorizes across ARM64 NEON `f32x4`,
     x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32`, and WASM SIMD128 `f32x4` (`@approx`-gated FMA).
     Opt into `@dense [bool]` / `@dense [f4]` / `@dense [int[0..=7]]` (`1 <= W <= 63`) for
     LSB-first bit packing over owned native words (`+1` zero guard word for straddling widths,
     canonical tail-zero for mask-free word-wide `==`/`hash`/`popcount`).
   - **Nested auto swap-out (`cs[c]*.method(...)`), monomorphized generics, & `@unboxed` structs:**
     Write `cs[c]*.push(v)` / `bodies[i]*.step(dt)` on uniquely owned `[[f64]]` / `[Struct]` so
     compiler auto swap-out (`s1_arr_take_slot`/`put_slot`/`restore_slot`) preserves inner
     `RC == 1` in-place reuse. Use parenthesized generics (`struct Handle(T)`, `struct Assets(T)`,
     never `<>`) and `@unboxed struct Vec3 { x: f32, y: f32, z: f32 }` for zero-box AoS `[Vec3]`.

<pre><code><i>// `@unboxed` flat structs, monomorphized generics, `@borrowed` slice FFI, `@dense [f4]`,</i>
<i>// packed `[f32]` SIMD, and nested `RC == 1` auto swap-out (`cs[c]*.push(v)`):</i>
<b><i>@unboxed</i></b>
<b>struct</b> Vec3 { x: <b>f32</b>, y: <b>f32</b>, z: <b>f32</b> }

<b>struct</b> Handle(T) { id: <b>int</b>, payload: T }

<b>struct</b> Assets(T) { items: [T], root: Handle(T) }

<b><i>@foreign</i></b>("c", "vec3_dot_sum")
vec3_dot_sum: (<b><i>@borrowed</i></b> a: [Vec3], <b><i>@borrowed</i></b> b: [Vec3]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

<b><i>@foreign</i></b>("c", "fp4_dot")
fp4_dot: (<b><i>@borrowed</i></b> w: <b><i>@dense</i></b> [<b>f4</b>], n: <b>u64</b>, <b><i>@borrowed</i></b> x: [<b>f32</b>]) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

append_slot(cs: [[<b>f64</b>]], c: <b>int</b>, v: <b>f64</b>) -&gt; [[<b>f64</b>]] = <b>loop</b> i {
    <b>initial</b> .grid = cs;
    <b>while</b> i &lt; 1;
    <b>if</b> c &gt;= 0 &amp;&amp; c &lt; .grid.len {
        .grid[c]*.push(v);
    }
}.grid;</code></pre>

<pre><code>ESCAPE_CP = <b>IntervalSet</b>([0..&lt;32, 34, 92, 127]);

<b>type</b> Grid2x3 = [<b>int</b>; 2, 3];

needs_escape(cp: <b>int</b>[0..=0x10FFFF]) -&gt; <b>bool</b> = cp <b>in</b> ESCAPE_CP;

speed(dist: <b>f64</b> <b>with</b> <b>units</b>("m"), time: <b>f64</b> <b>with</b> <b>units</b>("s")) -&gt; <b>f64</b> <b>with</b> <b>units</b>("m/s") {
    dist / time
}

spin_metrics(grid: Grid2x3) {
    q = quat(1.0, 0.0, 1.0, 0.0);
    o = oct(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
    .grid = grid;
    .norm_total = normSq(q) + normSq(o);
}

main() -&gt; <b>int</b> {
    v = speed(100.0 <b>with</b> <b>units</b>("m"), 4.0 <b>with</b> <b>units</b>("s"));
    esc = <b>if</b> needs_escape(92) &amp;&amp; 65 <b>not</b> <b>in</b> ESCAPE_CP <b>then</b> 1 <b>else</b> 0;
    <b>if</b> v &gt; 20.0 <b>with</b> <b>units</b>("m/s") <b>then</b> esc + 25 <b>else</b> esc
}</code></pre>

## 9. Software-Engineering Durability Standards

Apply these standards to every durable library, service, compiler, or multi-module codebase:

| Pillar | Standard | Verification Gate |
|---|---|---|
| **3-Level DAG Layering** | Outer **rings** (`R0 -> R1 -> ...`), middle **goal/package** acyclic directed graph (DAG), inner **task/file** sub-DAG ([`make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)). Always call Zed modules/libraries **packages** (never "crates"). Zero cycles or layer skips. | `zedc check --deny-warnings` *(planned: `zedc ports`)* |
| **Modularity Ceilings** | Every durable source file `<= 500` LOC (`OVER_500 = 0`), every prod fn `<= 80` LOC, lines `<= 110` cols (`<= 92` cols in Markdown fences). | `zedc fmt --check` |
| **DRY & Layer Pushdown** | Search `zed/prelude`, `zed/lib`, `libzed.<domain>.<mod>`, and lower rings first. Push reusable logic down instead of copying across siblings. | Code & DAG audit |
| **Tests & Coverage** | Unit + edge + property + negative-control tests; `>= 95.0%` unrounded region/function/line coverage; 0 failed/ignored tests; 4-way differential parity (`live_objects == 0`). | `zedc test`, `zedc cover --workspace --min-pct 95.0` |
| **`<= O(n log n)` PMU** | `1x -> 8x` hardware performance-counter (PMU) scaling (`ZED_BENCH_REQUIRE_PMU=1`): `<= 9.0x` preferred (`< 10.5x` hard cap) for `O(n)`/`O(n log n)`, `<= 1.5x` `O(1)`, `<= 2.0x` `O(log n)`, plus quadratic negative control. | `zedc test` / PMU harness *(planned: `zedc bench --require-pmu`)* |
| **Markdown Docstrings** | `//!` module header + `///` on every top-level decl (`## Params`, `## Returns`, `## Fails`, `## Invariants`, `## Examples`); checked `[symbol]` links (`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, `[#atom]`); backtick non-link brackets (`[int]`, `xs[i]`). | `zedc doc --document-private --strict-links` |
| **Four Standalone Binaries, `ZABI v1` Cross-Builds & Kintex-7 `.bit`** | Four separate `main` binaries with distinct per-binary CLI option sets + PE/tree-shaking: host-only static **`zedc`** (`host_main.zed`, no `--target`/`--backend-dir`/`--list-backends` options; `zedc.wasm` compiles unconditionally to WASM32 with only a `wasi` mode flag), **`zedc-cross`** (`cross_main.zed` + portable **`zedc-cross.wasm`** + `libzed_{be,os}_*.wasm`, owning `--target`/`--list-backends`/`--backend-dir`/`--part`/`--emit` and loading orthogonal `libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}` × `libzed_os_{linux,macos,windows,wasi}` `ZABI v1` dynlibs from `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`; strict `@export("c")` isolation, shared `ZedRtContext` Perceus RC, W^X `.zed_got` + `Zed-RELRO`) across all 6 native OS × ISA pairs, `riscv64-linux`, `wasm32-wasi`/`wasm32-standalone`, and direct pure-Zed Kintex-7 `.bit` (`--target=kintex7 --part=xc7k70t --emit=bit\|fasm\|sv`, bit-exact `int[0..=N]` / `int[lo..=hi]` hardware bit-width synthesis + bounded incremental CDCL SAT LUT6/miter pass), plus standalone **`zedi`** (`zedi_main.zed`) and **`zedsh`** (`zedsh_main.zed`) across all 16 channels. | `zedc-cross --list-backends`, `zedc-cross build --target <triple> --strip` *(planned: `zedc check-exe`)* |
| **Capabilities, Sockets/DNS, Colorless Blocking, `@cli`, & Security** | Pure core (`PortCaps = []`), explicit ports from `main(m: MainArgs)` (prefer field-level `@opt(...)` / `@positional` or `with opt(...)` on `struct Opts` paired with `@cli(prog:, summary:)` on `main(m: MainArgs, opts: Opts)`, auto-inferring `takesArg`/`default`/`required`, strict `requiredIf: [Opts.field::ref]`, `-n`/`--name`, stacked `-cstn` with `<= 1` trailing arg-taking switch, typed `int`/`int[lo..=hi]`/`f64`/`bool`/`char`/ISO 8601 `IsoDate`, and `<= 1` `@positional` `[Utf8String]`), capability-gated live multi-OS TCP/UDP/Unix sockets & pure-Zed RFC 1035 DNS (`PortCaps = [#net]`, `os_net_linux`/`macos`/`windows`/`wasi` Preview 2 `wasi:sockets` + `os_net_dns`, zero `libc` `getaddrinfo`), colorless implicit blocking (**no `async`/`await` or `@blocking`**; ports block by default unless `@nonblocking` O(1) verified; checker infers `blocking`/`may_block` across call trees/conditionals for LSP badges while M:N park-on-block releases OS carrier threads until `io_uring`/`epoll`/`kqueue`/IOCP/WASI wakeup), Unix-structured paths (`/c/work/app.zed`, `//server/share/a.zed`, never raw `\`), nanosecond monotonic clock (`monotonic_ns_fast()` / `Timer`), `Random.from_seed(seed)` vs. `Random.system()` / `CryptoRandom` (NIST SP 800-90B), linear `mustConsume`/`onAbort` + DB-backed `with store(zedqlite(...))`, `with taint(#clean)` + `@sanitizer` SQLi defense, and `@cryptosafe(#secret)`. | `zedc check --deny-warnings` *(planned: `zedc ports`, `zedc diff`)* |
| **3-Tier `libzed` vs `libzed-framework` & `--valgrind-slab`** | `<prefix>/lib[64]/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` (NEVER `bin/lib`, monotonic `T0(src) < T1(zir) < T2(lib, .zed_meta)`, link priority Tier-3 native -> Tier-2 `.zir` -> Tier-1 `.zed` source; embedded `.zed_meta` powers zero-source compiler/linker/LSP/MCP + `src/` go-to-definition). Keep Tier-1 platform core in `libzed` and Tier-2 domain frameworks (`zedqlite`, ML, `dataframe`, dataviz/`charting`) in `libzed-framework` (`0` upward edges). Audit slab memory via opt-in `--valgrind-slab` (`0` Valgrind NOPs/symbols in default builds). | `scripts/package_libzed_3tier.sh verify`, `--valgrind-slab` |
| **Structural AST & Trust Audits** | Run whole-package typed AST & signature audits via `zedc query --ast-match` / MCP `lsp_ast_match`, plus `zedc proof --audit`, `zedc proof --kernel-gate`, `zedc cache`, `zedc opt-audit` *(planned: standalone `zedc kernel-gate`, `--opt-notes`)*; CLI/LSP apply phased root-cause diagnostic cascade suppression (`diag_cascade.zed`). | `zedc query --ast-match`, `zedc proof --audit`, `zedc proof --kernel-gate`, `zedc opt-audit` |

See the normative docstring specification in
[`design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)
for complete ZedDoc rules and executable doc-test fence tags (`zed`, `zed no-run`,
`zed pseudo`). Intra-doc `[symbol]` links in `///` and `//!` comments (implemented in
`zed/selfhost/lsp/doc_links_*.zed` and `zed/selfhost/zedc/doc_gen_links.zed`) resolve
`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, and
`[#atom]` for both `zedc doc --document-private --strict-links` (including `--out`
HTML `href`/`id="..."` anchor verification) and live LSP `textDocument/definition`,
`textDocument/hover`, and `textDocument/documentLink`. Markdown links `[text](url)`,
reference links `[text][ref]`, inline code spans (`` `[int]` ``, `` `xs[i]` ``,
`` `plan.out_val` ``), and fenced code blocks are ignored as non-link brackets. Place
extracted `local` helpers *above* the parent function's `///` docblock, write inline
`test { expr -> expected, ... }` with comma-separated rows, and return `bool` from `@test` /
`test_*` functions.

## 10. Standard Whole-Codebase Structural Audits (`zedc query --ast-match`)

Run these verified Ch. VI.6 structural queries (or LSP `zed/astSearch` / MCP `lsp_ast_match`) to sweep an entire
workspace for legacy anti-patterns in seconds. Patterns use conflict-free braced `${var:kind}` slots (zero conflict with shell pipe `with prop: val`, strict unique `$` symbols `E_PAT_DUPLICATE_SYMBOL`) and emit deterministic JSON mapping `$match` and each `$var` to `{ file, uri, line, col, end_line, end_col, start_byte, end_byte, span, lsp_range, ast_kind }`:

| Audit Target | `zedc query --dot-assign --json --ast-match <PAT> <FILE>` *(note: `--root` and `--where-json` are CLI-planned; use MCP `lsp_ast_match` for `where` clauses)* |
|---|---|
| Perceus `RC == 2` `.set` trap | `'${xs}.set(${i}, ${v}) else #outOfBounds -> ${fb}' --where-json '[{"same_symbol":["$xs","$fb"]}]'` |
| Redundant `.set` fallback | `'${xs}.set(${i}, ${v}) else #outOfBounds -> []'` |
| Banned `.filter(` calls | `'${xs}.filter(${f})'` |
| Wildcard `else _ ->` | `'${e} else _ -> ${fb}'` |
| Map membership `@sentinel false` | `'${m}.get(${k}) else #notFound -> @sentinel false'` *(check `false` is never stored!)* |
| Guardable `.pop()` / `.first` | `'${xs}.pop() else #empty -> @sentinel ${d}'` / `'${xs}.first else #none -> @sentinel ${d}'` |
| Unannotated `else` swallowers | `'${e} else #${t} -> ${fb}'` *(filter out disjoint `#atom` rewrites & `@sentinel`)* |
| Shell pipe `with prop: val` *(planned)* | ``'`${cmd}`[${args}] with ${prop:with_opt}: ${val}'`` *(planned syntax — backticks are not yet accepted by the compiler lexer/parser)* |

> **Fast Zero-LLVM / Zero-Cargo / Zero-C++ Pure-Zed Compilation, Four Standalone Binaries + `ZABI v1`, Incremental LSP, & Agent Setup:** Set `ZED_COMPILE_JOBS=<N>` for deterministic `jobs=1 == jobs=N` SHA-256 identical parallel builds (`ds/par_exec` + `driver/par_pipeline`), use host-only static `zedc` (`host_main.zed`) for native builds and `zedc-cross --target <triple>` (`cross_main.zed`, orthogonal `ZABI v1` dynlibs in `<prefix>/lib[64]/zed/backends/`, NEVER `bin/lib`, zero `LD_LIBRARY_PATH`) for tiny-build-time zero-SDK cross-compilation across all 6 native OS×ISA targets + `riscv64-linux` + Wasm32 + direct Kintex-7 `.bit` bitstreams (`--target=kintex7 --part=xc7k70t --emit=bit|fasm|sv`), and set `ZED_PROFILE_PHASES=1` for zero-overhead `[zed-prof]` phase wall-time/RSS profiling on `stderr`. `zedc lsp` runs an incremental reverse-propagation dependency-graph (RP-DAG) file watcher with `[symbol]` intra-doc hover/definition/documentLink navigation, and `zedc mcp install` auto-configures the 20-tool `zed` MCP server across 46 AI coding agent harnesses on Linux, macOS, and Windows.
