# Zed Canonical Style Guide

> **Purpose:** Authoritative guidelines for writing clean, elegant, idiomatic **Zed** code
> (`SyntaxMode::DotAssign`, **4-space** indent, `110`-col `CanonFmt`, `<= 500` LOC/file,
> `<= 80` LOC/fn). Served as MCP resource `zed://docs/style-guide` and prompt
> `zed-style-guide` by `zedc mcp`.
> **Companion References:** Normative PEG grammar (`zed://grammar/full`,
> [`zed/grammar/`](../zed/grammar/)), full CLI switches (`zed://docs/cli-reference`,
> [`docs/CLI_REFERENCE.md`](./CLI_REFERENCE.md)), ZedDoc standard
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
   (zero `#notFound`, zero `else` boilerplate) and constant-folds at compile time (`S0`).
4. **First-class bijective maps (`K <-> V` + `.inv`):** Use `{ #fp <-> 29, #lr <-> 30 }` for
   invertible tables. Both `REG[#lr]` and `REG.inv[30]` are statically total and fold to
   immediates without UFCS shadowing.
5. **Preserve singleton types on scalar constants:** Omit `: int` on top-level integer
   constants (`WORD_BYTES = 4;`, never `WORD_BYTES: int = 4;`) so `zed-check` keeps exact
   singleton bounds (`int[4..=4]`).

Before (avoid — flat integer cluster, magic numbers, redundant `else #notFound`):
```text
REG_FP = 29; REG_LR = 30; REG_SP = 31;
is_frame(r: int) -> bool = r == 29 || r == 30 || r == 31;
```

After (idiomatic — `#atom` union, total map, bijective `K <-> V` with `.inv`):
```zed
/// Internal ALU logic operation (no wire integers needed).
type LogicOp = #bic | #orn | #eon;

/// Grouped ABI opcode table: statically total on [LogicOp].
ALU_OP = { #bic -> 0, #orn -> 1, #eon -> 2 };

/// First-class bijective register map: forward and `.inv` are statically total.
FRAME_REG = { #fp <-> 29, #lr <-> 30, #sp <-> 31 };

is_frame_reg(reg: int[0..=31]) -> bool {
    reg == FRAME_REG[#fp] || reg == FRAME_REG[#lr] || reg == FRAME_REG[#sp]
}

main() -> int {
    inv_sym = FRAME_REG.inv[30];
    bonus = if is_frame_reg(FRAME_REG[#sp]) then 10 else 0;
    ALU_OP[#orn] + FRAME_REG[inv_sym] + bonus
}
```

## 2. Dot-Assignment (`x*.method()`), Block Polarity, & Loop Read-Out Forms

1. **Default-local blocks:** Inside `{ ... }`, bare `x = e;` is private; leading `.x = e;`
   exposes a Form 2 record field. Never write `local x = e;` inside blocks (top-level only).
2. **Pure methods + `x*.method()`:** Never look for a `mut` keyword. Write pure methods
   returning `S` (`c*.bump(d);` desugars to `c' = c.bump(d);`) or `(S, R)` (`old = c*.take(d);`
   desugars to `(c', old) = c.take(d);`). Loop `Theta` SROA keeps fields in registers (`0 B`).
3. **Two canonical loop read-out styles (never mix them):**
   - **Form 3 (last-expression, no leading `.`):** Declare private `initial c = ...;`, update
     via `c*.bump(d);` or `c' = ...;`, and end with bare trailing **`c'`** (final post-step
     state; bare `c` returns the penultimate state!).
   - **Form 2 (`.` last-frame record, leading `.`):** Omit any bare tail and dot-expose state
     via `initial .c = ...;` (read `.c`) or top-level `.seen' = ...;` (read `.seen'`).
4. **Automatic carry-forward & canonical punning:** Omit `x' = x;` on unchanged branches
   (`W_REDUNDANT_SELF_NEXT_ASSIGN`), write `x'` at most once per path, and pun matching names
   (`Counter(n:, step:)`, never `Counter(n: n, step: step)`).

Before (avoid — redundant `x' = x;`, unpunned constructor, manual tuple plumbing):
```text
c_next = Counter(n: c.n + d, step: c.step);
if keep { c' = c_next; } else { c' = c; };
```

After (idiomatic — pure methods, `c*.method()`, Form 3 tail `c'` vs Form 2 `.` frame):
```zed
struct Counter { n: int, step: int }

Counter.bump(d: int) -> Counter = this with { n = this.n + d };

Counter.take(d: int) -> (Counter, int) = (this with { n = this.n + d }, this.n);

/// Form 3: private `initial c`, `c*.bump(...)`, trailing `c'` returns final state.
run_tail(k: int[0..=100]) -> int {
    end_c = loop i {
        initial c = Counter(n: 0, step: 3);
        while i < k;
        if i mod 2 == 0 {
            c*.bump(c.step);
        };
        c'
    };
    end_c.n
}

/// Form 2: dot-exposed final frame (`initial .c` + top-level `.seen'`).
run_frame(k: int[0..=100]) -> int {
    r = loop i {
        initial .c = Counter(n: 0, step: 3);
        initial seen = 0;
        while i < k;
        old = c*.take(c.step);
        .seen' = seen + old;
    };
    r.c.n + r.seen'
}

main() -> int = run_tail(5) + run_frame(4);
```

## 3. Declarative Pipelines: `.where(...)` / `.whereMap(...)`, Ranges, & `><` Reductions

1. **Use `.where(...)` / `.whereMap(...)` — NEVER `.filter(`:** `.filter(` is banned in Zed
   source. Use `.where(p)` to keep matching elements (e.g. `xs.where(keep)`) and `.whereMap(f)`
   to transform and drop `#none` in one fused pass.
2. **Comprehensions & fused pipelines:** Prefer `for i in 0..<n { expr }`, `.where`, `.map`,
   `.scan`, `.foldl`, and `.orderedValues` over hand-allocated scratch vectors — UMP fuses
   them in registers with zero intermediate heap allocations.
3. **Deterministic parallel reductions (`><`):** Use `xs >< (+) tree` (default canonical
   balanced tree — bit-identical floats across core counts) or `compensated` (Neumaier `O(eps)`).
   Filter failure atoms with `.where` before reducing.

Before (avoid — `.filter(` and manual temporary accumulator loops):
```text
evens = xs.filter(x -> x mod 2 == 0);
```

After (idiomatic — `for` range comprehension, `.where`, `.map`, `.foldl`, `><`):
```zed
/// Keep positive even numbers and square them via `.where` + `.map` + `.foldl`.
sum_even_squares(n: int[0..=100]) -> int {
    nums = for i in 0..<n { i + 1 };
    evens = nums.where(x -> x mod 2 == 0).orderedValues;
    evens.map(x -> x * x).orderedValues.foldl(0, (a, b) -> a + b)
}

main() -> int {
    total = [1, 2, 3, 4] >< (+);
    sum_even_squares(6) + total
}
```

## 4. Declarative Bijective Codecs (`struct ... grammar`)

Prefer `struct ... grammar { ... }` over hand-written byte or text scanners. One grammar
declaration generates both `.parseBytes`/`.serializeBytes` (binary, with `endian`, `bits`,
`bitorder`, `at`) or `.parseText`/`.serializeText` (phrase, with `alpha`/`digit`/`sep`),
automatically enforcing round-trip fidelity and failing with `#syntaxError(...)` on malformed
input. Never mix binary and text grammar items in the same struct.

Before (avoid — manual byte offset slicing, bit-shifting, and ad-hoc magic checks):
```text
if raw[0] != 0x5A || raw[1] != 0x45 { #err(#badMagic) } else { ... }
```

After (idiomatic — declarative binary `struct ... grammar` with explicit `#syntaxError`):
```zed
struct FrameHdr grammar { bytes(0x5A, 0x45) kind: u8 seq: u16 with endian(#big) }

decode_sum(raw: Bytes) -> int | #badFrame {
    decoded = FrameHdr.parseBytes(raw) else #syntaxError(_) -> #badFrame;
    match decoded { #badFrame -> #badFrame, h -> h.kind + h.seq }
}

main() -> int | #badFrame {
    raw = FrameHdr(kind: 7, seq: 512).serializeBytes;
    decode_sum(raw)
}
```

## 5. Algebraic Error Atoms, `@sentinel`, & Explicit `else #err -> ...`

1. **Failure as data, never silent sentinels:** Return `#ok(V) | #err(E)` or loose failure
   unions (`int | #divByZero`, `T | #outOfBounds`). Returning an unannotated same-domain
   fallback silently swallows failure (`W_SILENT_SENTINEL`).
2. **Explicit `@sentinel` vs. disjoint domain-atom rewrites:** When an API boundary genuinely
   needs an in-band sentinel, mark it explicitly (`else #outOfBounds -> @sentinel -1`). When
   rewriting a failure atom to a disjoint domain atom (`else #notFound -> #userNotFound`),
   omit `@sentinel` (`W_REDUNDANT_SENTINEL`). Using `@sentinel` outside an `else` failure arm
   or degenerate identity-unwrap `match` failure arm is an error (`E_MISPLACED_SENTINEL`).
3. **Single explicit `else` clause:** Handle failures with `else #atom -> val`,
   `else #a -> v1, #b -> v2`, or `else { #a -> v1, #b -> v2 }`. Never write bare `e else v`
   (`E_SYN_BARE_ELSE`), never chain `else ... else ...` (`E_SYNTAX_CHAINED_ELSE`), and never
   use wildcard `else _ ->` in `zed/selfhost/`.
4. **Exhaustive `match` ordering:** Place `#atom` arms before value binders (`#notFound ->
   @sentinel 0, v -> v`), parenthesize operator patterns (`(a | b)`, `(0..=9)`), and omit
   `_ ->` on closed domains.

```zed
type Err = #empty | #big;

checked_half(n: int) -> #ok(int) | #err(Err) {
    if n <= 0 { #err(#empty) } else if n > 1000 { #err(#big) } else { #ok(n div 2) }
}

safe_div(a: int, b: int) -> int | #zeroDivisor = a div b else #divByZero -> #zeroDivisor;

find_or_sentinel(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel -1;

lookup_user(m: int ->? int, uid: int) -> int | #userNotFound {
    m.get(uid) else #notFound -> #userNotFound
}

main() -> int | #zeroDivisor | #userNotFound {
    a = match checked_half(42) { #ok(v) -> v, #err(#empty) -> 0, #err(#big) -> 1000 };
    s = find_or_sentinel([10, 20], 5);
    m: int ->? int = Map();
    u = lookup_user(m.set(1, 7), 1);
    match u {
        #userNotFound -> #userNotFound,
        uv -> match safe_div(20, 4) { #zeroDivisor -> #zeroDivisor, dv -> a + dv + s + uv },
    }
}
```

## 6. Relational Bounds, Static Totality, & Zero Silent `#outOfBounds` Swallowers

1. **Tight domain types:** Constrain parameters and struct fields (`int[0..=15]`,
   `int[0..=255]`, `int[0..<xs.len]`, `int[1..]`, `f64[finite]`). Never accept unbounded `int`
   with silent `_ ->` catch-alls or 10–97-arm character `match` ladders.
2. **Prove safety statically:** Use relational bounds (`idx: int[0..<xs.len]`), `where`,
   `@ensure`, or explicit pre-checks so the checker proves array indexing, division, and map
   lookups total. Do not mask real indexing bugs behind silent `else #outOfBounds -> 0`
   swallowers.
3. **Use prelude bounded helpers:** Use `from_codepoint`, constant `.char_at(n)`, and
   `zed/prelude/text.zed` (`hex_nibble`, `dec_digit`, `byte_to_hex`, `int_to_dec`).

Before (avoid — unbounded `int` + silent `#outOfBounds` swallower + 16-arm hex ladder):
```text
bad_hex(n: int) -> Utf8String = match n { 0 -> "0", ..., 14 -> "e", _ -> "f" };
bad_get(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
```

After (idiomatic — relational loop bound `while i < xs.len` & total bounded arithmetic):
```zed
/// Statically total indexing inside a relational loop bound (zero `#outOfBounds`).
sum_proven(xs: [int]) -> int = loop i {
    initial acc = 0;
    while i < xs.len;
    acc' = acc + xs[i];
    acc'
};

/// Statically total nibble-to-ASCII byte (zero catch-alls, zero match ladders).
nibble_ascii(n: int[0..=15]) -> int[0..=255] = if n < 10 then 48 + n else 87 + n;

/// Statically total Euclidean quotient: `d` excludes zero (`int[1..]`).
pos_div(n: int, d: int[1..]) -> int = n div d;

main() -> int {
    xs = [10, 20, 30];
    sum_proven(xs) + nibble_ascii(10) + pos_div(27, 3)
}
```

## 7. Perceus `RC == 1` Zero-Copy Idioms & Arena Discipline

1. **Avoid the `RC == 2` `.set` copy trap:** Referencing `xs` in `xs.set(i, v) else
   #outOfBounds -> xs` keeps `xs` live at `RC == 2`, forcing an `O(n)` copy per update
   (`O(n^2)` in loops). Always guard bounds **before** `.set` and return `[]` in the
   unreachable error arm so `xs` stays uniquely owned (`RC == 1`, `O(1)` in-place reuse).
2. **Flat arenas + iterative worklists:** Store graphs, ASTs, and IRs in flat `[Node]` arenas
   indexed by integer IDs and traverse with explicit `loop` worklists (`<= O(n log n)`).
   Never use unbounded recursion or `O(n^2)` nested scans.
3. **Zero trivial 1-line forwarding wrappers:** Never write passthroughs like
   `foo_new(x) = Foo(x:)` or `set_union(a, b) = a.union(b)` — call constructors and methods
   directly inline.

Before (avoid — aliases `xs` in `else`, forcing `RC == 2` full-array copy on every step):
```text
bad_set(xs: [int], i: int, v: int) -> [int] = xs.set(i, v) else #outOfBounds -> xs;
```

After (idiomatic — `RC == 1` in-place reuse with bounds check before `.set`):
```zed
/// Updates [xs] at [idx] in O(1) via Perceus `RC == 1` in-place reuse (statically total).
set_unique(xs: [int], idx: int, val: int) -> [int] {
    if idx >= 0 && idx < xs.len { xs.set(idx, val) } else { xs }
}

main() -> int {
    base = for i in 0..<4 { i * 10 };
    out = set_unique(base, 2, 99);
    if out.len > 2 then out[2] else 0
}
```

## 8. `IntervalSet`, Exact Numerics, & Physical Units

1. **`IntervalSet` & multi-range `is int[...]`:** Replace long numeric disjunction chains
   (`cp == 34 || cp == 92 || ...`) with named `IntervalSet([...])` or `cp is int[...]`. PE
   folds them into 64-bit bitmasks, `.rodata` bitsets, or `O(log K)` binary search.
2. **Exact numerics & dimensional units:** Use `div`/`mod` for Euclidean integers, `/` for
   `f64`/`Rat`, `f64[finite]` to ban NaN/Inf at boundaries, and `with units("...")` so unit
   mismatches fail at compile time with zero runtime overhead.

```zed
ESCAPE_CP = IntervalSet([0..<32, 34, 92, 127]);

needs_escape(cp: int[0..=0x10FFFF]) -> bool = cp in ESCAPE_CP;

speed(dist: f64 with units("m"), time: f64 with units("s")) -> f64 with units("m/s") {
    dist / time
}

main() -> int {
    v = speed(100.0 with units("m"), 4.0 with units("s"));
    esc = if needs_escape(92) && 65 not in ESCAPE_CP then 1 else 0;
    if v > 20.0 with units("m/s") then esc + 25 else esc
}
```

## 9. Software-Engineering Durability Standards

Apply these standards to every durable library, service, compiler, or multi-module codebase:

| Pillar | Standard | Verification Gate |
|---|---|---|
| **3-Level DAG Layering** | Outer **rings** (`R0 -> R1 -> ...`), middle **goal/module** acyclic DAG, inner **task/file** sub-DAG ([`make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)). Zero cycles or layer skips. | `cargo run -p xtask -- check-dag` |
| **Modularity Ceilings** | Every durable source file `<= 500` LOC (`OVER_500 = 0`), every prod fn `<= 80` LOC, lines `<= 110` cols (`<= 92` cols in Markdown fences). | `zedc fmt --check` |
| **DRY & Layer Pushdown** | Search `zed/prelude`, `zed/lib`, `libzed.<domain>.<mod>`, and lower rings first. Push reusable logic down instead of copying across siblings. | Code & DAG audit |
| **Tests & Coverage** | Unit + edge + property + negative-control tests; `>= 95.0%` unrounded R/F/L coverage; 0 failed/ignored tests; 4-way differential parity (`live_objects == 0`). | `zedc test`, `zedc cover`, `llvm-cov` |
| **`<= O(n log n)` PMU** | `1x -> 8x` hardware-PMU scaling (`ZED_BENCH_REQUIRE_PMU=1`): `<= 9.0x` preferred (`< 10.5x` hard cap) for `O(n)`/`O(n log n)`, `<= 1.5x` `O(1)`, `<= 2.0x` `O(log n)`, plus quadratic negative control. | `zedc bench --require-pmu` |
| **Markdown Docstrings** | `//!` module header + `///` on every top-level decl (`## Params`, `## Returns`, `## Fails`, `## Invariants`, `## Examples`); checked `[sym]` links; backtick non-link brackets (`[int]`, `xs[i]`). | `zedc doc --test --document-private --strict-links` |
| **Capabilities & Security** | Pure core (`PortCaps = []`), explicit ports from `main(m: MainArgs)`, `with taint(...)` + `@sanitizer` on untrusted input, `@cryptosafe(#secret)` on secret crypto. | `zedc ports`, `zedc diff` |
| **Structural AST Audits** | Run whole-codebase typed AST & signature audits (e.g. `RC == 2` `.set`, silent sentinels) via `zedc query --ast-match` / `--sig-match` or MCP `lsp_ast_match` (`zed/astSearch`). | `zedc query --ast-match`, `lsp_ast_match` |

See the normative docstring specification in
[`design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)
for complete ZedDoc rules and executable doc-test fence tags (`zed`, `zed no-run`,
`zed pseudo`).
