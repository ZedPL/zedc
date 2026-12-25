# Zed Canonical Style Guide (`zedpl`)

> **Purpose:** Authoritative guidelines for writing clean, elegant, idiomatic **Zed** code
> across Zed **packages** (`SyntaxMode::DotAssign`, **4-space** indent, `110`-col `CanonFmt`,
> `<= 500` LOC/file, `<= 80` LOC/fn). Served as MCP resource `zed://docs/style-guide` and
> prompt `zed-style-guide` by `zedc mcp` (3-binary `zedpl` suite: `zedc`, `zedi` "Jedi",
> `zedsh`; auto-configured across 12 AI coding agent harnesses via `zedc mcp install`).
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
   (zero `#notFound`, zero `else` boilerplate) and constant-folds at compile time (`S0`).
4. **First-class bijective maps (`K <-> V` + `.inv`):** Use `{ #fp <-> 29, #lr <-> 30 }` for
   invertible tables. Both `REG[#lr]` and `REG.inv[30]` are statically total and fold to
   immediates without UFCS shadowing. Reserve `K <-> V` for tables whose `.inv` is actually
   queried; use one-way `K -> V` when only forward lookup is needed (especially for
   string-valued tables).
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

1. **Default-local blocks & `.field = val;` dot-setting:** Inside `{ ... }`, bare `x = e;` is
   private; prefer leading `.field = val;` dot-setting in Form 2 blocks (`{ t = n * 2; .a = t;
   .b = t + 1; }`), `for` comprehensions (`for i in 0..<n { .idx = i; .sq = i * i; }`), and
   `loop` frames (`initial .c = ...;` / `.seen' = ...;`) over manual record/tuple plumbing.
   Never write `local x = e;` inside blocks (top-level only).
2. **Pure methods + `x*.method()`:** Never look for a `mut` keyword. Write pure methods
   returning `S` (`c*.bump(d);` desugars to `c' = c.bump(d);`) or `(S, R)` (`old = c*.take(d);`
   desugars to `(c', old) = c.take(d);`). Loop `Theta` SROA keeps fields in registers (`0 B`).
3. **Two canonical loop read-out styles (never mix them):**
   - **Form 3 (last-expression, no leading `.`):** Declare private `initial c = ...;`, update
     via `c*.bump(d);` or `c' = ...;`, and end with bare trailing **`c'`** (final post-step
     state; bare `c` returns the penultimate state!).
   - **Form 2 (`.` last-frame record, leading `.`):** Omit any bare tail and dot-expose state
     via `initial .c = ...;` (read `.c`) or top-level `.seen' = ...;` (read `.seen'`).
4. **Automatic carry-forward, zero dead Form 0 `{}` arms, & canonical punning:** Omit
   `x' = x;` on unchanged branches (`W_REDUNDANT_SELF_NEXT_ASSIGN`), write `x'` at most once
   per path, and pun matching names (`Counter(n:, step:)`, never `Counter(n: n, step: step)`).
   Never write empty `#none -> {}` / `_ -> {}` arms (`E_DEAD_EFFECTLESS_BLOCK`) — use a
   value-returning `match` (`acc' = match opt { #none -> acc, v -> f(acc, v) };`) or
   one-armed `if cond { acc' = v; }`. Never combine primed updates (`x' = v;`) with `break;`
   on the same path (use an explicit `done` flag when the final step must commit). Annotate
   tuple loop accumulators (`initial .acc: (int, int) = (0, 0);`) and avoid nested LHS tuple
   destructuring (`(rest, (a, b)) = ...`) — flatten or use a named struct.
5. **Functional struct update (`s with { ... }`), branch symmetry, & clean semicolons:** Prefer
   `s with { x = v }` over manual 6+ field reconstructors. Never mix `if c then a` with
   `else { b }` (`{ b }` parses as a `Set(T)` literal or `E_MIXED_IF_BRANCH_FORM`); inside
   indented `match` arms or long lines, prefer braced `if c { a } else { b }` to avoid deep
   `CanonFmt` wrapping. Omit unnecessary trailing `;` after non-bound `if` and `for` statements
   (`if cond { acc' = v; }`, `for x in xs { ... }`; keep `;` on bound `v = if ...;` / `xs = for
   ...;` bindings), and never write empty `;` statements.

Before (avoid — redundant `x' = x;`, trailing `;` on non-bound `if`, manual tuple plumbing):
```text
c_next = Counter(n: c.n + d, step: c.step);
if keep { c' = c_next; } else { c' = c; };
```

After (idiomatic — pure methods, `c*.method()`, `.field = val;` in blocks/`for`/`loop`, no `;` after non-bound `if`):
```zed
struct Counter { n: int, step: int }

Counter.bump(d: int) -> Counter = this with { n = this.n + d };

Counter.take(d: int) -> (Counter, int) = (this with { n = this.n + d }, this.n);

/// Form 2 dot-setting in a block and `for` comprehension.
mk_grid(n: int[0..=16]) {
    rows = for i in 0..<n {
        .idx = i;
        .sq = i * i;
    };
    .count = rows.len;
    .rows = rows;
}

/// Form 3: private `initial c`, `c*.bump(...)`, trailing `c'` returns final state.
run_tail(k: int[0..=100]) -> int {
    end_c = loop i {
        initial c = Counter(n: 0, step: 3);
        while i < k;
        if i mod 2 == 0 {
            c*.bump(c.step);
        }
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

main() -> int = run_tail(5) + run_frame(4) + mk_grid(3).count;
```

## 3. Declarative Pipelines: `.where(...)` / `.whereMap(...)`, Ranges, & `><` Reductions

1. **Use `.where(...)` / `.whereMap(...)` — NEVER `.filter(`:** `.filter(` is banned in Zed
   source. Use `.where(p)` to keep matching elements and `.whereMap(f)` to transform and drop
   `#none` in one fused pass. **Important:** `xs.where(p)` on `[T]` returns key-preserving
   `Map(int[0..], T)`, NOT `[T]` — append `.orderedValues` when you need a dense `[T]`.
2. **Comprehensions & fused pipelines:** Prefer `for i in 0..<n { expr }` (never wrap in
   `[for ...]`, as `for` already yields `[T]`), `.where`, `.map`, `.any`/`.all`, `.scan`,
   `.foldl`, `Set(int)` + `.orderedValues` (for `O(n log n)` deduplication), and `.orderedValues`
   over hand-allocated `loop`/`.push` fillers — UMP fuses them in registers with zero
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

```zed
type Err = #empty | #big;

checked_half(n: int) -> #ok(int) | #err(Err) {
    if n <= 0 { #err(#empty) } else if n > 1000 { #err(#big) } else { #ok(n div 2) }
}

safe_div(a: int, b: int) -> int | #zeroDivisor = a div b else #divByZero -> #zeroDivisor;

find_or_sentinel(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> @sentinel -1;

clamp_sentinel(xs: [int], i: int) -> int = xs[i]
    else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel 999;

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
   (`O(n^2)` in loops). Always guard bounds **before** `.set` (`if idx >= 0 && idx < xs.len
   { xs.set(idx, val) } else { xs }`) so `zedc` proves `.set` statically total with `xs`
   uniquely owned (`RC == 1`, `O(1)` in-place reuse) — omit any redundant `else #outOfBounds`
   arm (`W_UNREACHABLE_HANDLER`).
2. **Flat arenas + iterative worklists:** Store graphs, ASTs, and IRs in flat `[Node]` arenas
   indexed by integer IDs and traverse with explicit `loop` worklists (`<= O(n log n)`).
   Never use unbounded recursion or `O(n^2)` nested scans.
3. **Clean splits & zero forwarding wrappers:** Split large passes along `match_* -> Plan` /
   `emit_*` or loop-state struct + step-helper boundaries to stay `<= 500` LOC/file and `<= 80`
   LOC/fn. Never write trivial 1-line forwarding wrappers (`foo_new(x) = Foo(x:)`). Alias union
   map values (`type V = A | B; K ->? V`), avoid reserved keywords as identifiers (`desc`,
   `law`, `emit`), and note `import m.{Sym}` does not re-export `Sym` (use `import a.b as ab;`
   for module aliases).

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
| **3-Level DAG Layering** | Outer **rings** (`R0 -> R1 -> ...`), middle **goal/package** acyclic DAG, inner **task/file** sub-DAG ([`make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)). Always call Zed modules/libraries **packages** (never "crates", which is Rust/Cargo terminology). Zero cycles or layer skips. | `cargo run -p xtask -- check-dag` |
| **Modularity Ceilings** | Every durable source file `<= 500` LOC (`OVER_500 = 0`), every prod fn `<= 80` LOC, lines `<= 110` cols (`<= 92` cols in Markdown fences). | `zedc fmt --check` |
| **DRY & Layer Pushdown** | Search `zed/prelude`, `zed/lib`, `libzed.<domain>.<mod>`, and lower rings first. Push reusable logic down instead of copying across siblings. | Code & DAG audit |
| **Tests & Coverage** | Unit + edge + property + negative-control tests; `>= 95.0%` unrounded R/F/L coverage; 0 failed/ignored tests; 4-way differential parity (`live_objects == 0`). | `zedc test`, `zedc cover`, `llvm-cov` |
| **`<= O(n log n)` PMU** | `1x -> 8x` hardware-PMU scaling (`ZED_BENCH_REQUIRE_PMU=1`): `<= 9.0x` preferred (`< 10.5x` hard cap) for `O(n)`/`O(n log n)`, `<= 1.5x` `O(1)`, `<= 2.0x` `O(log n)`, plus quadratic negative control. | `zedc bench --require-pmu` |
| **Markdown Docstrings** | `//!` module header + `///` on every top-level decl (`## Params`, `## Returns`, `## Fails`, `## Invariants`, `## Examples`); checked `[symbol]` links (`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, `[#atom]`); backtick non-link brackets (`[int]`, `xs[i]`). | `zedc doc --test --document-private --strict-links` |
| **Pure-Zed Cross-Builds** | Zero-LLVM, zero-Xcode, zero-Windows-SDK native cross-compilation across all 7 targets (`x86_64`/`aarch64` Linux, macOS, Windows + `wasm32-wasi`) via built-in pure-Zed emitters/linkers (`zed/backend/link/`), plus fast pure-Zed compilation (`--backend pure-zed`, `ZED_COMPILE_JOBS=<N>`). | `zedc build --target <triple> --strip`, `zedc check-exe` |
| **Capabilities, Paths & Security** | Pure core (`PortCaps = []`), explicit ports from `main(m: MainArgs)`, Unix-structured paths (`/c/work/app.zed`, `//server/share/a.zed`, never raw `\`), nanosecond monotonic clock (`monotonic_ns_fast()` / `Timer`, never wall clock for elapsed timing), pure value-threaded `Random.from_seed(seed)` vs. `Random.system()` / `CryptoRandom` (ChaCha20 DRBG + continuous NIST SP 800-90B RCT/APT `EntropyMonitor`), `with taint(...)` + `@sanitizer`, and `@cryptosafe(#secret)`. | `zedc ports`, `zedc diff` |
| **Structural AST & Trust Audits** | Run whole-package typed AST & signature audits via `zedc query --ast-match` / MCP `lsp_ast_match`, plus `zedc proof --audit --no-cache`, `zedc kernel-gate`, `zedc cache`, `zedc opt-audit`, and `zedc build --opt-notes [--json]` (`OptFallback` ledger); CLI/LSP apply phased root-cause diagnostic cascade suppression (`diag_cascade.zed`). | `zedc query --ast-match`, `zedc proof --audit`, `zedc opt-audit`, `--opt-notes` |

See the normative docstring specification in
[`design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard`](../design/06-tooling-and-architecture/01-tooling-and-ide.md#normative-docstring--commenting-standard)
for complete ZedDoc rules and executable doc-test fence tags (`zed`, `zed no-run`,
`zed pseudo`). Intra-doc `[symbol]` links in `///` and `//!` comments (implemented in
`zed/selfhost/lsp/doc_links_*.zed` and `zed/selfhost/zedc/doc_gen_links.zed`) resolve
`[param]`, `[field]`, `[Struct.field]`, `[Type]`, `[fn_name]`, `[module.symbol]`, and
`[#atom]` for both `zedc doc --test --document-private --strict-links` (including `--out`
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

| Audit Target | `zedc query --root <DIR> --dot-assign --json --ast-match ...` |
|---|---|
| Perceus `RC == 2` `.set` trap | `'${xs}.set(${i}, ${v}) else #outOfBounds -> ${fb}' --where-json '[{"same_symbol":["$xs","$fb"]}]'` |
| Redundant `.set` fallback | `'${xs}.set(${i}, ${v}) else #outOfBounds -> []'` |
| Banned `.filter(` calls | `'${xs}.filter(${f})'` |
| Wildcard `else _ ->` | `'${e} else _ -> ${fb}'` |
| Map membership `@sentinel false` | `'${m}.get(${k}) else #notFound -> @sentinel false'` *(check `false` is never stored!)* |
| Guardable `.pop()` / `.first` | `'${xs}.pop() else #empty -> @sentinel ${d}'` / `'${xs}.first else #none -> @sentinel ${d}'` |
| Unannotated `else` swallowers | `'${e} else #${t} -> ${fb}'` *(filter out disjoint `#atom` rewrites & `@sentinel`)* |
| Shell pipe `with prop: val` | ``'`${cmd}`[${args}] with ${prop:with_opt}: ${val}'`` *(braced `${...}` eliminates `:` conflict)* |

> **Fast Pure-Zed Compilation, RP-DAG LSP, & Agent Setup:** Set `ZED_COMPILE_JOBS=<N>` for deterministic `jobs=1 == jobs=N` SHA-256 identical parallel builds (`ds/par_exec` + `driver/par_pipeline`), use `--backend pure-zed` or `--target <triple>` for fast zero-LLVM/zero-Xcode native compilation across all 7 targets, and set `ZED_PROFILE_PHASES=1` for zero-overhead `[zed-prof]` phase wall-time/RSS profiling on `stderr`. `zedc lsp` runs an RP-DAG incremental file watcher with `[symbol]` intra-doc hover/definition/documentLink navigation, and `zedc mcp install` auto-configures the 20-tool `zed` MCP server across 12 AI coding agent harnesses on Linux, macOS, and Windows.
