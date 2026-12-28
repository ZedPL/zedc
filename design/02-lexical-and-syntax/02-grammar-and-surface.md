# II.2 — Surface Grammar & Desugaring

[Specification Index](../README.md) › [Part II](README.md) › Surface Grammar & Desugaring

This chapter specifies Zed's complete surface grammar, disambiguation rules, expression/type/pattern precedence ladders, embedded grammar sub-language, documentation notation, post-parse static rejections, and kernel desugaring. It is strictly synchronized with [`../../zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg) and [`../../zed/grammar/notation.peg`](../../zed/grammar/notation.peg).

---

## 1. PEG Notation and Parser Modes

Zed's grammar is specified as a Parsing Expression Grammar (PEG) over the token stream produced by [II.1](01-lexical-structure.md):

- `e1 | e2` is **ordered choice**: the first alternative that matches wins.
- `e*`, `e+`, `e?` denote zero-or-more, one-or-more, and optional repetition; `&e` and `!e` are positive and negative zero-width lookaheads.
- `e % s` denotes a non-empty list separated by `s` (`e (s e)*`).
- Left-recursive rules (`E = E op T | ~T`) grow iteratively from the base case to express left-associative ladders.
- `~R` denotes a transparent pass-through alternative that emits the node of `R` directly without creating an extra wrapper node.
- Literal strings `'...'` match exact keyword, operator, or positional-identifier tokens (`'where'`, `'then'`, `'sep'`, `'tree'`, `'compensated'`, `'carryForward'`). `IDENT`, `INT`, `FLOAT`, `RAT`, `STRING`, `ATOM`, `ANNOT`, `INFIX`, `WILD`, and `END` match tokens of the corresponding kind.

### 1.1 The `HEAD` Flag (`head(e)` and `nest(e)`)

Two parser state wrappers enforce Zed's brace-in-head rule cleanly:

- `head(e)` parses `e` with the `HEAD` flag **set** (used for the condition of `if`, scrutinee of `match`, and iterable/guard of `for`).
- `nest(e)` parses `e` with `HEAD` **cleared** (entered automatically inside every `(...)`, `[...]`, `{...}`, type argument list, refinement, and output pattern).
- `HEAD` succeeds on empty input if and only if the flag is set. Guarding block primaries (`!HEAD &('{' (Item | SingleBind)) ~Block`) and `else`-tail blocks (`!HEAD Block`) ensures that the first `{` following a complete head opens the construct's body rather than continuing the head expression.
- Displays, brace-led record types, and `with { ... }` updates require no parentheses inside heads because no infix or postfix rule continues a complete operand with `{`:
  - `if k in { 1, 2 } { ... }`
  - `if p is { x: int } { ... }`
  - `if p with { x = 3 } == q { ... }`
- A block inside a head **MUST** be parenthesized: `if ({ x = f(); x > 0 }) { ... }`. Because `break;` is strictly a statement and never an expression, `if c || break { 1 }` cannot steal a body brace.

---

### 1.2 Outline Incremental Parser and Item-Relative Spans (`outline_inc`)

**Normative.** For sub-100ms incremental recompilation and LSP editing, the pure-Zed syntax package (`zed/selfhost/syntax/outline_inc/{scanner,rel_span,batcher}.zed`) provides a single-pass, body-skipping outline scanner paired with item-relative spans:

1. **Body-skipping outline scan (`scanner.zed`):** Scans top-level declarations (`import`, `struct`, `enum`, `type`, `trait`, `const`, `fn`, and Zed-style `name(...)` functions) without constructing a full token stream or AST. Item bodies `{ ... }` are skipped linearly while respecting `//` line comments, nested `/* ... */` block comments, escaped `"..."` string literals, and nested braces.
2. **Dual hashes per `OutlineItem`:** Every scanned item records a normalized `sig_hash` over its header/signature only (immune to comments, whitespace formatting, and body edits) and a raw `body_hash` over its body byte range.
3. **Item-relative spans (`RelSpan`, `rel_span.zed`):** AST and diagnostic spans are stored as `RelSpan { item_id, rel_start, rel_end }` relative to the enclosing `OutlineItem`'s `header_start`. Inserting or deleting lines above an untouched item shifts its absolute byte offset without perturbing its `RelSpan` or downstream hashes.
4. **Green early cutoff vs. red wave (`diff_outlines`):** Diffing two outline revisions classifies every item as `ItemChangeKind = #unchanged | #bodyOnlyChanged | #sigChanged | #added | #removed`. `#bodyOnlyChanged` triggers a green early cutoff (re-parsing and re-checking only that item's body without invalidating downstream importers), whereas `#sigChanged`, `#added`, or `#removed` propagates a red invalidation wave.

---

## 2. Top-Level Units, Declarations, and Scoping

### 2.1 Compilation Unit (`Unit`)

```peg
Unit          = Item* END
Item          = !(Annot ';') Annotated | UnitAnnot | Decl
UnitAnnot     = Annot ';'
```

- A unit's top-level items define one mutually visible environment. Permuting top-level items (including overloaded function arrows) **SHALL NOT** change any verdict, semantic result, or diagnostic witness other than source positions; top-level items may reference one another in any written order.
- A unit-level annotation (`@log(#off);`) stands only at top level (rejected inside blocks).
- Error recovery: when an `Item` fails to parse, recovery resumes at the next line beginning at column 1 with a token other than `)`, `]`, or `}`, so remaining items continue parsing and checking.

### 2.2 Declaration vs. Statement Disambiguation

`Decl` tries declaration heads before `ExprStmt` (the final fallback):

- `f(x) = ...`, `f(x) { ... }`, `f(x) -> T { ... }`, `T.m(...) ...`, and `T.m = e;` parse as `Function` or `Method` declarations.
- `f(x);` falls through to `ExprStmt`.
- `p.x = 3;` parses as a `Method` declaration head when `p` is a value binding and is rejected post-parse with the verified repair `p' = p with { x = 3 };`.

### 2.3 Statement Terminators (`;`) vs. Separators (`,`)

- **`;` terminates statements (and is FORBIDDEN after non-bound `if`/`for` statements):** Every binding (`x = e;`, `.x = e;`), push (`p <- e;`), signature (`f: T;`), `return`, `emit`, `while`, `until`, `break;`, `initial`, `import`, `type`, `ExprStmt`, and equation-form function/method (`f(x) = e;`) **MUST** end with `;`, subject to two normative rules:
  1. **No trailing `;` after non-bound statement-position `if` and `for` blocks (FORBIDDEN — `E_SYN_EMPTY_STMT`):** A non-bound statement-position braced `if` (`if cond { ... } [else if cond2 { ... }]* [else { ... }]`) or statement-position `for` (`for b in D [where p] { ... }`) — including annotated block statements (`@annot if cond { ... }`, `@annot for b in D { ... }`) and expression-position blocks led by braced control statements (`{ if c { g(); } 42 }`, `{ for x in xs { g(x); } 42 }`) — terminates directly at its closing `}` and **MUST NOT** carry a trailing `;` (there is no `';'?` on `IfStmt` or `ForStmt` in `syntax.peg`). Any trailing `;` immediately after a non-bound braced `if` or `for` statement (`if c { f(); };`, `for x in xs { f(x); };`) is **FORBIDDEN (not optional)** and fails closed with hard parse error **`E_SYN_EMPTY_STMT`**! When a statement starting with `(`, `[`, or `-` follows a non-bound `if`/`for` where expression continuation would otherwise parse (tuple destructuring `(a, b) = ...;` and dot-exposed bindings `.x = ...;` are separated by lookahead), bind or parenthesize the expression cleanly rather than writing a stray `;` (and `W_AMBIGUOUS_NEWLINE_CONTINUATION` diagnoses unintended newline continuation).
  2. **Mandatory `;` for all expression and bound forms:** Whenever `if` or `for` stands in **expression / bound position** — including value bindings (`x = if c { 1 } else { 2 };`, `xs = for i in 0..<n { i };`), brace-less expression-`if` (`if c then a else b;`), `match` / `loop` / block bindings (`s = loop { ... };`, `f(x) = match e { ... };`), and any non-trailing `ExprStmt` — the terminating `;` remains **strictly mandatory** (only a block's sole bare expression `{ 5 }` or sole dot-exposed binding `{ .a = 1 }` → `{ a: 1 }` may omit its trailing `;` before `}`; bare `{ a = 1 }` is a dead effectless Form 0 block rejected with `E_DEAD_EFFECTLESS_BLOCK`, and `{ local a = 1 }` is rejected with `E_RETIRED_LOCAL_BINDING`). When a block contains two or more items, every non-`IfStmt`/non-`ForStmt` statement before an optional single final bare (non-assignment) expression **MUST** end with `;`. **At most one bare (non-assignment) expression is allowed per block** (enforced post-parse with `E_MULTIPLE_BARE_EXPRESSIONS`, showing both bare expressions' source lines).
- **Hard error `E_SYN_EMPTY_STMT` on ALL stray empty `;` statements (Normative):** Zed has **no** empty-statement AST node. Any stray empty `;` — at block start (`{ ; x = 1; }`, `{ ; 1 }`), mid-block or standalone (`{ x = 1; ; y = 2; }`, `{ ; }`), after any non-bound braced `if`/`for` statement (`if c { f(); };`, `for x in xs { f(x); };`), as a double semicolon after any statement (`x = 1;;`, `if c { f(); };;`, `for x in xs { f(x); };;`), after a braced declaration (`struct S { x: int };`, `f() { 1 };`), or at unit top level (`;`) — **MUST** fail closed at parse with hard error **`E_SYN_EMPTY_STMT`** (*"stray empty statement `;` is not allowed"*) and a verified `FormatOnly` repair deleting the stray `;`.
- **Mandatory explicit `.acc` / `.acc'` dot-prefix on `initial .acc` loop fields (`E_SYN_UNDOTTED_FIELD_REF`, Normative):** Inside any `loop` declaring a dot-exposed state field (`initial .acc = e0;`), **every** read (`.acc`, `.acc'`, `while .acc < n;`), write (`.acc' = ...;` at loop top-level AND inside nested `if`/`match` branches), and mutating method call (`.acc*.push(x);`) targeting that field **MUST** carry the explicit leading `.` prefix (`DotFieldRef = '.' Name` in `Primary`, plus `.Name` in `BindTarget`). Any undotted reference (`acc`, `acc'`, `acc*.push(x)`) to an `initial .acc` loop field fails closed with **`E_SYN_UNDOTTED_FIELD_REF`** and a verified `FormatOnly` repair inserting `.` (while private non-dotted `initial tmp = 0;` loop locals continue to use bare `tmp` / `tmp'`, and member accesses `r.acc` / `r?.acc` / `r*.acc()` and record/named-arg labels `acc: v` remain untouched).
- **Braced declarations and trailers:** `struct Name { ... }`, `struct Name grammar { ... }`, `interface Name { ... }`, braced functions/methods `f(x) { ... }`, and declarations ending in a `proof { ... }` trailer end at their closing `}` and take no `;`. An inline `test { ... }` trailer on an expression-bodied function (`f(x) = expr test { ... }` or `f(x) = expr test { ... };`) **MAY** carry at most one optional trailing `;` (ZED-001; a second `;` or any genuinely stray `;` still fails closed with `E_SYN_EMPTY_STMT`). An equation whose RHS expression merely happens to end in `}` (`s = loop { ... };`, `f(x) = match e { ... };`) is a binding/equation statement and **MUST** end with `;`.
- **`,` separates items inside a form:** Display entries, match arms, struct fields, tuple components, parameter/argument lists, destructuring targets, `with` items, `for` generators, and sort keys use `,`. Trailing commas are permitted before closing brackets/braces everywhere except on a single output-level sort key (`into (desc score,)` is rejected).
- **One-tuples:** `(e,)` is the one-tuple value, `(p,)` the one-tuple pattern, and `(T,)` the one-tuple type; `(e)` is grouping.

### 2.4 Block Scoping: Name Defined Above Every Use (Normative)

Inside a block, a line **MAY** reference a local name only if that name is a parameter, an enclosing scope name, or bound on an **earlier** line of the block (except for a bare generation variable `x` inside a `loop`, which reads frame `t` from before the step starts and may appear above `x' = ...` and `initial x = e;`). The same top-down rule applies to parameter defaults/refinements and struct field defaults/laws.

This rule governs **textual readability only**: runtime evaluation order follows data dependency edges, never line order.

### 2.5 Scope Graph Reachability & Visibility Table (Normative)

Name resolution across lexical blocks, compilation units, selective/qualified imports, and the standard prelude forms an immutable **Scope Graph** whose edges carry four normative labels and strict specificity order `D < P < I < W`:

| Edge Label | Meaning | Specificity Rank | Reachability Role |
|---|---|---:|---|
| **`D`** | Direct declaration | `0` (highest) | Binds a symbol directly in its declaring lexical or unit scope. |
| **`P`** | Lexical parent | `1` | Transitions from an inner scope (`Block`, `Function`, `Method`, `Lambda`, `MatchArm`, `ForLoop`, `Struct`, `TypeAlias`) to its enclosing scope. |
| **`I`** | Unit / selective import | `2` | Binds explicit selective imports (`import u.{x}`) or qualified unit aliases (`import u [as alias]`) at the unit's import tier. |
| **`W`** | Wildcard / prelude import | `3` (lowest) | Binds implicit wildcard or standard prelude exports (`core`, `math`, `codec`, `text`, etc.) at the root prelude tier. |

Normative reachability, isolation, and refactoring laws:

1. **Path Well-Formedness (`P* (I | W)? D`):** A reference in scope `s` reaches a declaration `d` if and only if there exists a directed path matching the regular expression `P* (I | W)? D` whose final declaration `d` carries the queried `(name, Namespace)`. Non-transitive import chains (`I I D`, `W I D`, `I P D`) are **FORBIDDEN**: re-exporting an imported symbol requires an explicit declaration.
2. **Exact Specificity Order (`D < P < I < W`):** Well-formed paths compare lexicographically under the strict total order `D < P < I < W`. Consequently, every lexical binding `D` or `P* D` strictly beats any explicit import `I D` or prelude binding `W D` (never ambiguous), an inner lexical binding shadows outer non-overloadable bindings (`D < P D < P P D`), and explicit imports `I D` strictly beat wildcard/prelude bindings `W D`. Function/method overload sets merge across unit and prelude tiers while inner block scopes shadow cleanly.
3. **One-Meaning-Per-Category Namespace Isolation:** Resolution partitions bindings into three disjoint namespaces — **`Value`** (values, functions, methods, parameters, locals), **`Type`** (structs, type aliases, type parameters, primitive types), and **`Unit`** (imported unit qualifiers) — so bindings in distinct categories never collide. Struct fields belong strictly to their owning `struct`'s member table and **NEVER** enter lexical `Value` scope.
4. **Capture-Avoiding Rename Invariant:** Renaming a definition `target_def` declared in scope `S` from `old` to `new` in namespace `N` is **ADMISSIBLE** if and only if:
   - *No same-scope collision:* `S` contains no conflicting declaration of `(new, N)` (and for `struct` fields, the owning `struct` declares no field named `new`);
   - *No downward shadowing:* no descendant scope `S' ⊂ S` containing a reference to `target_def` declares `(new, N)`;
   - *No upward capture:* no existing reference to `(new, N)` reachable from `target_def`'s scope region currently resolves to an enclosing, imported, or prelude declaration outside `S`.
   Any violation **MUST** fail closed with a structured collision diagnostic without silent capture.
5. **Per-Symbol Incremental Cutoff Invariant:** A downstream unit's resolved bindings depend exclusively on the alpha-normalized per-symbol fingerprints of its outgoing `(target_unit, symbol_name, Namespace)` queries (including absent-symbol queries for wildcard/import tiers). Whenever every queried entry has an identical fingerprint after an upstream edit, downstream resolution is bit-for-bit identical and cuts off without recompilation.

<pre><code><b>struct</b> Point { x: <b>int</b>, y: <b>int</b> }

Point.norm -&gt; <b>int</b> = <b>this</b>.x + <b>this</b>.y;

scope_demo(p: Point) -&gt; <b>int</b> {
    inner = {
        x = p.x + 1;
        x + p.norm()
    };
    inner
}</code></pre>

### 2.6 Flat Value Structs (`@unboxed`), Generic Struct Declarations, and `@borrowed` FFI Parameters (Normative)

Four surface forms support zero-overhead value layouts, opt-in bit-packed storage, parametric data structures, and zero-copy C interoperability without introducing new keywords or angle-bracket syntax:

1. **Flat value structs (`@unboxed struct`):** Attaching `@unboxed` to a `struct` declaration requests a flat, inline, non-reference-counted value layout with deterministic fixed stride:
   - **Transitive non-RC scalar constraint:** Every field of an `@unboxed struct` **MUST** resolve to a flat non-RC scalar (`int`, `f64`, `f32`, `bool`, fixed-width integers/floats), a Hurwitz algebra value (`Complex(T)`/`Quat(T)`/`Oct(T)`), or another transitively valid `@unboxed struct`. Including any heap-allocated or Perceus-managed field (`Utf8String`, `Bytes`, `[T]`, boxed struct, or closure) or forming a recursive/mutually recursive `@unboxed` cycle is rejected fail-closed at compile time.
   - **Contiguous inline array storage:** Arrays `[Vec3]` of an `@unboxed struct` store element fields contiguously inline inside a flat backing buffer with **zero per-element heap boxes** and **zero per-element Perceus RC operations**, disjoint element spans, and value-preserving field round-trip and frame preservation on indexing and updates.
2. **Monomorphized generic struct declarations (`struct Name(T)`):** Following `Struct = 'struct' Name TypeParams? '{' ... '}'` with parenthesized `TypeParams = '(' Name % ',' ','? ')'` (never angle brackets), user structs may declare one or more type parameters:
   - **Canonical specialization & substitution equivalence:** Each ground instantiation `S(A1, ..., Ak)` elaborates to a unique canonical monomorphic layout whose field types satisfy exact substitution equivalence (`field_ty(S(A), f) = subst(T -> A, field_ty(S(T), f))`).
   - **Strict type-argument invariance:** Distinct ground instantiations (e.g., `Handle(int)` vs. `Handle(Utf8String)`) are distinct nominal types; passing a mismatched instantiation or bare primitive fails closed at type check.
   - **Finite-subterm termination & pointer-shape deduplication:** Monomorphization terminates over finite reachable ground type subterms. Specializations sharing an identical runtime word and RC-slot shape (such as `Handle(int)` and `Handle(f64)`) may share deduplicated monomorphic method machine code while remaining statically distinct types; specializations with differing RC shapes (such as `Handle(int)` vs. `Handle(Utf8String)`) never deduplicate.
3. **`@borrowed` parameter qualifier in `@foreign("c", ...)` signatures:** Following `Param = ANNOT? Name (':' Type)? ('=' Expr)?`, parameters in `@foreign("c", ...)` declarations may carry the `@borrowed` qualifier directly before the parameter name:
   - **Placement constraint:** `@borrowed` is valid strictly on parameters of `@foreign` signatures and is rejected on return types or ordinary local bindings.
   - **Read-only scoped loan:** On sliceable buffer types (`Bytes`, `Utf8String`, Option A 1 B sub-byte & exact `1/2/4/8/16 B` primitives, Hurwitz `[Complex(T)]`/`[Quat(T)]`/`[Oct(T)]`, packed `[f32]`, and `@unboxed [T]`), `@borrowed` lowers to a read-only `(const T *ptr, size_t len)` loan valid strictly for the duration of the foreign call with zero pointer retention and exact Perceus RC invariance; `@dense [T]` borrows strictly as raw bytes `(const uint8_t *ptr, size_t byte_len)` (`E_DENSE_ELEM_PTR_BORROW` on typed element-pointer borrows; [5.6 §3.2](../05-compilation-and-runtime/06-ffi-and-interoperability.md#32-zero-copy-borrowed-read-only-slice-ffi)).
4. **Option A byte-packed primitives, Hurwitz algebras, and opt-in `@dense` bit-packing:** Default primitive arrays pack at Option A 1 B for sub-byte elements (`[bool]`, `[f4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) and exact `1/2/4/8/16 B` for wider widths, while all three Hurwitz algebras (`[Complex(T)]`/`[complex(T)]` `2×`, `[Quat(T)]`/`[quat(T)]` `4×`, `[Oct(T)]`/`[oct(T)]` `8×`) pack contiguously inline (`elem_rc = 0`). Opt-in `@dense` annotations (`@dense struct` and normative `@dense [bool]`/`@dense [f4]`/`@dense [int[0..=7]]`) request exact `W`-bit LSB-first storage over owned word-rounded backing with a `+1` zero guard word for non-power-of-two `W` ([4.5 §8.5](../04-type-system-and-verification/05-numerics-and-approx.md#85-unified-packed-primitive-hurwitz-algebra-unboxed-and-dense-arrays), [5.9b](../05-compilation-and-runtime/09-dense-bitpacked-word-abi.md)).

<pre><code><b><i>@unboxed</i></b>
<b>struct</b> Vec3 {
    x: <b>f32</b>,
    y: <b>f32</b>,
    z: <b>f32</b>,
}

<b>struct</b> Handle(T) {
    id: <b>int</b>,
    payload: T,
}

<b>struct</b> Assets(T) {
    count: <b>int</b>,
    root: Handle(T),
}

<b><i>@foreign</i></b>("c", "vec3_dot_sum")
vec3DotSum: (
    <b><i>@borrowed</i></b> a: [Vec3],
    <b><i>@borrowed</i></b> b: [Vec3],
) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);</code></pre>

---

## 3. Expression Precedence and Associativity Ladder

Zed permits **no user-defined operators** and **no custom precedence** (`P13(1)`). Built-in operators have fixed precedence from Tier 1 (tightest) to Tier 15 (loosest), matching `syntax.peg`:

| Tier | PEG Rule | Forms | Assoc | Normative Notes |
|---:|---|---|---|---|
| **1** | `Postfix` | `f(x)`, `m[k]`, `m[n: k]`, `.f`, `?.f`, `*.m`, `::r`, `sym::ref` | Left | Trailing generation prime `'` is lexical (`pos'.x`). Postfix `::ref` quotes a symbol path (`sym::ref`, `mod.f::ref`, `Type.method::ref`, `Struct.field::ref`) without eager evaluation, carrying the exact static type of `sym` (`ref` is not a reserved keyword; see [IV.4 §3.1](../04-type-system-and-verification/04-facets-units-and-security.md#31-symbol-quoting-symref-normative)). Contextual keywords `desc`, `test`, and `emit` are valid field labels in struct/record/variant definitions, construction/named-argument labels, patterns, `with` updates, and `.f`/`?.f` field access while retaining their keyword roles in statement/expression positions (ZED-010). Tuple components use bracket indexing `p[0]`; `expr.0` is rejected with the diagnostic hint `use tuple index syntax \`p[0]\` instead of \`.0\`` (ZED-010). |
| **2** | `Power` | `^` | Right | Tighter than prefix `-` (`-x^2` = `-(x^2)`). Right operand may carry prefix (`2^-1` = `2^(-1)`). |
| **3** | `Prefix` | `-`, `!`, `@annot ...` | Right | `-1.abs` parses as `-(1.abs)` and is **rejected post-parse** (repairs: `(-1).abs`, `-(1.abs)`). `AnnotExpr` extends through `Or` to `AnnotEnd`. |
| **4** | `Multiplicative` | `*`, `/`, `div`, `mod` | Left | `/` on float/rat only; `div`/`mod` on `int` (`mod` requires modulus `>= 1`). `%` is not an operator; lexing `%` emits `unexpected character '%'; use 'mod' for remainder` (ZED-016). |
| **5** | `Additive` | `+`, `-`, `++` | Left | `+` is commutative; concatenation is `++`. |
| **6** | `Infix` | `a ~f~ b` | Left | Desugars identically to `f(a, b)`. Unparenthesized arithmetic at either inner edge (`p ~scale~ k * 2`, `a + b ~f~ c`, `-p ~plus~ v`) is **rejected post-parse** with both parenthesized readings; right-side unary (`p ~scale~ -1`) is valid. |
| **7** | `Range` | `..<`, `..=`, `a..` | Non | Endpoints are `Infix`/arithmetic (`0..<s::len - 1`). |
| **8** | `Reduce` | `>< op [policy]`, `as (p)`, `into (q)`, `with { ... }`, `with f(...)`, `without f(...)` | Left | All five chain left-to-right; postfix suffixes may follow `as`/`into`/`with`/`without` (`m into (...).orderedValues`). Record update `with { ... }` supports field punning `with { b: }` and `with { b }` alongside `with { b = val }`, desugaring in the AST to `b = b` (ZED-005). Looser than arithmetic (`(xs >< (+)) / n`). Policies: `tree`, `compensated`, `unordered`. |
| **9** | `Relation` | `<`, `<=`, `>`, `>=`, `is`, `is not`, `in`, `not in` | Non* | `is not` and `not in` are single relations. *In algebraic and proof contexts, monotonic chains (`a < b <= c`, `a >= b > c`) form conjunctions (`AscChain`/`DescChain`). |
| **10** | `Equality` | `==`, `!=` | Non* | *In algebraic and proof contexts, `a == b == c` forms a conjunction (`EqChain`). |
| **11** | `And` | `&&`, `&&&` | Left / N-ary | `&&` is left-to-right sequential short-circuiting (`if(a, b, false)`). `&&&` is **parallel-eligible temporal short-circuiting**: chains `x &&& y &&& z` flatten into one N-ary unordered conjunction permitting concurrent execution and temporal cancellation on the first `false` whenever static cost planning (`>= tau_fork`) and runtime work-stealing admit a fork (tiny operands run inline cheapest-first with zero fork cost). Mixing `&&` and `&&&` at the same level without parentheses is rejected post-parse with both parenthesized readings. |
| **12** | `Or` | `\|\|`, `\|\|\|` | Left / N-ary | `\|\|` is left-to-right sequential short-circuiting (`if(a, true, b)`). `\|\|\|` is **parallel-eligible temporal short-circuiting**: chains `x \|\|\| y \|\|\| z` flatten into one N-ary unordered disjunction permitting concurrent execution and temporal cancellation on the first `true` whenever static cost planning (`>= tau_fork`) and runtime work-stealing admit a fork (tiny operands run inline cheapest-first with zero fork cost). Mixing `\|\|` and `\|\|\|` at the same level without parentheses is rejected post-parse with both parenthesized readings. |
| **13** | `Expr12` | `e else P1 -> d1, P2 -> d2` / `e else { P1 -> d1, P2 -> d2 }` | Non | Strictly **one** `else` clause per expression (`Or ElseTail`); chained `e else P1 -> d1 else P2 -> d2` is rejected fail-closed at parse (`E_SYNTAX_CHAINED_ELSE`). Each `Pi` **MUST** be `AtomPattern`, `AtomUnion` (`(#a \| #b)`), atom wildcard `#_`, or explicit wildcard `_`. Comma-separated multi-arm `else` is permitted everywhere outside an unparenthesized `match` arm body (where `,` separates `match` arms; use braced `else { P1 -> d1, P2 -> d2 }` or parentheses inside a `match` arm). Bare `else d` without a pattern + `->` is rejected fail-closed at parse (`E_SYN_BARE_ELSE`) with closed repairs (`else _ -> d` and `else #atom -> d`). |
| **14** | `Lambda` | `x -> e`, `(a, b) -> e`, `((a, b)) -> e` | Right | Body extends to `,`, `;`, or closing delimiter (`a -> a else #none -> 0`). |
| **15** | `SortArg` | `asc e`, `desc e`, bare `asc`/`desc` | Prefix | Legal only in argument lists and output-pattern levels; looser than lambda (`desc x -> x.score`). |

### 3.1 Keyword-Led Primaries and Block vs. Display Classification

`if`, `match`, `for`, `loop`, and `{ ... }` are keyword- or brace-led primaries. Block-form `if`, `match`, `for`, `loop`, and `{ ... }` are complete at their closing `}` (`if c { a } else { b } + 1` adds `1` to the conditional's result).

**Two Symmetric Forms of `if` (Normative):**
1. **Block form:** `if cond { ... } else { ... }` (plus chained `else if cond2 { ... }`, and one-armed `if cond { ... }` in statement position when the body performs effects or loop next-state updates). In non-bound statement position, a trailing `;` after `if cond { ... } [else { ... }]` (and after statement-position `for b in D [where p] { ... }`) is **FORBIDDEN** (`E_SYN_EMPTY_STMT`); in bound/expression position (`x = if cond { ... } else { ... };`), `;` is **mandatory** (§2.3). Single-expression braced branches `if cond { expr1 } else { expr2 }` remain valid.
2. **Expression form (brace-less):** `if cond then expr1 else expr2` (plus chained `else if cond2 then expr2 else expr3`), where `then` is a position-sensitive keyword (`§3.3` of [II.1](./01-lexical-structure.md)). Semantics are identical to `if cond { expr1 } else { expr2 }` (Form 1/Form 3 union-of-return-types typing, narrowing, and dead-branch exclusion).
   - **Strict symmetry (fail-closed):** Either **both** branches (and every branch of an `else if` chain) are blocks, or **both** are single non-block expressions. Mixing forms (`if cond then e1 else { ... }`, `if cond { e1 } else e2`, `if cond then { x = 1; x } else e2`, `if cond then e1 else if cond2 { ... } else { ... }`) is rejected fail-closed (`E_MIXED_IF_BRANCH_FORM`) with verified repairs.
   - **Mandatory `else`:** Expression-form `if` **MUST** include `else expr2` (`E_IF_THEN_MISSING_ELSE` if omitted).
   - **Precedence & disambiguation:** `cond` is `head(Expr12)`, and each expression branch parses as non-block `Or` (below `ElseTail`). Consequently `if c then a + b else c + d`, right-nested `if c1 then if c2 then a else b else c`, and outer error handling `if c then f() else g() else #err -> 0` parse unambiguously with zero dangling-`else` conflict; an error-fallback inside a branch is parenthesized (`if c then (f() else #err -> 0) else 1`). Display literals (`{ a: 1 }`, `{}`) remain valid expressions inside expression-`if`.

**Brace Classification (Normative):**
1. **Body position** — directly after a function/method signature, `if` condition, `if`'s `else`, an `else` failure arm's `->` (`else #atom ->` / `else #_ ->` / `else _ ->`), `loop`, `for`, a `match` arm's `->`, or a lambda's `->`: braces **ALWAYS** parse as `Block` (whereas `else { #a -> ..., #b -> ... }` directly after `else` when a `pat ->` failure arm leads inside `{ ... }` is a braced multi-arm `else` clause). Writing a display `{ 1, 2 }` or a bare lambda `{ k -> v }` in body position parses via the diagnostic recovery arm of `Block` and is **rejected post-parse** with verified repairs (`({ 1, 2 })` for display, `{ (k -> v) }` for a block returning a lambda).
2. **Expression position** — elsewhere:
   - `&('{' (Item | SingleBind))` (when not in `HEAD`) parses a `Block` (starts with a declaration, a `;`-terminated statement, a single value binding such as `{ .a = 1 }`, or a semicolon-free braced `if`/`for` statement followed by a non-continuation block item such as `{ if c { g(); } 42 }` or `{ for x in xs { g(x); } 42 }`). Because records use `:`, maps use `->`, and set displays separate elements with `,`, `{ .a = 1 }` and `{ if c { g(); } 42 }` unambiguously parse as `Block`, while `{ if c { 1 } else { 2 } }`, `{ if c { 1 } else { 2 }, 3 }`, `{ if c { 1 } else { 2 } -> v }`, and `{ if c { 1 } else { 2 } + 3 }` remain displays.
   - Otherwise `Display` is tried in ordered choice: record display `{ name: e, name:, ... }` first, then empty morphism `{}`, then map display `{ k -> v, ... }` or set display `{ k, ... }`. Mixing `k -> v` entries and bare set members `{ "a" -> 1, b }` is a static error.
   - Consequently `{ x }` in expression position is always the singleton set, `{}` is the empty morphism, `{ .a = 1 }` and `{ .a = 1; .b = 2; }` are dot-exposed Form 2 blocks evaluating to records (`{ a: 1 }` and `{ a: 1, b: 2 }`), and `{ x = 1; x }` is a default-local Form 3 helper block evaluating to `1` ([III.5b](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md)).
   - **Redundant trailing record literal or block-tail `return` warning (`W_REDUNDANT_BLOCK_RETURN`):** Returning a non-empty trailing anonymous record literal `{ f1: e1, f2: e2 }` as the final bare expression of a multi-statement block, `for` body, or `loop` body (e.g., `for chunk in chunks { filtered = ...; { count: filtered.len, hist: ... } }`) when the enclosing block can expose those fields directly as Form 2 dot-exposed statements (`.count = filtered.len; .hist = ...;`), or writing a redundant `return expr;` at a block tail where a bare expression `expr` suffices, emits the advisory warning **`W_REDUNDANT_BLOCK_RETURN`** (`zed/selfhost/syntax/warn_block_return.zed` & `syntax/parser/block_return_lint.zed`) with a verified `BehaviorPreserving` repair. Pure standalone record expressions (`r = { a: 1, b: 2 };`, `f() = { a: 1, b: 2 };`), single-expression blocks with zero preceding statements (`f() { { a: 1, b: 2 } }`, `for x in xs { { a: x } }`), asymmetric or one-armed `if` branches whose siblings do not share one identical Form-2-compatible field shape (`E_BRANCH_SHAPE_MISMATCH`), and dot-exposed blocks emit zero warnings. For trailing anonymous record literals, the warning and rewrite fire if and only if all six soundness preconditions hold: (1) trailing anonymous record literal inside a `#dotAssign` block, (2) non-empty field list (empty `{}` is excluded), (3) no prior dot-exposed fields in the same block, (4) distinct field names, (5) no cross-field lexical shadowing (`f_i ∉ FV(e_j)` for `i < j`, excluding identity punning `f_i:` / `f_i: f_i`), and (6) no unguarded `break`/`return` inside field expressions — guaranteeing identical values, canonical sorted records, effect traces, `@cryptosafe` constant-time traces, and Perceus RC balance (see [III.5b §1.2](../03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md#12-normative-binding-semantics-inside-blocks) and `verify/lean/BlockRecordDotWarningSound.lean`, `verify/lean/BlockFieldDotSugaringSound.lean`).

### 3.2 Expression Annotations (`AnnotExpr`)

An expression annotation (`@timeout(d) fetch(u)`, `@approx(relErr: 1e-4) f(x)`, `@memoizationArena x - y`, `@sentinel -1`) attaches as a facet to the evaluation or value of its `Or` operand and **MUST** terminate at `AnnotEnd` (`)`, `]`, `}`, `,`, `;`, `then`, `else`, `->`, `{`, or `END`). Thus:
- `@timeout(d) fetch(u) else #timeout -> 0` parses as `(@timeout(d) fetch(u)) else #timeout -> 0`.
- An annotation cannot cover only the left half of a binary operator (`into(@f a && ?b)` is rejected; write `into((@f a) && ?b)`).
- Parentheses immediately following `@name` parse as annotation arguments only when another operand (not starting with `-`) follows; to pass a negated operand after arguments, parenthesize it (`@approx(relErr: 1e-4) (-f(x))`).
- **`@sentinel` argument-free rule (`!'@sentinel'` in `syntax.peg`):** `@sentinel` takes zero annotation arguments, so parentheses immediately following `@sentinel` (`@sentinel (-1)`, `@sentinel (a + b)`) **ALWAYS** parse as a parenthesized operand rather than annotation arguments (and `@sentinel(1) 2` is rejected fail-closed). Both single-ended (`else #outOfBounds -> @sentinel -1`) and double-ended forms (`else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel MAX` or `@sentinel if i < 0 then -1 else MAX`) parse directly via `AnnotExpr` inside `ElseArm` / `IfExprArm`.

---

## 4. Type-Expression Precedence Ladder

Type expressions follow their own precedence ladder (`syntax.peg:356-434`), tightest first:

| Tier | PEG Rule | Forms | Assoc / Rules |
|---:|---|---|---|
| **1** | `TypePrimary` | `Path`, `Path(args)`, `#a`, `#a(args)`, `#a(..)`, `#_`, `[T]`, `[T; dims]`, `()`, `(T, U)`, `(..)`, `{ f: T }`, `{..}`, `(x: T)`, `(T)`, literal/product types (`2^32`, `-1`), `_`, `?` | `TypeApply` uses parentheses (`Set(T)`, `Stream(T)`), never angle brackets. `SetType` (`{1, 2}`) is retired; write `1 \| 2` or `Set(T)`. |
| **2** | `TypePostfix` | `T[lo..<hi]`, `T[lo..=hi]`, `T[lo..]`, `T[r1, r2, ...]`, `T matching grammar { ... }` | Left. Bounds may be `_` (open) or `Additive` expressions; singleton literals (`42`, `"a"`, `true`) parse at `TypePrimary` (with `int[42..=42]` as the normalized singleton interval), while bracketed single-point/multi-interval refinements (`int[0..<32, 92, 127, 128..=159]`, `f64[finite]`) parse at `TypePostfix` and work in both type position and `is` / `is not` tests. |
| **3** | `TypeNot` | `!T` | Right (prefix complement). |
| **4** | `TypeAnd` | `T & U` | Left (intersection). |
| **5** | `TypeOr` / `TypeDiff` | `T \| U`, `T \ U` | Left. Difference `\` takes only `TypeNot`-level operands and **MUST NOT** mix unparenthesized with `\|` or `&` (write `(A \| B) \ C`). |
| **6** | `Arrow` | `(params) -> R`, `K -> R`, `K ->? R`, `L .. U -> R` | Right (`r -> c -> f64` = `r -> (c -> f64)`). Unions/intersections/differences on the arrow LHS **MUST** be parenthesized: `(int \| #a) -> int`; bare `int \| #a -> int` is rejected with both readings offered. Single-tuple key uses double parens `((A, B)) -> C` because `(A)` is grouping. |
| **7** | `TypeFacet` | `T with f(...)`, `T with { ... }`, `T with type Part1 = ...` | Left. Local `type Name = Arrow` aliases scope only across the type to the left and later `with` items. |
| **8** | `TypeWhere` | `T where pred` | Predicate refinement over the type. |
| **9** | `TypeBounds` | `T for A in U, B in V` | Binds type variables across `T`, `TypeFacet` items, and `TypeWhere`. |

---

## 5. Patterns

```peg
Pattern       = ~OrPat | ~RangePat | ~IsPat | ~AtomPattern | ~WildPat
              | ~CtorPat | ~TuplePat | ~SignedLit | ~NamePat | ~ListPat | ~RecordPat
```

Normative pattern rules:

1. **Mandatory Parentheses on Operator Patterns:** Every `OrPat` `(p | q)`, `RangePat` `(a..=b)`, and `IsPat` `(n is T)` / `(is T)` **MUST** be parenthesized wherever it stands (except as the sole payload of an atom `#p(0..=9)`), eliminating pattern precedence ambiguity completely. Unparenthesized forms (`#a | #b -> 1`, `0..=9 -> #d`) are rejected post-parse with parenthesized repairs.
2. **Or-Pattern Binding Coherence:** Every alternative of `(p1 | p2 | ...)` **MUST** bind the exact same set of variable names; each bound variable receives the union of its types across alternatives.
3. **Type Names vs. Binders:** A bare `NamePat` that resolves to a type in scope is a type test (`is T`), never a binder. Every unused match binder is a static error (preventing misspelled type names from becoming silent catch-alls). Every non-match binder (`let`, lambda, `for`, remap, `n` before `is`) **MUST NOT** shadow a type name in scope.
4. **Atoms and Structs:**
   - Bare `#e` matches `#e` with any payload or none; `#e()` is rejected in favor of `#e`. (In **type** position, bare `#e` is payload-free and `#e(..)` matches any payload or none.)
   - `CtorPat` (`Circle(r:)`, `Point(x: px, y:)`) matches struct fields strictly **by name** in any order (omitted fields match any value; at least one field is required, otherwise write bare `Point`).
   - `AtomPattern` matches named-field payloads by name and tuple payloads by position.
5. **Lists and Open Records:** `[a, b]` matches exact length; `[first, ..rest]` matches `len >= 1` and rekeys `rest` from `0`; `{ x:, y: }` matches any record carrying at least fields `x` and `y`.

---

## 6. Keyspace Remap and Join-Pattern Calculus

```peg
InPattern     = Binder ('->' Binder)*
OutPattern    = Level ('->' Level)*
Level         = SortKey (',' SortKey)+ (',' &')')?
              | ('asc' | 'desc')? JoinTerm ('><' Postfix ReducePolicy?)?
SortKey       = ('asc' | 'desc') JoinTerm
JoinTerm      = ~AndJoin | KeyTerm ('||' KeyTerm)+ | KeyTerm '==' KeyTerm | KeyTerm
AndJoin       = AndJoin '&&' ('?' | '!')? KeyTerm | KeyTerm '&&' ('?' | '!')? KeyTerm
```

- `as (k1 -> k2 -> v)` names source morphism levels outermost-first.
- `into (q)` reshapes those levels into the target keypath. Multiple comma-separated `SortKey` items (`desc score, asc name`) form **one** lexicographically ordered rank level.
- Inside `OutPattern`, `&&` (inner), `&& ?` (left), `&& !` (anti-join/difference), `||` (outer), and `==` (exact alignment) are **pattern-only join operators** with no relative precedence between `&&` and `||`: mixing them without parentheses is a syntax error.
- Parentheses in `JoinTerm` group join slots structurally: `a && ?(b && ?c)` and `a && ?b && ?c` share keys but differ in nested tuple shape. A parenthesized expression followed by a `KeyOp` (postfix or arithmetic operator) reverts to an ordinary key expression (`into ((a || b).x -> v)`).

---

## 7. Embedded Grammars (`grammar { ... }`)

```peg
Struct        = ... | 'struct' Name 'grammar' '{' GAlt '}'
TypeSuffix    = ... | 'matching' GrammarBlock
GrammarBlock  = 'grammar' '{' GAlt '}'
GAlt          = GSeq ('|' GSeq)*
GSeq          = GItem+
GItem         = (Name ':')? GPrimary ('*' | '+' | '?')? ('sep' GPrimary)? ('with' FacetCall)*
GPrimary      = STRING | !'sep' Name | '(' GAlt ')'
```

Normative grammar-block rules:

1. **Phrase vs. Token Grammars:** `struct Name grammar { ... }` defines a phrase grammar that skips ASCII whitespace (`[ \t\r\n]`) between items and derives `Name.parseText` and `.serializeText` (satisfying `parseText(serializeText(x)) == x`, inserting a single space between adjacent items only when concatenated text would re-lex differently). `Utf8String matching grammar { ... }` defines an exact token-level grammar with no skipped whitespace.
2. **Binary Grammars:** Attaching format facets (`with bits(N)` for `1..=64`, `with bitorder(#msb | #lsb)`, `with endian(#big | #little)`, `with length(n)`, `with tagged(tag, 1, 2)`) defines a binary grammar with zero skipped whitespace, deriving `Name.parseBytes` and `.serializeBytes` (and no `parseText`). Sub-byte and non-byte-aligned fields (`bits % 8 != 0`) require an explicit `with bitorder(#msb | #lsb)` facet, and the cumulative bit width of every binary struct **MUST** reach a byte boundary (`total_bits % 8 == 0`) at compile time.
3. **Captures and Character Classes:** `p*`, `p+`, and `p sep q` (1+ separated list; `(p sep q)?` for 0+) capture `[T]`; `p?` captures `T | #none`. Built-in ASCII character classes are `alpha`, `digit`, `alnum`, `space`, and `any`.
4. **Nullability Rejection:** Any `p*` or `p+` where `p` can succeed on empty input, or `p sep q` where both `p` and `q` are nullable (computed as a least fixed point), **MUST** be rejected at compile time.

### 7.1 End-to-End Binary Protocol Example: RFC 791/793 TCP/IP Stack & DAYTIME Service

Inspired by the Viewpoints Research Institute STEPS TCP/IP stack (Jeff Moser, *"Towards Moore's Law Software, Part 3 of 3"*), Zed's bijective binary grammars declare both the 160-bit RFC 791 IPv4 header and 160-bit RFC 793 TCP header directly from their bit-level wire diagrams with zero manual bit-packing. The complete, runnable, 4-way verified module lives in [`../../zed/lib/net/tcp_ip_stack.zed`](../../zed/lib/net/tcp_ip_stack.zed):

<pre><code><b>struct</b> IpHeader <b>grammar</b> {
    version: <b>u8</b> <b>with</b> bits(4) <b>with</b> bitorder(<b>#msb</b>)
    headerSize: <b>u8</b> <b>with</b> bits(4) <b>with</b> bitorder(<b>#msb</b>)
    typeOfService: <b>u8</b>
    length: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    identification: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    flags: <b>u8</b> <b>with</b> bits(3) <b>with</b> bitorder(<b>#msb</b>)
    offset: <b>u16</b> <b>with</b> bits(13) <b>with</b> <b>endian</b>(<b>#big</b>) <b>with</b> bitorder(<b>#msb</b>)
    timeToLive: <b>u8</b>
    protocol: <b>u8</b>
    checksum: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    sourceAddress: <b>u32</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    destinationAddress: <b>u32</b> <b>with</b> <b>endian</b>(<b>#big</b>)
}

<b>struct</b> TcpHeader <b>grammar</b> {
    sourcePort: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    destinationPort: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    sequenceNumber: <b>u32</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    acknowledgementNumber: <b>u32</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    offset: <b>u8</b> <b>with</b> bits(4) <b>with</b> bitorder(<b>#msb</b>)
    reserved: <b>u8</b> <b>with</b> bits(3) <b>with</b> bitorder(<b>#msb</b>)
    ecn: <b>u8</b> <b>with</b> bits(3) <b>with</b> bitorder(<b>#msb</b>)
    controlBits: <b>u8</b> <b>with</b> bits(6) <b>with</b> bitorder(<b>#msb</b>)
    window: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    checksum: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
    urgentPointer: <b>u16</b> <b>with</b> <b>endian</b>(<b>#big</b>)
}</code></pre>

From those two declarations alone, Zed generates:
- `IpHeader.parseBytes(raw)` / `ip.serializeBytes` and `TcpHeader.parseBytes(raw)` / `tcp.serializeBytes`,
- compile-time verification that sub-byte bitfields pack to exact byte boundaries (`4 + 4 = 8`, `3 + 13 = 16`, `4 + 3 + 3 + 6 = 16`), and
- runtime bit-width bounds validation during `.serializeBytes` and `#syntaxError(pos:, expected:)` failure data during `.parseBytes`.

Packet framing, RFC 1071 ones'-complement checksum verification, a stateless/reactive `tcp_ip_step(services, raw)` responder (`SYN -> SYN|ACK`, `REQ -> ACK|PSH|FIN` with handler output, `FIN|ACK -> ACK`, bare `ACK -> #ignored`, unregistered port `-> RST|ACK`), and a port-13 RFC 867 DAYTIME service calling example compose directly on top of the derived codecs without any unsafe code or external runtime capabilities (`PortCaps = []`):

<pre><code>daytime_receive(ip: IpHeader, tcp: TcpHeader, req: <b>Bytes</b>) -&gt; <b>Bytes</b> {
    _ = (ip, tcp, req);
    "Fri 11 Dec 2026 21:05:00 UTC\n".bytes()
}

services = { 13 -&gt; daytime_receive };

syn_pkt = encode_tcp_ip_packet(
    client_ip,
    server_ip,
    49152,
    13,
    1000,
    0,
    TCP_SYN,
    65535,
    <b>Bytes</b>(),
);

syn_ack = tcp_ip_step(services, syn_pkt);  <i>// SYN|ACK (controlBits == 18)</i></code></pre>

Execute the complete loopback handshake, DAYTIME request/reply, teardown, closed-port `RST|ACK` probe, and exact wire round-trip check directly via:

```bash
zedc run zed/lib/net/tcp_ip_stack.zed
# => (18, 25, 16, 20, "Fri 11 Dec 2026 21:05:00 UTC\n", true)
```

---

## 8. Documentation Notation (`notation.peg`)

Standalone specification fragments (such as bare operator signatures or standalone remap patterns) parse via [`../../zed/grammar/notation.peg`](../../zed/grammar/notation.peg) only as a fallback when a documentation fence does not parse as a `Unit`:

```peg
DocFence      = DocItem* Expr? END
DocItem       = ~Item
              | (Name | '(' BinOp ')') ':' Type
              | 'as' '(' InPattern ')' 'into' '(' nest(OutPattern) ')'
```

Elided documentation snippets using `…` substitute a fresh placeholder identifier before lexing so specification examples stay mechanically parsed.

### 8.1 Structured Doc-Comment Hyperlinks (`[symbol]`)

Inside `///` item doc comments and `//!` module doc comments ([II.1 §7](01-lexical-structure.md#7-comments-and-documentation-comments)), bracketed intra-doc references follow a single shared grammar consumed by both the pure-Zed LSP server (`zed/selfhost/lsp/doc_links_{types,parse,scope,resolve}.zed`, `zed/tooling/lsp_handlers/doc_{links,dispatch}.zed`) and the static HTML doc compiler (`zed/selfhost/driver/doc_site/{parse_doc,links,render_html,verify}.zed`, `zed/selfhost/zedc/doc_gen_links.zed`):

```peg
DocLink       = '[' DocTarget ']' !'(' !'[' !':'
              | '[' DocLabel '][' DocTarget ']'
DocTarget     = '#' Name
              | Name ( ('.' | '::') Name )*
```

Normative scanning, resolution, and dual-surface rendering rules:

1. **Scanner exclusions:** `[...]` inside inline code spans (`` `...` `` of arbitrary backtick width), fenced code blocks (```` ``` ```` / `~~~`, resetting on non-doc lines), backslash-escaped brackets (`\[...`), Markdown inline URLs (`[text](url)`), and reference definitions (`[ref]: url`) are never scanned as doc links.
2. **Strict lexical scope precedence:** Targets resolve deterministically in order: (a) attached item's own parameters, type parameters, and struct/interface fields (for `///` comments within the `#max_annot_gap_lines = 6` attachment window; never accessible from `//!` module docs), (b) failure atoms `[#atom]`, (c) same-module declarations and members (`[foo]`, `[Struct.method]`, `[Struct::field]`), (d) selective imports and unit aliases (`[alias.sym]`), and (e) workspace-qualified paths (`[mod.sym]`, `[pkg.mod.sym]`) — respecting `local` visibility barriers across modules.
3. **LSP & HTML docgen parity:** In LSP, resolved `[symbol]` references power `textDocument/definition` (F12), `textDocument/hover` (identical Markdown signature tooltips to source-code hover), and `textDocument/documentLink` (`#L<line>,<col>` clickable fragments) with guaranteed cross-endpoint agreement. In HTML docgen (`zedc doc --out`), resolved links emit `<a class="doc-sym-link" href="..." title="...">` anchors (with `param-chip` / `tparam-chip` / `field-chip` / `atom-pill` classes and deterministic `#item-<kind>-<slug>` / `#<kind>-<item>-param-<name>` anchors), while unresolved links render `<span class="unresolved-link">` with bounded-Levenshtein suggestions and fail `zedc doc --test` / `--strict-links` (formally verified in `verify/lean/DocCommentHyperlinkResolveSound.lean`, `verify/lean/DocHtmlCrossLinkResolutionSound.lean`, `verify/lean/LspDocLinkResolveSound.lean`, `verify/lean/LspDocCommentHoverGotoSound.lean`, and `verify/lean/LspDocCommentSymbolLinkSound.lean`; see [VI.1 §1.2 & §1.5](../06-tooling-and-architecture/01-tooling-and-ide.md)).

---

## 9. Static-Rejection Recovery Productions (Normative)

Certain intentionally invalid forms are accepted by `syntax.peg` solely so the type checker can emit high-signal, verified repair menus rather than generic parse failures:

| Parsed Recovery Form | Post-Parse Rejection & Verified Repair |
|---|---|
| `e else d` (bare `else`, rejected at parse) | Rejected fail-closed at parse (`E_SYN_BARE_ELSE`; `syntax.peg` has no bare-`else` arm); closed repairs offer explicit `e else #atom -> d` and `e else _ -> d`. |
| `e else P1 -> d1 else P2 -> d2` (chained `else`, rejected at parse) | Rejected fail-closed at parse (`E_SYNTAX_CHAINED_ELSE`; `syntax.peg` allows at most one `ElseTail` per `Expr12`); separate multiple failure arms with `,` (`e else P1 -> d1, P2 -> d2`) or braces (`e else { P1 -> d1, P2 -> d2 }`). |
| `f(x: 1, 2)` | Positional argument after named; rejected (`E_POSITIONAL_AFTER_NAMED`) with reordered call repair. |
| `-1.abs` | Prefix `-` on numeric-literal postfix chain; rejected with repairs `(-1).abs` and `-(1.abs)`. |
| `p ~scale~ k * 2` / `-p ~plus~ v` | Unparenthesized arithmetic next to `~f~`; rejected with both parenthesized groupings. |
| `x -> { 1, 2 }` / `e else #a -> { k -> v }` | Display or bare lambda in body position (`Block` arm 2); rejected with repairs `({ 1, 2 })` / `{ (k -> v) }`. |
| `#e()` | Empty atom payload; rejected in favor of bare `#e`. |
| `int \| #a -> int` | Unparenthesized union/intersection/diff on arrow LHS; rejected with repairs `(int \| #a) -> int` and `int \| (#a -> int)`. |
| Bare `#a \| #b -> 1` or `0..=9 -> #d` | Unparenthesized operator pattern; rejected with parenthesized form. |
| `{ 1, 2 }` in type position (`SetType`) | Retired literal-set type syntax; rejected with repairs `1 \| 2` or `Set(int)`. |
| Stray empty `;`, trailing `;` after non-bound `if`/`for`, or double `;;` (`{ ; }`, `{ ; 1 }`, `x = 1;;`, `if c { ... };`, `for x in xs { ... };`) | Hard syntax error (`E_SYN_EMPTY_STMT`: *"stray empty statement `;` is not allowed"*); Zed has no empty-statement node and forbids trailing `;` on non-bound `if`/`for`; verified `FormatOnly` repair deletes the stray `;`. |
| Undotted read/write of `initial .acc` loop field (`acc' = acc + 1;`, `while acc < n;`, `acc*.push(x);`) | Hard syntax error (`E_SYN_UNDOTTED_FIELD_REF`); ALL reads, writes, and `*.` calls on `initial .acc` fields (at loop top-level and inside nested `if`/`match`) require explicit `.acc` / `.acc'`; verified `FormatOnly` repair inserts `.`. |
| Trailing anonymous record literal in multi-statement block/`for`/`loop` (`{ x = 1; { a: x } }`) or redundant block-tail `return expr;` | Advisory warning (`W_REDUNDANT_BLOCK_RETURN`) when the 6-condition soundness gate and symmetric `if`-branch shape check hold (or when a block ends with a redundant `return expr;`); verified `BehaviorPreserving` repair rewrites to Form 2 dot-exposed statements (`.a = x;`) or bare tail `expr`. |
| `expr.0` (integer token immediately after `.`, ZED-010) | Rejected at parse with explicit diagnostic hint `use tuple index syntax \`p[0]\` instead of \`.0\``. |
| `%` (lexed remainder attempt, ZED-016) | Rejected at lex with explicit diagnostic hint `unexpected character '%'; use 'mod' for remainder` and replacement repair `mod`. |

---

## 10. Surface-to-Kernel Desugaring Summary

Every executable surface production elaborates after name/type/overload resolution into core pure value forms (literals, variables, `fn`, application, `let`, `if`, `match`, tuples, records, atoms, `else`, primitives, disjoint union) and the seven kernel generators — Tier 0 pure (`fam`, `reindex`, `discard`, `fold`, `fix`) and Tier 1 causal (`gen`, `port`; see [III.1](../03-core-calculus-and-semantics/01-kernel-calculus.md)):

| Surface Construct | Elaborated Kernel Term / Effect |
|---|---|
| `x = e;` / `a, b = e;` | `let x = ⟦e⟧` in dependency order; tuple destructuring `let t = ⟦e⟧; a = t[0]; b = t[1]` |
| `f(params) = body` | `λ(params). ⟦body⟧`; cyclic self/mutual reference elaborates to definedness `fix` |
| `T.m(params) = body` | Function `T.m` with positional receiver `this: T`; primed receiver fields yield `(T, R)` |
| `struct S { f: T, ... }` | Structural record type + named-arg constructor `λ(f, ...). { #f -> f, ... }` |
| `e else P1 -> d1, ...` / `e else { P1 -> d1, ... }` | Single flat `match ⟦e⟧ { P1 -> ⟦d1⟧, ..., x -> x }` (`#_` matches any failure atom without re-catching handler return atoms) |
| `x?.f` | `match ⟦x⟧ { a -> a (for each loose atom a), v -> ⟦v.f⟧ }` (family atom member is a type error) |
| `a && b` / `a \|\| b` | `if(⟦a⟧, ⟦b⟧, false)` / `if(⟦a⟧, true, ⟦b⟧)` |
| `a ~f~ b` | `f(a, b)` |
| `x.f(a)` | `get(x, #f)` when `x`'s type guarantees field `f`, else uniform call `f(x, a)` |
| `sym::ref` / `mod.f::ref` / `Type.method::ref` / `Struct.field::ref` | Compile-time quoted symbol reference with exact static type of `sym` and zero eager evaluation (used in `with mustConsume(by: [a::ref, b::ref], else: b::ref)` + `with onAbort(fn::ref)` + optional `hint: "..."`) |
| `F >< op` | `fold(⟦F⟧, ⟦op⟧, ev)` with checked algebraic/tree evidence |
| `F as (p) into (q)` | `reindex` (plus `fold` for any level collapsed by `><` and `discard` for join terms) |
| `F with { k = v }` / `F with { b: }` / `F with { b }` | `discard` of updated keypaths unioned with updated entries (`b:` and `b` punning desugar in the AST to `b = b`; fields widen/overwrite; keyed steps require presence) |
| `for b in D where p { e }` | `fam(discard(⟦D⟧, p), k -> ⟦e⟧)`; with `while`/`until`/`break;` elaborates to `gen` |
| `f[i in D] = e with ...` | Non-recursive: `fam`; bounded lookback: `gen` window; general recursion: definedness `fix` |
| `loop t { initial ...; ... }` | `gen(init, step, guard)` with negative sentinel frame `-1`, `U_k` break barriers, or finite-height lattice `fix` |
| `p <- e;` / `a = p <- e;` | `port` write (`push(p, ⟦e⟧)`); unread acknowledgment failures merge out of the block |
| `emit e;` | Appends `⟦e⟧` at the body's emission rank level `{ 0 -> ⟦e0⟧, 1 -> ⟦e1⟧, ... }` |

---

## 11. Built-In Annotations, Facets, and Forms by Conceptual Stratum

Unknown `@name` annotations are always compile errors (`@name is not an annotation`), never silently ignored. Using an annotation, facet, or prelude form restricted to an ungranted capability or unsupported target produces a structured diagnostic with a closed repair menu.

| Conceptual Stratum | Built-In Annotations | Built-In Facets (`with ...`) | Key Surface & Prelude Forms |
|---|---|---|---|
| **Pure Expressions & Primitives** | — | — | `main(m: MainArgs) -> int`, `MainArgs`, `main::files`, `Never`, `Utf8String`, `Bytes`, `char32`, `i8`..`i128`, `u8`..`u128`, bit ops (`bitAnd`..`shr`), `if` / `if..then..else`, single-`else` failure arms (`else #atom ->`, comma-separated, braced `else { ... }`, `#_`), functions, tuples, arrays, `DotAssign` default-local/dot-exposed blocks, `IntervalSet`, 7 bounded `Utf8String` primitives (`from_codepoint`, `char_at`, `slice`, `byte_at`, `len`/`count`/`byte_len`, `bytes`, `str_from_bytes`), typed `?` holes (`E_TYPED_HOLE`), `test { ... }` |
| **Data Modeling, Match & Modules** | `@hash`, `@nonblocking`, `@deprecated`, `@docHidden`, `@name`, `@unboxed` | — | `struct`, `struct Name(T)`, `type`, `local` (unit & struct-field visibility), `import`, `match`, `with { field = e }`, `T.m`, `~f~`, `else (#a \| #b) ->`, `build`, prelude `core`/`math` |
| **Collections, Remapping & Joins** | — | — | `Set`, `Seq`, `map`, `where`, `foldl`, `foldr`, `reduce`, `any`, `all`, `find`, `rekey`, `group`, `flatMap`, `image`, `tag`, `sort`, `orderedValues`, `scan`, `zip`, `join`, `diff`, `first`, `last`, `slice`, `take`, `drop`, `chunkBy`, `as`/`into`/`><` (`tree`/`compensated`/`unordered`), `::domain`/`::card`/`::len`, `#collision`, `#assertEmpty` |
| **Generations, Loops & Recursion** | `@fuel` | `reducer`, `bound` | `loop`, `initial` (automatic carry-forward; legacy `with carryForward` compatibility-only), `while`, `until`, `break;`, `x'`, `*.`, `f[i in D] = e`, `::frames`, `patch`, `splice`, `Edit`, `#skippedByBreak`, recursive unions `.fold` |
| **Streams, Waves, Ports & Codecs** | `@log`, `@memoized`, `@after`, `@timeout`, `@durable`, `@retry`, `@recovery`, `@concurrency`, `@idempotentWrite`, `@onAbort` | `commutes`, `timeout`, `failure`, `order`, `finite`, `concurrency`, `period`, `priority`, `coalesce`, `cancel`, `kill`, `limits`, `restrict`, `handles`, `names`, `store`, `retry`, `hedge`, `breaker`, `rate`, `peers`, `mustConsume`, `idempotentWrite` | `Stream`, `window`, `merge`, `latest`, `Instant`, `Duration`, `now`, `clock`, `randomBytes`, `readFile`/`writeFile`, `readBytes`/`writeBytes` (`readFileBytes`/`writeFileBytes`), `readStdinBytes`, `fileExists`, `readDir`, `spawn`, `run`, `Process`, `connect`, `listen`, `Signal`, `IoReason`, `Pmu` port (`pmu_open`..`heap_live_objects`), `ResourceSpec`, `::bytes`, `::ref`, `Codec`, `CanonicalCodec`, `utf8Text`, `lines`, `delimited`, `lengthPrefixed`, `fixedSize`, `#badEncoding`, `#unavailable`, `#late` |
| **Facets, Units, Numerics & Proofs** | `@checked`, `@approx`, `@exactEmulate`, `@invariant`, `@ensure`, `@exhaustive`, `@exact`, `@associative`, `@commutative`, `@idempotent`, `@injective`, `@assume`, `@fair`, `@sanitizer`, `@measure`, `@pure`, `@total`, `@erased`, `@grants`, `@monotone`, `@orderIndependent`, `@cost`, `@equivalent`, `@cryptosafe` | `units`, `assumedUnits`, `countedIn`, `taint`, `layout`, `unique`, `nan`, `overflow`, `divByZero`, `underflow`, `lossOfPrecision`, `inexact`, `Fixed`, `Quant` | `interface`, `law`, `proof`, `Proof`, tactics, `::units`, `UnitDef`, `to(...)`, sanitizers, `complex`, `quat`, `oct`, `matmul`, `dot`, `norm`, `cross`, `solve`, `jvp`, `vjp`, `gradient`, `hvp`, `ctDivRem`, `::zir`, `::shape`, `::fields`, `::constraints`/`::min`/`::max`/`::range`/`::residue`, `::grade`, `::cost`, `::depth` |
| **Staging, Grammars, Intrinsics & FFI** | `@foreign`, `@export`, `@borrowed`, `@stateless`, `@packed`, `@align`, `@wireLayout`, `@thread`, `@fused`, `@memoizationArena`, `@noalloc`, `@preallocated`, `@stack`, `@decides`, `@target`, `@require`, `@intrinsic` | `bits`, `endian`, `at`, `length`, `terminated`, `tagged`, `arg`, `release`, `keeps`, `consumes`, `transfer`, `held`, `notPassed`, `anyThread`, `handedBack`, `dropsHeld`, `bitorder`, `target`, `recovery`, hardware port facets | `mix`, `compile`, `::residual`, `struct ... grammar`, `matching grammar`, `Json`, `Csv`, `Ptr`, `#lost`, `Semigroup`/`Monoid`/`Ring`/`CommRing`, `derivative`, `integral`, `BoolRing`, `target::has_intrinsic`/`target::intrinsics`, `#cpu`, `#wasm`, `#gpu`, `#cluster`, `#mcu`, `#contractMismatch`, `Picture`, device ports (`Pointer`, `Keys`, `Midi`, `Camera`, `Audio`, `Sensors`), `verify`, `explain`, `obligations` |

> **Note (informative):** The executable PEG grammar productions in [`../../zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg) define the syntactic acceptance boundary for all forms in this table.
