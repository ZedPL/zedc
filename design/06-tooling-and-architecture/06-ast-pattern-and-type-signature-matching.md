[Zed Language Specification](../README.md) › [Part VI](README.md) › **Chapter 6 — Typed AST Pattern & Type-Signature Matching (`zed/astSearch`, `lsp_ast_match`)**

# 6. Typed AST Pattern & Type-Signature Matching

**Status:** Normative.
**Surfaces:** LSP custom request `zed/astSearch`, MCP tool `lsp_ast_match`, CLI `zedc query --ast-match` / `--sig-match`.
**Shared Engine:** `crates/zed-driver/src/ast_match/` (pure-Zed mirror `zed/selfhost/driver/ast_match/`).

This chapter specifies how Zed compiles surface AST search patterns containing metavariable slots (`$` / `${...}`) into typed AST pattern fragments across **every production of [`zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg)** (plus the planned spread and shell grammar extensions in [Part III Ch. 3](../03-core-calculus-and-semantics/03-collections-and-remapping-part2.md) and [Part VI Ch. 5](05-zed-executor-zedsh-and-shell-semantics.md)), enforces **strict uniqueness of introduced `$` symbols**, evaluates **type-signature and semantic constraints** lazily through the incremental LSP session in $`O(N \log N)`$ workspace time, and returns each match as a **JSON map from `$symbol` to a rich location-and-semantics record**.

---

## 6.1 Lexical Foundation & Exhaustive Grammar Conflict Audit

### 6.1.1 Lexical Status of `$` in [`zed/grammar/lexical.peg`](../../zed/grammar/lexical.peg)

Scanning the entire Zed lexical specification (`zed/grammar/lexical.peg` and `crates/zed-syntax/src/lexer/`):

1. **Outside string literals:** `$` (`0x24`) is **completely unused** in Zed source syntax. Identifiers are `[A-Za-z_][A-Za-z0-9_]*'?`, atoms `#name`, annotations `@name`, infix operators `~name~`, backtick commands `` `cmd` ``, spread `...`/`...?`, pipe `|`, and rightward sink `=>`.
2. **Inside string literals (`"..."`, `"""..."""`):** `${...}` **is** Zed's string interpolation hole (`lexical.peg:25: Hole = '${' HoleText '}'`), and `\$` escapes a literal `$`.
   - **Normative Rule (String Literals in Patterns):** Inside quotes, `"..."` lexes identically to Zed. Every unescaped `${...}` inside quotes is a `StringInterp` hole whose interior is recursively lexed in **pattern mode** — so `"err: ${$msg}"` or `"err: ${${msg:expr}}"` matches an interpolated string with a slot inside its hole (`StringPart::Hole`), while matching an entire string literal node uses an unquoted slot `${s:string}` or `${s:lit}`.
3. **Comments & trivia:** Line (`// ...`) and nested block (`/* ... */`) comments are ignored as trivia inside pattern source, matching Zed's standard lexer.

### 6.1.2 Complete Inventory of Conflicts Eliminated by Self-Delimited `${...}`

Scanning all 443 lines of `zed/grammar/syntax.peg` plus `design/03-03` (spreads) and `design/06-05` (shell pipes), bare postfix modifiers after `$name` collide with Zed grammar in four distinct families (13 concrete productions):

| Forbidden Bare Suffix | Colliding Zed Grammar Productions | Why Unambiguous With `${...}` |
| --- | --- | --- |
| `$name:kind` (`:`) | (1) Shell `with prop: val` (`06-05`), (2) `NamedArg = Name ':' Expr?`, (3) `Display` record field `{ f: v }`, (4) `TypedBinding = '.'? Name ':' Type '=' Expr ';'`, (5) `Param = Name ':' Type`, (6) `Signature = Name ':' Type ';'`, (7) `StructField` & `InterfaceMember` `Name ':' Type`, (8) `FieldPat = Name ':' Pattern?`, (9) `RecordType` / `FieldType` / `NamedTypeParam` / `TypeArg`, (10) `SliceKey = Name ':' Expr`, (11) Remap `Key = Name ':' Additive`, (12) `ShapeDim = Name ':' Extent`, (13) Grammar `GItem = Name ':' GPrimary` | `with ${prop:with_opt}: $val` — the `:` inside `${...}` is consumed by the pattern lexer; the `:` outside `${...}` is unequivocally Zed's `:` token. |
| `$name{m..=n}` (`{`) | `IfBlock` (`if $c { ... }`), `Match` (`match $s { ... }`), `For` (`for $x in $xs { ... }`), `Loop` (`loop $t { ... }`), `Struct` / `Interface` / `TestTable` / `Proof` bodies | `if ${c:expr} { ${...body:stmt} }` — the closing `}` of `${...}` terminates the slot before Zed's `{` block token. |
| `$name?` (`?`) | Safe navigation `$x?.field`, partial arrow `->?`, typed hole `?`, atom-aware spread `...?` | `${g:expr?}` encloses `?` inside `${...}`, keeping `$x?.field` and `...?$xs` unambiguous. |
| `$name...` (`..` / `...`) | Ranges (`$a..$b`, `$a..<$b`, `$a..=$b`), spread (`...$xs`, `...?$xs`), list rest (`..$rest`), open tuple/record/atom (`(..)`, `{..}`) | Variadic prefix is strictly `$...name` / `${...name}` (`$` precedes `...`), whereas Zed spread is `...$name` / `...?$name` (`...` precedes `$`). |

**Normative Enforcement (`E_PAT_UNBRACED_MODIFIER`):** Bare `$name` followed immediately (without whitespace) by `{`, `?`, `*`, or `+` outside quotes is rejected at pattern compile time with a deterministic repair showing the `${...}` spelling. Bare `$name:` is ALWAYS parsed as plain slot `$name` followed by Zed token `:` (e.g., `with $prop: $val` or `$x: int = $e;` — never a slot kind constraint!).

---

## 6.2 Metavariable Micro-Grammar & Strict `$` Symbol Uniqueness

### 6.2.1 Pattern Token Micro-Grammar

Outside string literals, the pattern lexer scans every `$` into a single atomic `TokenKind::MetaSlot(SlotId)`:

```peg
MetaSlot   = BracedSlot | BareSlot
BareSlot   = '$' '...'? SlotName '\''?
BracedSlot = '${' '...'? SlotName (':' SlotKind)? SlotQuant? '}' '\''?
SlotName   = '_' | [A-Za-z][A-Za-z0-9_]*

SlotQuant  = '?'                       # optional: 0..=1
           | '*'                       # unbounded variadic: 0..
           | '+'                       # non-empty variadic: 1..
           | '{' UINT '}'              # exact count: n..=n
           | '{' UINT '..' UINT '}'    # half-open count: m..<n  (requires m < n)
           | '{' UINT '..=' UINT '}'   # closed count: m..=n     (requires m <= n)
           | '{' UINT '..' '}'         # lower-bounded: m..
           | '{' '..=' UINT '}'        # upper-bounded: 0..=n

SlotKind   = 'expr' | 'stmt' | 'item' | 'decl' | 'type' | 'pat' | 'block'
           | 'ident' | 'sym' | 'path' | 'atom' | 'annot' | 'field' | 'method' | 'facet' | 'bind'
           | 'lit' | 'int' | 'float' | 'rat' | 'string' | 'string_interp' | 'bool'
           | 'op' | 'binop' | 'cmp' | 'arith' | 'logic' | 'unop' | 'range_op' | 'infix'
           | 'arm' | 'else_arm' | 'param' | 'arg' | 'rec_field' | 'update' | 'entry'
           | 'gen' | 'struct_field' | 'iface_member' | 'type_arg' | 'type_param'
           | 'type_field' | 'refine' | 'shape_dim' | 'test_case' | 'index_key'
           | 'cmd' | 'with_opt'
```

**Normalization & Modifiers:**
- `sym` is an alias for `ident`.
- `$...name` normalizes to `{ name: "name", min: 0, max: None, variadic: true }`.
- `${...name+}` normalizes to `{ min: 1, max: None, variadic: true }`.
- Writing a multi-cardinality quantifier (`*`, `+`, `{m..=n}`) inside `${name...}` automatically sets `variadic = true` even if leading `...` is omitted (so `${args{1..=3}}` and `${...args{1..=3}}` are identical).
- Trailing `'` (`$x'` or `${x:ident}'`) sets `primed: true` on the slot (matches only primed generation identifiers such as `acc'`; legal because Zed has no `'`-delimited character literals).
- Leading `.` in binding position (`.$x = $e;`, `.${x:ident}: $T = $e;`) matches a dot-exposed binding (`DotBindMeta::target_exposed == true`), whereas `$x = $e;` matches a block-local binding unless `"dot_exposed": "any"` is set in `slots["$x"]`.
- Inside `[...]` and `{...}` collection literals:
  - `[...$xs]` = literal Zed spread `...` applied to single expression slot `$xs`.
  - `[...?$xs]` = literal Zed atom-aware spread `...?` applied to single expression slot `$xs`.
  - `[$...xs]` / `[${...xs:expr}]` = variadic AST slot matching `0..` elements of any kind (plain or spread).

### 6.2.2 Strict Uniqueness of Introduced `$` Symbols (`E_PAT_DUPLICATE_SYMBOL`)

**Normative Invariant:**
1. Every named symbol introduced with `$` (any `SlotName != "_"`) **MUST** be globally unique across the entire search expression (`pattern`, `signature`, and any embedded type-pattern strings inside `slots`).
2. The identifier `$match` is **reserved** for the root matched AST fragment itself and **SHALL NOT** be declared as a user slot (`E_PAT_RESERVED_SYMBOL`).
3. Declaring the same named symbol twice (e.g., `match $e { #notFound -> $d, $v -> $v }`) is a **hard pattern compilation error (`E_PAT_DUPLICATE_SYMBOL`)** reporting both source spans and recommending unique names (`$v_pat`, `$v_body`) coupled with an explicit `where` relation (`{"same_symbol": ["$v_pat", "$v_body"]}`).
4. **Why:** Every match in the result array is a JSON map `symbol -> CaptureRecord` with exact 1-to-1 source coordinates (`file`, `line`, `col`, `char_offset`, `span`). Unique `$` symbols guarantee every captured occurrence has its own unambiguous span and allow precise semantic relations (`same_symbol` vs `same_def` vs `same_ast` vs `same_type` vs `subtype` vs `disjoint_type`).
5. **Anonymous wildcards (`$_`, `${_:kind}`, `$...`, `${..._:kind}`, `${_:expr?}`):** Do not introduce a symbol key, may appear arbitrarily many times, and are never emitted in the output match map.

---

## 6.3 Complete Grammar-to-AST Fragment Compilation Specification

Pattern compilation reuses Zed's authoritative grammar structure via a **3-stage pipeline** whose AST representation (`PatternArena`) is strictly separate from production `zed_syntax::AstArena` (zero overhead on normal builds):

1. **Stage 1 (`pattern_lex`):** Single-pass $`O(|P|)`$ lexing into `Vec<PatToken>` + `Vec<SlotSpec>`, enforcing `E_PAT_DUPLICATE_SYMBOL`, `E_PAT_RESERVED_SYMBOL`, `E_PAT_UNBRACED_MODIFIER`, and quantifier well-formedness (`min <= max`, valid `SlotKind`).
2. **Stage 2 (`pattern_parse`):** Fragment-entry parser lowering into `PatternArena` (flat `u32`-indexed arenas `PatExprId`, `PatStmtId`, `PatDeclId`, `PatTypeId`, `PatPatId`, `SlotId` — zero `Box` recursion, `#![forbid(unsafe_code)]`) and validating that every `SlotSpec`'s `SlotKind` and `SlotQuant` are legal for the grammatical host position in which it landed (`E_PAT_KIND_MISMATCH`, `E_PAT_VARIADIC_NOT_ALLOWED`).
3. **Stage 3 (`pattern_compile`):** Extracts the deterministic **Structural Fingerprint** (required literal tokens/atoms/keywords/methods, required AST node-kind bitmask, `needs_resolve`, `needs_types`) for Phase-1 workspace pre-filtering.

### 6.3.1 All 11 Pattern Entry Roots (`kind`)

Every valid Zed grammar fragment compiles under one of 11 explicit roots (covering 100% of `zed/grammar/syntax.peg`):

| `kind` | Grammar Entry (`syntax.peg`) | Matches Against Target AST Nodes |
| --- | --- | --- |
| `"expr"` | `Expr` (L127–274) | Every `ExprId` in `AstArena` |
| `"stmt"` | `Item` / `Decl` (L39–125) | Every `StmtId` inside any `Expr::Block` |
| `"stmts"` | `Item* Expr?` (L214–215) | Any contiguous statement subsequence (plus optional tail expr) inside any `Expr::Block` or `Unit` |
| `"decl"` | `UnitItem` (L1–37, L79–125) | Every top-level or nested `DeclId` (`Function`, `Method`, `Struct`, `TypeAlias`, `Interface`, `Law`, `Proof`, `Import`, `Bind`, `IndexedDef`, `Push`, `Signature`, `Annotated`, `UnitAnnot`) |
| `"type"` | `Type` (L284–356) | Every `TypeId` in annotations, params, returns, struct/interface fields, `type` aliases, `is` tests, signatures |
| `"pat"` | `Pattern` (L242–264) | Every `PatId` in `MatchArm`, `ElseArm`, and nested patterns |
| `"arm"` | `Arm` (L229) | Every `MatchArm` inside `Expr::Match` or `for ... where match` |
| `"else_arm"` | `'else'? ElseArm` (L131–137) | Every `ElseArm` inside `Expr::Else` |
| `"annot"` | `Annot` (L44) | Every `Annot` on `Decl::Annotated`, `Decl::UnitAnnot`, or `Expr::Annotated` |
| `"unit"` | `UnitItem* END` (L1) | Whole `.zed` compilation units |
| `"signature"` | `Arrow` / `Type` (L284–356) | Callable & item type signatures (explicit **or** LSP-inferred — see §6.5) |

**Deterministic `"auto"` Root Resolution (default when `kind` is omitted):**
1. If `signature` parameter is provided -> `"signature"`.
2. Else if top-level tokens (outside `()`, `[]`, `{}`) contain `;` or begin with statement-only keywords (`initial`, `while`, `until`, `break`, `return`, `emit`) or top-level binding/push/sink (`=`, `<-`, `=>` at depth 0) -> `"stmts"` if more than one item/trailing expr follows `;`, else `"stmt"`.
3. Else if tokens begin with decl-only keywords (`struct`, `type`, `interface`, `law`, `proof`, `import`, `local`) or callable header (`Name(...) [-> Type] (= | {)`, `Name.Name(...)`) -> `"decl"`.
4. Else if tokens begin with `else` -> `"else_arm"`.
5. Else if tokens consist solely of a single `@annot(...)` with no trailing expression/decl -> `"annot"`.
6. Else attempt `"expr"`; if that fails, attempt `"arm"` (for `Pat [where E] -> Body` where `Pat` is not a valid lambda parameter list, e.g., `#outOfBounds -> 0`), then `"pat"`, then `"type"`.
7. The resolved `query_kind` is always returned in the response envelope. Callers matching ambiguous single-token forms (such as `int`, which is both an `Expr::Name` and `Type::Name`) should pass `"kind"` explicitly.

### 6.3.2 Exhaustive Map of All 10 Grammatical Slot Host Categories Across `syntax.peg`

Every legal occurrence of a `MetaSlot` anywhere in Zed's 443-line grammar falls into **exactly one of 10 disjoint host categories**, implemented by 10 localized hooks in the pattern parser:

#### Category 1 — Expression Primary (`Primary`, `syntax.peg:198–236`)
- **Grammar sites:** Every expression operand, call/method receiver, call argument value, index expression, range endpoint, `if` condition & branch, `match` scrutinee & arm body, `else` base & arm body, `for` iterable & guard, `with` base & update RHS, `return`/`emit`/`push`/`bind`/`initial` RHS, `StringInterp` hole `${...}`, and spread operand `...$x` / `...?$x`.
- **Default `SlotKind`:** `expr`.
- **Accepted `SlotKind`s & AST filter predicates:**
  - `expr`: any `Expr` variant.
  - `ident` / `sym`: `Expr::Name(_)`.
  - `atom`: `Expr::Atom(_)`.
  - `lit`: `Expr::Int | Rat | Float | String | Bool`.
  - `int` / `float` / `rat` / `string` / `string_interp` / `bool`: matching exact literal variant.
  - `block`: `Expr::Block { .. }`.
  - `cmd`: future backtick command expression `` `cmd` `` (`design/06-05`).
- **Cardinality:** Single (except in optional expression positions — see Category 8 — or as an element of a sequence container — see Category 7).

#### Category 2 — Operator Position (`BinOp`, `ParBoolOp`, `UnaryOp`, `RangeKind`, `RefineCmpOp`, `InfixCall`, `OpFunction`)
- **Grammar sites:**
  - Binary expression: `$a ${op:cmp} $b`, `$a ${op:arith} $b`, `$a ${op:logic} $b`, `$a ${op:binop} $b`, `$a ${op:op} $b`.
  - Range expression: `$lo ${op:range_op} $hi`.
  - Infix call: `$a ${op:infix} $b` or `$a ~${name:ident}~ $b`.
  - Prefix unary: `${op:unop} $x`.
  - Operator-as-function: `(${op:binop})`, `(${op:cmp})`, `(${op:arith})`.
  - Type bracket refinement comparison: `${T:type}[${op:cmp} $n]` (`RefineCmpOp`).
- **Pratt Precedence & Lookahead Disambiguation Rule (CRITICAL):**
  - The Pratt infix loop treats a `MetaSlot` as an infix operator **if and only if** its explicit `SlotKind` is in `{op, binop, cmp, arith, logic, range_op, infix}`. An unconstrained `$x` after an expression is **never** treated as an infix operator (so `$a $b` remains a syntax error rather than misparsing!).
  - Precedence binding power matches Zed's exact precedence table: `logic` (`Or`/`And`), `cmp` (`Equality`/`Relation`), `range_op` (`Range`), `infix` (`Infix`), `arith` (`Additive`/`Multiplicative`), and `binop`/`op` (lowest binary precedence, above `else`; use parentheses `($a ${op:binop} $b)` when nesting).
- **Exact Operator Sets:**
  - `cmp`: `==`, `!=`, `<`, `<=`, `>`, `>=` (matches `Expr::Binary`, chained `EqChain`/`AscChain`/`DescChain` links, and `RefineCmpOp`).
  - `arith`: `+`, `-`, `*`, `/`, `div`, `mod`, `^`, `++`.
  - `logic`: `&&`, `||`, `&&&`, `|||` (matches `Expr::Binary` and `Expr::ParBool`).
  - `binop` / `op`: union of `cmp`, `arith`, `logic`, `in`, `not in`, `><`.
  - `unop`: `-`, `!`.
  - `range_op`: `..<`, `..=`, `..`.
  - `infix`: any `Expr::InfixCall { op, .. }` (span covers `~op~`; `~${name:ident}~` captures `op` without tildes).

#### Category 3 — Identifier, Member, Method, Facet, Path & Binder Position (`Name`, `Path`, `BindTarget`, `PushTarget`, `InitTarget`, `RemapBinder`)
- **Grammar sites:**
  - Callable & item headers: `${f:ident}(...)`, `${T:ident}.${m:method}(...)`, `struct ${S:ident}`, `type ${T:ident}`, `interface ${I:ident}`, `law ${L:ident}`, `proof ${P:ident}`, `loop ${t:ident}`.
  - Postfix accesses: `$r.${f:field}`, `$r?.${f:field}`, `$r.${m:method}($...args)`, `$r*.${m:method}($...args)`, `$r::${fc:facet}`, `with ${fc:facet}($...args)`, `without ${fc:facet}`.
  - Named labels & paths: `${k:ident}: $v` (`NamedArg`, `RecordField`, `FieldPat`, `SliceKey`, `TypeField`, `TypeArg`, `NamedTypeParam`, `ShapeDim`, `RemapOutLevel`, shell `with ${k:with_opt}: $v`), dotted `Path` (`import ${p:path}`, `import $a.${...mid:ident}.$z`, `CtorPat`, `TypeName`, `TypeApply`, `PushTarget`, `FieldUpdate` path).
  - Binders: `${b:bind} = $e;`, `.${b:bind} = $e;`, `initial ${b:ident} = $e;`, `for ${b:bind} in $xs`, `$xs as ${k:bind} -> ${v:bind} into ...`, `(${p:ident}: $T)`.
  - Sigil-prefixed names: `#${tag:ident}` (atom name), `@${name:ident}` (annotation name), `~${op:ident}~` (infix name).
- **Default `SlotKind`:** `ident` (or `bind` in binder positions where `_` is legal, `path` in `Path` positions, `method` in `.m(...)`/`*.m(...)`, `field` in `.f`/`?.f`, `facet` in `::f`/`with f`/`without f`).
- **Variadic paths:** `${...segs:ident}` inside a dotted `Path` (`import a.${...mid}.z` or `with { a.${...mid}.z = $v }`) matches `0..` intermediate path segments!

#### Category 4 — Pattern Position (`Pattern`, `ElsePat`, `InPattern`, `RemapInPattern`, `syntax.peg:134–137, 242–264`)
- **Grammar sites:** `MatchArm.pat`, `ElseArm.pat`, `AtomUnion`, `OrPat`, `TuplePat`, `ListPat`, `RecordPat`, `CtorPat`, `AtomPattern`, `FieldPat`.
- **Default `SlotKind`:** `pat`.
- **Accepted `SlotKind`s:**
  - `pat`: any `Pat` variant (`Wild`, `Name`, `Bool`, `Int`, `Rat`, `Float`, `String`, `Atom`, `Ctor`, `Tuple`, `List`, `Record`, `Or`, `Is`, `Range`).
  - `ident` / `sym`: `Pat::Name(_)` ONLY (does NOT match `_` or `#atom` — critical for identity-unwrap `match` detection!).
  - `bind`: `Pat::Name(_)` OR `Pat::Wild`.
  - `atom`: `Pat::Atom { .. }` (matches bare `#tag` or payload `#tag(...)`; use `${tag:atom}()` or `"has_payload": false` to require bare atom).
  - `lit` / `int` / `float` / `rat` / `string` / `bool`: literal pattern variants.
- **Note on `#_` and `_`:** Literal `#_` in a pattern matches Zed's `WildAtomPat` `#_` specifically; to match *any* atom pattern use `${tag:atom}`. Literal `_` matches `Pat::Wild` specifically; to match *any* pattern use `$_` or `${p:pat}`.

#### Category 5 — Type Position (`Type`, `TypeUnion`, `Arrow`, `Refinement`, `ShapeDim`, `syntax.peg:284–356`)
- **Grammar sites:** `Result` (`-> $T`), `Param`/`TypedBinding`/`Signature`/`StructField`/`InterfaceMember`/`FieldType`/`RecordType` (`: $T`), `TypeDecl` (`= $T;`), `IsTest` / `IsPat` (`is $T`), `TypeApply` (`Map($K, $V)`), `AtomApply` (`#err($P)`), `ArrayType` (`[$T; $D]`), `RankArrayType` (`[$T]`), `TupleType`, `Arrow` (`($...P) -> $R`), `TypeOr` (`$A | $...rest`), `TypeAnd`, `TypeDiff`, `TypeNot`, `TypeBounds` (`for $A in $B`), `TypeWhere`, `TypeFacet`, `BiMap` (`$K <-> $V`), `Refinement` (`int[${r:refine}]`).
- **Default `SlotKind`:** `type` (or `refine` inside `[...]`, `shape_dim` after `;` in `[T; ...]`, `type_field` inside `{...}`, `type_arg` inside `Path(...)`, `type_param` in `TypeParams`).
- **Accepted `SlotKind`s:** `type`, `ident`/`path` (`Type::Name`), `atom` (`Type::Atom` / `Type::AtomApply`), `lit` (`Type::Lit*`), `refine` (`BracketRefineItem`), `shape_dim` (`ShapeDim`), `type_field` (`TypeField`), `type_arg` (`TypeArg`), `type_param` (`TypeParamDecl`).
- **Union & Intersection Flattening:** `Type::Or` (`A | B | C`) and `Type::And` (`A & B & C`) are matched **order-insensitively and associatively** by default (`$ok | #outOfBounds` matches `#outOfBounds | int` AND `int | #empty | #outOfBounds` when combined with `$...other` -> `$ok | #outOfBounds | $...other`!).

#### Category 6 — Annotation Position (`Annot`, `AnnotExpr`, `UnitAnnot`, `syntax.peg:40–46, 169–171`)
- **Grammar sites:** Leading annotations on `Decl::Annotated`, `UnitItem`, `Item`, `Expr::Annotated`, `Decl::UnitAnnot`, and `AnnotArg`.
- **Forms:**
  - `${a:annot}` — matches one whole `@name` or `@name(...)` annotation.
  - `${...annots:annot}` — matches `0..` annotations (order-insensitive by default!).
  - `@${name:ident}` / `@${name:ident}(${...args})` — captures annotation name and arguments separately.
  - Literal `@sentinel $e` — matches specifically an `Expr::Annotated` carrying `@sentinel`!

#### Category 7 — All 22 Sequence / List Containers (Bounded & Unbounded Variadic Slots)
Every variadic slot (`$...x`, `${...x+}`, `${...x{m..=n}}`, `${...x{m}}`, etc.) is legal in **all 22 sequence containers of `syntax.peg`**, automatically inferring its element `SlotKind` from the enclosing production:

| # | Container | Default Order Mode | Default Element `SlotKind` |
| --- | --- | --- | --- |
| 1 | `Block` statements (`{ $...stmts }`) & `stmts` root | Ordered | `stmt` |
| 2 | `Unit` top-level items | Ordered | `decl` |
| 3 | `Call` / `MethodCall` / `MutMethodCall` / `FacetCall` / `Annot` arguments | Positional: Ordered; Named: Unordered | `arg` |
| 4 | `ArrayExpr` elements (`[ $...elems ]`) | Ordered | `expr` |
| 5 | `TupleExpr` elements (`( $...elems )`) | Ordered | `expr` |
| 6 | `Record` display fields (`{ $...fields }`) | Unordered | `rec_field` |
| 7 | `Display` Set elements & Map/BiMap entries (`{ $...entries }`) | Unordered | `entry` (`expr` or `k -> v` / `k <-> v`) |
| 8 | `With` field updates (`with { $...updates }`) | Unordered | `update` |
| 9 | `Match` arms (`match $s { $...arms }`) | Unordered | `arm` |
| 10 | `Else` arms (`else { $...arms }` or chained `else`) | Unordered | `else_arm` |
| 11 | `For` generators (`for $...gens { ... }`) | Ordered | `gen` |
| 12 | `Function` / `Method` / `Lambda` / `Law` / `Proof` parameters | Ordered | `param` |
| 13 | `Struct` fields & embedded laws | Unordered | `struct_field` |
| 14 | `Interface` members | Unordered | `iface_member` |
| 15 | `TestTable` cases (`test { $...cases }`) | Ordered | `test_case` |
| 16 | `Import` selective names (`import p.{ $...names };`) | Unordered | `ident` |
| 17 | Multi-target `Bind` / `Return` / `Initial` lists (`$...targets = $e;`) | Ordered | `bind` / `expr` |
| 18 | `IndexedDef` / `BoundaryItem` / `KeyedPush` index keys | Ordered | `index_key` |
| 19 | `ParBool` operands (`$a &&& $...rest`, `$a \|\|\| $...rest`) | Ordered | `expr` |
| 20 | `TuplePat` / `ListPat` / `OrPat` / `RecordPat` / `CtorPat` / `AtomPattern` elements | Tuple/List: Ordered; Or/Record/Ctor: Unordered | `pat` / `rec_field` |
| 21 | `TypeOr` / `TypeAnd` / `TupleType` / `RecordType` / `ArrowParams` / `TypeApply` / `TypeParams` / `BracketRefineItem` / `ShapeDim` | Or/And/Record/Refine: Unordered; Tuple/Arrow/Apply/Params/Shape: Ordered | `type` / `type_field` / `type_arg` / `type_param` / `refine` / `shape_dim` |
| 22 | `Remap` key binders & output levels; Shell `with` options (`with $...opts`) | Remap: Ordered; Shell `with`: Unordered | `bind` / `expr` / `with_opt` |

*(Any container's default ordering may be overridden with query-level `"ordered": true | false`.)*

**Polynomial Complexity Guarantee (No Catastrophic Backtracking):**
- **Ordered sequence matching** runs dynamic programming with a visited-state bitset `(pat_idx, ast_idx)` in **$O(P \cdot K)$** time (never exponential $2^K$, even with multiple adjacent variadic slots `$...a, $mid, $...b`!).
- **Unordered container matching** sorts pattern elements concrete-first (exact atoms/literals -> constrained slots -> unconstrained single slots -> variadic remainder), uses bounded bipartite matching with fail-closed `max_backtrack_steps` (default `4096`), and absorbs all remaining unmatched AST elements into at most one trailing variadic slot in $O(K)$.

#### Category 8 — All 15 Optional Grammar Clauses (`?` Quantifier)
A slot carrying `?` (`${g:expr?}`, `${ret:type?}`, `${else_b:expr?}`) is permitted in every optional grammatical clause of `syntax.peg`:
1. Callable return type (`-> ${ret:type?}`),
2. `MatchArm` guard (`where ${g:expr?}`),
3. `For` guard (`where ${g:expr?}`),
4. `If` else-branch (`else ${e:expr?}`),
5. `Loop` step variable (`loop ${t:ident?}`),
6. `Param` type (`: ${T:type?}`) & default (`= ${d:expr?}`),
7. `StructField` default (`= ${d:expr?}`),
8. `TypedBinding` / destructuring type annotation (`: ${T:type?}`),
9. `Remap` reducer (`>< ${r:expr?}`),
10. `Range` upper bound (`$lo..${hi:expr?}`),
11. `Import` alias (`as ${a:ident?}`) & pin (`@hash(${p:string?})`),
12. `Law` proof trailer (`proof ${p:block?}`),
13. `AtomPattern` payload (`#tag(${p:pat?})`),
14. `TypeWhere` (`where ${p:expr?}`) & `TypeBounds` (`for ${b:type?}`),
15. Leading optional annotation (`${a:annot?} $decl`).

When absent in the matched AST node, the symbol is still present in the match map with `"present": false`, `"span": ""`, and zero-width anchor coordinates (`line`/`col`/`char_offset`/`byte_offset`) at the exact insertion point.

#### Category 9 — Shell (`design/06-05`) & Collection-Literal Spread (`design/03-03`) Host Positions
The pattern grammar is strictly forward-compatible with all §9.3 and §9.5.5 syntax:
- Backtick commands: `` `${c:cmd}` `` and `` `${c:cmd}`[$...args] ``.
- Pipe chains: `$src | $stage | $sink` (distinguished from `TypeOr` `A | B` by root/expression context!).
- Explicit `with` options: `` `${c:cmd}` with ${k:with_opt}: $v `` and `` `${c:cmd}` with stderr: $policy ``.
- Rightward sink: `$expr => $target` and `$expr => ($out, $err)`.
- Spreads & literal control flow: `[...$xs]`, `[...?$xs]`, `[if $c then $e]`, `[for $x in $xs then $e]`.

#### Category 10 — Side-Table & Surface-Polarity Metadata
Attributes stored in `AstArena` side tables (`DotBindMeta`, `IfStyle`, `SortDir`, `ReducePolicy`, `SpecMetaTables`) are matched faithfully:
- `.x = e;` vs `x = e;`: leading `.` in the pattern requires dot-exposure; omitting `.` requires local unless `"dot_exposed": "any"` is set in `slots`.
- `if $c then $t else $f` vs `if $c { $t } else { $f }`: matches `IfStyle::ThenElse` vs `IfStyle::Block` specifically unless `"if_style": "any"` is set.
- `asc $k` / `desc $k`, `>< $op compensated|tree|unordered`: matched directly by surface keyword or wildcarded via slot constraints.

---

## 6.4 Per-Slot Constraints (`slots`) & Cross-Slot Relations (`where`)

### 6.4.1 Per-Slot Constraints (`slots` JSON Object, Keyed by `"$name"`)

Every unique named slot `"$name"` may specify additional structural or semantic predicates:

| Field | Type | Semantics |
| --- | --- | --- |
| `kind` | `string` | Refines/overrides `SlotKind` (must be compatible with host position). |
| `min` / `max` | `integer` | Cardinality bounds for variadic slots (alternative to inline `{m..=n}`). |
| `in` / `not_in` | `string[]` | Exact spelling allowlist / denylist (e.g., `["#notFound", "#outOfBounds"]`, `["<", "<="]`). |
| `regex` | `string` | Linear-time regex matched against the captured token/identifier/literal text. |
| `type` | `string` | Zed type-pattern string (e.g., `"Utf8String"`, `"Map($K, $V)"`, `"[_] \| #_"`). Triggers Phase-2 LSP typing. |
| `type_mode` | `string` | `"exact"` (default) \| `"subtype"` \| `"supertype"` \| `"overlaps"` \| `"disjoint"` \| `"assignable"`. |
| `has_annot` / `lacks_annot` | `string[]` | Requires or forbids named `@annotation`s directly attached to the captured node (e.g., `"lacks_annot": ["sentinel"]`). |
| `pure` | `boolean` | Requires expression/callable to be effect-pure (`true`) or impure (`false`). |
| `primed` | `boolean` | Requires identifier/binder to be primed `x'` (`true`) or unprimed (`false`). |
| `dot_exposed` | `boolean \| "any"` | Overrides default `.x` vs `x` polarity matching on bindings. |
| `if_style` | `"block" \| "then_else" \| "any"` | Overrides default `IfStyle` matching on `if` expressions. |
| `has_payload` | `boolean` | For `atom` slots: requires payload (`#err(x)`) or bare atom (`#notFound`). |

### 6.4.2 Cross-Slot Semantic & Structural Relations (`where` JSON Array)

Because all `$` symbols are unique, equality and relational constraints across distinct occurrences are expressed explicitly in `"where"`:

| Predicate | Arguments | Phase | Semantics |
| --- | --- | --- | --- |
| `same_symbol` / `not_same_symbol` | `["$a", "$b"]` | Phase 1 (AST) | Exact interned identifier/atom/field spelling equality (`SymId == SymId`). |
| `same_ast` / `not_same_ast` | `["$a", "$b"]` | Phase 1 (AST) | Trivia-insensitive structural AST subtree equality (`zed_syntax::ast_eq`). |
| `same_def` / `not_same_def` | `["$a", "$b"]` | Phase 2 (LSP) | Both slots resolve to the **exact same lexical definition (`DefId`)** — safe against variable shadowing! |
| `same_type` / `not_same_type` | `["$a", "$b"]` | Phase 2 (LSP) | Canonical resolved Zed types are equal. |
| `subtype` | `["$a", "$b"]` | Phase 2 (LSP) | `type($a) <: type($b)` (e.g., fallback sentinel is in-domain of success type). |
| `disjoint_type` | `["$a", "$b"]` | Phase 2 (LSP) | `type($a) ∩ type($b) == ∅` (e.g., disjoint domain-atom rewrite). |
| `overlaps_type` | `["$a", "$b"]` | Phase 2 (LSP) | `type($a) ∩ type($b) != ∅` (e.g., in-domain sentinel check). |
| `in_scope_of` | `["$use", "$bind"]` | Phase 2 (LSP) | `$use` is lexically nested inside the scope introduced by `$bind`. |

Every `$sym` referenced inside `slots` or `where` MUST exist in the compiled pattern (`E_PAT_UNKNOWN_SYMBOL`).

---

## 6.5 Whole-Codebase Type-Signature Matching (`kind: "signature"`)

Type-signature queries match declarations (`function`, `method`, `signature`, `struct_field`, `iface_member`, `type_alias`, `bind` — selectable via `decl_kinds`) using Zed's `Arrow` / `Type` grammar with unique `$` slots and bounded/unbounded variadic parameter or union lists:

- **Examples:**
  - `(${...pre}, Utf8String, ${...post}) -> ${ret:type} | #outOfBounds` — finds every function taking a `Utf8String` anywhere in its parameter list whose return union includes `#outOfBounds`.
  - `(${...params{1..=3}}) -> ${ok:type} | ${err:atom}` — 1–3 parameter fallible functions returning any atom error.
  - `(${t_in:type}) -> ${t_out:type}` with `where: [{"same_type": ["$t_in", "$t_out"]}]` — endomorphisms `T -> T`.
  - `Map(${k:type}, ${v:type}) -> ${r:type}` — matches both explicitly annotated signatures **and** inferred signatures via LSP incremental type checking (setting `"inferred": true` on inferred captures).
- **Signature `type_mode`:**
  - `"structural"` (default): structural type-tree match with order-insensitive `|` / `&` unions.
  - `"subtype"`: callable subtyping (contravariant parameters, covariant return — finds every callable assignable to the query signature).
  - `"union_contains"`: matches when the candidate return/item type contains all queried union arms.

---

## 6.6 Result Schema: JSON Map From `$symbol` to Rich Location & Semantic Record

Every entry in `"matches"` is a **JSON object mapping each unique introduced symbol key (`"$sym"`) — plus the reserved root key `"$match"` — directly to a `CaptureRecord`** (deterministic key order: `"$match"` first, followed by slots in pattern declaration order):

```json
{
  "query_kind": "expr",
  "files_scanned": 5853,
  "files_parsed": 412,
  "files_typechecked": 38,
  "total_matches": 1,
  "truncated": false,
  "matches": [
    {
      "$match": {
        "file": "zed/selfhost/codegen/wasm_wat_sourcemap.zed",
        "uri": "file:///abs/workspace/zed/selfhost/codegen/wasm_wat_sourcemap.zed",
        "line": 142,
        "col": 12,
        "end_line": 145,
        "end_col": 5,
        "char_offset": 4810,
        "end_char_offset": 4912,
        "byte_offset": 4810,
        "end_byte_offset": 4912,
        "lsp_range": {
          "start": { "line": 141, "character": 12 },
          "end":   { "line": 144, "character": 5 }
        },
        "span": "match s.byte_at(i) {\n        #outOfBounds -> 0,\n        v -> v,\n    }",
        "ast_kind": "Expr::Match",
        "inferred_type": "int[0..=255]",
        "enclosing_symbol": "sbyte",
        "file_hash": "blake3:..."
      },
      "$recv": {
        "file": "zed/selfhost/codegen/wasm_wat_sourcemap.zed",
        "uri": "file:///abs/workspace/zed/selfhost/codegen/wasm_wat_sourcemap.zed",
        "line": 142,
        "col": 18,
        "end_line": 142,
        "end_col": 19,
        "char_offset": 4816,
        "end_char_offset": 4817,
        "byte_offset": 4816,
        "end_byte_offset": 4817,
        "lsp_range": {
          "start": { "line": 141, "character": 18 },
          "end":   { "line": 141, "character": 19 }
        },
        "span": "s",
        "ast_kind": "Expr::Name",
        "inferred_type": "Utf8String",
        "def_location": {
          "file": "zed/selfhost/codegen/wasm_wat_sourcemap.zed",
          "uri": "file:///abs/workspace/zed/selfhost/codegen/wasm_wat_sourcemap.zed",
          "line": 141,
          "col": 6
        }
      },
      "$idx": { "...": "..." },
      "$tag": { "span": "#outOfBounds", "ast_kind": "Pat::Atom", "...": "..." },
      "$def": { "span": "0", "ast_kind": "Expr::Int", "inferred_type": "0", "...": "..." },
      "$p":   { "span": "v", "ast_kind": "Pat::Name", "...": "..." },
      "$b":   { "span": "v", "ast_kind": "Expr::Name", "...": "..." }
    }
  ]
}
```

### Normative `CaptureRecord` Field Definitions

| Field | Type | Presence | Definition & LSP/MCP Purpose |
| --- | --- | --- | --- |
| `file` | `string` | Always | Workspace-relative POSIX path (confined strictly inside MCP/LSP `--root`). |
| `line` | `integer` | Always | **1-based** line number of span start (matches `zedc` diagnostics & editor line numbers). |
| `col` | `integer` | Always | **0-based** Unicode scalar character index within `line`. |
| `char_offset` | `integer` | Always | **0-based** Unicode scalar character index from the beginning of the file (`0` = first scalar). |
| `span` | `string` | Always | Exact source text substring (`&src[byte_offset..end_byte_offset]`). |
| `end_line` | `integer` | Always | **1-based** line number of span end. |
| `end_col` | `integer` | Always | **0-based** Unicode scalar character index within `end_line` (exclusive). |
| `end_char_offset` | `integer` | Always | **0-based** Unicode scalar character index of span end (exclusive). |
| `byte_offset` | `integer` | Always | **0-based** UTF-8 byte start offset — plugs directly into `patch_apply`'s `edits[].start`. |
| `end_byte_offset` | `integer` | Always | **0-based** UTF-8 byte end offset — plugs directly into `patch_apply`'s `edits[].end`. |
| `uri` | `string` | Always | Canonical `file://...` URI for LSP `Location` / `WorkspaceEdit` interop. |
| `lsp_range` | `object` | Always | LSP 3.17 `{ start: { line, character }, end: { line, character } }` (**0-based** lines, **0-based UTF-16** code units) — plugs directly into `lsp_hover`, `lsp_definition`, `lsp_references`, `lsp_code_actions`, and editor highlighters. |
| `ast_kind` | `string` | Always | Exact AST node variant name (`"Expr::Match"`, `"Pat::Atom"`, `"BinOp::Lt"`, `"Decl::Function"`, etc.). |
| `enclosing_symbol` | `string?` | On `$match` | Name of the innermost enclosing function, method, struct, interface, law, or top-level binding. |
| `file_hash` | `string` | On `$match` | BLAKE3 hex digest of the file — plugs directly into `patch_apply`'s `expect_hash` with zero extra round-trips! |
| `inferred_type` | `string` | When typed | Canonical resolved Zed type string (emitted when Phase-2 typing ran or `include_types: true`). |
| `def_location` | `object` | When resolved | `{ file, uri, line, col }` of the bound symbol's definition (emitted when resolver ran or `include_defs: true`). |
| `present` | `boolean` | On `?` slots | `true` when optional clause matched; `false` when absent (`span: ""`, offsets at insertion anchor). |
| `matched_count` | `integer` | On variadic | Exact number of matched elements (`0`, `1`, `2`, ...). |
| `elements` | `CaptureRecord[]` | On variadic | Per-element `CaptureRecord` array in matched order; the outer variadic record spans first-start to last-end (or empty anchor span when `matched_count == 0`). |

---

## 6.7 Two-Phase $`O(N \log N)`$ Workspace Execution & Protocol Surfaces

### 6.7.1 Two-Phase Pipeline (`McpLspBridge` + `LspWorkspaceSession`)

1. **Phase 1 — Cached Lexical Pre-Filter + Iterative AST Match (`0` type-checking):**
   - Enumerates `.zed` files under the confined workspace root (skipping `.git/`, `build/`, `target/`, `node_modules/`, symlink escapes; default `max_files: 10000`, `max_matches: 1000`; honors unsaved in-memory LSP buffers!).
   - Rejects files missing ANY concrete required token/atom/keyword/method from the compiled `StructuralFingerprint` via single-pass byte scan before parsing.
   - Parses surviving files through `McpLspBridge`'s BLAKE3-keyed `AstArena` + `LineIndex` cache (precomputing newline byte & scalar prefix sums once per file in $O(L)$ so every `CaptureRecord` computes `(line, col, char_offset, lsp_range)` in $O(\log L)$ binary search!).
   - Runs a stackless iterative AST matcher (`Vec<MatchFrame>`, zero recursion) checking structural shape, `SlotKind`, `in`/`not_in`/`regex`, `has_annot`/`lacks_annot`, and Phase-1 `where` relations (`same_symbol`, `same_ast`).
2. **Phase 2 — Lazy Incremental LSP Resolution & Type Checking (Surviving Candidates Only):**
   - Triggered **only** when `kind == "signature"`, any slot carries `type` / `pure`, any `where` predicate uses `same_def` / `same_type` / `subtype` / `disjoint_type` / `overlaps_type` / `in_scope_of`, or the caller explicitly requests `include_types: true` / `include_defs: true`.
   - Calls `LspWorkspaceSession::apply_unit_edit` lazily on surviving candidate files only, preserving sub-second latency across 5,800+ files.

### 6.7.2 Protocol & CLI Surfaces

1. **LSP Custom Request (`zed/astSearch`):**
   - Advertised in `initialize.result.capabilities.experimental.zedAstSearch = { method: "zed/astSearch", signatureMatching: true, uniqueSymbols: true, maxDefaultFiles: 10000 }`.
   - Parameters: `{ pattern?, signature?, kind?, decl_kinds?, slots?, where?, ordered?, root?, globs?, files?, max_files?, max_matches?, include_types?, include_defs? }`.
   - Invalid patterns return JSON-RPC error `-32602` carrying structured diagnostic code (`E_PAT_DUPLICATE_SYMBOL`, `E_PAT_RESERVED_SYMBOL`, `E_PAT_UNBRACED_MODIFIER`, `E_PAT_UNKNOWN_SYMBOL`, `E_PAT_KIND_MISMATCH`, `E_PAT_VARIADIC_NOT_ALLOWED`, `E_PAT_SYNTAX`).
2. **MCP Tool (`lsp_ast_match`):**
   - Registered in `crates/zedc/src/mcp_schemas.rs` and dispatched through `McpLspBridge` directly to `zed/astSearch`, inheriting strict `--root` confinement and live unsaved-buffer awareness.
3. **CLI (`zedc query --ast-match` / `zedc query --sig-match`):**
   - Exposes the exact same engine for shell scripts, CI gates, and `zed_xtask` audits (`--kind`, `--slots-json`, `--where-json`, `--root`, `--glob`, `--max-matches`, `--include-types`, `--json`).

---

## 6.8 Worked Real-World Queries

1. **Find all verbose identity-unwrap `match` workarounds (`v -> v`) across a repo:**
   ```json
   {
     "pattern": "match $scrut { ${tag:atom} -> $def, ${p:ident} -> ${b:ident} }",
     "slots": { "$tag": { "in": ["#notFound", "#outOfBounds", "#empty", "#divByZero"] } },
     "where": [{ "same_symbol": ["$p", "$b"] }]
   }
   ```
2. **Find `Utf8String.byte_at` identity-unwrap sites (type-filtered!):**
   ```json
   {
     "pattern": "match $recv.byte_at($idx) { #outOfBounds -> $def, ${p:ident} -> ${b:ident} }",
     "slots": { "$recv": { "type": "Utf8String" } },
     "where": [{ "same_symbol": ["$p", "$b"] }]
   }
   ```
3. **Find Perceus `RC=2` `.set` CoW fallback traps:**
   ```json
   {
     "pattern": "$recv.set($idx, $val) else #outOfBounds -> $fallback",
     "where": [{ "same_ast": ["$recv", "$fallback"] }]
   }
   ```
4. **Find unannotated in-domain sentinel `else` arms (missing `@sentinel`):**
   ```json
   {
     "pattern": "$expr else ${tag:atom} -> $val",
     "slots": { "$val": { "lacks_annot": ["sentinel"] } },
     "where": [{ "overlaps_type": ["$val", "$expr"] }]
   }
   ```
5. **Find shell pipe commands configuring a `with` option (zero `:` conflict!):**
   ```json
   {
     "pattern": "`${cmd:cmd}`[$...args] with ${opt:with_opt}: $val | $next"
   }
   ```
6. **Find all 1–3 parameter functions taking a `Utf8String` and returning `#outOfBounds`:**
   ```json
   {
     "kind": "signature",
     "signature": "(${...pre}, Utf8String, ${...post}) -> ${ok:type} | #outOfBounds",
     "slots": { "$pre": { "max": 2 }, "$post": { "max": 2 } }
   }
   ```
