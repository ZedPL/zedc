# Zed TextMate Grammar & Editor Package

Official GitHub-Linguist-compliant TextMate grammar, language configuration,
and snippet package (`zedpl.zed-language`) for the
[Zed programming language](https://github.com/ZedPL/zedc) (`*.zed`, `*.znb`,
`*.zmd`, `scopeName: "source.zed"`).

- **Website & Interactive Playground:** <https://zedpl.org/>
- **Compiler Repository & Spec:** <https://github.com/ZedPL/zedc>

## Files

- `zed.tmLanguage.json` — Oniguruma-compatible TextMate grammar synchronized
  with `zed/grammar/lexical.peg`, `zed/grammar/syntax.peg`,
  `design/02-lexical-and-syntax/01-lexical-structure.md`,
  `design/02-lexical-and-syntax/02-grammar-and-surface.md`,
  `design/03-core-calculus-and-semantics/05-default-local-and-dot-exposed-blocks.md`,
  `design/06-tooling-and-architecture/05-zed-executor-zedsh-and-shell-semantics.md`,
  and `design/06-tooling-and-architecture/06-ast-pattern-and-type-signature-matching.md`.
- `language-configuration.json` — Comment delimiters, bracket matching,
  auto-closing/surrounding pairs (including planned backtick shell commands `` `...` `` — not yet accepted by the compiler lexer/parser),
  folding markers, indentation rules, and a `wordPattern` supporting trailing
  generation primes (`x'`), atoms (`#ok`), annotations (`@sentinel`), and
  AST structural search metavariables (`$var`).
- `snippets/zed.json` — Editor snippets for single/double-ended `@sentinel`,
  disjoint `else #atom -> #domainAtom`, `is #atom(...)`, generational `loop` /
  `initial` / `while`, inline `test { ... }`, `with prop: val` shell pipelines,
  `//!` / `///` ZedDoc comments, and `${var:kind}` / `$var:kind` AST search slots.
- `package.json` — VS Code grammar/snippet contribution manifest (
  `publisher: "zedpl"`, `firstLine` shebang detection for `zedc`, `zedi`, and
  `zedsh`; also required for GitHub Linguist grammar validation).
- `verify_grammar.mjs` — Zero-dependency Node.js TextMate state-stack tokenizer,
  Oniguruma safety checker, and `zed/corpus/` verification suite (`npm test`).

## ZedPL Toolchain & Editor Integration

The official `zedpl` toolchain ships **four genuinely separate standalone `main` binaries** — each with its own minimal CLI option set, partial-evaluation/tree-shaken dependency closure, and bundled **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `zed_start.o`, zero C shims, zero `libc`):

- **`zedc`** (`host_main.zed`, plus `zedc.wasm`) — Self-contained statically-linked host-only compiler (no `--target`, `--backend-dir`, or `--list-backends` flags), 110-column canonical formatter (`zedc fmt`),
  LSP server (`zedc lsp`, including RP-DAG incremental file watching with `.zedi`
  interface-hash early cutoff, `zed/astSearch`, `zed/reflowComment`,
  `zed/watchProbes`, `zed/livePatch`, and `zed/fastDevLink`), MCP `2024-11-05`
  server (`zedc mcp`, 20 tools including 13 `lsp_*` semantic tools plus
  `resources/*` & `prompts/*`), typed AST structural search
  (`zedc query --ast-match` / `--sig-match`), transitive proof witness auditing
  (`zedc proof --audit` & `zedc kernel-gate`), global bounded-LRU build cache
  inspection (`zedc cache`), and optimizer fallback auditing
  (`zedc opt-audit` / `opt-ledger`).
- **`zedc-cross`** (`cross_main.zed`, plus `zedc-cross.wasm`) — Multi-target
  `ZABI v1` dynamic cross-compiler owning `--target`, `--list-backends`,
  `--backend-dir`, `--part`, `--emit=bit|fasm|sv`, `--standalone`, and `--wasi`,
  dynamically loading `12` orthogonal `ZABI v1` plugins (`8` `libzed_be_*` +
  `4` `libzed_os_*`) from `<prefix>/lib[64]/zed/backends/` with zero
  `LD_LIBRARY_PATH` (never `bin/lib/`).
- **`zedi` ("Jedi")** (`zedi_main.zed`) — Standalone interpreter, JIT script
  runner, and syntax-highlighted multi-line interactive REPL (`zedi`,
  `zedi -e '<expr>'`, `zedi [--interp] script.zed`, zero compiler backends/LSP/MCP).
- **`zedsh`** (`zedsh_main.zed`) — Standalone interactive and scripting
  Zed-syntax shell (`zedsh`, `zedsh -c '<code...>'`, `#!/usr/bin/env zedsh`,
  `/etc/shells`-compatible, zero compiler backends/LSP/MCP) featuring planned backtick
  commands (not yet accepted by the compiler lexer/parser), `with prop: val` options, and single-stream `|` pipelines.

### VS Code

Copy or symlink `editors/textmate` into your VS Code extensions directory
(`~/.vscode/extensions/zed-language`) and reload the window, or package
it directly with `vsce package`.

For full `zedc lsp` diagnostics, hover, go-to-definition, completion,
formatting, AST structural search (`zedc query --ast-match`), RP-DAG file
watching, `zedc proof --audit` / `zedc cache` / `zedc opt-audit` tooling,
pure watch probes (`//>`), visual DAG margin, and reactive `.znb` sketchbook
notebooks, install the full official VS Code extension
`zedpl.zed-language-server` (`zed/tooling/vscode_ext/`), which shares this
exact `zed.tmLanguage.json` grammar and `language-configuration.json`.

### Shiki (Web / Docs)

Load `zed.tmLanguage.json` directly as a custom language grammar:

```js
import { createHighlighter } from "shiki";
import zedGrammar from "./zed.tmLanguage.json" with { type: "json" };

const highlighter = await createHighlighter({
  themes: ["github-dark"],
  langs: [zedGrammar],
});
```

### Sublime Text / TextMate

Install `zed.tmLanguage.json` into your TextMate bundle (`Syntaxes/`) or
convert via Sublime's TextMate grammar importer; all regular expressions are
strictly Oniguruma-compatible with fixed-length lookbehinds and linear runtime.

### GitHub Linguist Readiness

The package adheres to GitHub Linguist's grammar guidelines:

- `scopeName: "source.zed"`, `name: "Zed"`, `fileTypes: ["zed", "znb", "zmd"]`
- Valid `package.json` grammar contribution manifest referencing
  `./zed.tmLanguage.json` and `./language-configuration.json`
- Strictly Oniguruma-compatible regular expressions (no PCRE/Python extensions,
  fixed-length lookbehinds only, no nested-quantifier backtracking)
- Ready for upstream `github-linguist/linguist` submission once the 200 public
  repository threshold is met.

## Scope Taxonomy Overview

| Construct | Example | Scope |
|---|---|---|
| Doc / watch / line / nested block comments | `///`, `//!`, `//>`, `//`, `/* /* */ */` | `comment.line.documentation.zed`, `comment.line.watch-probe.zed`, `comment.line.double-slash.zed`, `comment.block.zed` |
| Single / triple strings, backtick shell commands *(planned)* & escapes | `"a\n\u{202E}"`, `"""..."""`, `` `grep`["-n", "${p}"] `` | `string.quoted.{double,triple}.zed`, `string.interpolated.shell.zed`, `constant.character.escape.*`, `invalid.illegal.escape.zed`, `meta.interpolation.zed` |
| Numbers | `0xFF`, `0o75`, `0b10`, `0.1r`, `1.0f64`, `1_000` | `constant.numeric.{integer.*,rational,float}.zed` |
| Atoms, `@sentinel`, `@dense`, `@unboxed` & annotations | `#ok`, `#_`, `else #outOfBounds -> @sentinel -1`, `@dense`, `@unboxed`, `@borrowed`, `@intrinsic`, `@cryptosafe` | `constant.other.symbol.atom.*`, `storage.modifier.annotation.{sentinel,dense,unboxed}.zed`, `storage.modifier.annotation.zed`, `entity.name.tag.annotation.zed` |
| AST structural search slots | `${tag:atom}`, `${opt:with_opt}`, `$lhs:expr`, `$...xs` | `variable.other.ast-slot.zed`, `variable.other.metavariable.zed`, `support.type.ast-slot-kind.zed` |
| Reserved keywords (36) | `if`, `else`, `match`, `loop`, `initial`, `while`, `test`, `is`, `struct`, `local`, `div`, `mod`, `true` | `keyword.control.*`, `keyword.declaration.*`, `keyword.operator.word.zed`, `keyword.other.zed`, `storage.modifier.zed`, `constant.language.boolean.zed`, `variable.language.this.zed` |
| Position-sensitive words & `with prop: val` | `if c then a else b`, `where`, `with carryForward`, `with cwd: "/tmp"`, `>< (+) tree`, `grammar { bytes(0x5A) a sep "," }` | Context-scoped keywords, `variable.parameter.property.zed`, and binary grammar `bytes(...)` without clobbering `outer.then(inner)` or `xs.where(p)` |
| Dot-exposed bindings & loop fields | `.x = e;`, `.x: T = e;`, `.(a, b) = e;`, `.{ a } = e;`, `initial .acc = 0;`, `while .acc < n;`, `.acc' = .acc + 1;`, `.out*.push(v);` | `punctuation.accessor.expose.zed`, `variable.other.exposed.zed`, `punctuation.accessor.prime.zed` |
| Primed state variables | `x'`, `.acc'`, `pos'.x` | `variable.other.primed.zed`, `variable.other.exposed.zed`, `punctuation.accessor.prime.zed` |
| Infix calls & meta-reads | `a ~plus~ b`, `xs::len`, `main::files` | `entity.name.function.infix.zed`, `support.variable.property.meta.zed` |
| Operators | `<->`, `<-`, `><`, `\|>`, `*.`, `?.`, `&&&`, `\|\|\|`, `..<`, `..=`, `..`, `->`, `->?`, `\`, `?`, `_` | `keyword.operator.*.zed`, `constant.language.{hole,wildcard}.zed` |
| Types, Hurwitz algebras & type variables | `int`, `f64`, `f4`, `Complex(f64)`, `Quat(f32)`, `Oct(f64)`, `complex(f64)`, `quat(f32)`, `oct(f64)`, `Utf8String`, `Point`, `T`, `T1` | `support.type.{primitive,builtin}.zed`, `support.type.algebra.hurwitz.zed`, `entity.name.type.zed`, `entity.name.type.parameter.zed` |
| Declarations, calls & labels | `struct Point`, `law assoc`, `proof lemma`, `test { 1 -> 2 }`, `Point.origin`, `f(x)`, `label:`, `pl:` | `entity.name.type.*`, `entity.name.function.*`, `variable.parameter.label.zed` |

## Verification

Run the automated zero-dependency Node.js grammar, Oniguruma safety, corpus tokenization, VS Code parity, and linear scaling verification suite:

```bash
npm --prefix editors/textmate test
node editors/textmate/verify_grammar.mjs
```
