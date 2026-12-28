# Changelog

## 0.9.0

- Synchronized `editors/textmate/package.json` version with `zed/selfhost/zedc/version_info.zed` (`ZED_TOOL_VERSION`), added `zedc-cross` to metadata, keywords, and `#!` `firstLine` shebang detection alongside `zedc`, `zedi`, and `zedsh`.
- Expanded `zed.tmLanguage.json` syntax highlighting for `@dense`, `@unboxed`, explicit dotted loop state (`.acc` / `.acc'`), `><` reductions, and Hurwitz algebra types (`Complex` / `Quat` / `Oct` and `complex` / `quat` / `oct`), synced byte-identically with `zed/tooling/vscode_ext/`.

## 0.0.1

- Aligned `editors/textmate/package.json` to `0.0.1` under publisher `zedpl` with `https://zedpl.org/` homepage, `https://github.com/ZedPL/zedc` repository/issues URLs, `npm test` script, and `firstLine` shebang detection for `zedc`, `zedi`, and `zedsh`.
- Synced `zed.tmLanguage.json` and `language-configuration.json` with latest Zed syntax: dedicated `@sentinel` annotation scope (single-ended & double-ended forms), `with prop: val` shell/option syntax, backtick shell commands (`` `cmd` ``), `|>` pipe operator, `${var:kind}` / `$var:kind` / `$...xs` AST structural search slots, `else #atom -> ...`, `is #atom(...)`, `loop` / `initial` / `while`, `test { ... }`, and `//!` / `///` ZedDoc comments, while preserving the exact 36 reserved Zed keywords.
- Added `snippets/zed.json` covering `@sentinel`, disjoint domain-atom rewrites, `is #atom(...)`, generational `loop` / `initial` / `while`, inline `test { ... }`, `with prop: val` shell pipelines, ZedDoc comments, and AST structural search patterns.
- Expanded `verify_grammar.mjs` with static Oniguruma/keyword/scope safety checks, manifest/snippet checks, and tokenization tests for all new constructs.
- Documented the full `zedpl` toolchain (`zedc` compiler/LSP/MCP, `zedi` "Jedi" interpreter/JIT/REPL, `zedsh` shell, `query --ast-match`, RP-DAG incremental file watching, and `proof --audit` / `cache` / `opt-audit`) in `README.md`.
