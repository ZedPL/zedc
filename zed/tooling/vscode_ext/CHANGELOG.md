# Changelog

## 0.9.0

- Synchronized `zed/tooling/vscode_ext/package.json` version with `zed/selfhost/zedc/version_info.zed` (`ZED_TOOL_VERSION`) and `editors/textmate/package.json`, added `zedc-cross` to metadata, keywords, and `#!` `firstLine` shebang detection alongside `zedc`, `zedi`, and `zedsh`.
- Synced TextMate grammar (`syntaxes/zed.tmLanguage.json`) byte-identically with `editors/textmate/zed.tmLanguage.json`, covering `@dense`, `@unboxed`, dotted loop state (`.acc` / `.acc'`), `><` reductions, and Hurwitz algebra types (`Complex` / `Quat` / `Oct` and `complex` / `quat` / `oct`).

## 0.0.1

- Aligned extension version to `0.0.1` under publisher `zedpl` (`zedpl.zed-language-server`, <https://zedpl.org/>, <https://github.com/ZedPL/zedc>), extending `firstLine` shebang detection to `zedc`, `zedi` ("Jedi" interpreter/JIT/REPL), `zedsh` (Zed shell), and `zed`.
- Synced TextMate grammar (`source.zed`), `language-configuration.json`, and `snippets/zed.json` byte-identically with `editors/textmate/`: dedicated `@sentinel` scope (single-ended & double-ended forms), `else #atom -> #domainAtom`, `is #atom(...)`, `with prop: val` pipe/option syntax, backtick shell commands, `|>` pipe operator, `$var:kind` / `${var:kind}` / `$...xs` AST match slots, `//!` & `///` ZedDoc comments, `#atom` symbols, `::` / `.` module paths, and exact 36 reserved keywords (`local`, no stray `pub`).
- Expanded `zedc lsp` & `zedc mcp` client capabilities and custom RPC/notification support: `zed/astSearch`, `zed/watchProbes`, `zed/livePatch`, `zed/liveStatus`, `zed/fastDevLink`, `textDocument/didSave`, and RP-DAG package file watcher notifications (`workspace/didChangeWatchedFiles`, `zed/rpDagChanged`).
- Added Command Palette actions for `zedc query --ast-match`, `zedc proof --audit` (`zedc proof check`), `zedc cache`, and `zedc opt-audit` (`zed.opt.audit`) alongside visual DAG margin, pure watch probes (`//>`), live document sync, and reactive `.znb` sketchbook notebooks.
