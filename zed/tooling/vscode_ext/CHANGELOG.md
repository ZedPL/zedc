# Changelog

## 0.0.1

- Aligned extension version to `0.0.1` under publisher `zedpl` (`zedpl.zed-language-server`, <https://zedpl.org/>, <https://github.com/ZedPL/zedc>).
- Synced TextMate grammar (`source.zed`) with latest Zed syntax: `@sentinel`, `else #atom -> #domainAtom`, `with prop: val` pipe/option syntax, backtick shell commands, `|>` pipe operator, `$var:kind` / `${var:kind}` AST match slots, `local` / `pub` modifiers, `//!` & `///` ZedDoc comments, `#atom` symbols, and `::` / `.` module paths.
- Expanded `zedc lsp` client capabilities and custom RPC/notification support: `zed/astSearch`, `zed/watchProbes`, `zed/livePatch`, `zed/liveStatus`, `zed/fastDevLink`, `textDocument/didSave`, and RP-DAG package file watcher notifications (`workspace/didChangeWatchedFiles`, `zed/rpDagChanged`).
- Added Command Palette actions for `zedc query --ast-match`, `zedc proof --audit` (`zedc proof check`), and `zedc cache` alongside visual DAG margin, pure watch probes (`//>`), live document sync, and reactive `.znb` sketchbook notebooks.
