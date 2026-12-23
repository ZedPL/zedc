# Zed Programming Language for Visual Studio Code

Official language support and `zedc lsp` client (`zedpl.zed-language-server`, v0.0.1) for the [Zed programming language](https://github.com/ZedPL/zedc).

- **Live Documentation & Interactive Playground:** <https://zedpl.org/>
- **Source Repository & Spec:** <https://github.com/ZedPL/zedc>

## Features

- **Full Language Server (`zedc lsp`):** Live push/pull diagnostics, hover types & docs, go-to-definition, type-directed completion, canonical 110-column formatting (`zedc fmt`), Markdown-aware live comment reflow (`zed/reflowComment`), structural AST search (`zed/astSearch`), live watch probes (`zed/watchProbes`), optional live patching (`zed/livePatch` / `zed/liveStatus`), fast dev linking (`zed/fastDevLink`), and RP-DAG package file watcher notifications (`workspace/didChangeWatchedFiles`, `zed/rpDagChanged`).
- **Syntax Highlighting & Editing:** Official TextMate grammar (`source.zed`) and language configuration for `.zed`, `.znb`, and `.zmd` files, covering `@sentinel` and other `@annotations`, `else #atom -> #domainAtom` failure routing, `with prop: val` pipe/option syntax and backtick shell commands, `$var:kind` / `${var:kind}` AST match slots, `local` / `pub` modifiers, `//!` & `///` ZedDoc comments, `#atom` symbols, `::` / `.` module and meta paths, primed state `x'`, and `//>` pure watch probes.
- **Structural AST Search, Proof Audit & Cache Tooling:** Run `zedc query --ast-match`, `zedc proof --audit` (`zedc proof check`), and `zedc cache` directly from the VS Code Command Palette across Zed packages.
- **Visual DAG Margin:** Inspect dataflow dependencies and fold buffers to a selected dependency cone.
- **Pure Watch Probes (`//>`):** Inline live expression evaluation with one-click promotion to inline `test` rows.
- **Reactive Sketchbook Notebooks (`.znb`):** Topological incremental notebook cells with early-cutoff propagation and SVG DAG visualization.

## Requirements

Install `zedc` on your `PATH`, or point `zed.lsp.path` to your `zedc` binary in VS Code Settings:

```json
{
  "zed.lsp.path": "/path/to/zedc",
  "zed.commentReflow.enable": true,
  "zed.commentReflow.maxWidth": 110,
  "zed.lsp.livePatch": false,
  "zed.rpDag.watchFiles": true
}
```

## Commands

- `Zed: Open Reactive Sketchbook`
- `Zed: Toggle Visual DAG Margin`
- `Zed: Fold Buffer to Selected Dependency Cone`
- `Zed: Synchronize Live Document Outputs`
- `Zed: Promote Watch Probe to Inline Test Row`
- `Zed: Reflow Comment Paragraph`
- `Zed: Search AST Pattern (zedc query --ast-match)`
- `Zed: Audit Proof Witness (zedc proof --audit)`
- `Zed: Inspect Package Build Cache (zedc cache)`
