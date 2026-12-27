# Zed Programming Language for Visual Studio Code

Official language support, TextMate syntax grammar, snippets, and `zedc lsp` / `zedc mcp` client (`zedpl.zed-language-server`) for the [Zed programming language](https://github.com/ZedPL/zedc).

- **Live Documentation & Interactive Playground:** <https://zedpl.org/>
- **Source Repository & Spec:** <https://github.com/ZedPL/zedc>

## ZedPL Toolchain

The official `zedpl` toolchain ships four standalone binaries detected automatically via `.zed` / `.znb` / `.zmd` extensions and `#!` shebang lines (`zedc`, `zedc-cross`, `zedi`, `zedsh`, `zed`):

- **`zedc` (Host-Only Static Compiler, LSP & MCP):** Self-hosted host-target compiler, 110-column canonical formatter (`zedc fmt`), Language Server (`zedc lsp`), Model Context Protocol `2024-11-05` server (`zedc mcp`, 20 tools including 13 `lsp_*` semantic tools plus `resources/*` and `prompts/*`), structural AST search (`zedc query --ast-match`), proof witness auditing (`zedc proof --audit`), build cache inspection (`zedc cache`), and optimizer fallback ledger auditing (`zedc opt-audit`).
- **`zedc-cross` (Multi-Target `ZABI v1` Cross-Compiler):** Dynamically loads orthogonal `libzed_be_*` × `libzed_os_*` backend plugins from `<prefix>/lib[64]/zed/backends/` (zero `LD_LIBRARY_PATH`), targeting `x86_64`, `aarch64`, `riscv64`, `wasm32`, GPU PTX/SPIR-V, and direct Kintex-7 `.bit` synthesis.
- **`zedi` ("Jedi" Interpreter, JIT & REPL):** Standalone interpreter, JIT script runner, and interactive REPL (`zedi`, `zedi -e '<expr>'`, `zedi [--interp] script.zed`, `#!/usr/bin/env zedi`).
- **`zedsh` (Zed Shell):** Interactive and scripting Zed-syntax shell (`zedsh`, `zedsh -c '<code...>'`, `#!/usr/bin/env zedsh`, `/etc/shells`-compatible) featuring backtick commands, `with prop: val` options, and single-stream `|` pipelines.

## Features

- **Full Language Server (`zedc lsp`) & MCP (`zedc mcp`):** Live push/pull diagnostics, hover types & docs, go-to-definition, type-directed completion, canonical 110-column formatting (`zedc fmt`), Markdown-aware live comment reflow (`zed/reflowComment`), structural AST search (`zed/astSearch`), live watch probes (`zed/watchProbes`), optional live patching (`zed/livePatch` / `zed/liveStatus`), fast dev linking (`zed/fastDevLink`), and `ZedMcpClient` for `zedc mcp` tool/resource integration.
- **RP-DAG Incremental File Watcher:** Watches Zed package files (`**/*.{zed,znb,zmd,manifest,pins,proof}`) and emits `workspace/didChangeWatchedFiles` and `zed/rpDagChanged` notifications so `zedc lsp` can perform incremental `.zedi` interface-hash early-cutoff recomputation across workspace packages.
- **Syntax Highlighting, Language Config & Snippets:** Byte-identical TextMate grammar (`source.zed`), `language-configuration.json`, and `snippets/zed.json` synchronized with `editors/textmate/` for `.zed`, `.znb`, and `.zmd` files (plus `zedc`, `zedi`, and `zedsh` shebangs), covering `@sentinel` (single-ended and double-ended forms), `@dense`, `@unboxed`, and other `@annotations`, `else #atom -> #domainAtom` failure routing, `is #atom(...)`, `with prop: val` pipe/option syntax and backtick shell commands, `|>` pipelines, `$var:kind` / `${var:kind}` / `$...xs` AST match slots, `local` visibility modifier, `//!` & `///` ZedDoc comments, `#atom` symbols, `::` / `.` module and meta paths, explicit dot-exposed loop fields `.acc` / `.acc'` and primed state `x'`, and `//>` pure watch probes.
- **Structural AST Search, Proof Audit, Cache & Optimizer Audit Tooling:** Run `zedc query --ast-match`, `zedc proof --audit` (`zedc proof check`), `zedc cache`, and `zedc opt-audit` directly from the VS Code Command Palette across Zed packages.
- **Visual DAG Margin:** Inspect dataflow dependencies and fold buffers to a selected dependency cone.
- **Pure Watch Probes (`//>`):** Inline live expression evaluation with one-click promotion to inline `test` rows.
- **Reactive Sketchbook Notebooks (`.znb`):** Topological incremental notebook cells with early-cutoff propagation and SVG DAG visualization.

## Requirements

Install `zedc` (alongside `zedi` and `zedsh`) on your `PATH`, or point `zed.lsp.path` to your `zedc` binary in VS Code Settings:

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
- `Zed: Audit Optimizer Fallback Ledger (zedc opt-audit)`
