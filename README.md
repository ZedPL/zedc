<p align="center">
  <img src="docs/assets/banner.svg" alt="Zed programming language" width="420">
</p>

<p align="center">
  <strong>Deterministic, race-free, pause-free dataflow systems &amp; numerical programming</strong><br>
  <a href="https://github.com/ZedPL/zedc/wiki">Wiki</a> ·
  <a href="https://github.com/ZedPL/zedc/wiki/Features">Features</a> ·
  <a href="https://github.com/ZedPL/zedc/wiki/Command-Line-Options">Command-Line Options</a> ·
  <a href="https://github.com/ZedPL/zedc/wiki/Zedi-and-Zedsh"><code>zedi</code> &amp; <code>zedsh</code></a> ·
  <a href="INSTALL.md">Install</a> ·
  <a href="https://zedpl.org/">Playground &amp; Lessons</a> ·
  <a href="https://zedpl.org/benchmarks.html">Benchmarks</a> ·
  <a href="design/README.md">Language Spec</a> ·
  <a href="design/ZED_AUTHORING_PROMPT.md">Authoring Prompt</a> ·
  <a href="CHANGELOG.md">Changelog</a> ·
  <a href="https://github.com/ZedPL/zedc/releases">Releases</a>
</p>

---

# Zed Compiler & Runtime

**Zed** is a general-purpose dataflow programming language built on a single foundational premise: **removing the ability to read the "current" value of a mutable place turns every program's source text into an explicit, acyclic value-dependency directed acyclic graph (DAG)**.

From that single premise follow automatic multicore and GPU parallelization, zero data races, exact pause-free Perceus reference counting with `RC == 1` in-place reuse and zero-RAM register streaming, bit-identical deterministic parallel reductions (`1-core == N-core`), set-theoretic failure-as-data typing (`T | #atom` with single-`else` multi-arm recovery), compile-time partial-evaluation staging (`mix`, specializing interpreters into compilers via Futamura projections), and spreadsheet-style reactive incrementality.

- **New to Zed?** Start with the **[Zed Wiki](https://github.com/ZedPL/zedc/wiki)**, browse the full **[Features](https://github.com/ZedPL/zedc/wiki/Features)** catalog, read **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)**, or try live lessons in your browser at **[zedpl.org](https://zedpl.org/)**.
- **Looking for flags & subcommands?** See **[Command-Line Options](https://github.com/ZedPL/zedc/wiki/Command-Line-Options)** in the Wiki (or [`docs/CLI_REFERENCE.md`](docs/CLI_REFERENCE.md)).

---

## The Zed Toolchain (`zedc`, `zedc-cross`, `zedi`, `zedsh`)

Installing `zedpl` gives you **four genuinely separate standalone `main` binaries** — each with its own minimal CLI option set and compile-time partial-evaluation/tree-shaken dependency closure (`zedc` host-only static compiler, `zedc-cross` `ZABI v1` dynamic cross-compiler, `zedi` standalone interpreter/JIT/REPL, and `zedsh` standalone shell; see [Command-Line Options](https://github.com/ZedPL/zedc/wiki/Command-Line-Options) and the [`zedi` & `zedsh` Scripting & Shell Guide](https://github.com/ZedPL/zedc/wiki/Zedi-and-Zedsh) with 12 Bash-to-Zed examples):

| Binary | What It Is | Typical Usage |
| --- | --- | --- |
| **`zedc`** | **Self-Contained Host-Only Static Compiler, Verifier, Formatter, Test/Benchmark Runner, LSP & MCP Server (`host_main.zed`).** Fast pure-Zed host-target native compiler with **zero runtime shared-library dependencies, zero foreign backends, zero LLVM, zero Cargo/Rust, zero C++, zero Xcode, and zero Windows SDK** (delivering tiny build times and standalone `< 1 MB` stripped executables); defines its own host-only CLI option set (no `--target`, `--backend-dir`, or `--list-backends` — passing `--target` is simply an unrecognized option, usage exit code `2`), runs static domain/failure/unit/taint/`@cryptosafe` verification, unit & hardware performance-counter (PMU) scaling tests, 110-column canonical formatting, checked documentation, and serves both the IDE Language Server Protocol (`zedc lsp`) and the 20-tool AI agent Model Context Protocol server (`zedc mcp`). | `zedc build app.zed -o app`<br>`zedc check --deny-warnings app.zed`<br>`zedc test app.zed` · `zedc fmt app.zed`<br>`zedc lsp` · `zedc mcp install` |
| **`zedc-cross`** | **Multi-Target `ZABI v1` Dynamic Cross-Compiler (`cross_main.zed`).** Owns the cross-target CLI option set (`--target`, `--list-backends`, `--backend-dir`, `--part`, `--emit=bit\|fasm\|sv`, `--standalone`, `--wasi`) and loads orthogonal **`ZABI v1`** dynamic libraries (`libzed_be_<isa>` × `libzed_os_<os>`, with strict default-hidden C isolation, shared `ZedRtContextV1` Perceus RC conservation, and W^X Zed-RELRO `.zed_got` locking) automatically from sibling non-`bin/lib` paths (`~/.local/lib/zed/backends/`, `/usr/lib/zed/backends/`, `/usr/lib64/zed/backends/`) with **zero `LD_LIBRARY_PATH`** — targeting all 6 native OS × CPU-architecture pairs (`{linux, macos, windows} × {x86_64, aarch64}`) + `riscv64-linux` + WebAssembly (`wasm32-wasip1` & standalone) + CUDA PTX / SPIR-V GPUs + bare-metal MCUs + **native pure-Zed Xilinx Kintex-7 FPGA direct `.bit` bitstreams (`--target=kintex7 --part=xc7k70t`)**. Also ships as portable WebAssembly (`zedc.wasm` compiling unconditionally to WASM32 + `zedc-cross.wasm` + `libzed_{be,os}_*.wasm`). | `zedc-cross build --target aarch64-macos app.zed -o app-macos`<br>`zedc-cross build --target x86_64-windows app.zed -o app.exe`<br>`zedc-cross build --target wasm32-wasip1 --wasi app.zed -o app.wasm`<br>`zedc-cross build --target=kintex7 --part=xc7k70t design.zed -o design.bit` |
| **`zedi`** (*"Jedi"*) | **Standalone Interpreter, JIT Script Runner & Interactive REPL (`zedi_main.zed`).** Evaluates Zed expressions, scripts, stdin pipelines, and syntax-highlighted multi-line interactive TTY REPL sessions directly with its own minimal CLI option set (`-e`, script, `--interp`, `--batch`, `--json`, `--version`, `--help`) and zero AOT/cross compiler backends, `zedsh`, LSP, or MCP. | `zedi` *(interactive REPL)*<br>`zedi -e '1 + 2 * 3'`<br>`zedi script.zed arg1 arg2`<br>`zedi --interp script.zed` · `zedi -` *(stdin)* |
| **`zedsh`** | **Standalone Zed-Syntax Interactive & Scripting Shell (`zedsh_main.zed`).** A `/etc/shells`-compatible interactive and scripting shell with its own shell CLI option set (`-c`, script+args, `-i`, `-l`/`--login`, `--interp`, `--json`, `--version`, `--help`) and zero compiler backends, `zedi`, LSP, or MCP — featuring planned backtick external commands (`` `git status` `` — planned, not yet accepted by the compiler lexer/parser), structured `with prop: val` options, single-stream `\|` pipelines, and failure-as-data error handling instead of silent exit-code swallowing. | `zedsh` *(interactive shell)*<br>`zedsh -c '<code...>'`<br>`zedsh deploy.zed arg1` |

---

## Installation

Install signed binaries for **`zedc`**, **`zedc-cross`**, **`zedi`**, and **`zedsh`** — along with the **Zero-C-Shim pure-Zed runtime** (`lib/zed/rt/libzed_rt_pure.a` + CRT-free `zed_start.o`, zero C shims, zero `libc` dependency) and **`12` orthogonal `ZABI v1`** `libzed_{be,os}_*` dynamic libraries under `<prefix>/lib/zed/backends/` (zero `LD_LIBRARY_PATH` required, never `bin/lib/`) — with one command (SHA-256 verified):

- **macOS & Linux (`x86_64` & `aarch64`):**
  ```bash
  curl -fsSL https://zedpl.org/install.sh | sh
  ```
- **Windows (`x86_64` & `ARM64`, Authenticode-signed):**
  ```powershell
  irm https://zedpl.org/install.ps1 | iex
  ```

Verify your installation:

```bash
zedc --version && zedc-cross --version && zedi --version && zedsh --version
```

For all **16 automated distribution channels** — **GitHub Releases + SLSA provenance (direct archives, Debian/Ubuntu `.deb`, Fedora/RHEL `.rpm`, Arch/Omarchy `.pkg.tar.zst`, portable WASI `zedc.wasm` + `zedc-cross.wasm` + `libzed_{be,os}_*.wasm`), Docker/GHCR OCI, Homebrew, Scoop, `zedpl.org` one-line installers (`install.sh`/`install.ps1`), GitHub Actions (`ZedPL/setup-zed`), `mise`/`asdf`, WinGet, Arch Linux & Omarchy `pacman` repo, Fedora/RHEL COPR, npm (`@zedpl/cli`), PyPI (`zedpl` via `uv`/`pip`), Chocolatey, VS Code Marketplace, Open VSX Registry, and `zedpl.org` live playground & `libzed` API docs** (plus Nix Flakes, all bundling the pure-Zed Zero-C-Shim runtime `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` and non-`bin/lib` `ZABI v1` `lib/zed/backends/` libraries for zero-config native & cross compilation) — see **[INSTALL.md](INSTALL.md)** (and [`docs/RELEASE_DISTRIBUTION_SETUP.md`](docs/RELEASE_DISTRIBUTION_SETUP.md)).

---

## Your First 60 Seconds with Zed

New to Zed? Here is a complete walkthrough from a blank file to a standalone native executable.

1. **Try an instant one-liner or interactive REPL with `zedi`** (no files needed):
   ```bash
   zedi -e '([1, 2, 3, 4] >< (+))'
   # or launch the interactive REPL:
   zedi
   ```

2. **Save your first Zed program as `hello.zed`:**

   <pre><code><i>//! First Zed program: bounded domain, inline unit tests, parallel fold, and stdout output.</i>

   <i>/// Maps a 0..=15 nibble to its ASCII hex character.</i>
   hex_digit(n: <b>int</b>[0..=15]) -&gt; <b>Utf8String</b> {
       code = <b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n;
       from_codepoint(code)
   } <b>test</b> { 0 -&gt; "0", 9 -&gt; "9", 10 -&gt; "a", 15 -&gt; "f" }

   <i>/// Sums an array using deterministic parallel tree reduction (`&gt;&lt;`), or `0` if empty.</i>
   sum_all(xs: [<b>int</b>]) -&gt; <b>int</b> = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0 <b>test</b> {
       [] -&gt; 0,
       [1, 2, 3, 4] -&gt; 10,
   }

   <i>/// Entry point: writes to stdout via the explicit `MainArgs` capability.</i>
   main(m: <b>MainArgs</b>) {
       hex = hex_digit(10);
       total = sum_all([1, 2, 3, 4]);
       m.stdout &lt;- "Hello from Zed!\n10 in hex is ${hex}; sum is ${total}\n";
   }</code></pre>
   A few things to notice right away:
   - **`int[0..=15]`** is a compile-time bounded integer domain — calling `hex_digit(16)` is rejected statically, with zero runtime overhead.
   - **`test { ... }`** attaches inline unit tests directly to any function.
   - **`xs >< (+)`** reduces an array in parallel with bit-identical results across 1 or N cores; **`else #empty -> @sentinel 0`** explicitly handles the empty-array failure atom (Zed has no `null` and no hidden exceptions).
   - **`m: MainArgs`** is an explicit OS capability — pure functions have no ambient I/O, while `main` writes explicitly to `m.stdout <- "..."`.

3. **Format, statically verify, run tests, execute, and compile to a native binary:**
   ```bash
   zedc fmt --check hello.zed              # Canonical 110-column formatter
   zedc check --deny-warnings hello.zed    # Static domain, failure, unit & warning check
   zedc test hello.zed                     # Runs all 6 inline `test { ... }` cases
   zedc run hello.zed                      # Compiles & runs immediately via JIT
   zedc build --strip --no-dwarf hello.zed -o hello && ./hello
   ```

4. **Cross-compile out of the box with `zedc-cross` across every OS/ISA pair & FPGA target — zero LLVM, zero Cargo, zero C++, zero Xcode, zero Windows SDK:**
   ```bash
   zedc-cross --list-backends
   zedc-cross build --target aarch64-macos --strip --no-dwarf hello.zed -o hello-macos
   zedc-cross build --target x86_64-windows --strip --no-dwarf hello.zed -o hello.exe
   zedc-cross build --target riscv64-linux --strip --no-dwarf hello.zed -o hello-rv64
   zedc-cross build --target wasm32-wasip1 --wasi hello.zed -o hello.wasm
   zedc-cross build --target=kintex7 --part=xc7k70t design.zed -o design.bit
   ```

5. **Explore interactively in your browser:** Try the 8-lesson visual showcase and live playground (no install required) at **[zedpl.org](https://zedpl.org/)**, or read [A Tour of Zed](https://github.com/ZedPL/zedc/wiki/A-Tour-of-Zed) on the Wiki.

---

## Editor Support, VS Code Extension & TextMate Grammar

Official IDE support — `zedc lsp` diagnostics, hover, goto-definition, completions, formatting, abstract syntax tree (AST) search, visual DAG margin, pure watch probes, reactive `.znb` sketchbook notebooks, syntax highlighting (`scopeName: "source.zed"` for `*.zed`, `*.znb`, `*.zmd`, plus `#!/usr/bin/env zedc|zedi|zedsh` shebang detection), bracket/indentation rules, and Zed snippets — is published as **`zedpl.zed-language-server`** ([`zed/tooling/vscode_ext/`](zed/tooling/vscode_ext/)) and backed by the standalone TextMate bundle in [`editors/textmate/`](editors/textmate/README.md):

- **VS Code Extension ([VS Code Marketplace](https://marketplace.visualstudio.com/items?itemName=zedpl.zed-language-server)):** Works in VS Code, Cursor, Windsurf, and other Marketplace-compatible editors:
  ```bash
  code --install-extension zedpl.zed-language-server
  ```
- **Open VSX Extension ([Open VSX Registry](https://open-vsx.org/extension/zedpl/zed-language-server)):** For VSCodium, Positron, Eclipse Theia, and open-source VS Code forks:
  ```bash
  codium --install-extension zedpl.zed-language-server
  ```
- **Standalone TextMate Highlighting Mode ([`editors/textmate/`](editors/textmate/README.md)):** Use the GitHub-Linguist-compliant Oniguruma TextMate grammar directly in TextMate, Sublime Text, JetBrains IDEs (*Settings → Editor → TextMate Bundles*), Shiki, or any TextMate-compatible highlighter:
  - Grammar: [`editors/textmate/zed.tmLanguage.json`](editors/textmate/zed.tmLanguage.json)
  - Language configuration: [`editors/textmate/language-configuration.json`](editors/textmate/language-configuration.json)
  - Snippets: [`editors/textmate/snippets/zed.json`](editors/textmate/snippets/zed.json)
  - Grammar verification suite: [`editors/textmate/verify_grammar.mjs`](editors/textmate/verify_grammar.mjs)
- **Language Server (`zedc lsp`):** Built into `zedc` for any LSP-capable editor (Neovim, Helix, Emacs, Sublime LSP) with incremental diagnostics, hover types, goto-definition, references, completions, inlay hints, code actions (`@sentinel`, disjoint `else` rewrites), AST structural search (`zed/astSearch`), rename, and 110-column formatting.

---

## MCP Server Setup (`zedc mcp`) for AI Agent Harnesses

Because Zed is a brand-new programming language, frontier LLMs have little or no Zed code in their pre-training data. That is not a problem when working with AI coding agents: `zedc` ships with a built-in **Model Context Protocol (MCP)** server (`zedc mcp`) that gives any MCP-compatible agent everything it needs on demand:

- **Complete embedded language documentation & authoring prompt:** Served live as MCP resources and prompts (`zed://prompt/authoring` / `zed-authoring`, `zed://docs/style-guide`, `zed://docs/cli-reference`, `zed://grammar/full`, and `zed://skills/<topic>`), teaching your agent idiomatic Zed syntax, idioms, testing workflow, and compiler rules automatically.
- **Live semantic context directly from the Zed Language Server (LSP) & compiler (`20` tools):** 7 core compiler/skill tools (`dev`, `explain`, `skills`, `ports`, `cover`, `patch_apply`, `skill_prompt`) plus **13 `lsp_*` semantic tools** (`lsp_diagnostics`, `lsp_hover`, `lsp_definition`, `lsp_references`, `lsp_document_symbols`, `lsp_workspace_symbols`, `lsp_completions`, `lsp_inlay_hints`, `lsp_code_actions`, `lsp_rename_preview`, `lsp_format`, `lsp_semantic_tokens`, `lsp_ast_match`).

Instead of guessing syntax or hallucinating APIs, your agent reads the authoritative spec directly from `zedc mcp` and iterates against live compiler types, diagnostics, tests, and quick-fixes — writing clean, idiomatic, compiler-verified Zed code immediately without ever having been trained on Zed.

### One-Command Setup

Run one command to automatically detect installed AI coding agent harnesses on Linux, macOS, or Windows and install the Zed MCP server into each of them:

```bash
zedc mcp install
```

`zedc mcp install` auto-discovers up to **46 AI coding agent harnesses**, safely adds or updates the `zed` MCP server entry without touching your other settings, and prints every harness directory it configured (pass `--dry-run` to preview or `--uninstall` to remove). **Restart your agent harnesses** afterward so they pick up the `zed` MCP server. For manual configuration snippets, see [`INSTALL.md`](INSTALL.md#manual-mcp-server-configuration) or the Wiki's [Tooling & MCP](https://github.com/ZedPL/zedc/wiki/Tooling-and-MCP) guide.

### Prompting Your Agent

Once `zed` is connected, simply tell your agent:

> *"Use the `zed` MCP server to develop a project in Zed that..."*

The harness and the built-in Zed MCP prompt handle the rest — loading the language reference, checking live diagnostics, writing and running unit tests, and iterating until your project builds with zero warnings or errors.

*(Using a web chat without MCP? Run `zedc skill --full` or copy [`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md) directly into your conversation.)*

---

## Idiomatic Zed Showcase

<pre><code><i>// Bounded domains, single-`else` atoms, units, `@cryptosafe`, and parallel morphisms.</i>
<b>type</b> Nibble = <b>int</b>[0..=15];

hex_digit(n: Nibble) -&gt; <b>Utf8String</b> = from_codepoint(<b>if</b> n &lt; 10 <b>then</b> 48 + n <b>else</b> 87 + n);

compute_rate(divisors: [<b>int</b>], slot: <b>int</b>) -&gt; <b>int</b> | <b>#outOfBounds</b> | <b>#divByZero</b> {
    d = divisors[slot];
    120 <b>div</b> d
}

<i>// Single `else` handles multiple failure atoms; `_` catches any remaining failure atom.</i>
rate_or_code(divisors: [<b>int</b>], slot: <b>int</b>, stale: <b>bool</b>) -&gt; <b>int</b> {
    raw = <b>if</b> stale { <b>#staleSlot</b> } <b>else</b> { compute_rate(divisors, slot) };
    raw <b>else</b> <b>#outOfBounds</b> -&gt; <b><i>@sentinel</i></b> -1, <b>#divByZero</b> -&gt; <b><i>@sentinel</i></b> 0, _ -&gt; <b><i>@sentinel</i></b> -2
}

<i>// Zero-cost affine &amp; SI physical units (`degC - degC -&gt; K`, erased at compile time).</i>
temp_delta(t1: <b>f64</b> <b>with</b> <b>units</b>("degC"), t0: <b>f64</b> <b>with</b> <b>units</b>("degC")) -&gt; <b>f64</b> <b>with</b> <b>units</b>(
    "K",
) = t1 - t0;

<i>// End-to-end `@cryptosafe` constant-time secret byte equality (branchless + return wiping).</i>
<b><i>@cryptosafe</i></b>
ct_eq_byte(
    x: <b>int</b>[0..=255] <b>with</b> <b>taint</b>(<b>#secret</b>),
    y: <b>int</b>[0..=255] <b>with</b> <b>taint</b>(<b>#secret</b>),
) -&gt; <b>int</b> {
    d = bitXor(x, y);
    d1 = bitOr(d, shr(d, 4));
    d2 = bitOr(d1, shr(d1, 2));
    d3 = bitOr(d2, shr(d2, 1));
    bitXor(bitAnd(d3, 1), 1)
}

<i>// Algebraic morphisms (`&gt;&lt;` parallel tree reduction, `.scan`) + dot-exposed `initial .acc` loop.</i>
summarize(xs: [<b>int</b>]) {
    par_sum = xs &gt;&lt; (+) <b>else</b> <b>#empty</b> -&gt; <b><i>@sentinel</i></b> 0;
    prefixes = xs.scan(0, (a, b) -&gt; a + b);
    loop_sum = <b>loop</b> i {
        <b>initial</b> .acc = 0;
        <b>while</b> i &lt; xs.len;
        .acc' = .acc + xs[i];
    }.acc;
    .count = prefixes.len;
    .sum = par_sum + loop_sum;
}

main() -&gt; <b>int</b> {
    dt = temp_delta(25.0 <b>with</b> <b>units</b>("degC"), 20.0 <b>with</b> <b>units</b>("degC")) <b>without</b> <b>units</b>("K");
    stats = summarize([1, 2, 3, 4]);
    _ = hex_digit(10);
    _ = dt;
    stats.count + stats.sum + rate_or_code([6, 0], 0, <b>false</b>) + ct_eq_byte(42, 42)
}</code></pre>

Built-in forward and reverse automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`) differentiate Zed functions directly with functorial unit propagation:

<pre><code><i>// Built-in forward &amp; reverse automatic differentiation (`grad`, `jvp`, `vjp`, `hvp`).</i>
cubic(x: <b>f64</b>) -&gt; <b>f64</b> = x * x * x - 3.0 * x;

ad_totals(x: <b>f64</b>) -&gt; <b>f64</b> {
    g = grad(cubic, x);
    (_, dy_fwd) = jvp(cubic, x, 1.0);
    (y_rev, dx_rev) = vjp(cubic, x, 1.0);
    h = hvp(cubic, x, 1.0);
    g + dy_fwd + y_rev + dx_rev + h
}

main() -&gt; <b>bool</b> = ad_totals(2.0) == 41.0;</code></pre>

Shaped 2D arrays (`[int; n, m]`), unified hypercomplex algebras (`quat` / `oct`), stdlib numeric parsing (`parse_pos_int`), and block `.field = val;` dot-setting compose cleanly with zero boilerplate:

<pre><code><i>// 2D shaped arrays (`[int; n, m]`), unified `quat`/`oct`, `parse_pos_int`, and `.field` dot-setting.</i>
<b>import</b> text.parse_num.{parse_pos_int};

<b>type</b> Grid2x3 = [<b>int</b>; 2, 3];

spin_summary(grid: Grid2x3) {
    q = quat(1.0, 0.0, 1.0, 0.0);
    o = oct(1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0);
    .grid = grid;
    .norm_total = normSq(q) + normSq(o);
}

parse_and_spin(raw_n: <b>Utf8String</b>, grid: Grid2x3) -&gt; (<b>int</b>, <b>f64</b>) | <b>#invalidNumber</b> | <b>#overflow</b> | <b>#nonPositive</b> {
    s = spin_summary(grid);
    <b>match</b> parse_pos_int(raw_n) {
        <b>#invalidNumber</b> -&gt; <b>#invalidNumber</b>,
        <b>#overflow</b> -&gt; <b>#overflow</b>,
        <b>#nonPositive</b> -&gt; <b>#nonPositive</b>,
        n -&gt; (n, s.norm_total),
    }
}</code></pre>

Flat `@unboxed` value structs (`[Vec3]`), monomorphized user generics (`Handle(T)` / `Assets(T)`), zero-copy `@borrowed` `(ptr, len)` slice FFI, packed 4-byte `[f32]` SIMD auto-vectorization (`NEON f32x4` / `AVX2 f32x8` / `RVV e32` / `WASM SIMD128`), and nested container `RC == 1` auto swap-out (`cs[c]*.method(...)`) compose seamlessly with zero per-element heap allocation:

<pre><code><i>// `@unboxed` flat value structs, monomorphized generics, `@borrowed` zero-copy `(ptr, len)`</i>
<i>// slice FFI, packed `[f32]` SIMD auto-vectorization, and nested `RC == 1` auto swap-out.</i>
<b><i>@unboxed</i></b>
<b>struct</b> Vec3 { x: <b>f32</b>, y: <b>f32</b>, z: <b>f32</b> }

<b>struct</b> Handle(T) { id: <b>int</b>, payload: T }

<b>struct</b> Assets(T) { items: [T], root: Handle(T) }

<b><i>@foreign</i></b>("c", "vec3_dot_sum")
vec3_dot_sum: (
    <b><i>@borrowed</i></b> a: [Vec3],
    <b><i>@borrowed</i></b> b: [Vec3],
) -&gt; <b>f32</b> <b>with</b> <b>commutes</b>(<b>#all</b>);

<i>// Packed 4-byte `[f32]` loop auto-vectorizes to NEON `f32x4` / AVX2 `f32x8` / RVV `e32` / WASM SIMD128.</i>
saxpy(a: <b>f32</b>, xs: [<b>f32</b>], ys: [<b>f32</b>]) -&gt; [<b>f32</b>] {
    n = min(xs.len, ys.len);
    <b>for</b> i <b>in</b> 0..&lt;n { a * xs[i] + ys[i] }
}

<i>// Nested `cs[c]*.push(v)` auto swap-out preserves inner `RC == 1` in-place Perceus reuse.</i>
append_sample(cs: [[<b>f64</b>]], c: <b>int</b>, v: <b>f64</b>) -&gt; [[<b>f64</b>]] = <b>loop</b> i {
    <b>initial</b> .grid = cs;
    <b>while</b> i &lt; 1;
    <b>if</b> c &gt;= 0 &amp;&amp; c &lt; .grid.len {
        .grid[c]*.push(v);
    }
}.grid;</code></pre>

### Systems, Hardware, Interop &amp; Numerical Highlights

- **Canonical `DotAssign` Surface Grammar:** Default-local blocks (`x = e;` private, `.x = e;` exposed Form 2 fields), mandatory explicit `.acc`/`.acc'`/`.acc*.method(...)` dot-prefix on all `initial .acc` loop fields (`E_SYN_UNDOTTED_FIELD_REF`), forbidden trailing `;` on non-bound `if`/`for` statements and zero stray empty `;` (`E_SYN_EMPTY_STMT`, with mandatory `;` on bound `x = if ...;` / `xs = for ...;` expressions), and zero redundant trailing record returns or block-tail `return` (`W_REDUNDANT_BLOCK_RETURN`; [`02-02 §2.3`](design/02-lexical-and-syntax/02-grammar-and-surface.md#23-statement-terminators--vs-separators-)).

- **Zero-Copy `@borrowed` `(ptr, len)` Slice FFI:** `@borrowed` parameters in `@foreign("c", ...)` declarations lower contiguous `Bytes`, `Utf8String`, Option A 1-byte sub-byte & exact `1/2/4/8/16 B` primitives (`[bool]`, `[f4]`, `[u8]`, `[f32]`, `[f64]`, `[int]`/`[i64]`), all 3 Hurwitz algebras (`[Complex(T)]`/`[complex(T)]`, `[Quat(T)]`/`[quat(T)]`, `[Oct(T)]`/`[oct(T)]`), and `@unboxed [T]` buffers directly to read-only `(const T *ptr, size_t len)` C slice pairs with zero heap copies and exact Perceus RC invariance — transparently auto-flattening persistent wide-trie views and pairing with fresh `RC == 1` unique out-buffers, while opt-in `@dense [T]` borrows strictly as raw bytes `(const uint8_t *ptr, size_t byte_len)` (`E_DENSE_ELEM_PTR_BORROW` on typed element-pointer borrows; [`05-06 §3.2`](design/05-compilation-and-runtime/06-ffi-and-interoperability.md#32-zero-copy-borrowed-read-only-slice-ffi), [`05-09b §4.3`](design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md#43-ffi-raw-byte-boundary-contract)).
- **Option A Packed Primitives, 3 Hurwitz Algebras, Word-Granularity `@dense [T]`, &amp; Cross-Target `[f32]` SIMD (`NEON f32x4` / `AVX2 f32x8` / `RVV e32` / `WASM SIMD128`):** Under Option A, sub-byte primitives (`[bool]`, `[f4]`/`[fp4]`/`[nf4]`, `[u1..u7]`, `[i1..i7]`, `[int[0..=255]]`) default to 1-byte flat storage for direct byte loads, SIMD byte lanes, and C FFI; wider primitives use exact `1`/`2`/`4`/`8`/`16 B` widths (`S1_ARR_AUX_PACKED_F32` 4-byte `[f32]` with native single-precision scalar ops and strict-IEEE auto-vectorization across ARM64 NEON `f32x4`, x86-64 AVX2 `f32x8`, RISC-V 64 RVV `e32`, and WebAssembly SIMD128 `f32x4` with `@approx`-gated FMA); all 3 Hurwitz division algebras (`[complex(T)]` `2×`, `[quat(T)]` `4×`, `[oct(T)]` `8×` — `[oct(f64)]` = exact 64 B cache line) pack contiguously inline; and opt-in word-granularity `@dense [T]` (`@dense [bool]`, `@dense [f4]`, `@dense [int[0..=7]]`, `1 <= W <= 63`) packs LSB-first over owned native words with a `+1` zero guard word for straddling widths and canonical tail-zero bits ([`04-05 §8.5`](design/04-type-system-and-verification/05-numerics-and-approx.md#85-unified-packed-primitive-hurwitz-algebra-unboxed-and-dense-arrays), [`05-09b`](design/05-compilation-and-runtime/09-dense-bitpacked-word-abi.md)).
- **Nested Container Auto Swap-Out (`RC == 1` In-Place Reuse for `cs[c]*.method(...)`):** Nested mutating method calls on `[[f64]]`, `[Struct]`, and other RC-element arrays automatically lower through slot take/put/restore (`s1_arr_take_slot` / `s1_arr_put_slot` / `s1_arr_restore_slot`) under static non-aliasing and failure-restitution proofs, keeping the inner element at `RC == 1` for in-place Perceus reuse instead of triggering `RC == 2` copy-on-write clones ([`05-09 §5`](design/05-compilation-and-runtime/09-perceus-resources-and-idempotency.md#5-nested-container-auto-swap-out-for-perceus-rc--1-in-place-reuse)).
- **Monomorphized User Generics (`Handle(T)` / `Assets(T)`):** Parenthesized parametric structs (`struct Handle(T)`, `struct Assets(T)`) specialize to canonical monomorphic layouts with strict type-argument invariance (`E_TYPE_MISMATCH`), finite-subterm recursion guards, and pointer-shape codegen deduplication across uniform RC pointer types ([`02-02 §2.6`](design/02-lexical-and-syntax/02-grammar-and-surface.md#26-flat-value-structs-unboxed-generic-struct-declarations-and-borrowed-ffi-parameters-normative)).
- **`@unboxed` Flat Value Structs (`[Vec3]`):** `@unboxed struct` declarations enforce transitive non-RC scalar fields and pack nested value aggregates (`Vec3`, `Quat`, `Transform`) inline into contiguous AoS `[Vec3]` buffers with deterministic `12B` natural or `16B` SIMD-aligned strides, zero per-element heap allocations, and zero per-element Perceus RC operations ([`02-02 §2.6`](design/02-lexical-and-syntax/02-grammar-and-surface.md#26-flat-value-structs-unboxed-generic-struct-declarations-and-borrowed-ffi-parameters-normative)).

- **Zero-Python Pure-Zed Repository (`0` `.py` Files, `check_zero_python.zed`):** The entire repository, CI workflow suite, release verification, grammar codemod, evergreen docs checker, and benchmark harnesses run in 100% pure Zed with zero Python files or Python runtime invocations — fail-closed gated by `zed/selfhost/tooling/check_zero_python.zed` and the unified pure-Zed `zed_repo_gate` runner (`zed/selfhost/tooling/zed_repo_gate.zed`, `scripts/lib_zed_repo_gate.sh`).
- **3-Tier `libzed` Distribution, Binary `.zed_meta` Zero-Source LSP/MCP, & `ZedPL/libzed-framework` Split:** Official packages split the ecosystem into a lean Tier-1 Platform Standard Library ([`ZedPL/libzed`](https://github.com/ZedPL/libzed): `16` core packages + isolated `src/linalg/`, shipped in strict monotonic 3-tier layout `<libdir>/libzed/{src/,zir/,libzed.{so,dylib,dll,wasm},.zed_meta}` with `mtime(src) < mtime(zir) < mtime(lib)`) and Tier-2 Domain Frameworks ([`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework): `zedqlite`, ML/AD/quant `tensor`, `dataframe`, `charting`, `smt`/`fuzz_smt`/`tla_model`, `db`, `net_server`, embedded/audio/DSP/sim, verified `0` upward edges by `scripts/verify_libzed_framework_split.zed` and `check_libzed_no_duplication.zed`). Embedded binary `.zed_meta` (`ZMET\x00\x01`) container sections (`zabi_zed_meta_*.zed`, `lib_tier_resolver.zed`) power full zero-source LSP 3.17 hover/completions/signature help (`lib_meta_provider.zed`) and MCP library introspection (`host_mcp_lib_meta.zed`: `lib_meta_inspect`, `lib_meta_complete`, `lib_meta_signature`, `lib_meta_definition`), automatically upgrading to `src/` go-to-definition when source is installed.
- **Low-ZIR Canonicalization, Target Instruction Selection & Final Peephole Passes (Waves L1–L3):** Pure-Zed Low-ZIR optimization stack wired before native/Wasm/accelerator codegen — **Wave L1** final bounded-fixpoint Low-ZIR peephole pass (`low_zir_peephole_final.zed`, step `41`: algebraic/bitwise identities, pow2 strength reduction, narrow-mask elision, intra-block load-after-store/DSE, CFG/trampoline/diamond `IR[#select]`, local Perceus RC pair cancellation & immortal elision, cascading pure DCE, plus `ZABI_PERCEUS_LAYOUT_HASH` and `-20..-23` pseudo-symbol isolation), **Wave L2** Low-ZIR canonicalization (`ir_opt_lowzir_canon.zed`: dominated bounds/niche elimination, `[base + idx*scale + disp]` SIB address-mode folding + overflow-safe magic-multiplier constant division, cold trap outlining & stub tail-merging), and **Wave L3** cross-ISA shared Low-ZIR abstractions, target instruction selection & peepholes (`zed/selfhost/opt/lowzir_{prims,peep,select}/`: x86-64/ARM64/RV64/Wasm/GPU/MCU-FPGA selection, local CSE/GVN, LICM, copy/DSE/LSE, IV strength reduction, RC loop-hoist, fat-slice SROA, tagged-union niche, and slab-bump fastpath) — all `@cryptosafe`-preserving and fail-closed on `ir_validate`.
- **Cross-OS Zero-C-Shim File Metadata (`fs_stat`, `fs_lstat`, `fs_list_dir_with_meta`):** Built-in `fs_stat`, `fs_lstat` (`FileMeta`), and `fs_list_dir_with_meta` (`[DirEntryMeta]`) lower via `lower_fs_meta.zed` to pure-RT binary decoders (`s1_gap_fs_meta.zed`, `s1_gap_fs_meta_os.zed`) across Linux x86-64/ARM64/RV64 (`SYS_newfstatat`/`SYS_getdents64`), macOS Darwin 64-bit, Windows (`WIN32_FILE_ATTRIBUTE_DATA`/`WIN32_FIND_DATAW`), and WASI Preview 1 (`__wasi_filestat_t`/`__wasi_dirent_t`) with zero `libc` and fail-closed `#notFound | #permissionDenied | #ioError`.
- **Zero-LLVM / Zero-Cargo / Zero-C++ / Zero-C-Shim Self-Bootstrap &amp; Zero-SDK Cross-Compilation:** Pure-Zed native backends (`x86_64`, `aarch64`, `riscv64`, `wasm32`) and built-in linkers (`zed/backend/link/`: ELF64, Mach-O 64 with built-in ad-hoc SHA-256 `LC_CODE_SIGNATURE`, PE32+ with Windows unwind and import tables, and Wasm32 WASI) deliver tiny compile times and hermetic Zero-C-Shim self-bootstrap (`sha256(s3) == sha256(s4)` via `ld.lld -static -nostdlib`, `0 NEEDED`, `0` libc, `0` leaks) plus out-of-the-box cross-compilation across all 6 native OS × CPU-architecture pairs (`{linux, macos, windows} × {x86_64, aarch64}`), `riscv64-linux`, and `wasm32-wasip1` / standalone Wasm — with **zero LLVM, zero Cargo/Rust, zero C++, zero C runtime shims, zero `libc` CRT, zero Xcode (`ld64`/`codesign`), and zero Windows SDK (`link.exe`)**, bundling `lib/zed/rt/{libzed_rt_pure.a,zed_start.o}` across all 16 distribution channels ([`05-04 §7.9`](design/05-compilation-and-runtime/04-codegen-and-targets.md#79-zero-c-shim-pure-zed-runtime-libzed_rt_purea-wave-0-__rt_-lowering--crt-free-entrypoints)).
- **Live Multi-OS Pure-Zed Sockets (`PortCaps = [#net]`) &amp; Pure-Zed RFC-1035 DNS:** All 25 capability-gated surface socket builtins (`netTcpListen`, `netTcpConnect`, `netTcpAccept`, `netTcpSend`, `netTcpRecv`, `netTcpSendBytes`, `netTcpRecvBytes`, `netTcpShutdown`, `netUdpBind`, `netUdpSendTo`, `netUdpRecvFrom`, `netUdpSendToBytes`, `netUdpRecvFromBytes`, `netUnixListen`, `netUnixConnect`, `netUnixAccept`, `netLocalAddr`, `netPeerAddr`, `netSetReadTimeout`, `netSetWriteTimeout`, `netSetNodelay`, `netSetKeepalive`, `netSetNonblocking`, `netPoll`, `netClose`) lower to pure-Zed OS adapters across Linux (`__rt_syscall6`), macOS (`libSystem.B.dylib`), Windows (`ws2_32.dll`), and WASI (`wasi_snapshot_preview1` / `wasi:sockets@0.2.0`), paired with a pure-Zed RFC-1035 DNS resolver (`os_net_dns`, 5 `s1_net_resolve_*`/`s1_net_parse_host_port` exports, `/etc/hosts`, `/etc/resolv.conf`, UDP + `TC=1` TCP fallback, `CNAME` chasing, reverse `PTR` — zero libc `getaddrinfo`; [`03-06 §6.2`](design/03-core-calculus-and-semantics/06-ports-capabilities-and-units.md#live-multi-os-tcpudpunix-socket-ports-and-pure-zed-dns-resolution-portcaps--net--portsocket), [`NET_PERSISTENCE_AND_ZEDQLITE.md`](docs/v091_features/NET_PERSISTENCE_AND_ZEDQLITE.md)).
- **Colorless Implicit Async, 3-State Blocking Lattice, M:N Park-on-Block Scheduler, &amp; Actors / MPMC Channels:** Zero `async`/`await` or `@blocking` function coloring; ports default to blocking while interprocedural 3-state blocking analysis (`#nonBlocking < #mayBlock < #blocking` in `static_blocking_prop.zed` and `#nonblocking < #assumedNonblocking < #blocking` in `order_facet/nonblocking.zed`, surfaced via LSP hover/inlay badges in `host_lsp_blocking.zed`) statically verifies `@nonblocking` `O(1)` call trees and elides all scheduler overhead on `#nonBlocking` paths (`lower_park_yield.zed`). Blocked continuations park threadlessly on the pure-RT M:N park-on-block work-stealing scheduler (`s1_gap_sched_park.zed`, `s1_gap_sched_reactor.zed`: Chase-Lev carrier deques, lost-wakeup-free atomic permits, blocking FFI offload, OS reactors `io_uring`/`epoll`, `kqueue`, IOCP/`WSAPoll`, WASI `poll_oneoff`), alongside built-in Perceus-safe MPMC channels (`chanBounded`, `chanUnbounded`, `send`, `recv`, `tryRecv`), cooperative `spawn`/`taskJoin`, stateful actors (`actorSpawn`, `actorSend`, `actorStep`, `actorDrain`, `actorStop`), glitch-free reactive waves, DBSP `Stream(T)`, and CALM `LVar` join-semilattices ([`CONCURRENCY_BLOCKING_AND_REACTIVE.md`](docs/v091_features/CONCURRENCY_BLOCKING_AND_REACTIVE.md), [`MN_PARK_SCHEDULER_DESIGN.md`](docs/v091_features/MN_PARK_SCHEDULER_DESIGN.md)).
- **Uninvoked `sym::ref`, Linear `mustConsume`/`onAbort`, DB-Backed `with store(...)`, &amp; `zedqlite` SQLi `taint(#clean)`/`@sanitizer`:** First-class `sym::ref` uninvoked symbol quoting (`mod.f::ref`, `Type.method::ref`, `Struct.field::ref`; `infer_sym_ref.zed`, `lower_sym_ref.zed`) carries exact static types with zero eager evaluation, powering workspace-wide linear `with mustConsume(by: [commit::ref, rollback::ref], else: rollback::ref)` and `with onAbort(onAbort::ref)` enforcement (`static_must_consume*.zed`, `lower_must_consume.zed`). DB-backed `with store(...)` Map index lookups lower to pure-RT `s1_gap_store.zed` (`s1_store_open`/`map_get`/`map_set`/`begin`/`commit`/`rollback`/`close`, Valgrind `0` leaks) with memory, atomic durable KV/file, and pluggable `zedqlite` hooks, while `zedqlite` SQLi defense enforces `Utf8String with taint(#clean)` on SQL query sinks (`E_TAINT_PARAM_VIOLATION` / `E_TAINT_RETURN_VIOLATION` on raw `m.args`/`m.env`/`m.stdin` or concatenated `#untrusted` input), allowing lowering strictly via auditable `@sanitizer` functions or bound parameters (`zedqlite_bind_value`).
- **Opt-In `--valgrind-slab` Memcheck Instrumentation (0% Default Overhead) &amp; Lazy User `ZABI v1` Dylibs:** Default pure-Zed binaries emit zero Valgrind hooks, symbols, or magic NOPs (`0%` overhead); opt-in `--valgrind-slab` builds `libzed_rt_pure_valgrind.a` with 16-byte `NOACCESS` redzones and pure-Zed ELF64 Memcheck client-request hooks (`s1_vg_client_req_elf.zed`) catching slab leaks, use-after-free, redzone out-of-bounds writes, and uninitialized recycled-slot reads. User-facing lazy singleton `ZABI v1` dynamic libraries (`s1_zabi_user_dl_*`) bind `.zed_got` slots atomically, seal them read-only via hardware `s1_mprotect_ro` (`Zed-RELRO`), and share host Perceus RC across `.so` boundaries with zero leaks ([`COMPILER_ZABI_PACKAGING_AND_WASI.md`](docs/v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md)).
- **Declarative `@cli(...)` Annotations &amp; Shared 4-Binary CLI Schemas:** Compile-time validated `@cli(OptsStruct, ...)` annotations on `main` (`static_cli_args.zed`, `lower_cli_args.zed`, `zed/prelude/cli_args*.zed`) pair with the shared pure-Zed 4-binary schema engine (`zed/selfhost/bins/cli_main_schemas.zed`), `zed/lib/cli/args.zed`, and proleptic Gregorian ISO 8601 / RFC 3339 date-time parsing (`zed/lib/time/iso8601_rfc3339.zed`), supporting long/short flags, bundled short-flag stacking, `--` terminators, auto `--help`, and fail-closed exit code `2` diagnostics ([`LANGUAGE_AND_SYNTAX_V091.md`](docs/v091_features/LANGUAGE_AND_SYNTAX_V091.md)).
- **Native Pure-Zed Kintex-7 Direct Bitstream Backend (`--target=kintex7 --part=xc7k70t`):** Direct pure-Zed ZIR-to-silicon `.bit` compilation (`zed/backend/fpga_kintex7/`) supporting arbitrary bit-exact integer hardware widths (`int[0..=N]` / `int[lo..=hi]`, `CARRY4`, `DSP48E1`, `BRAM36`/`SRL`), external don't-care (EXDC) LUT6 truth-table minimization, bounded-conflict incremental CDCL SAT sweeping, CLB packing, and miter formal equivalence checking, silicon-exact `prjxray-db` `xc7k70t` FAR geometry with `.bit` TLV headers, word-50 Hamming ECC, and UG470 startup sequences, a pure-Zed cycle-accurate `.bit` emulator/verifier (`prjxray`/`fasm2bels`/`verilator` harness support), and optional `--emit=fasm` and `--emit=sv` inspection emitters.
- **FFI Child-Crash Containment (`@foreign` `isolate: true`):** Sandboxed foreign C/C++ library calls execute in a dedicated child worker process (`--zed-isolate-worker`) guarded by Landlock/OS sandbox policies, framed inter-process communication (IPC), and resource-handle loss tracking (`zed/selfhost/rt/ffi_isolate_handle/`). If a foreign library crashes, segfaults, or aborts, the failure is contained to the child process and returned as a deterministic `#lost` failure atom without crashing the host process or leaking handles.
- **Chunked-50 Matrix-Chain Dynamic Programming (`zed/lib/linalg/matrix_chain_dp.zed`):** Computes exact $O(n^3)$ optimal matrix-chain parenthesization up to 50 matrices and automatically scales to $O(n)$ chunked-50 hierarchical dynamic programming (DP) for longer chains, with independent plan verification and zero-leak execution.

---

## Working with the Self-Hosted Compiler & Corpus

Zed is a self-hosting compiler — you only need an installed `zedc` binary (no external C/Rust SDK required) to check, format, test, and build corpus programs or compiler packages:

```bash
# Format, type-check, and compile a standalone < 1 MB native executable from the corpus
zedc fmt --check zed/corpus/01-word-count.zed
zedc check --deny-warnings zed/corpus/01-word-count.zed
zedc build --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count

# Cross-compile to macOS ARM64, Windows x64, WASI Preview 1, or Kintex-7 FPGA via `zedc-cross`
# (zero external SDKs)
zedc-cross build --target aarch64-macos --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count-macos
zedc-cross build --target x86_64-windows --strip --no-dwarf zed/corpus/01-word-count.zed -o word-count.exe
zedc-cross build --target wasm32-wasip1 --wasi zed/corpus/01-word-count.zed -o word-count.wasm
```

For reproducible self-rebuilding, hermetic fixpoint verification, and Wheeler Diverse Double-Compiling (DDC), see **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** on the Wiki (and [`docs/BOOTSTRAPPING.md`](docs/BOOTSTRAPPING.md)).

---

## Wiki Guides & Companion `ZedPL` Repositories

### Core Wiki Guides ([`ZedPL/zedc` Wiki](https://github.com/ZedPL/zedc/wiki) — Simplest to Deepest)

1. **[Home](https://github.com/ZedPL/zedc/wiki)** — Overview of Zed's core capabilities, guides, and specifications.
2. **[Solving the Multicore Dilemma](https://github.com/ZedPL/zedc/wiki/Solving-the-Multicore-Dilemma)** — Approachable first-principles introduction to static value-dependency DAGs, automatic parallelization, and GC-free memory management.
3. **[A Tour of Zed](https://github.com/ZedPL/zedc/wiki/A-Tour-of-Zed)** — A step-by-step tour of Zed from Hello World to its most useful everyday features (canonical `.field = val;` dot-assignment syntax, multi-level map remapping, `@opt`/`@cli`, and shell pipelines).
4. **[Features](https://github.com/ZedPL/zedc/wiki/Features)** — Complete inverted-pyramid catalog of Zed's language, zero-RAM cross-function fusion, partial evaluation, numerics, units, automatic differentiation (AD), static verification, and hardware targets.
5. **[Command-Line Options](https://github.com/ZedPL/zedc/wiki/Command-Line-Options)** — Full switch, subcommand, and environment-variable reference for `zedc`, `zedc-cross`, `zedi`, and `zedsh`.
6. **[Partial Evaluation](https://github.com/ZedPL/zedc/wiki/Partial-Evaluation)** — Concrete before/after guide unifying static/dynamic checking, `mix` staging, Futamura projections, compile-time target specialization and runtime tree-shaking (`< 1 MB` standalone binaries), units, and ML compiler-pushdown.
7. **[Memory Model & Unified Memory Plan](https://github.com/ZedPL/zedc/wiki/Memory-Model)** — Unified Extended Perceus memory model, compile-time `StaticCard` RC/CoW elision, inter-procedural SROA, scoped bump arenas (`RegionArena`), Laws `M1`–`M6` cross-function fusion, lifted algebraic layout reasoning, and 3-tier compile-time PE stack management.
8. **[Motivations and Design Philosophy Behind Zed](https://github.com/ZedPL/zedc/wiki/Motivations-and-Design-Philosophy-Behind-Zed)** — Architectural walkthrough of design goals `G1`–`G10`, three-tier acyclic data-dependency graphs (DDGs), deterministic Perceus resource management, set-theoretic refinement types, effect-oriented programming (EOP) without monads, and static vulnerability-class (CWE/CVE) elimination.
9. **[Tooling & MCP](https://github.com/ZedPL/zedc/wiki/Tooling-and-MCP)** — Developer tooling, canonical formatter, checked docs, whole-codebase AST search, incremental reverse-propagation dependency-graph (RP-DAG) LSP, and the 20-tool LSP-backed MCP server (`zedc mcp`).
10. **[Verification & Formal Proofs](https://github.com/ZedPL/zedc/wiki/Verification)** — `1,080+` top-level Lean 4 (`--trust=0`) modules (`1,260+` `.lean` files total) providing zero-trust formal proofs of compiler pass models, kernel soundness rules, and runtime invariants (not full compiler-source extraction from Lean), paired with compile-time IR validation (`ir_validate`) and machine-code verification (`mop_verify`) checking every compiled function, `zed-verify` certificate replay, 4-way differential parity, and adversarial satisfiability-modulo-theories (SMT) fuzzing.
11. **[Bootstrapping](https://github.com/ZedPL/zedc/wiki/Bootstrapping)** — Reproducible self-rebuild (6 native targets + `wasm32-wasip1`), zero-SDK cross-compilation, and hermetic Wheeler-DDC fixpoint verification.
12. **[Fuzzing & Concolic Testing](https://github.com/ZedPL/zedc/wiki/Fuzzing-and-Concolic-Testing)** — Structure-aware compiler and binary-format fuzzing, deterministic fault-injection simulation (VOPR via `zedc sim`), and pure-Zed concolic SMT testing.

### Companion Websites & `ZedPL/*` Repositories

- **[zedpl.org](https://zedpl.org/)** — Interactive browser playground featuring an **8-lesson simplest-to-most-complex showcase with live symbol hover inspector and `"Show values"` toggle**, plus 26 runnable lessons and 12 visualizers
- **[zedpl.org/benchmarks.html](https://zedpl.org/benchmarks.html)** — Cross-language performance & scaling results
- **[`ZedPL/zedc`](https://github.com/ZedPL/zedc)** — 100% pure-Zed (`0` `.py` files) self-hosted compiler, Low-ZIR optimizers, native/Wasm/GPU/Kintex-7 backends & linkers, Lean 4 formal soundness models, and Zero-C-Shim runtime
- **[`ZedPL/libzed`](https://github.com/ZedPL/libzed)** — Tier-1 pure-Zed Platform Standard Library (`core`, `collections`, `math`, `linalg`, `random`, `algo`, `graph`, `geom`, `text`, `parsing`, `sys`, `crypto`, `codec`, `compress`, `net`, `proto`, `vfs`), distributed in 3-tier `src/` + `zir/` + `libzed.*` + `.zed_meta` layout
- **[`ZedPL/libzed-framework`](https://github.com/ZedPL/libzed-framework)** — Tier-2 pure-Zed Domain Frameworks (`zedqlite` SQLite 3 port, `db`, `ml`/`ml_ext`/`ml_unified`, `tensor` AD/quant/DLPack, `dataframe`, `charting`, `net_server`/`http_arena_server`, `smt`/`fuzz_smt`/`tla_model`, robotics/MCU/audio/DSP/sim/cluster) depending strictly downward on `libzed` (`0` upward edges)
- **[`ZedPL/zed-benchmarks`](https://github.com/ZedPL/zed-benchmarks)** — Reproducible cross-language benchmark suite
- **[`ZedPL/make-no-mistakes`](https://github.com/ZedPL/make-no-mistakes)** — Language-design defect catalog informing Zed's static guarantees

---

## Repository Layout

- [`zed/selfhost/`](zed/selfhost/) & [`zed/backend/`](zed/backend/) — pure-Zed self-hosting compiler packages, native/Wasm/GPU emitters, direct Kintex-7 FPGA `.bit` bitstream backend (`zed/backend/fpga_kintex7/`), and zero-external-SDK linkers (`zed/backend/link/`)
- [`zed/prelude/`](zed/prelude/) — pure-Zed Zero-C-Shim runtime archives (`rt_*` -> `libzed_rt_pure.a`); user-facing standard prelude modules (`core`, `math`, `algebras`, `linalg`, `codec*`, `text`, `collections`, `sys/cli/args*`) are merged into [`ZedPL/libzed`](https://github.com/ZedPL/libzed) and auto-discovered by default across all 16 distribution channels
- [`zed/grammar/`](zed/grammar/) — normative PEG lexical, surface syntax, and notation grammars
- [`zed/lib/`](zed/lib/) — pure-Zed protocol, OS/ISA (`zed/lib/arch/`), networking (`zed/lib/net/`), and ML reference libraries (`zed/lib/ml/{llama,torch,jax}/`)
- [`zed/corpus/`](zed/corpus/) — end-to-end reference Zed programs and input/output fixtures
- [`zed/tests/`](zed/tests/) — pure-Zed selfhost verification, benchmark, parity, and diagnostic/domain regression suites
- [`design/`](design/README.md) — complete 7-part language specification, compiler architecture, and authoring prompt ([`design/ZED_AUTHORING_PROMPT.md`](design/ZED_AUTHORING_PROMPT.md))
- [`docs/`](docs/README.md) — CLI reference ([`docs/CLI_REFERENCE.md`](docs/CLI_REFERENCE.md)), style guide ([`docs/ZED_STYLE_GUIDE.md`](docs/ZED_STYLE_GUIDE.md)), release notes, bootstrapping guide, and the live playground site ([`docs/site/`](docs/site/))
- [`editors/textmate/`](editors/textmate/README.md) & [`zed/tooling/vscode_ext/`](zed/tooling/vscode_ext/) — official VS Code / Open VSX extension (`zedpl.zed-language-server`) and standalone GitHub-Linguist-compliant TextMate grammar
- [`verify/lean/`](verify/lean/) — `1,080+` top-level Lean 4 (`--trust=0`) modules (`1,260+` `.lean` files total; `2,240+` axiom-guarded core theorems in [`verify/lean/ZedVerify.lean`](verify/lean/ZedVerify.lean)) providing zero-trust formal proofs of compiler pass models, kernel soundness rules, certificate replay rules, and runtime invariants (not compiler-source extraction from Lean), paired with compile-time IR validation (`ir_validate`) and machine-code verification (`mop_verify`) checking every compiled function and 4-way differential parity

---

## Author

Zed was created by [Luke Hutchison](https://x.com/LH).

## License

Licensed under the [MIT License](LICENSE).

## Naming Style Guide

- **The name of this language is Zed, not ZedLang.** Please refer to this language simply as "Zed".
- "ZedPL" should be used where necessary to differentiate the Zed programming language from any other Zeds (yes, we're aware); the official domain is [zedpl.org](https://zedpl.org/) and the GitHub org is [ZedPL](https://github.com/ZedPL).
- "ZedLang" is used only in the official X/Twitter handle ([@ZedLang](https://twitter.com/ZedLang)) because `@zedpl` was already taken.
