//! Embedded language, LSP/MCP, and Rattle/Rain tooling sync addendum for
//! `zedc mcp` prompts and resources (`zedpl`).

#![forbid(unsafe_code)]

use std::sync::LazyLock;

use crate::mcp_resources_prompts::{
    AUTHORING_PROMPT, CLI_REFERENCE, URI_GRAMMAR_LEXICAL, URI_GRAMMAR_NOTATION, URI_GRAMMAR_SYNTAX,
    URI_SKILLS_INDEX, extract_markdown_section,
};

/// Compact MCP resource URI serving the latest language, LSP/MCP, and tooling sync digest.
pub(crate) const URI_TOOLING_SYNC: &str = "zed://docs/tooling-sync";

pub(crate) type PromptArg = (&'static str, &'static str, bool);
pub(crate) type PromptSpec = (&'static str, &'static str, &'static [PromptArg]);

const A_SEC: PromptArg = ("section", "Optional `##` section heading filter.", false);
const A_FOC: PromptArg = ("focus", "Alias for `section`.", false);
const A_PART: PromptArg = (
    "part",
    "Optional: `full` (default), `syntax`, `lexical`, `notation`.",
    false,
);
const A_TOP: PromptArg = (
    "topic",
    "Embedded skill topic id (see `zed://skills/index`).",
    true,
);

pub(crate) const STATIC_GRAMMAR_AND_INDEX_RESOURCES: [(&str, &str, &str, &str); 5] = [
    (
        URI_TOOLING_SYNC,
        "Zed Latest Syntax, LSP/MCP & Tooling Sync (zedpl)",
        "Concise zedpl sync digest: @sentinel (single & double-ended), disjoint domain-atom rewrites, bounded byte_at/char_at relational totality, `with prop: val` pipe syntax, AST structural match (`${var:kind}` / `$var:kind` & JSON span map), RP-DAG incremental LSP watcher, Rattle/Rain tooling (`proof --audit`, `cache`, `opt-audit`), and Zed packages terminology.",
        "text/markdown",
    ),
    (
        URI_GRAMMAR_SYNTAX,
        "Zed Syntax Grammar (zed/grammar/syntax.peg)",
        "Normative Zed PEG syntax productions (`zed/grammar/syntax.peg`).",
        "text/plain",
    ),
    (
        URI_GRAMMAR_LEXICAL,
        "Zed Lexical Grammar (zed/grammar/lexical.peg)",
        "Normative Zed PEG lexical tokens and literals (`zed/grammar/lexical.peg`).",
        "text/plain",
    ),
    (
        URI_GRAMMAR_NOTATION,
        "Zed Grammar Notation (zed/grammar/notation.peg)",
        "PEG operator notation conventions (`zed/grammar/notation.peg`).",
        "text/plain",
    ),
    (
        URI_SKILLS_INDEX,
        "Zed Skills Index",
        "Deterministic JSON index of all embedded Zed compiler skill topics and prelude digest.",
        "application/json",
    ),
];

pub(crate) const PROMPT_SPECS: &[PromptSpec] = &[
    (
        "zed-authoring",
        "Version-pinned zedpl authoring summary & index for Zed packages (includes @sentinel, disjoint atom rewrites, bounded byte_at/char_at, `with prop: val`, AST match `${var:kind}`/JSON span map, RP-DAG LSP watcher, and Rattle/Rain tooling); drill down into `zed://docs/style-guide`, `zed://grammar/full`, `zed://docs/cli-reference`, and `zed://docs/tooling-sync`.",
        &[A_SEC, A_FOC],
    ),
    (
        "zed-style-guide",
        "Canonical zedpl idiomatic style guide & package durability standards (`docs/ZED_STYLE_GUIDE.md`, `zed://docs/style-guide`).",
        &[A_SEC],
    ),
    (
        "zed-engineering",
        "Durable software engineering standards for moderate-to-large zedpl packages (nested-ring DAG architecture, packages terminology, <=500 LOC, DRY/layer promotion, >=95% coverage, 1x->8x O(n log n) PMU benchmarks, @sentinel, RP-DAG LSP, Rattle/Rain tooling, Markdown docstrings).",
        &[],
    ),
    (
        "zed-cli",
        "Complete zedpl `zedc` compiler command-line reference including Rattle/Rain tooling (`proof --audit`, `cache`, `opt-audit`), `query --ast-match`, and all switches (`docs/CLI_REFERENCE.md`).",
        &[A_SEC],
    ),
    (
        "zed-grammar",
        "Complete normative Zed PEG grammar (`notation.peg` + `lexical.peg` + `syntax.peg`) or a single grammar file.",
        &[A_PART],
    ),
    (
        "zed-skill",
        "Retrieve a specific embedded Zed compiler skill topic as an authoring prompt.",
        &[A_TOP, A_SEC],
    ),
];

/// Concise authoritative sync section appended to MCP authoring prompts (`zedpl`).
pub(crate) const AUTHORING_SYNC_ADDENDUM: &str = r#"## 11. Latest Syntax, Semantics, LSP/MCP & Tooling Sync (`zedpl`)

> **Branding & Package Terminology (`zedpl`):** Official organization, website, and VS Code Marketplace publisher branding is **`zedpl`** (`https://zedpl.org`, `https://github.com/ZedPL/zedc`, `zedpl.zed-language-server`). Always call Zed compiler and library units (`zed/selfhost/*`, `zed/backend/*`, `libzed/*`) **packages** — never "crates" (reserve "crate" strictly for legacy Rust/Cargo crates).

### Explicit `@sentinel` & Disjoint Domain-Atom Rewrite Rules
- **Single-ended in-domain sentinel (0 warnings):** Mark any intentional in-domain fallback value explicitly with `@sentinel`, e.g. `x = xs[i] else #outOfBounds -> @sentinel -1` or parenthesized `@sentinel (-1)` / `@sentinel (a + b)` (`@sentinel` takes zero annotation arguments so `(expr)` is always its operand).
- **Double-ended in-domain sentinel forms (0 warnings):** Cover every overlapping return leaf either per branch (`x = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel MAX`) or by wrapping the whole conditional/block (`x = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else MAX`).
- **Disjoint domain-atom rewrite (0 warnings, omit `@sentinel`):** Rewriting a handled failure atom to a disjoint domain-specific failure atom — e.g. `user = users[uid] else #notFound -> #userNotFound` or `#outOfBounds -> #invalidIndex(i)` — requires no annotation (`W_REDUNDANT_SENTINEL` warns if `@sentinel` is placed on a disjoint failure atom).
- **Fail-closed lints:** Unannotated in-domain fallbacks in `else` arms or degenerate identity-unwrap `match`es (`match xs[i] { #outOfBounds -> -1, v -> v }`) emit `W_SILENT_SENTINEL` (error under `--deny-warnings`). Placing `@sentinel` outside a failure-handler return position (`x = @sentinel 42`) fails closed with `E_MISPLACED_SENTINEL`.

### Bounded `byte_at` / `char_at` Relational Totality
- Guarding `s.byte_at(i)` with relational bounds (`if i >= 0 && i < s.byte_len { s.byte_at(i) } else { 0 }` or `while i < s.byte_len`) proves `s.byte_at(i) : int[0..=255]` statically total (zero `#outOfBounds`).
- Guarding `s.char_at(i)` with relational bounds (`if i >= 0 && i < s.len { s.char_at(i) } else { "" }` or `while i < s.len`) or indexing a constant string literal with a bounded domain (`"0123456789abcdef".char_at(n)` for `n: int[0..=15]`) proves `s.char_at(i) : Utf8String` statically total (zero `#outOfBounds`).

### Shell Pipe `with prop: val` Syntax
- Backtick command pipelines (`design/06-05`) attach explicit options via `with prop: val` and stream via `|` and rightward sink `=>`: `` `grep`["-n", "foo"] with cwd: "/tmp" | `wc`["-l"] `` (also `with env:`, `with timeout:`, `with bytes: true`, `with exit: #capture`, `with stderr: #drop | #merge | m.stderr | fs[p]`).

### Typed AST Structural Match (`${var:kind}` / `$var:kind` Disambiguation & JSON Span Map)
- **Surfaces:** LSP `zed/astSearch`, MCP `lsp_ast_match`, CLI `zedc query --ast-match` / `--sig-match`.
- **Conflict-free `${var:kind}` vs bare `$var:`:** Kind-constrained metavariables use self-delimited `${var:kind}` (e.g. `${tag:atom}`, `${p:ident}`, `${opt:with_opt}`, `${cmd:cmd}`, `${op:cmp}`, `${...args{1..=3}}`, `${g:expr?}`). Bare `$var:` is ALWAYS plain slot `$var` followed by Zed's `:` token, eliminating every conflict with `with prop: val` (`with $prop: $val` and `with ${opt:with_opt}: $val`), typed bindings (`$x: int = $e;`), named arguments, and record fields. Unbraced postfix modifiers (`$x?`, `$x*`, `$x+`, `$x{...}`) fail closed with `E_PAT_UNBRACED_MODIFIER`.
- **Strict `$` uniqueness & `where` relations:** Every named `$sym` is globally unique (`E_PAT_DUPLICATE_SYMBOL`; `$match` is reserved with `E_PAT_RESERVED_SYMBOL`). Cross-slot relations (`same_symbol`, `same_ast`, `same_def`, `same_type`, `subtype`, `disjoint_type`, `overlaps_type`, `in_scope_of`) live in `where`.
- **JSON span map output:** Each entry in `matches[]` is a deterministic JSON map from `"$match"` and every unique `"$sym"` to `{ file, uri, line, col, end_line, end_col, char_offset, end_char_offset, byte_offset, end_byte_offset, lsp_range, span, ast_kind, enclosing_symbol?, file_hash?, inferred_type?, def_location?, present?, matched_count?, elements? }`.

### RP-DAG Incremental LSP Watcher & Rattle/Rain Tooling (`proof --audit`, `cache`, `opt-audit`)
- **RP-DAG incremental LSP watcher:** Partitions workspace state into (1) static inputs (prelude, target config, syntax mode), (2) unchanged dynamic inputs (untouched watched files/overlays reused in `O(1)`), and (3) changed dynamic inputs (watched disk edits + `didOpen`/`didChange` editor overlays), propagating only the minimal reverse-dependency dirty cone with `.zedi` export-signature early cutoff and minimal AST/symbol splicing (`O(|dirty_cone|)`).
- **Rattle/Rain tooling suite:**
  - `zedc proof --audit <SYMBOL> --no-cache` — transitive trust-closure audit & soundness mutation ledger (`verify.proof_audit`, `#pureProved` / `#assumed` / `#unverifiedWaiver`) paired with `zedc kernel-gate` (Lean 4 `--trust=0` baseline lock + 28 bypass scanner + tamper self-tests).
  - `zedc cache [status]` & `zedc cache gc --max-bytes <N>` — global content-addressed bounded-LRU build cache (`$ZED_CACHE_DIR`) with `.zedi` interface-hash cutoff and fail-closed corruption quarantine (`driver.global_cache`).
  - `zedc opt-audit` (alias `opt-ledger`) — optimizer fallback ledger (`opt.fallback_ledger`) tracking missed optimizations, pass/loss counts, hot functions, `--max-fallbacks` / `--strict` CI gates, and LSP inlay hints."#;

/// Concise Rattle/Rain & Phase D/E/F CLI addendum appended to `zed://docs/cli-reference` / `zed-cli`.
pub(crate) const CLI_SYNC_ADDENDUM: &str = r#"## 10. Rattle/Rain & Phase D/E/F Tooling Subcommands (`zedpl`)

| Command | Purpose |
| --- | --- |
| `zedc proof --audit <SYMBOL> --no-cache [--strict] [--json]` | Run Rattle/Rain transitive trust-closure audit & soundness mutation ledger (`#pureProved` / `#assumed` / `#unverifiedWaiver`). |
| `zedc kernel-gate [--self-test] [--json]` | Verify Lean 4 `--trust=0` baseline manifest, scan 28 forbidden bypass patterns, and run tamper self-tests. |
| `zedc cache [status]` / `zedc cache gc --max-bytes <N> [--json]` | Inspect or deterministically evict the global content-addressed LRU build cache (`$ZED_CACHE_DIR`) with `.zedi` export-signature early cutoff and corruption quarantine. |
| `zedc opt-audit [--pass <P>] [--fn <F>] [--max-fallbacks <N>] [--strict] [--json]` | Inspect the optimizer fallback ledger (`opt-ledger`), hot fallback functions, loss counts, and LSP inlay hints. |
| `zedc query --ast-match <PAT> / --sig-match <SIG> [--kind <K>] [--slots-json <J>] [--where-json <J>] [--root <DIR>] [--json]` | Whole-package typed AST structural & signature search using conflict-free `${var:kind}` metavariables (zero conflict with `with prop: val`) emitting `$match`/`$sym` JSON span maps. |
| `zedc lsp [--max-width <N>] [--dot-assign] [--live-patch]` | Stdio LSP server with RP-DAG incremental dirty-cone watching, `textDocument/codeAction` quick-fixes (`@sentinel`, disjoint atom rewrite, `.where(`), trigger-aware completions (`.`, `?`, `:`, `@`, `#`), and `zed/astSearch`. |"#;

static FULL_AUTHORING_PROMPT: LazyLock<String> = LazyLock::new(|| {
    format!(
        "{}\n\n{}\n",
        AUTHORING_PROMPT.trim_end(),
        AUTHORING_SYNC_ADDENDUM
    )
});

static FULL_CLI_REFERENCE: LazyLock<String> =
    LazyLock::new(|| format!("{}\n\n{}\n", CLI_REFERENCE.trim_end(), CLI_SYNC_ADDENDUM));

static ENGINEERING_PROMPT: LazyLock<String> = LazyLock::new(|| {
    let base = extract_markdown_section(AUTHORING_PROMPT, "10. Durable")
        .unwrap_or_else(|| AUTHORING_PROMPT.to_owned());
    format!("{}\n\n{}\n", base.trim_end(), AUTHORING_SYNC_ADDENDUM)
});

/// Returns the full version-pinned authoring prompt synced with latest `zedpl` rules.
#[must_use]
pub(crate) fn full_authoring_prompt() -> &'static str {
    &FULL_AUTHORING_PROMPT
}

/// Returns the full `zedc` CLI reference synced with Rattle/Rain & Phase D/E/F tooling.
#[must_use]
pub(crate) fn full_cli_reference() -> &'static str {
    &FULL_CLI_REFERENCE
}

/// Returns the durable software engineering prompt synced with `zedpl` packages & tooling policies.
#[must_use]
pub(crate) fn engineering_sync_prompt() -> &'static str {
    &ENGINEERING_PROMPT
}
