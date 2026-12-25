# Part II — Lexical and Syntactic Structure

[Specification Index](../README.md) › Part II

Part II defines the exact lexical grammar, surface syntax, syntactic disambiguation rules, kernel desugaring contract, and canonical minimal-parentheses formatting for Zed.

Every rule in this part is strictly synchronized with the executable grammar files and parser/formatter packages in this repository:

- **Lexical PEG:** [`../../zed/grammar/lexical.peg`](../../zed/grammar/lexical.peg)
- **Syntactic PEG:** [`../../zed/grammar/syntax.peg`](../../zed/grammar/syntax.peg)
- **Documentation Fence PEG:** [`../../zed/grammar/notation.peg`](../../zed/grammar/notation.peg)
- **Lexer Implementation:** [`../../zed/selfhost/syntax/lexer.zed`](../../zed/selfhost/syntax/lexer.zed) and [`../../zed/selfhost/syntax/lexer/literal.zed`](../../zed/selfhost/syntax/lexer/literal.zed)
- **Formatter Implementation:** [`../../zed/selfhost/syntax/format.zed`](../../zed/selfhost/syntax/format.zed), [`../../zed/selfhost/syntax/format/expr.zed`](../../zed/selfhost/syntax/format/expr.zed), and [`../../zed/selfhost/syntax/format/ty_pat.zed`](../../zed/selfhost/syntax/format/ty_pat.zed)

## Chapters

1. **[Lexical Structure](01-lexical-structure.md)** — Source encoding (UTF-8 NFC, BOM ban), `Bidi_Control` rejection, ASCII identifiers, 36 reserved keywords, numeric and string literals, interpolation, atoms, annotations, infix tokens, comments, and lexical errors.
2. **[Surface Grammar & Desugaring](02-grammar-and-surface.md)** — PEG notation, the `HEAD` flag, 15-tier expression precedence ladder, type and pattern ladders, remap and join-pattern calculus, embedded `grammar` blocks, `DocFence` notation, static-rejection recovery rules, kernel desugaring, and built-in annotations, facets, and forms organized by conceptual stratum.
3. **[Canonical Minimal-Parentheses Formatting](03-canonical-formatting.md)** — Round-trip AST preservation, fixed-point idempotency, exact expression and type precedence tables, block-start and head-safety guards, canonical spacing rules, and comment/trivia preservation.

## Syntactic Monotonicity Guarantee (Normative)

Per Pillar `P13(3)` ([I.1](../01-philosophy-and-overview/01-design-philosophy.md)), Zed's grammar **SHALL** satisfy strict syntactic monotonicity across core and optional language strata:

1. **No optional feature alters a core parse:** Any source text accepted by the core grammar **MUST** parse to the exact same AST when optional verification, staging, grammar, or target extensions are present.
2. **No core production requires an optional rule:** Every core grammar rule **MAY** reference an optional-stratum rule only inside an optional (`?`) or zero-or-more (`*`) sub-expression that never fires on core source text.

This monotonicity invariant is mechanically verified across the 31-program reference corpus ([`../../zed/corpus/`](../../zed/corpus/)) and grammar test suite by `zed-syntax`.
