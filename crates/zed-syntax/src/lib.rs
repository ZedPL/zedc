//! Lexer, flat-arena AST, Pratt/RD parser, minimal-parentheses formatter,
//! structured syntax diagnostics, PEG grammar verifier, and corpus harness for Zed.
//!
//! All passes are pure value-to-value pipelines with flat `Vec`-backed arenas
//! and `Copy` `u32` handles: zero `Box<Expr>` recursion, zero `Rc`/`Arc`,
//! zero global state, and `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

pub mod ast;
pub mod ast_eq;
pub mod compat;
pub mod corpus;
pub mod diag;
mod diag_convert;
mod diag_dot_assign;
pub mod error;
pub mod format;
pub mod lexer;
pub mod outline_scan;
pub mod parser;
pub mod peg;
pub mod token;
pub mod user_grammar;

// Root compatibility re-exports matching the Wave-0 (`a0f6e8d36`) public API
// consumed by `zed-check` and `zed-driver`.
pub use compat::{AstArena, BinOp, Decl, DeclId, Expr, ExprId};
pub use error::{MixedIfRepair, SyntaxError};
pub use lexer::{Lexed, decode_string_literal, lex, lex_recovering};
pub use token::{FloatSuffix, Keyword, Token, TokenKind};

// Ergonomic re-exports for the modular L0–L2+ surface frontend, diagnostics, and M0-03 tools.
pub use ast::{
    BindDestructShape, BoundaryItem, DotBindMeta, DotLoopSyntaxSummary, FrameLookbackSite,
    GenVarUpdate, GenVarUpdateKind, IfStyle, IndexKey, InitTarget, InitialInfo, InterfaceMember,
    LoopKind, LoopSyntaxSummary, PatId, RecDestructField, SortDir, StepLocalInfo, StmtId, StopKind,
    StopSite, StructLaw, SyntaxMode, TypeId, analyze_loop_body_syntax, analyze_loop_syntax,
    analyze_loop_syntax_ext, collect_loop_primed_targets, extract_mut_root_var, is_primed_name,
    primed_base_name,
};
pub use ast_eq::{
    AstMismatch, ast_structurally_equal, check_exprs_structurally_equal,
    check_modules_structurally_equal, check_modules_structurally_equal_with_mode,
};
pub use corpus::{CorpusEntry, CorpusError, CorpusLexSummary, CorpusManifest, ProgramLayout};
pub use diag::{
    RepairApplyError, SyntaxDiag, SyntaxEdit, SyntaxLabel, SyntaxRepair, SyntaxSeverity,
    syntax_error_to_diag, syntax_errors_to_diags,
};
pub use format::{
    CANON_INDENT_WIDTH, CANON_INDENT_WIDTH_4, CANON_LINE_WIDTH, CanonFmtConfig,
    CanonicalFormatError, CanonicalFormatOutput, CommentReflowEdit, DocArena, DocId, FormatOptions,
    IndentWidth, WHERE_MATCH_SKIP_ATOM, canon4, canon4_imports_packed, canon4_max_line_cols,
    format_expr, format_expr_with_mode, format_module, format_module_4space,
    format_module_canonical, format_module_canonical_with_indent,
    format_module_canonical_with_mode, format_module_with_config, format_module_with_mode,
    format_pat, format_source_4space, format_source_canonical, format_source_canonical_with_indent,
    format_source_canonical_with_mode, format_source_canonical_with_options,
    format_source_canonical_with_options_and_indent, format_source_with_config, format_stmt,
    format_stmt_with_mode, format_type, reflow_comment_at_cursor, reflow_comment_block,
    split_where_match_body, verify_formatted_ast_equality,
};
pub use outline_scan::{
    MAX_OUTLINE_BYTES, OutlineError, OutlineErrorKind, OutlineItem, OutlineItemKind, OutlineScan,
    RelSpan, scan_outline, scan_outline_into,
};
pub use parser::{
    ParseOutput, parse_expr, parse_expr_with_mode, parse_module, parse_module_with_mode,
    parse_module_with_prelude, parse_pat, parse_type,
};
pub use peg::{
    ClauseId, CompiledPeg, LEXICAL_EXTERNAL_RULES, MatchId, MatchNode, PegAlt, PegError,
    PegExecError, PegExpr, PegGrammar, PegParseResult, PegParseStats, PegReport, PegRule, PegTree,
    RuleId, RuleSummary, SYNTAX_EXTERNAL_RULES, parse_peg, verify_peg,
};
