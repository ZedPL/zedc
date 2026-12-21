//! Typed structural AST pattern and type-signature matcher (Ch. VI.6).
//!
//! Implements self-delimited `${...}` metavariables, strict global `$` symbol
//! uniqueness (`E_PAT_DUPLICATE_SYMBOL`), all 11 pattern roots, 10 grammatical
//! host categories, per-slot constraints, cross-slot `where` relations,
//! whole-codebase two-phase `O(N log N)` scanning, and rich `CaptureRecord`
//! output keyed by `"$match"` and each unique `"$sym"`.

#![forbid(unsafe_code)]

pub mod json_render;
mod lex_util;
mod line_index;
pub mod matcher;
mod matcher_core;
mod matcher_pat;
mod matcher_seq;
mod matcher_seq_ext;
mod matcher_shell;
mod matcher_walk;
mod matcher_where;
mod model;
mod parse_shell;
pub mod pattern_lex;
pub mod pattern_parse;
mod prefilter;
pub mod sig_match;
mod sig_match_util;
mod type_lower;
pub mod workspace_scan;

use std::fmt;

pub use json_render::{
    render_ast_match_json, render_ast_match_text, write_ast_match_response_fields,
};
pub use line_index::{LineIndex, match_simple_pattern};
pub use matcher::{match_ast_in_source, match_compiled_unit};
pub use model::{
    AstMatchEntry, AstMatchRequest, AstMatchResponse, CaptureRecord, DefLocation, DotExposedFilter,
    IfStyleFilter, LspPos, SlotConstraint, WherePred,
};
pub use pattern_lex::{PatToken, PatTokenKind, SlotQuant, SlotSpec, lex_pattern};
pub use pattern_parse::{CompiledPattern, PatternArena, PatternRoot, compile_pattern};
pub use sig_match::{CompiledSigPattern, compile_sig_pattern, match_signature_in_unit};
pub use workspace_scan::{
    ast_match_source, ast_match_with_session, ast_match_workspace, collect_workspace_zed_files,
};

/// Default maximum `.zed` files scanned per query (no 256-file cap).
pub const DEFAULT_MAX_FILES: usize = 10_000;
/// Default maximum matches returned per query.
pub const DEFAULT_MAX_MATCHES: usize = 1_000;
/// Default fail-closed backtrack step limit for unordered containers.
pub const DEFAULT_MAX_BACKTRACK_STEPS: usize = 4_096;

/// Structured pattern compilation error with Ch. VI.6 normative error code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatError {
    /// Normative diagnostic code (`E_PAT_*`).
    pub code: &'static str,
    /// Human-readable error message.
    pub message: String,
    /// Primary byte span in pattern source.
    pub span: Option<(usize, usize)>,
    /// Secondary byte span (e.g. duplicate symbol declaration).
    pub second_span: Option<(usize, usize)>,
    /// Deterministic repair suggestion.
    pub suggestion: Option<String>,
}

impl PatError {
    /// Constructs a new `PatError` with code and message.
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            span: None,
            second_span: None,
            suggestion: None,
        }
    }

    /// Attaches a primary span.
    #[must_use]
    pub const fn with_span(mut self, start: usize, end: usize) -> Self {
        self.span = Some((start, end));
        self
    }

    /// Attaches a secondary span.
    #[must_use]
    pub const fn with_second_span(mut self, start: usize, end: usize) -> Self {
        self.second_span = Some((start, end));
        self
    }

    /// Attaches a deterministic repair suggestion.
    #[must_use]
    pub fn with_suggestion(mut self, s: impl Into<String>) -> Self {
        self.suggestion = Some(s.into());
        self
    }
}

impl fmt::Display for PatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)?;
        if let Some(s) = &self.suggestion {
            write!(f, " (suggestion: {s})")?;
        }
        Ok(())
    }
}

impl std::error::Error for PatError {}

/// All 11 normative pattern entry roots plus deterministic `"auto"`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum QueryKind {
    /// Deterministic automatic root resolution (Ch. VI.6 §6.3.1).
    #[default]
    Auto,
    /// Expression root (`Expr`).
    Expr,
    /// Single statement root (`Item` / `Decl` inside block).
    Stmt,
    /// Contiguous statement subsequence root (`Item* Expr?`).
    Stmts,
    /// Top-level or nested declaration root (`UnitItem`).
    Decl,
    /// Type expression root (`Type`).
    Type,
    /// Pattern root (`Pattern`).
    Pat,
    /// Match arm root (`Arm`).
    Arm,
    /// Else arm root (`'else'? ElseArm`).
    ElseArm,
    /// Annotation root (`Annot`).
    Annot,
    /// Whole compilation unit root (`UnitItem* END`).
    Unit,
    /// Callable / item type-signature root (`Arrow` / `Type`).
    Signature,
}

impl QueryKind {
    /// Parses a normative `kind` string.
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim() {
            "auto" => Some(Self::Auto),
            "expr" => Some(Self::Expr),
            "stmt" => Some(Self::Stmt),
            "stmts" => Some(Self::Stmts),
            "decl" => Some(Self::Decl),
            "type" => Some(Self::Type),
            "pat" => Some(Self::Pat),
            "arm" => Some(Self::Arm),
            "else_arm" => Some(Self::ElseArm),
            "annot" => Some(Self::Annot),
            "unit" => Some(Self::Unit),
            "signature" => Some(Self::Signature),
            _ => None,
        }
    }

    /// Canonical lowercase name for JSON output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Expr => "expr",
            Self::Stmt => "stmt",
            Self::Stmts => "stmts",
            Self::Decl => "decl",
            Self::Type => "type",
            Self::Pat => "pat",
            Self::Arm => "arm",
            Self::ElseArm => "else_arm",
            Self::Annot => "annot",
            Self::Unit => "unit",
            Self::Signature => "signature",
        }
    }
}

/// All normative `SlotKind` variants from Ch. VI.6 §6.2.1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SlotKind {
    /// Any expression.
    Expr,
    /// Any statement.
    Stmt,
    /// Block item or declaration.
    Item,
    /// Declaration.
    Decl,
    /// Type expression.
    Type,
    /// Pattern.
    Pat,
    /// Block expression (`{ ... }`).
    Block,
    /// Identifier (`ident` or `sym`).
    Ident,
    /// Dotted path.
    Path,
    /// Atom (`#tag` or `#tag(...)`).
    Atom,
    /// Annotation (`@name` or `@name(...)`).
    Annot,
    /// Field name.
    Field,
    /// Method name.
    Method,
    /// Facet name.
    Facet,
    /// Binder (`Name` or `_`).
    Bind,
    /// Any literal.
    Lit,
    /// Integer literal.
    Int,
    /// Float literal.
    Float,
    /// Rational literal.
    Rat,
    /// String literal.
    StringLit,
    /// Interpolated string literal.
    StringInterp,
    /// Boolean literal.
    BoolLit,
    /// Any binary operator (`op` / `binop`).
    BinOp,
    /// Comparison binary operator (`==`, `!=`, `<`, `<=`, `>`, `>=`).
    Cmp,
    /// Arithmetic binary operator (`+`, `-`, `*`, `/`, `div`, `mod`, `^`, `++`).
    Arith,
    /// Logical binary operator (`&&`, `||`, `&&&`, `|||`).
    Logic,
    /// Unary operator (`-`, `!`).
    UnOp,
    /// Range operator (`..<`, `..=`, `..`).
    RangeOp,
    /// Infix operator (`~op~`).
    Infix,
    /// Match arm.
    Arm,
    /// Else arm.
    ElseArm,
    /// Function/method parameter.
    Param,
    /// Call argument.
    Arg,
    /// Record field.
    RecField,
    /// `with` update.
    Update,
    /// Display set/map entry.
    Entry,
    /// `for` generator.
    Gen,
    /// Struct field.
    StructField,
    /// Interface member.
    IfaceMember,
    /// Type argument.
    TypeArg,
    /// Type parameter.
    TypeParam,
    /// Record type field.
    TypeField,
    /// Bracket refinement item.
    Refine,
    /// Array shape dimension.
    ShapeDim,
    /// Test table case.
    TestCase,
    /// Index key.
    IndexKey,
    /// Shell backtick command (`design/06-05`).
    Cmd,
    /// Shell `with` option key (`design/06-05`).
    WithOpt,
}

impl SlotKind {
    /// Parses a normative `SlotKind` name.
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim() {
            "expr" => Some(Self::Expr),
            "stmt" => Some(Self::Stmt),
            "item" => Some(Self::Item),
            "decl" => Some(Self::Decl),
            "type" => Some(Self::Type),
            "pat" => Some(Self::Pat),
            "block" => Some(Self::Block),
            "ident" | "sym" => Some(Self::Ident),
            "path" => Some(Self::Path),
            "atom" => Some(Self::Atom),
            "annot" => Some(Self::Annot),
            "field" => Some(Self::Field),
            "method" | "fn" | "callee" => Some(Self::Method),
            "facet" => Some(Self::Facet),
            "bind" => Some(Self::Bind),
            "lit" | "const" => Some(Self::Lit),
            "int" => Some(Self::Int),
            "float" => Some(Self::Float),
            "rat" => Some(Self::Rat),
            "string" => Some(Self::StringLit),
            "string_interp" => Some(Self::StringInterp),
            "bool" => Some(Self::BoolLit),
            "op" | "binop" => Some(Self::BinOp),
            "cmp" => Some(Self::Cmp),
            "arith" => Some(Self::Arith),
            "logic" => Some(Self::Logic),
            "unop" => Some(Self::UnOp),
            "range_op" => Some(Self::RangeOp),
            "infix" => Some(Self::Infix),
            "arm" => Some(Self::Arm),
            "else_arm" => Some(Self::ElseArm),
            "param" => Some(Self::Param),
            "arg" => Some(Self::Arg),
            "rec_field" => Some(Self::RecField),
            "update" => Some(Self::Update),
            "entry" => Some(Self::Entry),
            "gen" => Some(Self::Gen),
            "struct_field" => Some(Self::StructField),
            "iface_member" => Some(Self::IfaceMember),
            "type_arg" => Some(Self::TypeArg),
            "type_param" => Some(Self::TypeParam),
            "type_field" => Some(Self::TypeField),
            "refine" => Some(Self::Refine),
            "shape_dim" => Some(Self::ShapeDim),
            "test_case" => Some(Self::TestCase),
            "index_key" => Some(Self::IndexKey),
            "cmd" => Some(Self::Cmd),
            "with_opt" => Some(Self::WithOpt),
            _ => None,
        }
    }

    /// Returns true if this slot kind is an infix binary/range operator.
    #[must_use]
    pub const fn is_infix_op(self) -> bool {
        matches!(
            self,
            Self::BinOp | Self::Cmp | Self::Arith | Self::Logic | Self::RangeOp | Self::Infix
        )
    }

    /// Returns true if this slot kind is a prefix unary operator.
    #[must_use]
    pub const fn is_unary_op(self) -> bool {
        matches!(self, Self::UnOp)
    }
}

/// Type-checking relation mode for `slots["$x"].type` (Ch. VI.6 §6.4.1).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TypeMatchMode {
    /// Exact semantic equivalence (`is_equiv`, default per §6.4.1).
    #[default]
    Exact,
    /// `inferred <: spec`.
    Subtype,
    /// `spec <: inferred`.
    Supertype,
    /// Non-empty intersection `inferred ∩ spec != ∅`.
    Overlaps,
    /// Empty intersection `inferred ∩ spec == ∅`.
    Disjoint,
    /// Assignable (`inferred <: spec`).
    Assignable,
}

impl TypeMatchMode {
    /// Parses a `type_mode` string.
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim() {
            "exact" => Some(Self::Exact),
            "subtype" => Some(Self::Subtype),
            "supertype" => Some(Self::Supertype),
            "overlaps" => Some(Self::Overlaps),
            "disjoint" => Some(Self::Disjoint),
            "assignable" => Some(Self::Assignable),
            _ => None,
        }
    }
}

/// Type-signature comparison mode (Ch. VI.6 §6.5).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SigTypeMode {
    /// Structural type-tree match with order-insensitive `|`/`&` unions.
    #[default]
    Structural,
    /// Callable subtyping (contravariant params, covariant return).
    Subtype,
    /// Candidate union contains all queried union arms.
    UnionContains,
}

impl SigTypeMode {
    /// Parses a signature `type_mode` string.
    #[must_use]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim() {
            "structural" => Some(Self::Structural),
            "subtype" => Some(Self::Subtype),
            "union_contains" => Some(Self::UnionContains),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
