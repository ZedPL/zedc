//! Request, capture record, and response envelope models for Ch. VI.6 AST matching.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::PathBuf;

use zed_syntax::SyntaxMode;

use super::{
    DEFAULT_MAX_BACKTRACK_STEPS, DEFAULT_MAX_FILES, DEFAULT_MAX_MATCHES, QueryKind, SigTypeMode,
    SlotKind, TypeMatchMode,
};

/// Complete AST pattern and/or type-signature search request.
#[derive(Clone, Debug)]
pub struct AstMatchRequest {
    /// Optional surface AST pattern string.
    pub pattern: Option<String>,
    /// Optional type-signature pattern string.
    pub signature: Option<String>,
    /// Pattern entry root (`Auto` when omitted).
    pub kind: QueryKind,
    /// Optional declaration kind filter for `kind: "signature"`.
    pub decl_kinds: Vec<String>,
    /// Per-slot constraints keyed by normalized symbol name (without leading `$`).
    pub slots: BTreeMap<String, SlotConstraint>,
    /// Cross-slot structural and semantic relations.
    pub where_clauses: Vec<WherePred>,
    /// Override default container ordering (`None` = per-container Ch. VI.6 default).
    pub ordered: Option<bool>,
    /// Signature matching mode (`Structural` default).
    pub sig_type_mode: SigTypeMode,
    /// Optional workspace root directory.
    pub root: Option<PathBuf>,
    /// Optional path glob filters (workspace-relative).
    pub globs: Vec<String>,
    /// Optional explicit list of file paths.
    pub files: Vec<PathBuf>,
    /// Maximum `.zed` files scanned (default `10_000`).
    pub max_files: usize,
    /// Maximum matches returned (default `1_000`).
    pub max_matches: usize,
    /// Pagination offset (default `0`).
    pub offset: usize,
    /// Emit `inferred_type` on captures even without type constraints.
    pub include_types: bool,
    /// Emit `def_location` on symbol captures even without def constraints.
    pub include_defs: bool,
    /// Only match pure functions/methods.
    pub pure_only: bool,
    /// Only match functions/methods without write effects.
    pub no_writes: bool,
    /// Only match exported (non-local) declarations.
    pub exported_only: bool,
    /// Optional method receiver type filter.
    pub receiver_type: Option<String>,
    /// Optional return type overlap filter.
    pub return_overlaps: Option<String>,
    /// Fail-closed backtrack step cap for unordered containers.
    pub max_backtrack_steps: usize,
    /// Syntax mode for parsing target files.
    pub syntax_mode: SyntaxMode,
}

impl Default for AstMatchRequest {
    fn default() -> Self {
        Self {
            pattern: None,
            signature: None,
            kind: QueryKind::Auto,
            decl_kinds: Vec::new(),
            slots: BTreeMap::new(),
            where_clauses: Vec::new(),
            ordered: None,
            sig_type_mode: SigTypeMode::Structural,
            root: None,
            globs: Vec::new(),
            files: Vec::new(),
            max_files: DEFAULT_MAX_FILES,
            max_matches: DEFAULT_MAX_MATCHES,
            offset: 0,
            include_types: false,
            include_defs: false,
            pure_only: false,
            no_writes: false,
            exported_only: false,
            receiver_type: None,
            return_overlaps: None,
            max_backtrack_steps: DEFAULT_MAX_BACKTRACK_STEPS,
            syntax_mode: SyntaxMode::DotAssign,
        }
    }
}

impl AstMatchRequest {
    /// Returns true if Phase-2 LSP resolution or type-checking is required.
    #[must_use]
    pub fn needs_phase2(&self) -> bool {
        self.kind == QueryKind::Signature
            || self.signature.is_some()
            || self.include_types
            || self.include_defs
            || self.pure_only
            || self.no_writes
            || self.receiver_type.is_some()
            || self.return_overlaps.is_some()
            || self
                .slots
                .values()
                .any(|c| c.ty.is_some() || c.pure.is_some())
            || self.where_clauses.iter().any(WherePred::needs_phase2)
    }

    /// Normalizes a `"$name"` or `"name"` key to bare `"name"`.
    #[must_use]
    pub fn norm_sym_key(raw: &str) -> String {
        raw.trim()
            .strip_prefix('$')
            .unwrap_or_else(|| raw.trim())
            .to_owned()
    }
}

/// LSP 3.17 `{ line, character }` position (0-based line, 0-based UTF-16 code units).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LspPos {
    /// 0-based line number.
    pub line: u32,
    /// 0-based UTF-16 code unit offset within line.
    pub character: u32,
}

/// Definition location emitted when resolver ran or `include_defs: true`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DefLocation {
    /// Workspace-relative POSIX path.
    pub file: String,
    /// Canonical `file://...` URI.
    pub uri: String,
    /// 1-based line number.
    pub line: u32,
    /// 0-based Unicode scalar index within `line`.
    pub col: u32,
}

/// Rich location-and-semantics record for `"$match"` and every named `"$sym"` (Ch. VI.6 §6.6).
#[derive(Clone, Debug)]
pub struct CaptureRecord {
    /// Workspace-relative POSIX path.
    pub file: String,
    /// Canonical `file://...` URI.
    pub uri: String,
    /// 1-based start line.
    pub line: u32,
    /// 0-based Unicode scalar start column.
    pub col: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 0-based Unicode scalar end column (exclusive).
    pub end_col: u32,
    /// 0-based Unicode scalar offset from file start.
    pub char_offset: usize,
    /// 0-based Unicode scalar end offset (exclusive).
    pub end_char_offset: usize,
    /// 0-based UTF-8 byte start offset.
    pub byte_offset: usize,
    /// 0-based UTF-8 byte end offset (exclusive).
    pub end_byte_offset: usize,
    /// LSP 3.17 start position.
    pub lsp_start: LspPos,
    /// LSP 3.17 end position.
    pub lsp_end: LspPos,
    /// Exact source text substring.
    pub span: String,
    /// Exact AST node variant name (`"Expr::Match"`, `"Pat::Atom"`, etc.).
    pub ast_kind: String,
    /// Innermost enclosing symbol name (populated on `"$match"`).
    pub enclosing_symbol: Option<String>,
    /// BLAKE3 hex digest (`"blake3:..."`, populated on `"$match"`).
    pub file_hash: Option<String>,
    /// Canonical resolved Zed type string (when Phase-2 typing ran).
    pub inferred_type: Option<String>,
    /// True when signature was inferred rather than explicitly annotated.
    pub inferred: Option<bool>,
    /// Resolved symbol definition location (when resolver ran).
    pub def_location: Option<DefLocation>,
    /// Presence flag on `?` optional slots.
    pub present: Option<bool>,
    /// Matched element count on variadic slots.
    pub matched_count: Option<usize>,
    /// Per-element records on variadic slots.
    pub elements: Option<Vec<CaptureRecord>>,
}

/// One match entry: ordered `(symbol_key, CaptureRecord)` pairs (`"$match"` first).
#[derive(Clone, Debug)]
pub struct AstMatchEntry {
    /// Deterministic ordered pairs: `"$match"` first, then `"$sym"` in declaration order.
    pub entries: Vec<(String, CaptureRecord)>,
}

impl AstMatchEntry {
    /// Looks up a record by key (`"$match"` or `"$sym"`).
    #[must_use]
    pub fn get(&self, key: &str) -> Option<&CaptureRecord> {
        self.entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// Returns the `"$match"` root record.
    #[must_use]
    pub fn root(&self) -> Option<&CaptureRecord> {
        self.get("$match")
    }
}

/// Complete AST / signature search response envelope (Ch. VI.6 §6.6).
#[derive(Clone, Debug)]
pub struct AstMatchResponse {
    /// Resolved query root kind (`"expr"`, `"signature"`, etc.).
    pub query_kind: String,
    /// Total `.zed` files examined.
    pub files_scanned: usize,
    /// Files that survived Phase-1 token pre-filter and were parsed.
    pub files_parsed: usize,
    /// Files that entered Phase-2 LSP resolution / type-checking.
    pub files_typechecked: usize,
    /// Total matches found before `offset`/`max_matches` slicing.
    pub total_matches: usize,
    /// True when matches were sliced by `max_matches` or file scan hit `max_files`.
    pub truncated: bool,
    /// Ordered match entries (each rendered as a JSON object `"$sym" -> CaptureRecord`).
    pub matches: Vec<AstMatchEntry>,
}

/// Polarity filter for `.x = e;` dot-exposed bindings.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DotExposedFilter {
    /// Must be dot-exposed (`.x = e;`).
    True,
    /// Must be block-local (`x = e;`).
    False,
    /// Match either polarity.
    Any,
}

/// Surface style filter for `if` expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IfStyleFilter {
    /// `if c { ... }`
    Block,
    /// `if c then ... else ...`
    ThenElse,
    /// Match either style.
    Any,
}

/// Cross-slot structural or semantic relation in `where` (Ch. VI.6 §6.4.2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WherePred {
    /// Phase 1: `SymId == SymId`.
    SameSymbol(String, String),
    /// Phase 1: `SymId != SymId`.
    NotSameSymbol(String, String),
    /// Phase 1: trivia-insensitive structural AST equality.
    SameAst(String, String),
    /// Phase 1: structural AST inequality.
    NotSameAst(String, String),
    /// Phase 2: identical resolved `DefId`.
    SameDef(String, String),
    /// Phase 2: distinct resolved `DefId`.
    NotSameDef(String, String),
    /// Phase 2: canonical resolved types are equivalent.
    SameType(String, String),
    /// Phase 2: canonical resolved types are not equivalent.
    NotSameType(String, String),
    /// Phase 2: `type(a) <: type(b)`.
    Subtype(String, String),
    /// Phase 2: `type(a) ∩ type(b) == ∅`.
    DisjointType(String, String),
    /// Phase 2: `type(a) ∩ type(b) != ∅`.
    OverlapsType(String, String),
    /// Phase 2: `$use` is lexically nested inside the scope introduced by `$bind`.
    InScopeOf(String, String),
}

impl WherePred {
    /// Returns the two symbol names (without leading `$`) referenced by this predicate.
    #[must_use]
    pub fn symbols(&self) -> (&str, &str) {
        match self {
            Self::SameSymbol(a, b)
            | Self::NotSameSymbol(a, b)
            | Self::SameAst(a, b)
            | Self::NotSameAst(a, b)
            | Self::SameDef(a, b)
            | Self::NotSameDef(a, b)
            | Self::SameType(a, b)
            | Self::NotSameType(a, b)
            | Self::Subtype(a, b)
            | Self::DisjointType(a, b)
            | Self::OverlapsType(a, b)
            | Self::InScopeOf(a, b) => (a.as_str(), b.as_str()),
        }
    }

    /// Returns true if this predicate requires Phase-2 LSP resolution or type checking.
    #[must_use]
    pub const fn needs_phase2(&self) -> bool {
        matches!(
            self,
            Self::SameDef(..)
                | Self::NotSameDef(..)
                | Self::SameType(..)
                | Self::NotSameType(..)
                | Self::Subtype(..)
                | Self::DisjointType(..)
                | Self::OverlapsType(..)
                | Self::InScopeOf(..)
        )
    }
}

/// Per-slot constraint entry from `"slots": { "$name": { ... } }` (Ch. VI.6 §6.4.1).
#[derive(Clone, Debug, Default)]
pub struct SlotConstraint {
    /// Optional kind refinement/override.
    pub kind: Option<SlotKind>,
    /// Minimum cardinality for variadic slots.
    pub min: Option<usize>,
    /// Maximum cardinality for variadic slots.
    pub max: Option<usize>,
    /// Exact spelling allowlist.
    pub in_values: Vec<String>,
    /// Exact spelling denylist.
    pub not_in_values: Vec<String>,
    /// Linear-time pattern matched against captured text.
    pub regex: Option<String>,
    /// Zed type-pattern string triggering Phase-2 typing.
    pub ty: Option<String>,
    /// Type comparison mode (default: `Exact`).
    pub type_mode: TypeMatchMode,
    /// Required `@annotations` on captured node.
    pub has_annot: Vec<String>,
    /// Forbidden `@annotations` on captured node.
    pub lacks_annot: Vec<String>,
    /// Effect purity filter.
    pub pure: Option<bool>,
    /// Primed identifier filter (`x'`).
    pub primed: Option<bool>,
    /// Dot-exposed binding polarity override.
    pub dot_exposed: Option<DotExposedFilter>,
    /// `if` surface style override.
    pub if_style: Option<IfStyleFilter>,
    /// For `atom` slots: requires payload (`true`) or bare atom (`false`).
    pub has_payload: Option<bool>,
}
