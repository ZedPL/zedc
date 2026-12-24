//! Stage 2 fragment-entry pattern compiler implementing Ch. VI.6 §6.3.
//!
//! Supports all 11 normative pattern entry roots (`expr`, `stmt`, `stmts`,
//! `decl`, `type`, `pat`, `arm`, `else_arm`, `annot`, `unit`, `signature`,
//! plus deterministic `"auto"` resolution) and lowers into a dedicated
//! `PatternArena` strictly separate from production `AstArena`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::ast::{
    Annot, AstArena, Decl, DeclId, ElseArm, Expr, ExprId, MatchArm, Pat, PatId, StmtId,
    TypeId as SurfTypeId,
};
use zed_syntax::{SyntaxMode, parse_expr_with_mode, parse_module_with_mode, parse_pat, parse_type};

use super::parse_shell::{
    count_top_level_semicolons, has_top_level_assign, has_top_level_char,
    has_top_level_space_after_annot, has_trailing_after_semi, rewrite_tokens_to_zed,
    starts_with_decl_kw, starts_with_stmt_kw, try_parse_shell_pipe,
};
use super::pattern_lex::{LexedPattern, SlotSpec, lex_pattern};
use super::prefilter::{StructuralFingerprint, extract_fingerprint};
use super::{PatError, QueryKind, SlotConstraint, WherePred};

/// Dedicated pattern AST arena (separate from production compilation `AstArena`).
#[derive(Debug)]
pub struct PatternArena {
    /// Underlying flat `u32`-indexed syntax arena holding only pattern nodes.
    pub ast: AstArena,
    /// Interner scoped exclusively to this compiled pattern.
    pub interner: Interner,
}

/// Forward-compatible shell command / `with` / pipe pattern (Ch. VI.6 §6.3.2 Cat. 9).
#[derive(Clone, Debug)]
pub struct ShellPipePattern {
    /// Slot ID for the backtick command (`${cmd:cmd}`), or literal command text.
    pub cmd_slot: Option<u32>,
    /// Literal command text when not a slot.
    pub cmd_literal: Option<String>,
    /// Optional `[...]` argument slot ID (`$...args`).
    pub args_slot: Option<u32>,
    /// `with <opt>: <val>` clauses (`(opt_slot_or_lit, val_slot_or_lit)`).
    pub with_opts: Vec<(SlotOrLit, SlotOrLit)>,
    /// True if followed by `| <next>`.
    pub has_pipe: bool,
    /// Slot or literal for the RHS of `|`.
    pub pipe_next: Option<SlotOrLit>,
}

/// Either a slot ID or a literal token string in Category 9 shell patterns.
#[derive(Clone, Debug)]
pub enum SlotOrLit {
    /// Metavariable slot ID.
    Slot(u32),
    /// Concrete literal token.
    Lit(String),
}

/// Root node of a compiled AST pattern covering all 10 structural roots
/// (the 11th root, `Signature`, compiles via [`super::sig_match::compile_sig_pattern`]).
#[derive(Clone, Debug)]
pub enum PatternRoot {
    /// Expression root (`kind: "expr"`).
    Expr(ExprId),
    /// Single statement root (`kind: "stmt"`).
    Stmt(StmtId),
    /// Contiguous statement subsequence root (`kind: "stmts"`).
    Stmts(Vec<StmtId>, Option<ExprId>),
    /// Single declaration root (`kind: "decl"`).
    Decl(DeclId),
    /// Whole compilation unit root (`kind: "unit"`).
    Unit(Vec<DeclId>),
    /// Type expression root (`kind: "type"`).
    Type(SurfTypeId),
    /// Pattern root (`kind: "pat"`).
    Pat(PatId),
    /// Match arm root (`kind: "arm"`).
    Arm(MatchArm),
    /// Else arm root (`kind: "else_arm"`).
    ElseArm(ElseArm),
    /// Annotation root (`kind: "annot"`).
    Annot(Annot),
    /// Category 9 shell command / `with` / pipe pattern.
    ShellPipe(ShellPipePattern),
}

/// Compiled AST pattern ready for Phase-1 pre-filtering and iterative matching.
#[derive(Debug)]
pub struct CompiledPattern {
    /// Resolved query root kind (`"expr"`, `"stmt"`, etc.).
    pub resolved_kind: QueryKind,
    /// Dedicated pattern arena + interner.
    pub arena: PatternArena,
    /// Parsed root node.
    pub root: PatternRoot,
    /// All slot specs in declaration order.
    pub slots: Vec<SlotSpec>,
    /// Fast `SymId -> slot_id` lookup for synthetic sentinel identifiers.
    pub slots_by_sym: FastHashMap<SymId, u32>,
    /// Named slot declaration order (`"$sym"` keys emitted in output maps).
    pub named_order: Vec<String>,
    /// Phase-1 `O(bytes)` structural pre-filter.
    pub fingerprint: StructuralFingerprint,
}

impl CompiledPattern {
    /// Looks up slot metadata for a synthetic identifier `SymId`.
    #[must_use]
    pub fn slot_for_sym(&self, sym: SymId) -> Option<&SlotSpec> {
        let &id = self.slots_by_sym.get(&sym)?;
        self.slots.get(id as usize)
    }

    /// Returns true if `source` passes the Stage-3 `O(bytes)` pre-filter.
    #[must_use]
    pub fn prefilter_matches(&self, source: &str) -> bool {
        self.fingerprint.matches_source(source)
    }
}

/// Compiles a surface AST pattern string under `kind` (`Auto` or explicit root).
pub fn compile_pattern(
    raw: &str,
    kind: QueryKind,
    constraints: &BTreeMap<String, SlotConstraint>,
    where_clauses: &[WherePred],
    extra_sources: &[&str],
    syntax_mode: SyntaxMode,
) -> Result<CompiledPattern, PatError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PatError::new("E_PAT_SYNTAX", "AST pattern cannot be empty"));
    }
    let where_syms: Vec<(&str, &str)> = where_clauses.iter().map(WherePred::symbols).collect();
    let lexed = lex_pattern(trimmed, constraints, extra_sources, &where_syms)?;
    if let Some(shell_pat) = try_parse_shell_pipe(&lexed) {
        return finish_compiled(
            QueryKind::Expr,
            AstArena::new(),
            Interner::new(),
            PatternRoot::ShellPipe(shell_pat),
            lexed,
            constraints,
        );
    }
    let rewritten = rewrite_tokens_to_zed(&lexed);
    let (resolved_kind, ast, interner, root) = parse_fragment(&rewritten, kind, syntax_mode)?;
    finish_compiled(resolved_kind, ast, interner, root, lexed, constraints)
}

fn finish_compiled(
    resolved_kind: QueryKind,
    ast: AstArena,
    interner: Interner,
    root: PatternRoot,
    lexed: LexedPattern,
    constraints: &BTreeMap<String, SlotConstraint>,
) -> Result<CompiledPattern, PatError> {
    let mut slots_by_sym = FastHashMap::default();
    let mut named_order = Vec::new();
    for s in &lexed.slots {
        if let Some(sym) = interner.get(&s.synthetic_ident) {
            slots_by_sym.insert(sym, s.id);
        }
        if !s.anonymous {
            named_order.push(s.name.clone());
        }
    }
    let fingerprint = extract_fingerprint(
        &ast,
        &interner,
        &root,
        &slots_by_sym,
        &lexed.slots,
        constraints,
    );
    Ok(CompiledPattern {
        resolved_kind,
        arena: PatternArena { ast, interner },
        root,
        slots: lexed.slots,
        slots_by_sym,
        named_order,
        fingerprint,
    })
}

fn parse_fragment(
    rewritten: &str,
    requested: QueryKind,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let kind = if requested == QueryKind::Auto {
        detect_auto_kind(rewritten)
    } else {
        requested
    };
    match kind {
        QueryKind::Expr => parse_as_expr(rewritten, mode),
        QueryKind::Stmt => parse_as_stmt(rewritten, mode),
        QueryKind::Stmts => parse_as_stmts(rewritten, mode),
        QueryKind::Decl => parse_as_decl(rewritten, mode),
        QueryKind::Unit => parse_as_unit(rewritten, mode),
        QueryKind::Type => parse_as_type(rewritten),
        QueryKind::Pat => parse_as_pat(rewritten),
        QueryKind::Arm => parse_as_arm(rewritten, mode),
        QueryKind::ElseArm => parse_as_else_arm(rewritten, mode),
        QueryKind::Annot => parse_as_annot(rewritten, mode),
        QueryKind::Auto => parse_auto_fallback(rewritten, mode),
        QueryKind::Signature => Err(PatError::new(
            "E_PAT_SYNTAX",
            "`signature` root must be compiled with `compile_sig_pattern`",
        )),
    }
}

/// Deterministic `"auto"` root classifier implementing Ch. VI.6 §6.3.1 rules 1–6.
fn detect_auto_kind(src: &str) -> QueryKind {
    let s = src.trim();
    if s.starts_with("else ") || s.starts_with("else\t") || s.starts_with("else\n") {
        return QueryKind::ElseArm;
    }
    if s.starts_with('@') && !has_top_level_space_after_annot(s) {
        return QueryKind::Annot;
    }
    if starts_with_decl_kw(s) {
        return QueryKind::Decl;
    }
    if starts_with_stmt_kw(s) || has_top_level_char(s, ';') || has_top_level_assign(s) {
        if count_top_level_semicolons(s) > 1 || has_trailing_after_semi(s) {
            return QueryKind::Stmts;
        }
        return QueryKind::Stmt;
    }
    QueryKind::Auto
}

fn parse_auto_fallback(
    rewritten: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    if let Ok(ok) = parse_as_expr(rewritten, mode) {
        return Ok(ok);
    }
    if let Ok(ok) = parse_as_arm(rewritten, mode) {
        return Ok(ok);
    }
    if let Ok(ok) = parse_as_pat(rewritten) {
        return Ok(ok);
    }
    if let Ok(ok) = parse_as_type(rewritten) {
        return Ok(ok);
    }
    if let Ok(ok) = parse_as_decl(rewritten, mode) {
        return Ok(ok);
    }
    parse_as_expr(rewritten, mode)
}

fn parse_as_expr(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let mut interner = Interner::new();
    let (arena, eid, errors) = parse_expr_with_mode(FileId(0), src, &mut interner, mode);
    if errors.is_empty() && !matches!(arena.expr(eid), Some(Expr::Error)) {
        return Ok((QueryKind::Expr, arena, interner, PatternRoot::Expr(eid)));
    }
    let msg = errors.first().map_or_else(
        || "invalid expression pattern".to_owned(),
        |e| format!("{e:?}"),
    );
    Err(PatError::new(
        "E_PAT_SYNTAX",
        format!("invalid AST expression pattern: {msg}"),
    ))
}

fn parse_as_stmt(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let wrapped = format!("{{ {src} }}");
    let (_, arena, interner, root) = parse_as_expr(&wrapped, mode)?;
    if let PatternRoot::Expr(eid) = root
        && let Some(Expr::Block { stmts, tail }) = arena.expr(eid)
        && stmts.len() == 1
        && tail.is_none()
    {
        let first = stmts[0];
        return Ok((QueryKind::Stmt, arena, interner, PatternRoot::Stmt(first)));
    }
    Err(PatError::new(
        "E_PAT_SYNTAX",
        "expected a single statement pattern",
    ))
}

fn parse_as_stmts(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let wrapped = format!("{{ {src} }}");
    let (_, arena, interner, root) = parse_as_expr(&wrapped, mode)?;
    if let PatternRoot::Expr(eid) = root
        && let Some(Expr::Block { stmts, tail }) = arena.expr(eid)
    {
        let stmts_vec = stmts.clone();
        let tail_opt = *tail;
        return Ok((
            QueryKind::Stmts,
            arena,
            interner,
            PatternRoot::Stmts(stmts_vec, tail_opt),
        ));
    }
    Err(PatError::new(
        "E_PAT_SYNTAX",
        "expected a statement sequence pattern",
    ))
}

fn parse_as_decl(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    if parsed.errors.is_empty() && parsed.top_decls.len() == 1 {
        let did = parsed.top_decls[0];
        if !matches!(parsed.arena.decl(did), Some(Decl::Error)) {
            return Ok((
                QueryKind::Decl,
                parsed.arena,
                interner,
                PatternRoot::Decl(did),
            ));
        }
    }
    let msg = parsed.errors.first().map_or_else(
        || "invalid declaration pattern".to_owned(),
        |e| format!("{e:?}"),
    );
    Err(PatError::new(
        "E_PAT_SYNTAX",
        format!("invalid declaration pattern: {msg}"),
    ))
}

fn parse_as_unit(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    if parsed.errors.is_empty() {
        return Ok((
            QueryKind::Unit,
            parsed.arena,
            interner,
            PatternRoot::Unit(parsed.top_decls),
        ));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid unit pattern"))
}

fn parse_as_type(src: &str) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let mut interner = Interner::new();
    let (arena, tid, errors) = parse_type(FileId(0), src, &mut interner);
    if errors.is_empty() {
        return Ok((QueryKind::Type, arena, interner, PatternRoot::Type(tid)));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid type pattern"))
}

fn parse_as_pat(src: &str) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let mut interner = Interner::new();
    let (arena, pid, errors) = parse_pat(FileId(0), src, &mut interner);
    if errors.is_empty() && !matches!(arena.pat(pid), Some(Pat::Error)) {
        return Ok((QueryKind::Pat, arena, interner, PatternRoot::Pat(pid)));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid pattern"))
}

fn parse_as_arm(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let wrapped = format!("match __zpat_scrut__ {{ {src} }}");
    let (_, arena, interner, root) = parse_as_expr(&wrapped, mode)?;
    if let PatternRoot::Expr(eid) = root
        && let Some(Expr::Match { arms, .. }) = arena.expr(eid)
        && arms.len() == 1
    {
        let arm = arms[0];
        return Ok((QueryKind::Arm, arena, interner, PatternRoot::Arm(arm)));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid match arm pattern"))
}

fn parse_as_else_arm(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let body = src.trim().strip_prefix("else").map_or(src, str::trim);
    let wrapped = format!("__zpat_base__ else {body}");
    let (_, arena, interner, root) = parse_as_expr(&wrapped, mode)?;
    if let PatternRoot::Expr(eid) = root
        && let Some(Expr::Else { arms, .. }) = arena.expr(eid)
        && arms.len() == 1
    {
        let arm = arms[0];
        return Ok((
            QueryKind::ElseArm,
            arena,
            interner,
            PatternRoot::ElseArm(arm),
        ));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid else arm pattern"))
}

fn parse_as_annot(
    src: &str,
    mode: SyntaxMode,
) -> Result<(QueryKind, AstArena, Interner, PatternRoot), PatError> {
    let wrapped = format!("{src} 0");
    let (_, arena, interner, root) = parse_as_expr(&wrapped, mode)?;
    if let PatternRoot::Expr(eid) = root
        && let Some(Expr::Annotated { annots, .. }) = arena.expr(eid)
        && annots.len() == 1
    {
        let annot = annots[0].clone();
        return Ok((QueryKind::Annot, arena, interner, PatternRoot::Annot(annot)));
    }
    Err(PatError::new("E_PAT_SYNTAX", "invalid annotation pattern"))
}
