//! Insert an isolated kernel output probe on each branch edge and function entry.
#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use serde::Serialize;
use zed_driver::CompiledUnit;
use zed_intern::SymId;
use zed_kernel::{MatchArm, Pattern, PortOp, Term, TermArena, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::Decl;

#[derive(Serialize)]
pub(super) struct Site {
    pub func: String,
    pub file: String,
    pub kind: &'static str,
    pub arm: usize,
    pub line: u32,
    pub end_line: u32,
    pub start_byte: u32,
    pub end_byte: u32,
    pub hits: usize,
}

struct Probes<'a> {
    file: &'a zed_span::SourceFile,
    arena: &'a TermArena,
    port: SymId,
    extra: Vec<Term>,
    sites: Vec<Site>,
}

impl Probes<'_> {
    fn record_site(
        &mut self,
        body: &mut TermId,
        name: &str,
        kind: &'static str,
        arm: usize,
        span: Span,
    ) {
        let line = self.file.line_col(span.start).line;
        let end_line = self.file.line_col(span.end).line;
        // These forward references stay private until the final arena length is validated.
        let first = self.arena.len() + self.extra.len();
        let index = self.sites.len() as i64;
        self.sites.push(Site {
            func: name.into(),
            file: self.file.name().to_owned(),
            kind,
            arm,
            line,
            end_line,
            start_byte: span.start.0,
            end_byte: span.end.0,
            hits: 0,
        });
        self.extra.extend([
            Term::Lit(Value::Int(index.into())),
            Term::Port(PortOp::Push {
                port: self.port,
                key: None,
                value: TermId(first as u32),
            }),
            Term::Let {
                name: self.port,
                value: TermId((first + 1) as u32),
                body: *body,
            },
        ]);
        *body = TermId((first + 2) as u32);
    }

    fn edge(
        &mut self,
        body: &mut TermId,
        name: &str,
        kind: &'static str,
        arm: usize,
        fallback: Span,
    ) {
        let span = self
            .arena
            .span(*body)
            .filter(|s| s.file == self.file.id())
            .unwrap_or(fallback);
        self.record_site(body, name, kind, arm, span);
    }

    fn instrument(&mut self, term: &mut Term, name: &str, span: Span, entry: bool) {
        match term {
            // Always attribute function-entry sites to the declaration span so direct
            // AST-to-kernel and ZIR-to-kernel lowering emit identical `SiteKey`s.
            Term::Lambda { body, .. } if entry => self.record_site(body, name, "function", 0, span),
            Term::If {
                then_br, else_br, ..
            } => {
                self.edge(then_br, name, "branch", 0, span);
                self.edge(else_br, name, "branch", 1, span);
            }
            Term::Match { scrutinee, arms } => {
                if is_synthetic_zir_match(self.arena, *scrutinee, arms) {
                    return;
                }
                // Arms sharing the exact same lowered body TermId (e.g., `else #tag -> body`
                // bare+payload pairs or OR-patterns) represent a single user branch target.
                let mut seen: Vec<(TermId, TermId)> = Vec::new();
                for (i, arm) in arms.iter_mut().enumerate() {
                    if let Some(&(_, wrapped)) = seen.iter().find(|&&(orig, _)| orig == arm.body) {
                        arm.body = wrapped;
                    } else {
                        let orig = arm.body;
                        self.edge(&mut arm.body, name, "branch", i, span);
                        seen.push((orig, arm.body));
                    }
                }
            }
            Term::Else { fallback, .. } => self.edge(fallback, name, "branch", 0, span),
            _ => {}
        }
    }
}

/// Detects compiler-synthesized `Term::Match` wrappers emitted by `zir_to_kernel`
/// (`AtomTag` / `AtomPayload` enumeration across all workspace atoms in
/// `lower_atom_access`, and `Discard` error-propagation guards in `lower_discard_prim`)
/// so they never inflate user branch denominators.
pub(super) fn is_synthetic_zir_match(
    arena: &TermArena,
    scrutinee: TermId,
    arms: &[MatchArm],
) -> bool {
    let Some((last, init)) = arms.split_last() else {
        return false;
    };
    if init.is_empty() || !matches!(last.pattern, Pattern::Wildcard) {
        return false;
    }
    // 1. `AtomTag`: `[Atom(tag, [_]) -> Lit(Atom(tag, [])), ..., _ -> scrutinee]`
    if last.body == scrutinee
        && init.iter().all(|a| {
            matches!(
                (&a.pattern, arena.get(a.body)),
                (
                    Pattern::Atom { name, payload },
                    Some(Term::Lit(Value::Atom {
                        name: bname,
                        payload: bp,
                    }))
                ) if matches!(payload.as_slice(), [Pattern::Wildcard])
                    && bname == name
                    && bp.is_empty()
            )
        })
    {
        return true;
    }
    // 2. `AtomPayload`: `[Atom(tag, [Bind(p)]) -> Var(p), ..., _ -> Lit(Unit)]`
    if matches!(arena.get(last.body), Some(Term::Lit(Value::Unit)))
        && init.iter().all(|a| {
            matches!(
                (&a.pattern, arena.get(a.body)),
                (Pattern::Atom { payload, .. }, Some(Term::Var(v)))
                    if matches!(payload.as_slice(), [Pattern::Bind(p)] if p == v)
            )
        })
    {
        return true;
    }
    // 3. `Discard` failure guard: `[AnyAtom(Some(s)) -> Var(s), _ -> Discard { .. }]`
    init.len() == 1
        && matches!(
            (&init[0].pattern, arena.get(init[0].body), arena.get(last.body)),
            (
                Pattern::AnyAtom(Some(s)),
                Some(Term::Var(v)),
                Some(Term::Discard { .. })
            ) if v == s
        )
}

/// Each 64-byte block points to the first declaration that can overlap it.
/// A lookup checks at most one enclosing declaration plus 64 declaration starts.
pub(super) struct Owners {
    decls: Vec<(Span, String)>,
    first: Vec<usize>,
}

impl Owners {
    pub(super) fn of(unit: &CompiledUnit, source_len: usize) -> Self {
        let ast = &unit.staged.parsed.arena;
        let names = &unit.interner;
        let mut decls = Vec::new();
        let mut first = Vec::new();
        for &id in &unit.staged.parsed.top_decls {
            let id = crate::doc_commands::unwrap_annotated_id(ast, id);
            if let Some(span) = ast.decl_span(id)
                && span.start.as_usize() < source_len
            {
                let name = match ast.decl(id) {
                    Some(Decl::Function { name, .. }) => names.resolve_or_empty(*name).to_owned(),
                    Some(Decl::Method { receiver, name, .. }) => format!(
                        "{}.{}",
                        names.resolve_or_empty(*receiver),
                        names.resolve_or_empty(*name)
                    ),
                    _ => continue,
                };
                first.resize(span.end.as_usize() / 64 + 1, decls.len());
                decls.push((span, name));
            }
        }
        Self { decls, first }
    }

    pub(super) fn at(&self, span: Span) -> Option<&(Span, String)> {
        let &first = self.first.get(span.start.as_usize() / 64)?;
        self.decls[first..]
            .iter()
            .take_while(|(s, _)| s.start <= span.start)
            .find(|(s, _)| s.file == span.file && span.end <= s.end)
    }
}

pub(super) fn instrument(
    unit: &CompiledUnit,
    source_len: usize,
    port: SymId,
) -> Result<(TermArena, Vec<Site>)> {
    let file = unit
        .sources
        .get(unit.file_id)
        .context("missing probe source")?;
    instrument_with_source(unit, file, source_len, port)
}

pub(super) fn instrument_with_source(
    unit: &CompiledUnit,
    file: &zed_span::SourceFile,
    source_len: usize,
    port: SymId,
) -> Result<(TermArena, Vec<Site>)> {
    let kernel = &unit.elaborated().context("missing kernel oracle")?.kernel;
    let owners = Owners::of(unit, source_len);
    let mut p = Probes {
        file,
        arena: &kernel.arena,
        port,
        extra: Vec::new(),
        sites: Vec::new(),
    };
    let mut out = TermArena::new();
    for i in 0..kernel.arena.len() {
        let id = TermId(i as u32);
        let (mut term, span) = kernel
            .arena
            .get(id)
            .cloned()
            .zip(kernel.arena.span(id))
            .context("incomplete kernel arena")?;
        if let Some((decl, name)) = owners.at(span) {
            p.instrument(&mut term, name, span, *decl == span);
        }
        out.alloc_spanned(term, span);
    }
    u32::try_from(out.len() + p.extra.len()).context("instrumented arena exceeds TermId range")?;
    for term in p.extra {
        out.alloc(term);
    }
    Ok((out, p.sites))
}

/// Construct the executable coverage arena and source sites for a checked unit.
pub fn bench_cover_probes(unit: &CompiledUnit) -> anyhow::Result<impl Sized + use<>> {
    instrument(unit, usize::MAX, SymId(u32::MAX))
}

#[cfg(test)]
#[path = "probes_tests.rs"]
mod tests;
