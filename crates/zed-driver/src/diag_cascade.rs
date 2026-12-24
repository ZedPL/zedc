//! Principled causal error-cascade suppression across lex/syntax, import, name
//! resolution, type-checking, and unused-binding diagnostic phases.
//!
//! Ensures users and IDEs see root-cause diagnostics instead of redundant
//! downstream cascades triggered by an earlier failure (for example:
//! `E_RES_UNRESOLVED` + `E_UNKNOWN_TYPE` / `E_UNBOUND` on the same span,
//! uses of symbols from a broken `import`, `never`-type propagation inside a
//! poisoned declaration, or false-positive `W_UNUSED_VALUE` warnings caused by
//! a typo or syntax error).

#![forbid(unsafe_code)]

use zed_diag::{DiagBag, DiagDoc, Severity};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::{
    ParseOutput,
    ast::{Decl, ImportKind},
};

use crate::workspace_loader::LoadedUnit;

type ByteRange = (u32, u32);
type FileRanges = FastHashMap<FileId, Vec<ByteRange>>;
type FileNames = FastHashMap<FileId, FastHashSet<String>>;

fn is_malformed_parse_code(code: &str) -> bool {
    code.starts_with("E_LEX_")
        || matches!(
            code,
            "E_SYN_UNEXPECTED_TOKEN"
                | "E_SYN_UNCLOSED_DELIMITER"
                | "E_SYN_NESTING_TOO_DEEP"
                | "E_SYN_BARE_ELSE"
                | "E_IF_THEN_MISSING_ELSE"
        )
}

fn is_syntax_or_lex_code(code: &str) -> bool {
    code.starts_with("E_LEX_")
        || code.starts_with("E_SYN_")
        || matches!(
            code,
            "E_MIXED_PAR_SEQ_BOOL"
                | "E_RETIRED_LOCAL_BINDING"
                | "E_TOP_LEVEL_DOT_BINDING"
                | "E_DOT_WILDCARD"
                | "E_EMPTY_DOT_EXPOSURE"
                | "E_REDUNDANT_DOT_EXPOSURE"
                | "E_HALF_NAMED_ARROW"
                | "E_SYNTAX_CHAINED_ELSE"
                | "E_LEADING_DOT_EXPR"
                | "E_IF_THEN_MISSING_ELSE"
                | "E_DOT_ON_STATE_UPDATE"
                | "E_MIXED_IF_BRANCH_FORM"
        )
}

fn is_manifest_or_pin_code(code: &str) -> bool {
    code.starts_with("E_MANIFEST_") || code.starts_with("E_PIN_") || code == "E_UNIT_NO_MANIFEST"
}

fn is_resolve_root_code(code: &str) -> bool {
    matches!(
        code,
        "E_RES_UNRESOLVED"
            | "E_RES_UNKNOWN_UNIT"
            | "E_RES_UNKNOWN_ITEM"
            | "E_RES_PRIVATE"
            | "E_RES_AMBIGUOUS"
            | "E_RES_DUPLICATE"
            | "E_RES_INVALID_THIS"
            | "E_RES_CYCLE"
            | "E_RES_CAPABILITY"
    )
}

fn is_import_root_code(code: &str) -> bool {
    matches!(
        code,
        "E_RES_UNKNOWN_UNIT" | "E_RES_UNKNOWN_ITEM" | "E_RES_PRIVATE" | "E_RES_CYCLE"
    )
}

fn is_poisoned_ref_code(code: &str) -> bool {
    matches!(
        code,
        "E_RES_UNRESOLVED"
            | "E_RES_AMBIGUOUS"
            | "E_RES_INVALID_THIS"
            | "E_RES_UNKNOWN_ITEM"
            | "E_RES_PRIVATE"
            | "E_UNBOUND"
            | "E_UNKNOWN_TYPE"
    )
}

fn is_check_same_span_cascade(code: &str) -> bool {
    matches!(
        code,
        "E_UNBOUND"
            | "E_UNKNOWN_TYPE"
            | "E_AMBIGUOUS_CALL"
            | "E_AMBIGUOUS_OVERLOAD"
            | "E_NO_MATCHING_OVERLOAD"
            | "E_NOT_CALLABLE"
            | "E_ARITY_MISMATCH"
            | "E_UNKNOWN_ARG"
            | "E_UNKNOWN_FIELD"
            | "E_TYPE_MISMATCH"
            | "E_RETURN_TYPE_MISMATCH"
            | "E_INVALID_OPERATOR"
    )
}

fn is_enclosing_cascade_code(code: &str) -> bool {
    matches!(
        code,
        "E_TYPE_MISMATCH"
            | "E_RETURN_TYPE_MISMATCH"
            | "E_ARITY_MISMATCH"
            | "E_NOT_CALLABLE"
            | "E_NO_MATCHING_OVERLOAD"
            | "E_AMBIGUOUS_CALL"
            | "E_AMBIGUOUS_OVERLOAD"
            | "E_INVALID_OPERATOR"
            | "E_UNKNOWN_FIELD"
            | "E_UNKNOWN_ARG"
            | "E_BRANCH_SHAPE_MISMATCH"
            | "E_BRANCH_BINDING_MISMATCH"
            | "E_CONTRACT_NOT_BOOL"
            | "E_MATCH_GUARD_NOT_BOOL"
            | "E_GEN_GUARD_NOT_BOOL"
            | "E_NON_EXHAUSTIVE_MATCH"
            | "E_UNHANDLED_FAILURE"
            | "E_MISSING_FIELD"
            | "E_DUPLICATE_FIELD"
    )
}

fn is_never_cascade_code(code: &str) -> bool {
    matches!(
        code,
        "E_NOT_CALLABLE"
            | "E_UNKNOWN_FIELD"
            | "E_INVALID_OPERATOR"
            | "E_TYPE_MISMATCH"
            | "E_RETURN_TYPE_MISMATCH"
            | "E_ARITY_MISMATCH"
            | "E_NO_MATCHING_OVERLOAD"
            | "E_AMBIGUOUS_CALL"
            | "E_AMBIGUOUS_OVERLOAD"
            | "E_MISSING_FIELD"
    )
}

fn is_unused_code(code: &str) -> bool {
    matches!(code, "W_UNUSED_VALUE" | "E_RES_UNUSED_BINDING")
}

fn ranges_overlap(a: ByteRange, b: ByteRange) -> bool {
    if a.0 < a.1 && b.0 < b.1 {
        a.0 < b.1 && b.0 < a.1
    } else {
        a.0 <= b.1 && b.0 <= a.1
    }
}

fn range_contains(outer: ByteRange, inner: ByteRange) -> bool {
    outer.0 <= inner.0 && inner.1 <= outer.1
}

fn range_strictly_encloses(outer: ByteRange, inner: ByteRange) -> bool {
    range_contains(outer, inner) && (outer.0 < inner.0 || inner.1 < outer.1)
}

fn extract_backtick_token(text: &str, nth: usize) -> Option<&str> {
    let mut rest = text;
    for idx in 0..=nth {
        let open = rest.find('`')?;
        rest = &rest[open + 1..];
        let close = rest.find('`')?;
        let tok = &rest[..close];
        if idx == nth {
            return Some(tok);
        }
        rest = &rest[close + 1..];
    }
    None
}

fn doc_span_hull(doc: &DiagDoc) -> Option<(FileId, ByteRange)> {
    let primary = doc.primary_span().filter(|s| !s.is_synthetic())?;
    let mut lo = primary.start.0;
    let mut hi = primary.end.0;
    for lbl in &doc.labels {
        if !lbl.span.is_synthetic() && lbl.span.file == primary.file {
            lo = lo.min(lbl.span.start.0);
            hi = hi.max(lbl.span.end.0);
        }
    }
    Some((primary.file, (lo, hi)))
}

fn collect_decl_spans(parsed: &ParseOutput, out: &mut Vec<Span>) {
    for &did in &parsed.top_decls {
        if let Some(sp) = parsed.arena.decl_span(did)
            && !sp.is_synthetic()
        {
            out.push(sp);
        }
    }
}

fn collect_broken_import_names(
    docs: &[DiagDoc],
    parsed: &ParseOutput,
    interner: &Interner,
    poisoned: &mut FileNames,
) {
    let mut failed_unit_spans: FileRanges = FastHashMap::default();
    let mut failed_unit_names: FileNames = FastHashMap::default();
    for doc in docs {
        let code = doc.code.as_str();
        let Some(sp) = doc.primary_span().filter(|s| !s.is_synthetic()) else {
            continue;
        };
        if code == "E_RES_UNKNOWN_ITEM"
            && let Some(item) = extract_backtick_token(&doc.headline, 1)
        {
            poisoned.entry(sp.file).or_default().insert(item.to_owned());
        } else if code == "E_RES_PRIVATE"
            && let Some(item) = extract_backtick_token(&doc.headline, 0)
        {
            poisoned.entry(sp.file).or_default().insert(item.to_owned());
        } else if matches!(code, "E_RES_UNKNOWN_UNIT" | "E_RES_CYCLE") {
            failed_unit_spans
                .entry(sp.file)
                .or_default()
                .push((sp.start.0, sp.end.0));
            if let Some(uname) = extract_backtick_token(&doc.headline, 0) {
                failed_unit_names
                    .entry(sp.file)
                    .or_default()
                    .insert(uname.to_owned());
            }
        }
    }
    if failed_unit_spans.is_empty() && failed_unit_names.is_empty() {
        return;
    }
    for &did in &parsed.top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(cur) {
            cur = *decl;
        }
        let Some(Decl::Import { path, kind, .. }) = parsed.arena.decl(cur) else {
            continue;
        };
        let Some(dsp) = parsed.arena.decl_span(did).filter(|s| !s.is_synthetic()) else {
            continue;
        };
        let joined = path
            .iter()
            .map(|&s| interner.resolve_or_empty(s))
            .collect::<Vec<_>>()
            .join(".");
        let span_hit = failed_unit_spans.get(&dsp.file).is_some_and(|rs| {
            rs.iter()
                .any(|&r| ranges_overlap((dsp.start.0, dsp.end.0), r))
        });
        let name_hit = failed_unit_names
            .get(&dsp.file)
            .is_some_and(|ns| ns.contains(&joined));
        if !span_hit && !name_hit {
            continue;
        }
        let entry = poisoned.entry(dsp.file).or_default();
        match kind {
            ImportKind::Selective { names } => {
                for &sym in names {
                    let s = interner.resolve_or_empty(sym);
                    if !s.is_empty() {
                        entry.insert(s.to_owned());
                    }
                }
            }
            ImportKind::Unit { alias } => {
                let sym = alias.or_else(|| path.last().copied());
                if let Some(s) = sym.map(|id| interner.resolve_or_empty(id))
                    && !s.is_empty()
                {
                    entry.insert(s.to_owned());
                }
            }
        }
    }
}

struct CascadeIndex<'a> {
    decl_spans: &'a [Span],
    poisoned_imports: &'a FileNames,
    syntax_spans: FileRanges,
    resolve_roots: FileRanges,
    poisoned_values: FileRanges,
    syntax_poisoned_decls: FastHashSet<usize>,
    poisoned_decls: FastHashSet<usize>,
    file_has_syntax_or_import: FastHashSet<FileId>,
    file_has_structural_err: FastHashSet<FileId>,
}

impl<'a> CascadeIndex<'a> {
    fn build(docs: &[DiagDoc], decl_spans: &'a [Span], poisoned_imports: &'a FileNames) -> Self {
        let mut idx = Self {
            decl_spans,
            poisoned_imports,
            syntax_spans: FastHashMap::default(),
            resolve_roots: FastHashMap::default(),
            poisoned_values: FastHashMap::default(),
            syntax_poisoned_decls: FastHashSet::default(),
            poisoned_decls: FastHashSet::default(),
            file_has_syntax_or_import: FastHashSet::default(),
            file_has_structural_err: FastHashSet::default(),
        };
        for doc in docs {
            if doc.severity != Severity::Error {
                continue;
            }
            let code = doc.code.as_str();
            if is_malformed_parse_code(code)
                && let Some((fid, hull)) = doc_span_hull(doc)
            {
                idx.syntax_spans.entry(fid).or_default().push(hull);
                idx.file_has_syntax_or_import.insert(fid);
                idx.file_has_structural_err.insert(fid);
                for (di, d) in decl_spans.iter().enumerate() {
                    if d.file == fid && hull.0 <= d.end.0 && d.start.0 <= hull.1 {
                        idx.syntax_poisoned_decls.insert(di);
                        idx.poisoned_decls.insert(di);
                    }
                }
            }
            let Some(sp) = doc.primary_span().filter(|s| !s.is_synthetic()) else {
                continue;
            };
            let rng = (sp.start.0, sp.end.0);
            if is_import_root_code(code) {
                idx.file_has_syntax_or_import.insert(sp.file);
                idx.file_has_structural_err.insert(sp.file);
            }
            if is_resolve_root_code(code) {
                idx.resolve_roots.entry(sp.file).or_default().push(rng);
            }
            if is_poisoned_ref_code(code) {
                idx.poisoned_values.entry(sp.file).or_default().push(rng);
                idx.file_has_structural_err.insert(sp.file);
                if let Some(di) = idx.enclosing_decl(sp) {
                    idx.poisoned_decls.insert(di);
                }
            }
        }
        idx
    }

    fn enclosing_decl(&self, sp: Span) -> Option<usize> {
        self.decl_spans.iter().position(|d| {
            d.file == sp.file && range_contains((d.start.0, d.end.0), (sp.start.0, sp.end.0))
        })
    }

    fn is_suppressed(&self, doc: &DiagDoc) -> bool {
        let code = doc.code.as_str();
        if is_syntax_or_lex_code(code) || is_manifest_or_pin_code(code) {
            return false;
        }
        let Some(sp) = doc.primary_span().filter(|s| !s.is_synthetic()) else {
            return false;
        };
        let rng = (sp.start.0, sp.end.0);
        let decl_idx = self.enclosing_decl(sp);
        if self
            .syntax_spans
            .get(&sp.file)
            .is_some_and(|rs| rs.iter().any(|&r| ranges_overlap(rng, r)))
            || decl_idx.is_some_and(|di| self.syntax_poisoned_decls.contains(&di))
        {
            return true;
        }
        if matches!(
            code,
            "E_RES_UNRESOLVED" | "E_UNBOUND" | "E_UNKNOWN_TYPE" | "E_RES_AMBIGUOUS"
        ) && let Some(sym) = extract_backtick_token(&doc.headline, 0)
            && self
                .poisoned_imports
                .get(&sp.file)
                .is_some_and(|ns| ns.contains(sym))
        {
            return true;
        }
        if is_check_same_span_cascade(code)
            && self.resolve_roots.get(&sp.file).is_some_and(|rs| {
                rs.iter().any(|&r| {
                    range_contains(r, rng)
                        || (matches!(code, "E_UNBOUND" | "E_UNKNOWN_TYPE")
                            && ranges_overlap(rng, r))
                })
            })
        {
            return true;
        }
        if is_enclosing_cascade_code(code)
            && self
                .poisoned_values
                .get(&sp.file)
                .is_some_and(|ps| ps.iter().any(|&p| range_strictly_encloses(rng, p)))
        {
            return true;
        }
        if is_never_cascade_code(code) && doc.headline.contains("`never`") {
            let poisoned_scope = decl_idx.map_or_else(
                || self.file_has_structural_err.contains(&sp.file),
                |di| self.poisoned_decls.contains(&di),
            );
            if poisoned_scope {
                return true;
            }
        }
        if is_unused_code(code) {
            let poisoned_scope = self.file_has_syntax_or_import.contains(&sp.file)
                || decl_idx.map_or_else(
                    || self.file_has_structural_err.contains(&sp.file),
                    |di| self.poisoned_decls.contains(&di),
                );
            if poisoned_scope {
                return true;
            }
        }
        false
    }
}

/// Filters downstream cascading diagnostics while preserving every independent root cause.
#[must_use]
pub fn suppress_cascading_diagnostics(
    docs: Vec<DiagDoc>,
    decl_spans: &[Span],
    poisoned_imports: &FastHashMap<FileId, FastHashSet<String>>,
) -> Vec<DiagDoc> {
    if docs.len() <= 1 {
        return docs;
    }
    let index = CascadeIndex::build(&docs, decl_spans, poisoned_imports);
    docs.into_iter()
        .filter(|d| !index.is_suppressed(d))
        .collect()
}

pub(crate) fn suppress_unit_cascades(
    docs: Vec<DiagDoc>,
    parsed: &ParseOutput,
    interner: &Interner,
) -> Vec<DiagDoc> {
    if docs.len() <= 1 {
        return docs;
    }
    let mut decl_spans = Vec::with_capacity(parsed.top_decls.len());
    collect_decl_spans(parsed, &mut decl_spans);
    let mut poisoned_imports = FastHashMap::default();
    collect_broken_import_names(&docs, parsed, interner, &mut poisoned_imports);
    suppress_cascading_diagnostics(docs, &decl_spans, &poisoned_imports)
}

pub(crate) fn suppress_workspace_cascades(
    bag: DiagBag,
    units: &[LoadedUnit],
    interner: &Interner,
) -> DiagBag {
    let docs = bag.into_sorted();
    if docs.len() <= 1 {
        let mut out = DiagBag::new();
        out.extend_docs(docs);
        return out;
    }
    let mut decl_spans = Vec::new();
    let mut poisoned_imports = FastHashMap::default();
    for u in units {
        collect_decl_spans(&u.parsed, &mut decl_spans);
        collect_broken_import_names(&docs, &u.parsed, interner, &mut poisoned_imports);
    }
    let kept = suppress_cascading_diagnostics(docs, &decl_spans, &poisoned_imports);
    let mut out = DiagBag::new();
    out.extend_docs(kept);
    out
}
