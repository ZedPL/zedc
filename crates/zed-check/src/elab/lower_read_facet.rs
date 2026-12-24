//! Dedicated ZIR elaboration for runtime string `Expr::ReadFacet` views:
//! `::chars` and UAX #15 Unicode normalization (`::nfc`, `::nfd`, `::nfkc`, `::nfkd`).
//!
//! Mirrors `zed/selfhost/check/elab/lower_read_facet.zed`.

#![forbid(unsafe_code)]

use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::is_subtype;
#[cfg(test)]
use zed_zir::PrimOp;

use crate::coll_ops::CollectionOp;
use crate::elab::lower_expr_coll::CollStep;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::env::TypedUnit;

/// Runtime Unicode string `ReadFacet` view handled by this module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum UnicodeReadFacet {
    /// `s::chars` — Unicode scalar value array (`PrimOp::StrCodepoints`).
    Chars,
    /// `s::nfc` — UAX #15 Canonical Decomposition followed by Canonical Composition.
    Nfc,
    /// `s::nfd` — UAX #15 Canonical Decomposition.
    Nfd,
    /// `s::nfkc` — UAX #15 Compatibility Decomposition followed by Canonical Composition.
    Nfkc,
    /// `s::nfkd` — UAX #15 Compatibility Decomposition.
    Nfkd,
}

/// Classifies a surface `ReadFacet` identifier into a [`UnicodeReadFacet`].
#[must_use]
pub(crate) fn classify_unicode_read_facet(name: &str) -> Option<UnicodeReadFacet> {
    match name {
        "chars" => Some(UnicodeReadFacet::Chars),
        "nfc" => Some(UnicodeReadFacet::Nfc),
        "nfd" => Some(UnicodeReadFacet::Nfd),
        "nfkc" => Some(UnicodeReadFacet::Nfkc),
        "nfkd" => Some(UnicodeReadFacet::Nfkd),
        _ => None,
    }
}

/// Maps a [`UnicodeReadFacet`] to its checked [`CollectionOp`].
#[must_use]
pub(crate) const fn unicode_read_facet_coll_op(facet: UnicodeReadFacet) -> CollectionOp {
    match facet {
        UnicodeReadFacet::Chars => CollectionOp::StrCodepoints,
        UnicodeReadFacet::Nfc => CollectionOp::StrNfc,
        UnicodeReadFacet::Nfd => CollectionOp::StrNfd,
        UnicodeReadFacet::Nfkc => CollectionOp::StrNfkc,
        UnicodeReadFacet::Nfkd => CollectionOp::StrNfkd,
    }
}

/// Maps a [`UnicodeReadFacet`] to its canonical ZIR [`PrimOp`].
#[cfg(test)]
#[must_use]
pub(crate) const fn unicode_read_facet_prim_op(facet: UnicodeReadFacet) -> PrimOp {
    match facet {
        UnicodeReadFacet::Chars => PrimOp::StrCodepoints,
        UnicodeReadFacet::Nfc => PrimOp::StrNfc,
        UnicodeReadFacet::Nfd => PrimOp::StrNfd,
        UnicodeReadFacet::Nfkc => PrimOp::StrNfkc,
        UnicodeReadFacet::Nfkd => PrimOp::StrNfkd,
    }
}

/// Returns `true` when `eid` is an `Expr::ReadFacet` targeting a string receiver for `op`.
pub(crate) fn is_unicode_str_receiver(
    typed: &TypedUnit,
    eid: ExprId,
    receiver: ExprId,
    op: CollectionOp,
) -> bool {
    if typed.coll_op(eid) == Some(op) {
        return true;
    }
    typed
        .expr_type(receiver)
        .is_some_and(|ty| is_subtype(&typed.arena, ty, typed.arena.str_ty).unwrap_or(false))
}

/// Intercepts `Expr::ReadFacet` for `::chars`, `::nfc`, `::nfd`, `::nfkc`, and `::nfkd`
/// on string receivers and enqueues canonical ZIR lowering onto `work`.
pub(crate) fn try_enter_unicode_read_facet(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
) -> bool {
    let Some(&Expr::ReadFacet { receiver, facet }) = ctx.ast.expr(eid) else {
        return false;
    };
    let Some(fname) = ctx.interner.resolve(facet) else {
        return false;
    };
    let Some(ufacet) = classify_unicode_read_facet(fname) else {
        return false;
    };
    let op = unicode_read_facet_coll_op(ufacet);
    if !is_unicode_str_receiver(ctx.typed, eid, receiver, op) {
        return false;
    }
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let fact = ctx.expr_fact(eid);
    let ct = ctx.typed.effects.dead_branches.requires_constant_time(eid);
    work.push(LowerStep::Coll(CollStep::Op {
        eid,
        op,
        count: 1,
        ct,
        fact,
        span,
    }));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(receiver));
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::error::Error;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_zir::NodeKind;

    use crate::check_module_source;
    use crate::elab::lower_unit_to_zir;

    #[test]
    fn classify_and_map_all_unicode_read_facets() {
        let cases = [
            (
                "chars",
                UnicodeReadFacet::Chars,
                CollectionOp::StrCodepoints,
                PrimOp::StrCodepoints,
            ),
            (
                "nfc",
                UnicodeReadFacet::Nfc,
                CollectionOp::StrNfc,
                PrimOp::StrNfc,
            ),
            (
                "nfd",
                UnicodeReadFacet::Nfd,
                CollectionOp::StrNfd,
                PrimOp::StrNfd,
            ),
            (
                "nfkc",
                UnicodeReadFacet::Nfkc,
                CollectionOp::StrNfkc,
                PrimOp::StrNfkc,
            ),
            (
                "nfkd",
                UnicodeReadFacet::Nfkd,
                CollectionOp::StrNfkd,
                PrimOp::StrNfkd,
            ),
        ];
        for (name, facet, cop, prim) in cases {
            assert_eq!(classify_unicode_read_facet(name), Some(facet));
            assert_eq!(unicode_read_facet_coll_op(facet), cop);
            assert_eq!(unicode_read_facet_prim_op(facet), prim);
        }
        assert_eq!(classify_unicode_read_facet("u8"), None);
        assert_eq!(classify_unicode_read_facet("len"), None);
        assert_eq!(classify_unicode_read_facet("frames"), None);
    }

    #[test]
    fn lowers_all_five_unicode_read_facets_to_zir_prims() -> Result<(), Box<dyn Error>> {
        let src = r#"
main() -> int {
  s = "cafe\u{0301}";
  a = s::nfc;
  b = s::nfd;
  c = s::nfkc;
  d = s::nfkd;
  cs = a::chars;
  a.byte_len + b.byte_len + c.byte_len + d.byte_len + cs.len
}
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        assert!(!resolved.has_errors(), "{:?}", resolved.errors);
        assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
        let (zir, _) = lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
        let prims: Vec<PrimOp> = zir
            .nodes
            .values()
            .filter_map(|n| match n.kind {
                NodeKind::Prim(p) => Some(p),
                _ => None,
            })
            .collect();
        for expected in [
            PrimOp::StrNfc,
            PrimOp::StrNfd,
            PrimOp::StrNfkc,
            PrimOp::StrNfkd,
            PrimOp::StrCodepoints,
        ] {
            assert!(prims.contains(&expected), "missing {expected:?} in ZIR");
        }
        Ok(())
    }

    #[test]
    fn receiver_fallback_and_non_string_rejection() -> Result<(), Box<dyn Error>> {
        let src = r#"
main() -> int {
  s = "abc";
  n = 42;
  _ = s::nfc;
  _ = s::u8;
  n
}
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, mut typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        assert!(!resolved.has_errors(), "{:?}", resolved.errors);
        assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
        let mut str_rf = None;
        let mut int_eid = None;
        for idx in 0..parsed.arena.expr_count() {
            let eid = ExprId(idx as u32);
            match parsed.arena.expr(eid) {
                Some(Expr::ReadFacet { receiver, facet })
                    if interner.resolve(*facet) == Some("nfc") =>
                {
                    str_rf = Some((eid, *receiver));
                }
                Some(Expr::Int(_)) => int_eid = Some(eid),
                _ => {}
            }
        }
        let (rf_eid, recv_eid) = str_rf.ok_or("missing ReadFacet expression")?;
        let non_str = int_eid.ok_or("missing Int expression")?;
        typed.coll_ops.remove(&rf_eid);
        assert!(is_unicode_str_receiver(
            &typed,
            rf_eid,
            recv_eid,
            CollectionOp::StrNfc
        ));
        assert!(!is_unicode_str_receiver(
            &typed,
            rf_eid,
            non_str,
            CollectionOp::StrNfc
        ));
        let (zir, _) = lower_unit_to_zir(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
        assert!(
            zir.nodes
                .values()
                .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::StrNfc)))
        );
        Ok(())
    }
}
