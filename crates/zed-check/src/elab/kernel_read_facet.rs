//! Dedicated `zed-kernel` oracle lowering for runtime string `Expr::ReadFacet` views:
//! `::chars` and UAX #15 Unicode normalization (`::nfc`, `::nfd`, `::nfkc`, `::nfkd`).

#![forbid(unsafe_code)]

#[cfg(test)]
use zed_kernel::Prim;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};

use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_coll::KCollStep;
use crate::elab::kernel_bridge_step::KStep;
#[cfg(test)]
use crate::elab::lower_read_facet::UnicodeReadFacet;
use crate::elab::lower_read_facet::{
    classify_unicode_read_facet, is_unicode_str_receiver, unicode_read_facet_coll_op,
};

/// Maps a [`UnicodeReadFacet`] to its canonical `zed-kernel` [`Prim`].
#[cfg(test)]
#[must_use]
pub(crate) const fn unicode_read_facet_kprim(facet: UnicodeReadFacet) -> Prim {
    match facet {
        UnicodeReadFacet::Chars => Prim::StrCodepoints,
        UnicodeReadFacet::Nfc => Prim::StrNfc,
        UnicodeReadFacet::Nfd => Prim::StrNfd,
        UnicodeReadFacet::Nfkc => Prim::StrNfkc,
        UnicodeReadFacet::Nfkd => Prim::StrNfkd,
    }
}

/// Intercepts `Expr::ReadFacet` for `::chars`, `::nfc`, `::nfd`, `::nfkc`, and `::nfkd`
/// on string receivers and enqueues canonical `zed-kernel` lowering onto `work`.
pub(crate) fn try_enter_unicode_kread_facet(
    ctx: &KernelLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    span: Span,
    work: &mut Vec<KStep>,
) -> bool {
    let Expr::ReadFacet { receiver, facet } = *expr else {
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
    work.push(KStep::Coll(KCollStep::Op {
        eid,
        op,
        count: 1,
        span,
    }));
    work.push(KStep::PopNonTail);
    work.push(KStep::EnterExpr(receiver));
    work.push(KStep::PushNonTail);
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::error::Error;
    use zed_intern::Interner;
    use zed_kernel::{Term, TermId, Value};
    use zed_num::Int;
    use zed_span::FileId;

    use crate::check_module_source;
    use crate::elab::lower_unit_to_kernel;

    #[test]
    fn maps_all_unicode_read_facets_to_kernel_prims() {
        assert_eq!(
            unicode_read_facet_kprim(UnicodeReadFacet::Chars),
            Prim::StrCodepoints
        );
        assert_eq!(
            unicode_read_facet_kprim(UnicodeReadFacet::Nfc),
            Prim::StrNfc
        );
        assert_eq!(
            unicode_read_facet_kprim(UnicodeReadFacet::Nfd),
            Prim::StrNfd
        );
        assert_eq!(
            unicode_read_facet_kprim(UnicodeReadFacet::Nfkc),
            Prim::StrNfkc
        );
        assert_eq!(
            unicode_read_facet_kprim(UnicodeReadFacet::Nfkd),
            Prim::StrNfkd
        );
    }

    #[test]
    fn lowers_and_evaluates_all_five_unicode_read_facets_in_kernel() -> Result<(), Box<dyn Error>> {
        let src = r#"
main() -> int {
  s = "cafe\u{0301} \u{FB01}le";
  a = s::nfc;
  b = s::nfd;
  c = s::nfkc;
  d = s::nfkd;
  cs = a::chars;
  if a == "caf\u{00E9} \u{FB01}le"
    && b == "cafe\u{0301} \u{FB01}le"
    && c == "caf\u{00E9} file"
    && d == "cafe\u{0301} file"
    && cs.len == 8
  then 1
  else 0
}
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        assert!(!resolved.has_errors(), "{:?}", resolved.errors);
        assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
        let oracle = lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
        let prims: Vec<Prim> = (0..oracle.arena.len())
            .filter_map(|i| match oracle.arena.get(TermId(i as u32)) {
                Some(Term::Prim { prim, .. }) => Some(*prim),
                _ => None,
            })
            .collect();
        for expected in [
            Prim::StrNfc,
            Prim::StrNfd,
            Prim::StrNfkc,
            Prim::StrNfkd,
            Prim::StrCodepoints,
        ] {
            assert!(prims.contains(&expected), "missing {expected:?} in kernel");
        }
        let main_sym = interner.intern("main");
        let val = oracle.eval_call(main_sym, &[], &mut interner)?;
        assert_eq!(val, Value::Int(Int::from(1)));
        Ok(())
    }

    #[test]
    fn kernel_fallback_without_coll_op_and_non_unicode_passthrough() -> Result<(), Box<dyn Error>> {
        let src = r#"
main() -> int {
  s = "cafe\u{0301}";
  n = s::nfc;
  bs = s::u8;
  if n == "caf\u{00E9}" && bs.len > 0 then 7 else 0
}
"#;
        let mut interner = Interner::new();
        let (parsed, resolved, mut typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
        assert!(!resolved.has_errors(), "{:?}", resolved.errors);
        assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
        for idx in 0..parsed.arena.expr_count() {
            let eid = ExprId(idx as u32);
            if let Some(Expr::ReadFacet { facet, .. }) = parsed.arena.expr(eid)
                && interner.resolve(*facet) == Some("nfc")
            {
                typed.coll_ops.remove(&eid);
            }
        }
        let oracle = lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )?;
        let main_sym = interner.intern("main");
        let val = oracle.eval_call(main_sym, &[], &mut interner)?;
        assert_eq!(val, Value::Int(Int::from(7)));
        Ok(())
    }
}
