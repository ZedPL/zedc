//! Coverage tests for `crates/zed-check/src/elab/lower_reduce.rs` and
//! `crates/zed-check/src/coll_quant.rs` (including `@cryptosafe` full-scan
//! boolean reductions and non-`ParFold` combine branches).
#![forbid(unsafe_code)]

use zed_check::elab::lower_unit_to_zir;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_diag::Severity;
use zed_intern::Interner;
use zed_span::FileId;
use zed_zir::validate_module;

fn elab_ok(src: &str) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let mut errs = Vec::new();
    for d in typed.diags.as_slice() {
        if d.severity == Severity::Error {
            errs.push(d);
        }
    }
    assert!(errs.is_empty(), "unexpected check errors: {errs:?}");
    let zir = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(zir.is_ok(), "ZIR elaboration failed: {:?}", zir.err());
    if let Ok((module, _)) = zir {
        let valid = validate_module(&module);
        assert!(valid.is_ok(), "ZIR validation failed: {:?}", valid.err());
    }
}

#[test]
fn lower_reduce_covers_full_scan_seq_atom_empty_and_bytes_concat() {
    let src = r#"
@cryptosafe
cs_and(s: bool with taint(#secret), t: bool with taint(#secret)) -> bool | #empty =
    [s, t] >< (&&&);

@cryptosafe
cs_or(s: bool with taint(#secret), t: bool with taint(#secret)) -> bool | #empty =
    [s, t] >< (|||);

union_and(xs: [bool] | [true]) -> bool | #empty = xs >< (&&);

union_or(xs: [bool] | [false]) -> bool | #empty = xs >< (||);

union_mul(xs: [int] | [1]) -> int | #empty = xs >< (*);

atom_lhs(xs: [int] | #none) -> int | #empty | #none =
    xs >< ((a, b) -> a - b);

empty_lhs() -> #empty = [] >< ((a, b) -> a);

bytes_cat(bs: [Bytes]) -> Bytes | #empty = bs >< (++);

ann_op(xs: [int]) -> int | #empty = xs >< (@sequential (+));

main() -> int = 0;
"#;
    elab_ok(src);
}
