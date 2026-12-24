//! Comprehensive unit & coverage tests for [`super::outline_scan`].

#![forbid(unsafe_code)]

use zed_span::{BytePos, FileId, Span};

use super::{
    OutlineErrorKind, OutlineItemKind, OutlineScan, RelSpan, scan_outline, scan_outline_into,
    scan_outline_into_bounded,
};

#[test]
fn rel_span_roundtrip_and_clamping() {
    let f = FileId(7);
    let r = RelSpan::new(10, 4);
    assert_eq!(r, RelSpan { start: 10, end: 10 });
    assert_eq!(r.len(), 0);
    assert!(r.is_empty());

    let r2 = RelSpan::new(5, 17);
    assert_eq!(r2.len(), 12);
    assert!(!r2.is_empty());
    let abs = r2.to_file_span(f, 100);
    assert_eq!(abs, Span::new(f, BytePos(105), BytePos(117)));
    assert_eq!(RelSpan::from_file_span(abs, 100), Some(r2));
    assert_eq!(RelSpan::from_file_span(abs, 200), None);
    assert_eq!(r2.slice("01234hello_world!xyz"), Some("hello_world!"));
    assert_eq!(RelSpan::new(99, 105).slice("short"), None);
}

#[test]
fn scans_all_top_level_kinds_and_preserves_item_relative_spans() {
    let src = "\u{FEFF}// leading comment\n\
        /* outer /* nested */ comment */\n\
        @unit_flag(1, (2));\n\
        import std.math;\n\
        local struct Point { x: int, y: int };\n\
        type Scalar = int[0..=100];\n\
        interface Ring { add(a: int, b: int) -> int };\n\
        law comm { a + b == b + a };\n\
        proof comm_ok { true };\n\
        @pure\n\
        add_one(x: int) -> int = { y = x + 1; y };\n\
        answer: int = 42;\n\
        bare_expr + 1;\n";

    let scan = scan_outline(src);
    assert!(scan.is_balanced(), "errors: {:?}", scan.errors);
    assert_eq!(scan.bytes_scanned, src.len());
    assert_eq!(scan.items.len(), 10);

    let expected = [
        (OutlineItemKind::UnitAnnot, "unit_flag"),
        (OutlineItemKind::Import, "std"),
        (OutlineItemKind::Struct, "Point"),
        (OutlineItemKind::TypeAlias, "Scalar"),
        (OutlineItemKind::Interface, "Ring"),
        (OutlineItemKind::Law, "comm"),
        (OutlineItemKind::Proof, "comm_ok"),
        (OutlineItemKind::Function, "add_one"),
        (OutlineItemKind::Binding, "answer"),
        (OutlineItemKind::Other, "bare_expr"),
    ];
    for (item, (kind, name)) in scan.items.iter().zip(expected.iter()) {
        assert_eq!(item.kind, *kind);
        assert_eq!(item.kind.tag(), *kind as u8);
        assert_eq!(item.name_str(src), *name);
        let fspan = item.file_span(FileId(1));
        assert_eq!(fspan.len(), item.len);
    }

    let add_one = scan.items[7];
    assert!(add_one.header_str(src).contains("add_one(x: int) -> int"));
    assert_eq!(add_one.body_str(src), Some("{ y = x + 1; y }"));
    assert_eq!(scan.items[0].body_str(src), None);
}

#[test]
fn upstream_edit_leaves_downstream_relative_spans_invariant() {
    let tail = "f1(x: int) -> int = { x + 1 };\nf2(x: int) -> int = { x * 2 };\n";
    let v1 = format!("f0(x: int) -> int = {{ x }};\n{tail}");
    let v2 = format!(
        "// inserted comment\n// second comment\nf0(x: int) -> int = {{ a = x + 10; b = a * 3; b }};\n{tail}"
    );

    let mut buf = OutlineScan::with_capacity(8);
    scan_outline_into(&v1, &mut buf);
    assert!(buf.is_balanced());
    let f1_v1 = buf.items[1];
    let f2_v1 = buf.items[2];

    scan_outline_into(&v2, &mut buf);
    assert!(buf.is_balanced());
    let f1_v2 = buf.items[1];
    let f2_v2 = buf.items[2];

    assert!(f1_v2.base_offset > f1_v1.base_offset);
    assert_eq!(f1_v1.len, f1_v2.len);
    assert_eq!(f1_v1.name_rel, f1_v2.name_rel);
    assert_eq!(f1_v1.header_rel, f1_v2.header_rel);
    assert_eq!(f1_v1.body_rel, f1_v2.body_rel);
    assert_eq!(f2_v1.name_rel, f2_v2.name_rel);
    assert_eq!(f2_v1.header_rel, f2_v2.header_rel);
    assert_eq!(f2_v1.body_rel, f2_v2.body_rel);
}

#[test]
fn handles_strings_triple_strings_interpolations_and_nested_comments() {
    let src = r#"
        f(x: int) -> str = {
            a = "esc \" } ; ${ { inner = "hi"; inner } // line in hole
            /* block in hole */ }";
            b = """
                multiline } ; ${ """nested""" }
            """;
            // trailing comment inside body
            /* nested /* comment */ inside body */
            if x == 0 && x != 1 && x <= 2 && x >= 0 { a } else { b }
        };
        g(x: int) -> int = { x + 1 };
    "#;
    let scan = scan_outline(src);
    assert!(scan.is_balanced(), "errors: {:?}", scan.errors);
    assert_eq!(scan.items.len(), 2);
    assert_eq!(scan.items[0].name_str(src), "f");
    assert_eq!(scan.items[1].name_str(src), "g");
}

#[test]
fn fail_closed_on_unbalanced_delimiters_and_lexical_errors() {
    let unmatched_close = scan_outline("f(x: int) -> int = { x ) ] };");
    assert!(!unmatched_close.is_balanced());
    assert!(
        unmatched_close
            .errors
            .iter()
            .any(|e| matches!(e.kind, OutlineErrorKind::UnmatchedClose(b')')))
    );
    assert!(
        unmatched_close
            .errors
            .iter()
            .any(|e| matches!(e.kind, OutlineErrorKind::UnmatchedClose(b']')))
    );

    let unclosed = scan_outline("f(x: int) -> int = { [ ( x ");
    assert!(!unclosed.is_balanced());
    assert!(
        unclosed
            .errors
            .iter()
            .any(|e| matches!(e.kind, OutlineErrorKind::UnclosedDelimiter(b'{')))
    );

    let unterm_str_nl = scan_outline("f() -> str = \"unterminated\n;");
    assert!(
        unterm_str_nl
            .errors
            .iter()
            .any(|e| e.kind == OutlineErrorKind::UnterminatedString)
    );

    let unterm_str_eof = scan_outline("f() -> str = \"abc\\");
    assert!(
        unterm_str_eof
            .errors
            .iter()
            .any(|e| e.kind == OutlineErrorKind::UnterminatedString)
    );

    let unterm_blk = scan_outline("/* outer /* inner */");
    assert!(
        unterm_blk
            .errors
            .iter()
            .any(|e| e.kind == OutlineErrorKind::UnterminatedBlockComment)
    );

    let mut small_buf = OutlineScan::default();
    scan_outline_into_bounded("a = 1;", &mut small_buf, 2);
    assert_eq!(small_buf.errors.len(), 1);
    assert_eq!(small_buf.errors[0].kind, OutlineErrorKind::SourceTooLarge);
}

#[test]
fn handles_trailing_comments_and_unclosed_annot_parens() {
    let src = "@ann(a, (b /* c /* d */ */ // e\n))\nlocal x: int = 1;\n// eof comment";
    let scan = scan_outline(src);
    assert!(scan.is_balanced(), "errors: {:?}", scan.errors);
    assert_eq!(scan.items.len(), 1);
    assert_eq!(scan.items[0].kind, OutlineItemKind::Binding);
    assert_eq!(scan.items[0].name_str(src), "x");

    let weird = scan_outline("@ann(unclosed");
    assert!(!weird.is_balanced());
    assert_eq!(weird.items.len(), 1);
}

#[test]
fn handles_comments_between_head_tokens_and_body() {
    let src = "@ann /* outer /* inner */ */ // line\n\
               local /* mid */ type // line2\n\
               Foo = // line3\n\
               /* b1 /* b2 */ */ int;\n";
    let scan = scan_outline(src);
    assert!(scan.is_balanced(), "errors: {:?}", scan.errors);
    assert_eq!(scan.items.len(), 1);
    assert_eq!(scan.items[0].kind, OutlineItemKind::TypeAlias);
    assert_eq!(scan.items[0].name_str(src), "Foo");
    assert_eq!(scan.items[0].body_str(src), Some("int"));
}
