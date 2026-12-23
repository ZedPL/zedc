//! Unit tests for `zero_panic_gate` (aligned with `@sentinel` & disjoint domain-atom rewrites).

use super::*;

#[test]
fn scanner_and_strict_dirs_work() {
    let src = "// else #outOfBounds -> 0 panic(\"no\") xs.set(0, 1) else #outOfBounds -> xs\n\
        /* nested /* else _ -> 0 unreachable() */ still */\n\
        s1 = \"else #notFound -> 0 \\\" trap()\"; s2 = \"\"\"else #divByZero -> 0\n todo!()\"\"\";\n\
        f(xs: [int], m: Map[int, int], a: int, b: int) ->? int {\n\
          x = xs[0] else #outOfBounds -> -1; y = m.get(1) else #notFound -> 0;\n\
          z = a div b else #divByZero -> 0; w = xs[0] else _ -> 0;\n\
          u = xs[0] else { #outOfBounds -> 1, _ -> 2 };\n\
          p1 = panic(\"boom\"); p2 = unreachable!(); p3 = #todo; _t = #_;\n\
          ok = env.unreachable + 0x1f + (if true { 1 } else { match x { _ -> 2 } });\n\
          xs2 = xs.set(0, 1) else #outOfBounds -> xs; _plain = xs.set(0, 1);\n\
          st2 = st.arr.set(0, 1) else { #outOfBounds -> st.arr };\n\
          ok_s = (xs.set(0, 1) else #err -> ys, xs.set(0, 1) else #err -> xs.len, (xs).set(0, 1) else #err -> xs);\n\
          x + y + z + w + u + ok\n}\n";
    let c = scan_zed_source(src).counts;
    assert_eq!((c.sw, c.stub, c.rc2, c.total()), (8, 3, 2, 13));
    assert_eq!(scan_zed_source("\"unterm\n\"eof").counts.total(), 0);
    assert_eq!(scan_zed_source("a.b.set(0, 1) else #e -> a").counts.rc2, 0);
    let root = std::env::temp_dir().join(format!("zed_zp_{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    for d in ["zed/selfhost/ok", "zed/selfhost/bad", "zed/selfhost/nil"] {
        fs::create_dir_all(root.join(d)).expect("mkdir");
    }
    let ok = "zed/selfhost/ok";
    let bad_s = "f(xs: [int]) -> int = xs[0] else #outOfBounds -> 0;\n";
    let _ = fs::write(root.join(ok).join("a.zed"), "add(a: int) -> int = a;\n");
    let _ = fs::write(root.join("zed/selfhost/bad/b.zed"), bad_s);
    let _ = fs::write(root.join("zed/selfhost/bad/c.zed"), bad_s);
    assert_eq!(enforce_strict_dirs(&root, &[ok.into()]), Ok(1));
    for b in [
        "zed/selfhost/bad",
        "zed/selfhost/no",
        "zed/selfhost/nil",
        "",
    ] {
        assert!(enforce_strict_dirs(&root, &[b.into()]).is_err());
    }
    assert!(
        collect_zed_files(&root.join("zed/selfhost/no"), &mut Vec::new()).is_err()
            && read_src(&root.join("no")).is_err()
    );
    let rep = format_report(&audit_dirs(&root, TARGET_ROOTS).expect("a"));
    assert!(rep.contains("\"total_violations\":2"));
    assert!(run_cli_task(&root, false, &[]).is_ok());
    assert!(run_cli_task(&root, true, &[ok.into()]).is_ok());
    assert_eq!(dir_bucket("a/b"), "a");
    assert_eq!(dir_bucket("a/b/c"), "a/b");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn explicit_sentinel_and_domain_atom_rewrites_are_allowed() {
    let ok_src = r#"
f(xs: [int], m: Map(int, int), i: int) -> int | #userNotFound | #badIdx {
  a = xs[i] else #outOfBounds -> @sentinel -1;
  b = xs[i] else #outOfBounds -> (@sentinel (-1));
  c = xs[i] else #outOfBounds -> @sentinel if i < 0 then -1 else 99;
  d = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel 99;
  e = xs[i] else #outOfBounds -> if (i < 0) then @sentinel -1 else if i == 0 then #badIdx else @sentinel 99;
  g = m[i] else #notFound -> #userNotFound;
  h = xs[i] else { #outOfBounds -> @sentinel 0, _ -> #badIdx };
  a + b + c + d + e + g + h
}
"#;
    let c = scan_zed_source(ok_src).counts;
    assert_eq!((c.sw, c.stub, c.rc2), (0, 0, 0));

    // Negative controls: partial @sentinel in `if`, panic atoms, RC=2 `.set` with @sentinel, and malformed trailing `->`.
    let bad_src = r#"
bad(xs: [int], i: int) -> int {
  a = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else 99;
  b = xs[i] else #outOfBounds -> if i < 0 then -1 else @sentinel 99;
  c = xs[i] else #outOfBounds -> if i < 0 { @sentinel -1 };
  d = xs[i] else #outOfBounds -> #panic;
  xs2 = xs.set(i, 1) else #outOfBounds -> @sentinel xs;
  xs3 = xs.set(i, 1) else { #outOfBounds -> @sentinel xs };
  e = (xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else @sentinel 99);
  a + b + c + d + e + xs2.len + xs3.len
}
"#;
    let bc = scan_zed_source(bad_src).counts;
    assert_eq!(bc.sw, 4, "expected 4 silent swallowers, got {}", bc.sw);
    assert_eq!(bc.stub, 1, "expected 1 #panic stub, got {}", bc.stub);
    assert_eq!(
        bc.rc2, 2,
        "expected 2 rc2_set_fallback traps, got {}",
        bc.rc2
    );
    assert_eq!(
        scan_zed_source("x = a[0] else #outOfBounds ->").counts.sw,
        1
    );
    assert_eq!(
        scan_zed_source("x = a[0] else #outOfBounds -> (").counts.sw,
        1
    );
}

#[test]
fn block_if_sentinel_disjoint_atoms_dangling_sentinel_and_zedpl_branding() {
    let ok_blocks = r#"
f(xs: [int], i: int) -> int | #badIdx {
  a = xs[i] else #outOfBounds -> { k = i + 1; @sentinel k };
  b = xs[i] else #outOfBounds -> if i < 0 { @sentinel -1 } else { @sentinel 99 };
  c = xs[i] else #outOfBounds -> if i < 0 { @sentinel -1 } else if i == 0 { #badIdx } else { @sentinel 99 };
  d = xs[i] else #outOfBounds -> if match i { 0 -> true, _ -> false } { @sentinel 0 } else { #badIdx };
  // Canonical zedpl.org and zedlanguage.github.io references stay clean.
  a + b + c + d
}
"#;
    let ok_c = scan_zed_source(ok_blocks).counts;
    assert_eq!((ok_c.sw, ok_c.stub, ok_c.rc2, ok_c.brand), (0, 0, 0, 0));

    let legacy = concat!("zed", "lang");
    let bad_blocks = format!(
        concat!(
            "// legacy {legacy}.org mention\n",
            "bad(xs: [int], i: int) -> int {{\n",
            "  a = xs[i] else #outOfBounds -> {{ k = i + 1; k }};\n",
            "  b = xs[i] else #outOfBounds -> if i < 0 {{ @sentinel -1 }} else {{ 99 }};\n",
            "  c = xs[i] else #outOfBounds -> if i < 0 {{ -1 }} else {{ @sentinel 99 }};\n",
            "  d = xs[i] else #outOfBounds -> if i < 0 then @sentinel -1 else if i == 0 {{ @sentinel 0 }};\n",
            "  e = xs[i] else #outOfBounds -> @sentinel #panic;\n",
            "  g = xs[i] else #outOfBounds -> @sentinel;\n",
            "  h = xs[i] else #outOfBounds -> {{ unclosed\n",
            "  // trailing {legacy}\n",
            "}}\n",
        ),
        legacy = legacy
    );
    let bc = scan_zed_source(&bad_blocks).counts;
    assert_eq!(bc.sw, 7, "expected 7 silent swallowers, got {}", bc.sw);
    assert_eq!(bc.stub, 1, "expected 1 #panic stub, got {}", bc.stub);
    assert_eq!(
        bc.brand, 2,
        "expected 2 legacy brand hits, got {}",
        bc.brand
    );
    assert_eq!(
        scan_zed_source("x = a[0] else #outOfBounds -> if i < 0 { @sentinel 1")
            .counts
            .sw,
        1
    );
    // Guard deep brace recursion cleanly.
    let deep = format!(
        "x = a[0] else #outOfBounds -> {}@sentinel 1{}",
        "{ ".repeat(20),
        " }".repeat(20)
    );
    assert_eq!(scan_zed_source(&deep).counts.sw, 1);
}
