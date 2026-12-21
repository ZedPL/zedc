//! Coverage tests for `ast_match` matcher shard (Part B: `matcher_seq.rs`,
//! `matcher_seq_ext.rs`, and `matcher_shell.rs`).

#![forbid(unsafe_code)]

use zed_driver::ast_match::{
    AstMatchRequest, AstMatchResponse, PatError, QueryKind, SlotConstraint, WherePred,
    ast_match_source,
};

fn req_pat(pat: &str) -> AstMatchRequest {
    AstMatchRequest {
        pattern: Some(pat.to_owned()),
        ..AstMatchRequest::default()
    }
}

fn match_src(file: &str, src: &str, req: &AstMatchRequest) -> Result<AstMatchResponse, PatError> {
    ast_match_source(&format!("file:///{file}"), file, src, req)
}

#[test]
fn seq_match_arms_ordered_unordered_variadic_and_budget() {
    let src = "\
f(x: int) -> int =
  match x {
    1 -> 10,
    2 -> 20,
    3 -> 30,
    _ -> 40,
  };
";
    // Ordered match arms with variadic remainder
    let mut r_ord = req_pat("match $s { 1 -> $a, ${...mid}, _ -> $z }");
    r_ord.ordered = Some(true);
    let resp = match_src("seq.zed", src, &r_ord).expect("ordered arms");
    assert_eq!(resp.total_matches, 1);
    assert_eq!(
        resp.matches[0].get("$mid").expect("mid").matched_count,
        Some(2)
    );

    // Ordered mismatch when arms are reversed
    let mut r_ord_miss = req_pat("match $s { 2 -> 20, 1 -> 10, ${...rest} }");
    r_ord_miss.ordered = Some(true);
    assert_eq!(
        match_src("seq.zed", src, &r_ord_miss)
            .expect("ord miss")
            .total_matches,
        0
    );

    // Unordered match arms with variadic remainder (captures 2 remaining arms)
    let r_unord = req_pat("match $s { 3 -> $c, 1 -> $a, ${...rest} }");
    let resp_u = match_src("seq.zed", src, &r_unord).expect("unordered arms");
    assert_eq!(resp_u.total_matches, 1);
    assert_eq!(
        resp_u.matches[0].get("$rest").expect("rest").matched_count,
        Some(2)
    );

    // Unordered remainder bounds: min violated (`+` with 0 remaining) and max violated
    let r_min_fail = req_pat("match $s { 1 -> 10, 2 -> 20, 3 -> 30, _ -> 40, ${...rest+} }");
    assert_eq!(
        match_src("seq.zed", src, &r_min_fail)
            .expect("min fail")
            .total_matches,
        0
    );

    let mut r_max_fail = req_pat("match $s { 1 -> 10, ${...rest} }");
    r_max_fail.slots.insert(
        "rest".to_owned(),
        SlotConstraint {
            max: Some(1),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("seq.zed", src, &r_max_fail)
            .expect("max fail")
            .total_matches,
        0
    );

    // Unordered without variadic fails when extra arms remain
    let r_extra = req_pat("match $s { 1 -> 10, 2 -> 20 }");
    assert_eq!(
        match_src("seq.zed", src, &r_extra)
            .expect("extra fail")
            .total_matches,
        0
    );

    // Unordered backtrack step budget exhaustion (max_backtrack_steps = 1)
    let mut r_budget = req_pat("match $s { $p1 -> $b1, $p2 -> $b2, ${...rest} }");
    r_budget.max_backtrack_steps = 1;
    assert_eq!(
        match_src("seq.zed", src, &r_budget)
            .expect("budget")
            .total_matches,
        0
    );

    // Unordered backtracking undo (used[i] = false) when second fixed arm fails
    let r_bt_undo = req_pat("match $s { $p1 -> $b1, 999 -> 0, ${...rest} }");
    assert_eq!(
        match_src("seq.zed", src, &r_bt_undo)
            .expect("bt undo")
            .total_matches,
        0
    );
}

#[test]
fn seq_call_args_arrays_tuples_blocks_and_dp_memo() {
    let src = "\
f(a: int, b: int, c: int) -> int {
    x = g(a, b, c);
    y = g();
    t = (1, 2, 3, 4);
    arr = [10, 20, 30, 40];
    blk = {
        k = 1;
        k + 2;
        k + 3
    };
    blk2 = {
        k = 1;
        k + 2;
    };
    x + y
}
";
    // Variadic call args & optional call arg (present and absent)
    let r_call = req_pat("g($...args)");
    let rc = match_src("c.zed", src, &r_call).expect("call variadic");
    assert_eq!(rc.total_matches, 2);
    assert_eq!(
        rc.matches[0].get("$args").expect("args").matched_count,
        Some(3)
    );
    assert_eq!(
        rc.matches[1].get("$args").expect("args").matched_count,
        Some(0)
    );

    let r_opt_call = req_pat("g(${first?})");
    let ro = match_src("c.zed", src, &r_opt_call).expect("opt call");
    assert_eq!(ro.total_matches, 1);
    assert_eq!(
        ro.matches[0].get("$first").expect("first").present,
        Some(false)
    );

    let r_opt_call2 = req_pat("g(${first?}, b, c)");
    let ro2 = match_src("c.zed", src, &r_opt_call2).expect("opt call 2");
    assert_eq!(ro2.total_matches, 1);
    assert_eq!(
        ro2.matches[0].get("$first").expect("first").present,
        Some(true)
    );

    // Tuple & array variadic + bounded max + DP memo hit on double variadic failing tail
    let r_tup = req_pat("($a, $...mid, $z)");
    let rt = match_src("c.zed", src, &r_tup).expect("tuple var");
    assert_eq!(rt.total_matches, 1);
    assert_eq!(
        rt.matches[0].get("$mid").expect("mid").matched_count,
        Some(2)
    );

    let r_arr_fail = req_pat("[$...a, $...b, 999]");
    assert_eq!(
        match_src("c.zed", src, &r_arr_fail)
            .expect("dp memo")
            .total_matches,
        0
    );

    let r_arr_short = req_pat("[10, 20, 30, 40, 50]");
    assert_eq!(
        match_src("c.zed", src, &r_arr_short)
            .expect("ti==len")
            .total_matches,
        0
    );

    let mut r_arr_max = req_pat("[$...a, 40]");
    r_arr_max.slots.insert(
        "a".to_owned(),
        SlotConstraint {
            max: Some(2),
            ..SlotConstraint::default()
        },
    );
    assert_eq!(
        match_src("c.zed", src, &r_arr_max)
            .expect("max bound")
            .total_matches,
        0
    );

    // Block items: Stmt + Tail, PItem::Tail vs TItem::Stmt(Expr), PItem::Stmt(Expr) vs TItem::Tail
    let mut r_blk1 = req_pat("k = 1; k + 2; k + 3");
    r_blk1.kind = QueryKind::Stmts;
    assert_eq!(
        match_src("c.zed", src, &r_blk1)
            .expect("blk1")
            .total_matches,
        1
    );

    let mut r_blk2 = req_pat("k = 1; k + 2");
    r_blk2.kind = QueryKind::Stmts;
    assert_eq!(
        match_src("c.zed", src, &r_blk2)
            .expect("blk2")
            .total_matches,
        1
    );

    let mut r_blk3 = req_pat("k = 1; $...rest; k + 3;");
    r_blk3.kind = QueryKind::Stmts;
    assert_eq!(
        match_src("c.zed", src, &r_blk3)
            .expect("blk3")
            .total_matches,
        1
    );
}

#[test]
fn seq_ext_else_arms_and_record_fields() {
    let src = "\
f(xs: [int], x: int) -> int {
    a = xs[0] else {
        #errA -> 1,
        #errB -> 2,
        #errC -> 3,
    };
    r1 = { alpha: 1, beta: 2, gamma: 3 };
    r2 = { y: 1, x: };
    a
}
";
    // Ordered else arms with variadic remainder
    let mut r_eo = req_pat("$e else { #errA -> $v1, ${...rest} }");
    r_eo.ordered = Some(true);
    let eo = match_src("ext.zed", src, &r_eo).expect("else ordered");
    assert_eq!(eo.total_matches, 1);
    assert_eq!(
        eo.matches[0].get("$rest").expect("rest").matched_count,
        Some(2)
    );

    // Unordered else arms: reversed order + variadic
    let r_eu = req_pat("$e else { #errC -> $v3, #errA -> $v1, ${...rest} }");
    let eu = match_src("ext.zed", src, &r_eu).expect("else unordered");
    assert_eq!(eu.total_matches, 1);
    assert_eq!(
        eu.matches[0].get("$rest").expect("rest").matched_count,
        Some(1)
    );

    // Unordered else arms: backtracking undo + budget exhaustion
    let r_eu_fail = req_pat("$e else { ${p1:atom} -> $b1, #noSuch -> 9, ${...rest} }");
    assert_eq!(
        match_src("ext.zed", src, &r_eu_fail)
            .expect("else bt fail")
            .total_matches,
        0
    );

    let mut r_eu_budget = req_pat("$e else { ${p1:atom} -> $b1, ${p2:atom} -> $b2, ${...rest} }");
    r_eu_budget.max_backtrack_steps = 1;
    assert_eq!(
        match_src("ext.zed", src, &r_eu_budget)
            .expect("else budget")
            .total_matches,
        0
    );

    // Record fields: unordered exact, variadic remainder, missing field, extra field, punning
    assert_eq!(
        match_src("ext.zed", src, &req_pat("{ gamma: 3, alpha: 1, beta: 2 }"))
            .expect("rec exact")
            .total_matches,
        1
    );
    let r_rec_var = req_pat("{ beta: $b, ${...rest}: 0 }");
    let rv = match_src("ext.zed", src, &r_rec_var).expect("rec var");
    assert_eq!(rv.total_matches, 1);
    assert_eq!(
        rv.matches[0].get("$rest").expect("rest").matched_count,
        Some(2)
    );

    assert_eq!(
        match_src("ext.zed", src, &req_pat("{ alpha: 1 }"))
            .expect("rec extra")
            .total_matches,
        0
    );
    assert_eq!(
        match_src("ext.zed", src, &req_pat("{ missing: 1 }"))
            .expect("rec miss")
            .total_matches,
        0
    );
    assert_eq!(
        match_src("ext.zed", src, &req_pat("{ y: 1, x: }"))
            .expect("rec pun")
            .total_matches,
        1
    );
    assert_eq!(
        match_src("ext.zed", src, &req_pat("{ y: 1, x: 1 }"))
            .expect("rec pun mismatch")
            .total_matches,
        0
    );
}

#[test]
fn shell_pipe_negative_paths_and_anonymous_slots() {
    let src = "\
// `grep`[\"-n\"] with cwd: \"/tmp\" | `wc`[\"-l\"]
a = `grep`[] with cwd: \"/tmp\" | `wc`[\"-l\"];
b = `sed`[\"-e\"] with env: \"dev\" | `sort`;
c = `grep`[\"a\"] with bad_clause_no_colon | `wc`;
d = `grep`[\"a\"] | `wc`;
e = `grep`[\"a\"] with cwd: \"/tmp\";
";
    // Literal command + literal opt key & val + pipe
    let r_lit = req_pat("`grep` [$...args] with cwd: \"/tmp\" | $next");
    let resp = match_src("sh.zed", src, &r_lit).expect("sh lit");
    assert_eq!(resp.total_matches, 1);
    assert_eq!(
        resp.matches[0].get("$args").expect("args").matched_count,
        Some(0)
    );

    // Anonymous slots for cmd, args, opt, val, pipe_next
    let r_anon = req_pat("`${_:cmd}`[$..._] with ${_:with_opt}: $_ | $_");
    let resp_a = match_src("sh.zed", src, &r_anon).expect("sh anon");
    assert_eq!(resp_a.total_matches, 2);

    // Literal opt value mismatch & literal opt key mismatch
    let r_val_miss = req_pat("`grep` [$...a] with cwd: \"/other\" | $n");
    assert_eq!(
        match_src("sh.zed", src, &r_val_miss)
            .expect("val miss")
            .total_matches,
        0
    );
    let r_key_miss = req_pat("`grep` [$...a] with timeout: \"/tmp\" | $n");
    assert_eq!(
        match_src("sh.zed", src, &r_key_miss)
            .expect("key miss")
            .total_matches,
        0
    );

    // Failing where clause on shell pipe
    let mut r_where_fail = req_pat("`${cmd:cmd}`[$...a] with ${opt:with_opt}: $val | $next");
    r_where_fail
        .where_clauses
        .push(WherePred::SameAst("cmd".to_owned(), "opt".to_owned()));
    assert_eq!(
        match_src("sh.zed", src, &r_where_fail)
            .expect("sh where")
            .total_matches,
        0
    );
}
