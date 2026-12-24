//! Targeted branch-coverage unit tests for `rel_bounds` submodules.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::{DefId, PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

use crate::{CheckConfig, check_unit_with_config};

use super::{PlacePath, RelBoundsEnv, SymTerm};

fn check_src(src: &str) -> crate::TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::DOT_ASSIGN,
    )
}

fn assert_ok(src: &str) {
    let typed = check_src(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors, got:\n{:#?}",
        typed.diags
    );
}

fn assert_err(src: &str, needle: &str) {
    let typed = check_src(src);
    let rendered = format!("{:?}", typed.diags);
    assert!(
        typed.has_errors() && rendered.contains(needle),
        "expected error containing `{needle}`, got:\n{rendered}"
    );
}

#[test]
fn cov_direct_env_invalidation_and_bfs_edges() {
    let mut env = RelBoundsEnv::default();
    let d1 = DefId(10);
    let d2 = DefId(11);
    let t1 = SymTerm::Var(PlacePath::var(d1));
    let t2 = SymTerm::Var(PlacePath::var(d2));
    env.add_lower(t1.clone(), 0);
    env.add_lower(t1.clone(), -5);
    env.add_upper(t1.clone(), 10);
    env.add_upper(t1.clone(), 20);
    env.add_diff_le(t1.clone(), t2.clone(), 5);
    env.add_diff_le(t1.clone(), t2.clone(), 9);
    env.add_nonzero(t1.clone());
    env.add_nonzero(t1.clone());
    env.add_map_contains(PlacePath::var(d1), PlacePath::var(d2));
    env.add_map_contains(PlacePath::var(d1), PlacePath::var(d2));

    let m = env.mark();
    env.invalidate_def(d1);
    assert!(env.lower_bound(&t1).is_none());
    assert!(env.upper_bound(&t1).is_none());
    assert!(!env.proves_nonzero(&t1));
    assert!(!env.proves_map_contains(&PlacePath::var(d1), &PlacePath::var(d2)));
    env.rollback(m);
    assert_eq!(env.lower_bound(&t1), Some(0));
    assert_eq!(env.upper_bound(&t1), Some(10));
    assert!(env.proves_nonzero(&t1));

    // Multi-hop chain (> 32 hops) + diamond with worse path to exercise BFS cap & continue.
    for i in 0..40u32 {
        let a = SymTerm::Var(PlacePath::var(DefId(100 + i)));
        let b = SymTerm::Var(PlacePath::var(DefId(101 + i)));
        env.add_diff_le(a, b, 1);
    }
    let s0 = SymTerm::Var(PlacePath::var(DefId(100)));
    let s2 = SymTerm::Var(PlacePath::var(DefId(102)));
    let s3 = SymTerm::Var(PlacePath::var(DefId(103)));
    let s39 = SymTerm::Var(PlacePath::var(DefId(139)));
    env.add_diff_le(s0.clone(), s2.clone(), 10);
    assert_eq!(env.diff_le_bound(&s0, &s2), Some(10));
    assert_eq!(env.diff_le_bound(&s0, &s3), Some(3));
    assert_eq!(env.diff_le_bound(&s0, &s39), None);
}

#[test]
fn cov_extract_loop_iv_and_queries_edges() {
    assert_ok(
        r#"
array_fill(n: int, v: int) -> [int] = loop i {
  initial .out: [int] = [];
  while i < n;
  out' = out.push(v);
}.out;

len_le(a: [int]) -> int where a.len <= 5 = a.len;

test_ops(xs: [int], bs: Bytes, m: Map(int, int), k: int, cond: bool) -> int {
  fixed = [10, 20, 30];
  ll = len_le(fixed);
  c_fill = array_fill(4, 7);
  a5 = c_fill[3];
  mapped = xs.map(x -> x + 1);
  mv = if 0 <= k && k < xs.len { mapped[k] } else { 0 };
  by = if 0 <= k && k < bs.len { bs[k] } else { 0 };
  set_lp = if xs.len > 0 {
    ys = xs.set(0, 99);
    ys[0]
  } else { 0 };
  len_hi_chk = if 0 <= k && k < fixed.len { fixed[k] } else { 0 };
  iv_inc = loop {
    initial .i = 0;
    initial .acc = 0;
    while i < xs.len;
    acc' = acc + xs[i];
    if cond { i' = 1 + i; } else { i' = i + 2; };
  }.acc;
  iv_dec = loop {
    initial .j = 10;
    initial .s = 0;
    while j > 0;
    s' = s + j;
    if cond { j' = j - 1; } else { j' = j - 2; };
  }.s;
  iv_unch = loop {
    initial .u = 0;
    initial .v = 5;
    while u < 1;
    if cond { u' = u + 0; v' = v - 0; } else { u' = u - (-1); v' = v + (-1); };
  }.v;
  iv_unk = loop {
    initial .w = 1;
    while w < 4;
    w' = w * 2;
  }.w;
  iv_lp = loop {
    initial .arr = fixed;
    initial .t = 0;
    while t < arr.len;
    if cond { arr' = arr.set(t, 1); } else { arr' = arr.set(t, 2); };
    t' = t + 1;
  }.arr;
  sym_for = if 0 <= k && k <= xs.len {
    for i in k..<xs.len { xs[i] }
  } else { [] };
  lit_get = [1, 2, 3].get(0);
  lit_set = [1, 2, 3].set(0, 9);
  unk_get = xs.get(k) else #outOfBounds -> 0;
  unk_set = xs.set(k, 1) else #outOfBounds -> xs;
  fix_get = fixed.get(k) else #outOfBounds -> 0;
  fix_set = fixed.set(k, 1) else #outOfBounds -> fixed;
  pop_ok = if xs.len > 0 { (_, v) = xs.pop(); v } else { 0 };
  (_, pop_lit) = [1, 2].pop();
  (_, pop_unk) = xs.pop() else #empty -> (xs, 0);
  map_ok = if k in m { m.get(k) } else { 0 };
  map_lit = m.get(1) else #notFound -> 0;
  map_unk = m.get(k) else #notFound -> 0;
  map_expr = (if cond { m } else { m }).get(k) else #notFound -> 0;
  alias_arr = xs;
  al = if 0 <= k && k < xs.len { alias_arr[k] } else { 0 };
  emp_lit = if [1].isEmpty { 0 } else { 1 };
  (_, pop_emp) = [].pop() else #empty -> ([], 0);
  d_k1 = 10 div (k + 1) else #divByZero -> 0;
  fixed_ub = if fixed.len <= 10 { len_le(fixed) } else { 0 };
  ge_sym_chk = if xs.len >= k { 1 } else { 0 };
  ne_sym_chk = if xs.len != k { 1 } else { 0 };
  pushed = xs.push(1);
  sub_nonconst = if k - xs.len > 0 { 1 } else { 0 };
  mod_const = 10 mod 3;
  emp = if xs.isEmpty { 0 } else { xs[0] };
  gt_chk = if xs.len > k && k >= 0 { xs[k] } else { 0 };
  d_pos = if k > 0 { 10 div k } else { 0 };
  d_neg = if k < 0 { 10 div k } else { 0 };
  d_neg_off = if k <= 0 { 10 div (k - 1) } else { 0 };
  d_off = if k >= 0 { 10 div (k + 1) } else { 0 };
  d_mod = if k > 0 { 10 mod k } else { 0 };
  d_unk = 10 div k else #divByZero -> 0;
  d_expr = 10 div (k * 2 + 1) else #divByZero -> 0;
  d_nz = if k != 0 { 10 div k } else { 0 };
  ll + a5 + mv + by + set_lp + len_hi_chk + iv_inc + iv_dec + iv_unch + iv_unk + iv_lp.len + sym_for.len + lit_get + lit_set.len + unk_get + unk_set.len + fix_get + fix_set.len + pop_ok + pop_lit + pop_unk + map_ok + map_lit + map_unk + map_expr + al + emp_lit + pop_emp + d_k1 + fixed_ub + ge_sym_chk + ne_sym_chk + pushed.len + sub_nonconst + mod_const + emp + gt_chk + d_pos + d_neg + d_neg_off + d_off + d_mod + d_unk + d_expr + d_nz
}
"#,
    );

    assert_err(
        r#"
bad_get(xs: [int]) -> int = xs.get();
"#,
        "E_ARITY_MISMATCH",
    );
    assert_err(
        r#"
bad_set(xs: [int]) -> [int] = xs.set(0);
"#,
        "E_ARITY_MISMATCH",
    );
}

#[test]
fn cov_where_pre_symbolic_and_literal_matrix() {
    assert_ok(
        r#"
at_or(xs: [int], i: int) -> int where !(i < 0 || i >= xs.len) = xs[i];
at_plus(xs: [int], i: int) -> int where 0 <= i && i + 1 <= xs.len = xs[i];
at_lhs_add(xs: [int], i: int) -> int where 0 <= i && 1 + i <= xs.len = xs[i];
at_sub(xs: [int], i: int) -> int where 0 <= i && i <= xs.len - 1 = xs[i];
eq_len(a: [int], b: [int]) -> int where a.len == b.len && a.len > 0 = a[0] + b[0];
le_c(x: int) -> int where x <= 10 = x;
lt_c(x: int) -> int where x < 10 = x;
eq_c(x: int) -> int where x == 5 = x;
ne_c(x: int) -> int where x != 5 = x;
ne_zero(x: int, d: int) -> int where d != 0 = x div d;
pos_mod(x: int, d: int) -> int where d > 0 = x mod d;
neg_div(x: int, d: int) -> int where d < 0 = x div d;
gt_sym(a: int, b: int) -> int where a > b = a - b;
ge_sym(a: int, b: int) -> int where a >= b = a - b;
le_sym(a: int, b: int) -> int where a <= b = b - a;
lt_sym(a: int, b: int) -> int where a < b = b - a;
ne_sym_ok(a: int, b: int) -> int where a != b = a;

call_all(xs: [int], a: int, b: int, d: int) -> int {
  fixed = [10, 20, 30];
  l1 = at_or(fixed, 1) + at_plus(fixed, 0) + at_lhs_add(fixed, 2) + at_sub(fixed, 1);
  l2 = eq_len([1, 2], [3, 4]) + le_c(5) + lt_c(5) + eq_c(5) + ne_c(3);
  l3 = ne_zero(10, 2) + pos_mod(10, 3) + neg_div(10, -2) + gt_sym(5, 3) + ge_sym(5, 5) + le_sym(3, 5) + lt_sym(3, 5) + ne_sym_ok(3, 4);
  s1 = if a <= 10 && b < 10 { le_c(a) + lt_c(b) } else { 0 };
  s2 = if a == 5 && b > 5 { eq_c(a) + ne_c(b) } else if b < 5 { ne_c(b) } else { 0 };
  s3 = if d > 0 { ne_zero(10, d) + pos_mod(10, d) } else if d < 0 { ne_zero(10, d) + neg_div(10, d) } else { 0 };
  s4 = if a > b { gt_sym(a, b) + ge_sym(a, b) + le_sym(b, a) } else { 0 };
  s5 = if 0 <= a && a < xs.len { at_or(xs, a) + at_sub(xs, a) } else { 0 };
  l1 + l2 + l3 + s1 + s2 + s3 + s4 + s5
}
"#,
    );

    assert_err(
        r#"
at_or(xs: [int], i: int) -> int where !(i < 0 || i >= xs.len) = xs[i];
bad() -> int = at_or([1, 2], 5);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
ne_zero(x: int, d: int) -> int where d != 0 = x div d;
bad() -> int = ne_zero(10, 0);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
eq_len(a: [int], b: [int]) -> int where a.len == b.len = a.len;
bad() -> int = eq_len([1, 2], [3]);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
pos_mod(x: int, d: int) -> int where d > 0 = x mod d;
bad(d: int) -> int = if d != 0 { pos_mod(10, d) } else { 0 };
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
ne_sym(a: int, b: int) -> int where a != b = a;
bad(a: int, b: int) -> int = ne_sym(a, b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
non_cmp(b: bool) -> int where b = 1;
bad(b: bool) -> int = non_cmp(b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
or_pred(a: bool, b: bool) -> int where a || b = 1;
bad(a: bool, b: bool) -> int = or_pred(a, b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
len_le(a: [int]) -> int where a.len <= 5 = a.len;
bad(xs: [int]) -> int = len_le(xs.push(1));
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
push_len(xs: [int]) -> int where xs.push(1).len > 0 = 1;
bad(xs: [int]) -> int = push_len(xs);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_ok(
        r#"
struct Flag { ok: bool }
chk_flag(f: Flag) -> int = if f.ok { 1 } else { 0 };
"#,
    );
    assert_err(
        r#"
add_nonconst(a: int, b: int) -> int where a + b > 0 = a;
bad(a: int, b: int) -> int = add_nonconst(a, b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
sub_nonconst(a: int, b: int) -> int where a - b > 0 = a;
bad(a: int, b: int) -> int = sub_nonconst(a, b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
mul_pred(a: int) -> int where a * 2 > 0 = a;
bad(a: int) -> int = mul_pred(a);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
le_c(x: int) -> int where x <= 10 = x;
bad(a: int) -> int = le_c(a * 2);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
le_c(x: int) -> int where x <= 10 = x;
bad() -> int = le_c();
"#,
        "E_ARITY_MISMATCH",
    );
    assert_err(
        r#"
ovf_add(a: int) -> int where a + 9223372036854775807 + 1 > 0 = a;
bad(a: int) -> int = ovf_add(a);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
ovf_sub(a: int) -> int where a - 9223372036854775807 - 2 > 0 = a;
bad(a: int) -> int = ovf_sub(a);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
ovf_c(a: int) -> int where a + 1 > 0 = a;
bad() -> int = ovf_c(9223372036854775807);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
    assert_err(
        r#"
ovf_sym(a: int) -> int where a + 1 > 0 = a;
bad(x: int) -> int = ovf_sym(x + 9223372036854775807);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
}

#[test]
fn map_int_len_does_not_prove_key_present() {
    // Regression test: `m.len == 64` on a sparse `Map(int, int)` MUST NOT prove `m[0]` total;
    // `#notFound` remains reachable and its `else #notFound` handler must emit zero warnings.
    let typed = check_src(
        r#"
sparse_lookup(m: Map(int, int)) -> bool =
  m.len == 64 && (m[0] else #notFound -> @sentinel -1) == -1;
present_lookup(m: Map(int, int), k: int) -> int =
  if k in m { m[k] } else { -1 };
dense_map_alias(xs: [int], i: int) -> int =
  if 0 <= i && i < xs.len {
    ys = xs.map(x -> x + 1);
    zs = ys;
    zs[i]
  } else { 0 };
"#,
    );
    assert!(
        typed.diags.is_empty(),
        "unexpected diagnostics on sparse Map(int, int) lookup: {:?}",
        typed.diags
    );
    // Negative controls: omitting `else #notFound` under `m.len == 64` (or mapped sparse map) must fail.
    assert_err(
        r#"
unsound_lookup(m: Map(int, int)) -> int =
  if m.len == 64 { m[0] } else { 0 };
"#,
        "E_UNHANDLED_FAILURE",
    );
    assert_err(
        r#"
unsound_mapped_sparse(m: Map(int, int)) -> int {
  m2 = m.map(v -> v + 1);
  if m2.len == 64 { m2[0] } else { 0 }
}
"#,
        "E_UNHANDLED_FAILURE",
    );
    // Unit-level DenseSeq mark/invalidate/rollback coverage.
    let mut env = RelBoundsEnv::default();
    let p = PlacePath::var(DefId(77));
    let m0 = env.mark();
    env.mark_dense_seq(p.clone());
    assert!(env.is_dense_seq(&p));
    let m1 = env.mark();
    env.invalidate_def(DefId(77));
    assert!(!env.is_dense_seq(&p));
    env.rollback(m1);
    assert!(env.is_dense_seq(&p));
    env.rollback(m0);
    assert!(!env.is_dense_seq(&p));
}

#[test]
fn cov_byte_len_and_sum_term_edges() {
    let mut env = RelBoundsEnv::default();
    let d1 = DefId(501);
    let d2 = DefId(502);
    let p1 = PlacePath::var(d1);
    let p2 = PlacePath::var(d2);
    let f1 = PlacePath::with_fields(d1, vec![zed_intern::SymId(1)]);
    let f2 = PlacePath::with_fields(d1, vec![zed_intern::SymId(2)]);
    let bl = SymTerm::ByteLen(p1.clone());
    let sum_ab = SymTerm::sum(p1.clone(), p2.clone());
    let sum_ba = SymTerm::sum(p2.clone(), p1.clone());
    assert_eq!(sum_ab, sum_ba);
    assert_eq!(SymTerm::sum(f1.clone(), f2.clone()), SymTerm::sum(f2, f1));
    assert_eq!(bl.root_def(), d1);
    assert_eq!(sum_ab.root_def(), d1);
    assert!(bl.mentions_def(d1) && !bl.mentions_def(d2) && sum_ab.mentions_def(d2));
    let mut muts = zed_hash::FastHashSet::default();
    muts.insert(d2);
    assert!(!bl.mentions_any(&muts) && sum_ab.mentions_any(&muts));
    assert_eq!(env.lower_bound(&bl), Some(0));
    env.add_diff_le(sum_ab.clone(), bl.clone(), -1);
    let m = env.mark();
    env.invalidate_def(d2);
    assert_eq!(env.diff_le_bound(&sum_ab, &bl), None);
    env.rollback(m);
    assert_eq!(env.diff_le_bound(&sum_ab, &bl), Some(-1));

    assert_ok(
        r#"
cov_str_edges(s: Utf8String, a: int, b: int) -> int {
  u1 = if a + b >= 0 && a + b <= 3 && a >= 0 && b >= 0 && a <= 1 && b <= 1 && s.byte_len >= 4 {
    s.byte_at(a + b)
  } else { 0 };
  u2 = s.trim().byte_at(0) else #outOfBounds -> @sentinel 0;
  u3 = if a + (b * 2) < s.byte_len { 1 } else { 0 };
  u4 = if s.upper() == "" { 0 } else { 1 };
  u5 = if s.count() > 0 { s.char_at(0).byte_len } else { 0 };
  u6 = s.byte_at(a * 2) else #outOfBounds -> @sentinel 0;
  u1 + u2 + u3 + u4 + u5 + u6
}
"#,
    );
}
