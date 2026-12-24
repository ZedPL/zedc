//! Unit and integration tests for [`super::RelBoundsEnv`] static totality proving.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::{DefId, PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_types::format_type;

use crate::{CheckConfig, check_unit_with_config};

use super::{PlacePath, RelBoundsEnv, SymTerm};

fn check_src(src: &str) -> (crate::TypedUnit, Interner) {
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
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::DOT_ASSIGN,
    );
    (typed, interner)
}

fn assert_ok(src: &str) {
    let (typed, _) = check_src(src);
    assert!(
        !typed.has_errors(),
        "expected zero errors, got:\n{:#?}",
        typed.diags
    );
}

fn assert_err(src: &str, needle: &str) {
    let (typed, _) = check_src(src);
    assert!(
        typed.has_errors(),
        "expected compile error containing `{needle}`, got none"
    );
    let all: String = typed
        .diags
        .into_sorted()
        .iter()
        .map(|d| format!("{}: {}", d.code, d.headline))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        all.contains(needle),
        "expected `{needle}` in diagnostics, got:\n{all}"
    );
}

#[test]
fn rel_bounds_env_direct_ops_rollback_and_invalidation() {
    let mut env = RelBoundsEnv::default();
    let a = SymTerm::Var(PlacePath::var(DefId(1)));
    let b = SymTerm::Len(PlacePath::var(DefId(2)));
    let c = SymTerm::Len(PlacePath::var(DefId(3)));
    let m = PlacePath::var(DefId(4));
    let k = PlacePath::var(DefId(5));

    let m0 = env.mark();
    env.add_lower(a.clone(), 0);
    env.add_lower(a.clone(), -5); // weaker ignored
    env.add_upper(a.clone(), 10);
    env.add_upper(a.clone(), 20); // weaker ignored
    env.add_diff_le(a.clone(), b.clone(), -1);
    env.add_diff_le(a.clone(), b.clone(), 0); // weaker ignored
    env.add_eq_offset(b.clone(), c.clone(), 0);
    env.add_nonzero(a.clone());
    env.add_map_contains(m.clone(), k.clone());

    assert_eq!(env.lower_bound(&a), Some(0));
    assert_eq!(env.upper_bound(&a), Some(10));
    assert_eq!(env.diff_le_bound(&a, &a), Some(0));
    assert_eq!(env.diff_le_bound(&a, &b), Some(-1));
    assert_eq!(env.diff_le_bound(&a, &c), Some(-1));
    assert!(env.proves_nonzero(&a));
    assert!(!env.proves_positive(&a));
    assert!(env.proves_map_contains(&m, &k));

    // Invalidation removes all facts mentioning DefId(2) (b)
    let m1 = env.mark();
    env.invalidate_def(DefId(2));
    assert_eq!(env.diff_le_bound(&a, &b), None);
    assert_eq!(env.diff_le_bound(&a, &c), None);

    // Rollback to m1 restores invalidated facts
    env.rollback(m1);
    assert_eq!(env.diff_le_bound(&a, &b), Some(-1));
    assert_eq!(env.diff_le_bound(&a, &c), Some(-1));

    // Invalidation of m removes map_contains; rollback restores it
    let m2 = env.mark();
    env.invalidate_def(DefId(4));
    assert!(!env.proves_map_contains(&m, &k));
    env.rollback(m2);
    assert!(env.proves_map_contains(&m, &k));

    // Full rollback to m0 clears everything
    env.rollback(m0);
    assert_eq!(env.lower_bound(&a), None);
    assert_eq!(env.upper_bound(&a), None);
    assert_eq!(env.diff_le_bound(&a, &b), None);
    assert!(!env.proves_nonzero(&a));
    assert!(!env.proves_map_contains(&m, &k));
}

#[test]
fn guarded_index_get_set_pop_and_offsets_are_total() {
    assert_ok(
        r#"
read_guarded(xs: [int], i: int) -> int =
  if 0 <= i && i < xs.len { xs[i] + xs.get(i) } else { 0 };

set_guarded(xs: [int], i: int, v: int) -> [int] =
  if i >= 0 && i < xs.len { xs.set(i, v) } else { xs };

next_elem(xs: [int], i: int) -> int =
  if 0 <= i && i < xs.len - 1 { xs[i] + xs[i + 1] } else { 0 };

first_and_last(xs: [int]) -> int =
  if xs.len > 0 { xs[0] + xs[xs.len - 1] } else { 0 };

nonempty_pop(xs: [int]) -> int =
  if !xs.isEmpty {
    (rest, last) = xs.pop();
    _ = rest;
    last
  } else {
    0
  };
"#,
    );
}

#[test]
fn for_range_and_loop_monotone_iv_including_bitset_trimmed_len() {
    assert_ok(
        r#"
struct BitSet { words: [int] }

bitset_trimmed_len(bs: BitSet) -> int = loop {
  initial .end = bs.words.len;
  while end > 0 && bs.words[end - 1] == 0;
  end' = end - 1;
}.end;

sum_for_below(xs: [int]) -> int {
  ys = for i in 0..<xs.len { xs[i] };
  ys.len
}

sum_for_through(xs: [int]) -> int =
  if xs.len > 0 {
    ys = for i in 0..=xs.len - 1 { xs[i] };
    ys.len
  } else {
    0
  };

sum_loop_inc(xs: [int]) -> int = loop {
  initial .i = 0;
  initial .acc = 0;
  while i < xs.len;
  acc' = acc + xs[i];
  i' = i + 1;
}.acc;

sum_step_var(bs: BitSet) -> int = loop i {
  initial .acc = 0;
  while i < bs.words.len;
  acc' = acc + bs.words[i];
}.acc;
"#,
    );
}

#[test]
fn length_preserving_set_map_array_fill_and_map_membership_and_div() {
    assert_ok(
        r#"
array_fill(n: int, v: int) -> [int] = loop i {
  initial .out: [int] = [];
  while i < n;
  out' = out.push(v);
}.out;

len_prop(xs: [int], i: int) -> int =
  if 0 <= i && i < xs.len {
    ys = xs.set(i, 42);
    zs = ys.map(x -> x + 1);
    ys[i] + zs[i]
  } else {
    0
  };

fill_prop(n: int, i: int) -> int =
  if 0 <= i && i < n {
    arr = array_fill(n, 7);
    arr[i]
  } else {
    0
  };

map_total(m: Map(int, int), k: int) -> int =
  if k in m { m[k] } else { 0 };

map_contains_total(m: Map(int, int), k: int) -> int =
  if m.contains(k) { m.get(k) } else { 0 };

div_total(a: int, d: int) -> int =
  if d != 0 { a div d } else { 0 };

mod_total(a: int, d: int) -> int =
  if d > 0 { a mod d } else { 0 };
"#,
    );
}

#[test]
fn function_where_preconditions_assumed_and_checked_fail_closed() {
    assert_ok(
        r#"
at(xs: [int], i: int) -> int where 0 <= i && i < xs.len = xs[i];
head(xs: [int]) -> int where xs.len > 0 = xs[0];
safe_div(a: int, d: int) -> int where d != 0 = a div d;
dot_first(a: [int], b: [int] where a.len == b.len) -> int =
  if a.len > 0 { a[0] + b[0] } else { 0 };

ok_caller(xs: [int], k: int, d: int) -> int {
  v1 = if 0 <= k && k < xs.len { at(xs, k) } else { 0 };
  v2 = if xs.len > 0 { head(xs) } else { 0 };
  v3 = if d != 0 { safe_div(v1 + v2, d) } else { 0 };
  ys = for x in xs { x + 1 };
  v3 + dot_first(xs, ys)
}
"#,
    );

    // Fail-closed: unguarded call to `at` MUST be rejected
    assert_err(
        r#"
at(xs: [int], i: int) -> int where 0 <= i && i < xs.len = xs[i];
bad(xs: [int], i: int) -> int = at(xs, i);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );

    // Fail-closed: asymmetric-length call to `dot_first` MUST be rejected
    assert_err(
        r#"
dot_first(a: [int], b: [int] where a.len == b.len) -> int =
  if a.len > 0 { a[0] + b[0] } else { 0 };
bad(a: [int], b: [int]) -> int = dot_first(a, b);
"#,
        "E_WHERE_REFINEMENT_UNPROVED",
    );
}

#[test]
fn negative_controls_asymmetric_lengths_and_mutations_rejected() {
    // Exact negative control: `t.captures[c_idx]` under `c_idx < a.len` MUST be rejected!
    assert_err(
        r#"
struct Table { captures: [int] }
bad_captures(a: [int], t: Table, c_idx: int) -> int =
  if 0 <= c_idx && c_idx < a.len { t.captures[c_idx] } else { 0 };
"#,
        "outOfBounds",
    );

    // Mutation via `.pop()` invalidates length bound!
    assert_err(
        r#"
bad_pop(xs: [int], i: int) -> int =
  if 0 <= i && i < xs.len {
    (ys, _) = xs.pop() else #empty -> ([], 0);
    ys[i]
  } else {
    0
  };
"#,
        "outOfBounds",
    );

    // Mutation via `.remove(k)` invalidates map membership!
    assert_err(
        r#"
bad_map_remove(m: Map(int, int), k: int) -> int =
  if k in m {
    m2 = m.remove(k);
    m2[k]
  } else {
    0
  };
"#,
        "notFound",
    );

    // Non-total `i' = i + 2` read after increment MUST be rejected!
    assert_err(
        r#"
bad_step(xs: [int]) -> int = loop {
  initial .i = 0;
  initial .acc = 0;
  while i < xs.len;
  i' = i + 2;
  acc' = acc + xs[i'];
}.acc;
"#,
        "outOfBounds",
    );

    // Verify return type of `bitset_trimmed_len` has zero `#outOfBounds`
    let (typed, interner) = check_src(
        r#"
struct BitSet { words: [int] }
bitset_trimmed_len(bs: BitSet) -> int = loop {
  initial .end = bs.words.len;
  while end > 0 && bs.words[end - 1] == 0;
  end' = end - 1;
}.end;
"#,
    );
    assert!(!typed.has_errors());
    let all_tys: Vec<String> = typed
        .expr_types
        .iter()
        .map(|(_, &t)| format_type(&typed.arena, &interner, t))
        .collect();
    assert!(
        !all_tys.iter().any(|s| s.contains("outOfBounds")),
        "expected zero #outOfBounds in bitset_trimmed_len expr types, got: {all_tys:?}"
    );
}

#[test]
fn str_byte_at_char_at_and_bytes_relational_totality() {
    let src = r#"
struct Slice { src: Utf8String }

byte_if(s: Utf8String, i: int) -> int[0..=255] =
  if 0 <= i && i < s.byte_len { s.byte_at(i) } else { 0 };

byte_method_len(s: Utf8String, i: int) -> int[0..=255] =
  if 0 <= i && i < s.byte_len() { (@checked s).byte_at(i) } else { 0 };

byte_loop_sum(s: Utf8String) -> int = loop i {
  initial .acc = 0;
  while i < s.byte_len;
  acc' = acc + s.byte_at(i);
}.acc;

byte_for_range(s: Utf8String) -> [int[0..=255]] =
  for i in 0..<s.byte_len { s.byte_at(i) };

byte_edges(s: Utf8String) -> int {
  n = s.byte_len;
  a = if n > 0 { s.byte_at(0) + s.byte_at(n - 1) } else { 0 };
  b = if s.byte_len >= 2 { s.byte_at(s.byte_len - 1) + s.byte_at(n - 2) } else { 0 };
  c = if s.byte_len > 0 { m = s.byte_len; k = m - 1; s.byte_at(k) } else { 0 };
  a + b + c
}

byte_sum_offset(s: Utf8String, start: int, i: int) -> int =
  if start >= 0 && i >= 0 && start + i < s.byte_len {
    s.byte_at(start + i) + s.byte_at(i + start)
  } else { 0 };

byte_sum_plus1(s: Utf8String, start: int, i: int) -> int =
  if start >= 0 && i >= 0 && start + i + 1 < s.byte_len {
    s.byte_at(start + i) + s.byte_at(start + i + 1)
  } else { 0 };

byte_from_char_len(s: Utf8String, i: int) -> int {
  a = if !s.isEmpty { s.byte_at(0) } else { 0 };
  b = if 0 <= i && i < s.len { s.byte_at(i) } else { 0 };
  a + b
}

byte_field(sl: Slice, i: int) -> int[0..=255] =
  if 0 <= i && i < sl.src.byte_len { sl.src.byte_at(i) } else { 0 };

char_total(s: Utf8String, i: int) -> Utf8String {
  a = if 0 <= i && i < s.len { s.char_at(i) } else { "" };
  b = if 0 <= i && i < s.count { s.char_at(i) } else { "" };
  c = if 0 <= i && i < s.len() { s.char_at(i) } else { "" };
  d = if !s.isEmpty { s.char_at(0) } else { "" };
  _ = a; _ = b; _ = c; d
}

bytes_idx_total(b: Bytes, i: int) -> int[0..=255] =
  if 0 <= i && i < b.len { b[i] } else { 0 };
"#;
    let (typed, interner) = check_src(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors:\n{:#?}",
        typed.diags
    );
    let all_tys: Vec<String> = typed
        .expr_types
        .iter()
        .map(|(_, &t)| format_type(&typed.arena, &interner, t))
        .collect();
    assert!(
        !all_tys.iter().any(|t| t.contains("outOfBounds")),
        "expected zero #outOfBounds across all total string/bytes functions, got: {all_tys:?}"
    );
}

#[test]
fn str_soundness_negative_controls_keep_out_of_bounds() {
    // CRITICAL: `i < s.byte_len` must NEVER prove `s.char_at(i)` total (UTF-8 len <= byte_len)!
    assert_err(
        r#"
bad_char_from_byte_len(s: Utf8String, i: int) -> Utf8String =
  if 0 <= i && i < s.byte_len { s.char_at(i) } else { "" };
"#,
        "outOfBounds",
    );
    // Off-by-one `i <= s.byte_len` must still produce `#outOfBounds`
    assert_err(
        r#"
bad_off_by_one(s: Utf8String, i: int) -> int[0..=255] =
  if 0 <= i && i <= s.byte_len { s.byte_at(i) } else { 0 };
"#,
        "outOfBounds",
    );
    // Potentially negative `i` must still produce `#outOfBounds`
    assert_err(
        r#"
bad_neg_idx(s: Utf8String, i: int) -> int[0..=255] =
  if i < s.byte_len { s.byte_at(i) } else { 0 };
"#,
        "outOfBounds",
    );
    // Potentially negative `start` in `start + i` must still produce `#outOfBounds`
    assert_err(
        r#"
bad_neg_start(s: Utf8String, start: int, i: int) -> int[0..=255] =
  if i >= 0 && start + i < s.byte_len { s.byte_at(start + i) } else { 0 };
"#,
        "outOfBounds",
    );
    // Asymmetric strings: `i < s1.byte_len` must not prove `s2.byte_at(i)` total
    assert_err(
        r#"
bad_asym(s1: Utf8String, s2: Utf8String, i: int) -> int[0..=255] =
  if 0 <= i && i < s1.byte_len { s2.byte_at(i) } else { 0 };
"#,
        "outOfBounds",
    );
}
