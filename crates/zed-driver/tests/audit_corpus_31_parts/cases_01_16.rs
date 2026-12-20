//! Executable Zed 4-way differential parity workloads for Corpus `#01` through `#16`.

#![forbid(unsafe_code)]

use super::harness::CorpusCase;

pub(crate) const CASES_01_16: &[CorpusCase] = &[
    CorpusCase {
        id: 1,
        slug: "01-word-count",
        src: r#"
@total
count_word(xs: [int], target: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    i = xs.len - rem;
    v = xs[i] else #outOfBounds -> 0;
    inc = if v == target { 1 } else { 0 };
    count_word(xs, target, rem - 1, acc + inc)
  };
main() -> (int, int, int) = {
  tokens = [1, 2, 1, 3, 1, 2, 4, 1];
  n = tokens.len;
  (count_word(tokens, 1, n, 0), count_word(tokens, 2, n, 0), count_word(tokens, 3, n, 0))
};
"#,
        expected: "tuple:(int:4,int:2,int:1)",
    },
    CorpusCase {
        id: 2,
        slug: "02-histogram",
        src: r#"
@total
bucket_count(xs: [int], lo: int, hi: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    i = xs.len - rem;
    v = xs[i] else #outOfBounds -> 0;
    hit = if v >= lo && v < hi { 1 } else { 0 };
    bucket_count(xs, lo, hi, rem - 1, acc + hit)
  };
main() -> (int, int, int) = {
  vals = [3, 7, 12, 18, 21, 25, 29, 9];
  n = vals.len;
  (bucket_count(vals, 0, 10, n, 0), bucket_count(vals, 10, 20, n, 0), bucket_count(vals, 20, 30, n, 0))
};
"#,
        expected: "tuple:(int:3,int:2,int:3)",
    },
    CorpusCase {
        id: 3,
        slug: "03-edit-distance",
        src: r#"
min2(a: int, b: int) -> int = if a < b { a } else { b };
min3(a: int, b: int, c: int) -> int = min2(min2(a, b), c);
@total
lev(a: [int], b: [int], i: int, j: int, rem: int) -> int =
  if i <= 0 { j }
  else if j <= 0 { i }
  else if rem <= 0 { 0 }
  else {
    va = a[i - 1] else #outOfBounds -> 0;
    vb = b[j - 1] else #outOfBounds -> 0;
    cost = if va == vb { 0 } else { 1 };
    min3(
      lev(a, b, i - 1, j, rem - 1) + 1,
      lev(a, b, i, j - 1, rem - 1) + 1,
      lev(a, b, i - 1, j - 1, rem - 1) + cost
    )
  };
main() -> int = {
  s1 = [107, 105, 116, 116, 101, 110];
  s2 = [115, 105, 116, 116, 105, 110, 103];
  lev(s1, s2, s1.len, s2.len, s1.len + s2.len)
};
"#,
        expected: "int:3",
    },
    CorpusCase {
        id: 4,
        slug: "04-running-variance",
        src: r#"
@total
sum_sq(xs: [int], rem: int, sum: int, sq: int) -> (int, int) =
  if rem <= 0 { (sum, sq) }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    sum_sq(xs, rem - 1, sum + v, sq + v * v)
  };
main() -> (int, int) = {
  xs = [2, 4, 4, 4, 5, 5, 7, 9];
  n = xs.len;
  s, q = sum_sq(xs, n, 0, 0);
  var_num = n * q - s * s;
  mean = (s div n) else #divByZero -> 0;
  var = (var_num div (n * n)) else #divByZero -> 0;
  (mean, var)
};
"#,
        expected: "tuple:(int:5,int:4)",
    },
    CorpusCase {
        id: 5,
        slug: "05-max-prefix-sum",
        src: r#"
max2(a: int, b: int) -> int = if a > b { a } else { b };
@total
prefix_fold(xs: [int], rem: int, s: int, best: int) -> (int, int) =
  if rem <= 0 { (s, best) }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    ns = s + v;
    prefix_fold(xs, rem - 1, ns, max2(best, ns))
  };
main() -> (int, int) = {
  xs = [3, -2, 5, -1, -8, 4, 2];
  prefix_fold(xs, xs.len, 0, 0)
};
"#,
        expected: "tuple:(int:3,int:6)",
    },
    CorpusCase {
        id: 6,
        slug: "06-matrix-multiply",
        src: r#"
dot2(a0: int, a1: int, b0: int, b1: int) -> int = a0 * b0 + a1 * b1;
main() -> (int, int, int, int) = {
  c00 = dot2(1, 2, 5, 7);
  c01 = dot2(1, 2, 6, 8);
  c10 = dot2(3, 4, 5, 7);
  c11 = dot2(3, 4, 6, 8);
  (c00, c01, c10, c11)
};
"#,
        expected: "tuple:(int:19,int:22,int:43,int:50)",
    },
    CorpusCase {
        id: 7,
        slug: "07-json-parser",
        src: r#"
@total
json_depth(toks: [int], rem: int, cur: int, best: int) -> (int, int) =
  if rem <= 0 { (cur, best) }
  else {
    t = toks[toks.len - rem] else #outOfBounds -> 0;
    nc = if t == 1 { cur + 1 } else if t == -1 { cur - 1 } else { cur };
    nb = if nc > best { nc } else { best };
    json_depth(toks, rem - 1, nc, nb)
  };
main() -> (int, int) = {
  toks = [1, 0, 1, 0, -1, 1, 1, -1, -1, -1];
  json_depth(toks, toks.len, 0, 0)
};
"#,
        expected: "tuple:(int:0,int:3)",
    },
    CorpusCase {
        id: 8,
        slug: "08-utf8-percent",
        src: r#"
is_unreserved(b: int) -> bool =
  (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || (b >= 48 && b <= 57) || b == 45 || b == 95;
@total
encoded_len(bs: [int], rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    b = bs[bs.len - rem] else #outOfBounds -> 0;
    add = if is_unreserved(b) { 1 } else { 3 };
    encoded_len(bs, rem - 1, acc + add)
  };
main() -> int = {
  bs = [104, 105, 32, 47, 50, 48];
  encoded_len(bs, bs.len, 0)
};
"#,
        expected: "int:10",
    },
    CorpusCase {
        id: 9,
        slug: "09-canonical-equal",
        src: r#"
@total
arr_eq(a: [int], b: [int], rem: int) -> bool =
  if rem <= 0 { true }
  else {
    va = a[a.len - rem] else #outOfBounds -> 0;
    vb = b[b.len - rem] else #outOfBounds -> 0;
    if va != vb { false } else { arr_eq(a, b, rem - 1) }
  };
main() -> (bool, bool) = {
  x = [1, 2, 3, 4];
  y = [1, 2, 3, 4];
  z = [1, 2, 4, 3];
  (arr_eq(x, y, x.len), arr_eq(x, z, x.len))
};
"#,
        expected: "tuple:(bool:true,bool:false)",
    },
    CorpusCase {
        id: 10,
        slug: "10-regex-matcher",
        src: r#"
// Matches pattern `a+b*c` encoded as 1=a, 2=b, 3=c via deterministic DFA.
dfa_step(st: int, ch: int) -> int =
  if st == 0 { if ch == 1 { 1 } else { -1 } }
  else if st == 1 { if ch == 1 { 1 } else if ch == 2 { 2 } else if ch == 3 { 3 } else { -1 } }
  else if st == 2 { if ch == 2 { 2 } else if ch == 3 { 3 } else { -1 } }
  else { -1 };
@total
dfa_run(xs: [int], rem: int, st: int) -> bool =
  if st < 0 { false }
  else if rem <= 0 { st == 3 }
  else {
    ch = xs[xs.len - rem] else #outOfBounds -> 0;
    dfa_run(xs, rem - 1, dfa_step(st, ch))
  };
main() -> (bool, bool) = {
  a = [1, 1, 2, 2, 3];
  b = [2, 3];
  (dfa_run(a, a.len, 0), dfa_run(b, b.len, 0))
};
"#,
        expected: "tuple:(bool:true,bool:false)",
    },
    CorpusCase {
        id: 11,
        slug: "11-csv-split",
        src: r#"
// Count CSV fields with quote toggling (34 = '"', 44 = ',').
@total
csv_fields(bs: [int], rem: int, in_q: bool, fields: int) -> int =
  if rem <= 0 { fields }
  else {
    c = bs[bs.len - rem] else #outOfBounds -> 0;
    if c == 34 { csv_fields(bs, rem - 1, !in_q, fields) }
    else if c == 44 && !in_q { csv_fields(bs, rem - 1, in_q, fields + 1) }
    else { csv_fields(bs, rem - 1, in_q, fields) }
  };
main() -> int = {
  row = [97, 44, 34, 98, 44, 99, 34, 44, 100];
  csv_fields(row, row.len, false, 1)
};
"#,
        expected: "int:3",
    },
    CorpusCase {
        id: 12,
        slug: "12-cyk-table",
        src: r#"
// Catalan number C_n counts binary parse trees of length n+1 in CNF CYK table.
@total
catalan_iter(rem: int, k: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    next_acc = ((acc * 2 * (2 * k + 1)) div (k + 2)) else #divByZero -> 0;
    catalan_iter(rem - 1, k + 1, next_acc)
  };
main() -> (int, int) = (catalan_iter(3, 0, 1), catalan_iter(4, 0, 1));
"#,
        expected: "tuple:(int:5,int:14)",
    },
    CorpusCase {
        id: 13,
        slug: "13-union-find",
        src: r#"
@total
find_root(par: [int], x: int, rem: int) -> int =
  if rem <= 0 { x }
  else {
    p = par[x] else #outOfBounds -> x;
    if p == x { x } else { find_root(par, p, rem - 1) }
  };
@total
count_roots(par: [int], rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    i = par.len - rem;
    p = par[i] else #outOfBounds -> -1;
    add = if p == i { 1 } else { 0 };
    count_roots(par, rem - 1, acc + add)
  };
main() -> (int, bool) = {
  par = [0, 0, 1, 3, 3, 4];
  n = par.len;
  (count_roots(par, n, 0), find_root(par, 2, n) == find_root(par, 0, n))
};
"#,
        expected: "tuple:(int:2,bool:true)",
    },
    CorpusCase {
        id: 14,
        slug: "14-clustering",
        src: r#"
// Single-linkage 1D gap clustering: count clusters with threshold d.
@total
clusters(sorted: [int], thresh: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    i = sorted.len - rem;
    cur = sorted[i] else #outOfBounds -> 0;
    prev = sorted[i - 1] else #outOfBounds -> 0;
    split = if cur - prev > thresh { 1 } else { 0 };
    clusters(sorted, thresh, rem - 1, acc + split)
  };
main() -> int = {
  pts = [1, 2, 3, 10, 11, 25, 26, 27];
  clusters(pts, 3, pts.len - 1, 1)
};
"#,
        expected: "int:3",
    },
    CorpusCase {
        id: 15,
        slug: "15-spreadsheet",
        src: r#"
// Acyclic cell evaluation: A1=10, B1=A1*2+5, C1=B1+A1, D1=C1*3.
main() -> (int, int, int, int) = {
  a1 = 10;
  b1 = a1 * 2 + 5;
  c1 = b1 + a1;
  d1 = c1 * 3;
  (a1, b1, c1, d1)
};
"#,
        expected: "tuple:(int:10,int:25,int:35,int:105)",
    },
    CorpusCase {
        id: 16,
        slug: "16-game-tick",
        src: r#"
// Fixed-timestep ballistic ticks: pos += vel, vel += grav.
@total
tick(steps: int, pos: int, vel: int, grav: int) -> (int, int) =
  if steps <= 0 { (pos, vel) }
  else { tick(steps - 1, pos + vel, vel + grav, grav) };
main() -> (int, int) = tick(5, 0, 10, -2);
"#,
        expected: "tuple:(int:30,int:0)",
    },
];
