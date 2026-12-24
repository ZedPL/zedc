//! Executable Zed 4-way differential parity workloads for Corpus `#17` through `#31`.

#![forbid(unsafe_code)]

use super::harness::CorpusCase;

pub(crate) const CASES_17_31: &[CorpusCase] = &[
    CorpusCase {
        id: 17,
        slug: "17-sensor-pipeline",
        src: r#"
// Tumbling window sum over sensor samples clamped to [0, 100].
clamp(v: int) -> int = if v < 0 { 0 } else if v > 100 { 100 } else { v };
@total
win_sum(xs: [int], hi: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    v = xs[hi - rem] else #outOfBounds -> 0;
    win_sum(xs, hi, rem - 1, acc + clamp(v))
  };
main() -> (int, int) = {
  samples = [-5, 20, 120, 40, 50, 60];
  (win_sum(samples, 3, 3, 0), win_sum(samples, 6, 3, 0))
};
"#,
        expected: "tuple:(int:120,int:150)",
    },
    CorpusCase {
        id: 18,
        slug: "18-socket-wordfreq",
        src: r#"
// Streamed token frequency sum across two packet frames.
@total
freq(xs: [int], tok: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    freq(xs, tok, rem - 1, acc + (if v == tok { 1 } else { 0 }))
  };
main() -> (int, int) = {
  pkt1 = [7, 8, 7, 9];
  pkt2 = [7, 9, 9, 8];
  n1 = pkt1.len;
  n2 = pkt2.len;
  (freq(pkt1, 7, n1, 0) + freq(pkt2, 7, n2, 0), freq(pkt1, 9, n1, 0) + freq(pkt2, 9, n2, 0))
};
"#,
        expected: "tuple:(int:3,int:3)",
    },
    CorpusCase {
        id: 19,
        slug: "19-bank-ledger",
        src: r#"
// Double-entry bank ledger with overdraft rejection.
apply_tx(bal: int, delta: int) -> int = if bal + delta < 0 { bal } else { bal + delta };
@total
replay(txs: [int], rem: int, bal: int) -> int =
  if rem <= 0 { bal }
  else {
    d = txs[txs.len - rem] else #outOfBounds -> 0;
    replay(txs, rem - 1, apply_tx(bal, d))
  };
main() -> int = {
  txs = [100, -40, -80, 25, -50];
  replay(txs, txs.len, 0)
};
"#,
        expected: "int:35",
    },
    CorpusCase {
        id: 20,
        slug: "20-taint",
        src: r#"
// Sanitization boundary: strip negative/control bytes before sink.
sanitize(b: int) -> int = if b < 32 || b > 126 { 95 } else { b };
@total
clean_sum(xs: [int], rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    b = xs[xs.len - rem] else #outOfBounds -> 0;
    clean_sum(xs, rem - 1, acc + sanitize(b))
  };
main() -> int = {
  raw = [65, 10, 66, 127, 67];
  clean_sum(raw, raw.len, 0)
};
"#,
        expected: "int:388",
    },
    CorpusCase {
        id: 21,
        slug: "21-stats-module",
        src: r#"
// Stats module: min, max, and integer mean.
@total
stats_step(xs: [int], rem: int, lo: int, hi: int, sum: int) -> (int, int, int) =
  if rem <= 0 {
    mean = (sum div xs.len) else #divByZero -> 0;
    (lo, hi, mean)
  }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    nlo = if v < lo { v } else { lo };
    nhi = if v > hi { v } else { hi };
    stats_step(xs, rem - 1, nlo, nhi, sum + v)
  };
main() -> (int, int, int) = {
  xs = [10, 4, 22, 16, 8];
  x0 = xs[0] else #outOfBounds -> 0;
  stats_step(xs, xs.len - 1, x0, x0, x0)
};
"#,
        expected: "tuple:(int:4,int:22,int:12)",
    },
    CorpusCase {
        id: 22,
        slug: "22-top-k",
        src: r#"
// Top-2 largest elements in a single linear pass.
@total
top2(xs: [int], rem: int, m1: int, m2: int) -> (int, int) =
  if rem <= 0 { (m1, m2) }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    if v >= m1 { top2(xs, rem - 1, v, m1) }
    else if v > m2 { top2(xs, rem - 1, m1, v) }
    else { top2(xs, rem - 1, m1, m2) }
  };
main() -> (int, int) = {
  xs = [5, 19, 3, 27, 14, 27, 8];
  top2(xs, xs.len, -1, -1)
};
"#,
        expected: "tuple:(int:27,int:27)",
    },
    CorpusCase {
        id: 23,
        slug: "23-join-zoo",
        src: r#"
// Inner equi-join count between sorted key arrays A and B.
@total
join_count(a: [int], b: [int], rem: int, i: int, j: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    va = a[i] else #outOfBounds -> -1;
    vb = b[j] else #outOfBounds -> -1;
    if va < 0 || vb < 0 { acc }
    else if va == vb { join_count(a, b, rem - 1, i + 1, j + 1, acc + 1) }
    else if va < vb { join_count(a, b, rem - 1, i + 1, j, acc) }
    else { join_count(a, b, rem - 1, i, j + 1, acc) }
  };
main() -> int = {
  left = [1, 3, 5, 7, 9];
  right = [2, 3, 6, 7, 10];
  join_count(left, right, left.len + right.len, 0, 0, 0)
};
"#,
        expected: "int:2",
    },
    CorpusCase {
        id: 24,
        slug: "24-weighted-pick",
        src: r#"
// Deterministic CDF weighted selection by target weight threshold.
@total
pick(ws: [int], target: int, rem: int, cum: int) -> int =
  if rem <= 0 { ws.len - 1 }
  else {
    i = ws.len - rem;
    w = ws[i] else #outOfBounds -> 0;
    nc = cum + w;
    if target < nc { i } else { pick(ws, target, rem - 1, nc) }
  };
main() -> (int, int, int) = {
  ws = [10, 30, 60];
  n = ws.len;
  (pick(ws, 5, n, 0), pick(ws, 25, n, 0), pick(ws, 85, n, 0))
};
"#,
        expected: "tuple:(int:0,int:1,int:2)",
    },
    CorpusCase {
        id: 25,
        slug: "25-autocorrelation",
        src: r#"
// Lag-k integer autocorrelation dot product.
@total
acorr(xs: [int], lag: int, rem: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    i = xs.len - lag - rem;
    a = xs[i] else #outOfBounds -> 0;
    b = xs[i + lag] else #outOfBounds -> 0;
    acorr(xs, lag, rem - 1, acc + a * b)
  };
main() -> (int, int) = {
  sig = [1, 2, 3, 2, 1];
  n = sig.len;
  (acorr(sig, 0, n, 0), acorr(sig, 1, n - 1, 0))
};
"#,
        expected: "tuple:(int:19,int:16)",
    },
    CorpusCase {
        id: 26,
        slug: "26-heat-stencil",
        src: r#"
// 1D 3-point discrete heat stencil (scaled by 4 to stay exact in int).
step_center(a: int, b: int, c: int) -> int = (a + 2 * b + c) div 4;
main() -> (int, int, int) = {
  u1 = step_center(0, 100, 0);
  u2 = step_center(0, u1, 25);
  u3 = step_center(25, u2, 0);
  (u1, u2, u3)
};
"#,
        expected: "tuple:(int:50,int:31,int:21)",
    },
    CorpusCase {
        id: 27,
        slug: "27-parent-chain",
        src: r#"
@cryptosafe
depth_step(par: int, d: int) -> int = if par < 0 { d } else { d + 1 };
main() -> (int, int) = {
  d0 = depth_step(-1, 0);
  d1 = depth_step(0, d0);
  d2 = depth_step(1, d1);
  d3 = depth_step(2, d2);
  (d3, d1 + d2 + d3)
};
"#,
        expected: "tuple:(int:3,int:6)",
    },
    CorpusCase {
        id: 28,
        slug: "28-precedence-climbing",
        src: r#"
// Precedence-climbing arithmetic: 2 + 3 * 4 + 5 * 6 - 10 div 2.
eval_mul(a: int, b: int) -> int = a * b;
eval_add(a: int, b: int) -> int = a + b;
main() -> int = eval_add(eval_add(2, eval_mul(3, 4)), eval_mul(5, 6)) - (10 div 2);
"#,
        expected: "int:39",
    },
    CorpusCase {
        id: 29,
        slug: "29-late-dedup",
        src: r#"
// Count unique keys in sorted arrival log (first-arrival dedup).
@total
dedup_count(xs: [int], rem: int, last: int, acc: int) -> int =
  if rem <= 0 { acc }
  else {
    v = xs[xs.len - rem] else #outOfBounds -> 0;
    if v == last { dedup_count(xs, rem - 1, last, acc) }
    else { dedup_count(xs, rem - 1, v, acc + 1) }
  };
main() -> int = {
  ids = [10, 10, 20, 20, 20, 30, 40, 40];
  x0 = ids[0] else #outOfBounds -> 0;
  dedup_count(ids, ids.len - 1, x0, 1)
};
"#,
        expected: "int:4",
    },
    CorpusCase {
        id: 30,
        slug: "30-client-server",
        src: r#"
// Deterministic RPC request/response checksum across 3 price lookups.
price_of(sku: int) -> int =
  if sku == 1 { 150 } else if sku == 2 { 275 } else if sku == 3 { 420 } else { 0 };
main() -> int = price_of(1) + price_of(2) * 2 + price_of(3);
"#,
        expected: "int:1120",
    },
    CorpusCase {
        id: 31,
        slug: "31-typechecker",
        src: r#"
// Unification type-tag check: 1=Int, 2=Bool, 0=Error.
check_bin(op: int, lhs: int, rhs: int) -> int =
  if op == 1 { if lhs == 1 && rhs == 1 { 1 } else { 0 } }
  else if op == 2 { if lhs == rhs && lhs != 0 { 2 } else { 0 } }
  else { 0 };
main() -> (int, int, int) = {
  t_add = check_bin(1, 1, 1);
  t_eq = check_bin(2, t_add, 1);
  t_bad = check_bin(1, 1, 2);
  (t_add, t_eq, t_bad)
};
"#,
        expected: "tuple:(int:1,int:2,int:0)",
    },
];
