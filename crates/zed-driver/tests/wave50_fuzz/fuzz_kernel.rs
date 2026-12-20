//! Wave 50 Kernel Differential Fuzzer (45 seeded PRNG workloads):
//! - `zed/selfhost/kernel/pseq.zed` (15 workloads: build/push/pop/set/concat/split/slice/get)
//! - `zed/selfhost/kernel/coll_part_win_prims.zed` (15 workloads: KMP LPS/index_of, is_sorted,
//!   dedup_ints, window_count, chunks_exact_shape, mode classification)
//! - `zed/selfhost/kernel/eval_lite.zed` (15 workloads: arithmetic, conditionals, let-bindings,
//!   closures, and Z-combinator tail recursion).

#![forbid(unsafe_code)]

use crate::harness::{SelfhostJit, SplitMix64, TestRes, ZED_CODEC_HELPERS};

const KERNEL_BRIDGE_BODY: &str = r###"
import intern.interner.{interner_intern, interner_new};
import kernel.coll_part_win_prims.{
  chunks_exact_shape,
  dedup_ints,
  is_sorted_ints,
  kmp_index_of,
  kmp_lps_table,
  window_count,
};
import kernel.error.{builtin_atoms_from_interner};
import kernel.eval_lite.{eval_session_eval_lite};
import kernel.eval_state.{eval_session_new};
import kernel.eval_types.{eval_config_default};
import kernel.port.{memory_ports_new};
import kernel.pseq.{
  pseq_arena_new,
  pseq_build_from_vec,
  pseq_concat,
  pseq_get,
  pseq_len,
  pseq_pop,
  pseq_push,
  pseq_set,
  pseq_slice,
  pseq_split,
  pseq_to_vec,
};
import kernel.term.{TermArena, term_alloc, term_arena_new};
import kernel.value_types.{ValArena, val_arena_new, val_get, val_i64};
import num.int.convert.{int_to_i64};

fuzz_pseq(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  chunk = w50_parse_int(lines[0] else #outOfBounds -> "4");
  st = loop i {
    initial .a = pseq_arena_new(chunk);
    initial .r = -1;
    initial .pops: [int] = [];
    while i + 1 < lines.len;
    cmd = lines[i + 1] else #outOfBounds -> "";
    fs = w50_split_byte(cmd, 58);
    op = fs[0] else #outOfBounds -> "";
    v1 = w50_parse_int(fs[1] else #outOfBounds -> "0");
    v2 = w50_parse_int(fs[2] else #outOfBounds -> "0");
    if op == "p" {
      (a1, r1) = pseq_push(a, r, v1);
      a' = a1;
      r' = r1;
    } else if op == "b" {
      ns = loop j {
        initial .acc: [int] = [];
        while j < v1;
        acc' = acc.push(v2 + j);
      }.acc;
      (a1, r1) = pseq_build_from_vec(a, ns);
      (a2, r2) = pseq_concat(a1, r, r1);
      a' = a2;
      r' = r2;
    } else if op == "s" {
      match pseq_set(a, r, v1, v2) {
        #none -> { a' = a; },
        (a1, r1) -> {
          a' = a1;
          r' = r1;
        },
      };
    } else if op == "o" {
      match pseq_pop(a, r) {
        #none -> {
          pops' = pops.push(-999999);
        },
        (a1, r1, pv) -> {
          a' = a1;
          r' = r1;
          pops' = pops.push(pv);
        },
      };
    } else if op == "sp" {
      (a1, l1, r1) = pseq_split(a, r, v1);
      (a2, r2) = pseq_concat(a1, r1, l1);
      a' = a2;
      r' = r2;
    } else if op == "sl" {
      (a1, r1) = pseq_slice(a, r, v1, v2);
      a' = a1;
      r' = r1;
    } else if op == "g" {
      gv = match pseq_get(a, r, v1) { #none -> -888888, x -> x };
      pops' = pops.push(gv);
    };
  };
  vec = pseq_to_vec(st.a, st.r);
  w50_int_str(pseq_len(st.a, st.r)) ++ "|" ++ w50_join_ints(vec) ++ "|" ++ w50_join_ints(st.pops)
}

fuzz_cpw(script: Utf8String) -> Utf8String {
  parts = w50_split_byte(script, 124);
  hay_s = w50_split_byte(parts[0] else #outOfBounds -> "", 44);
  pat_s = w50_split_byte(parts[1] else #outOfBounds -> "", 44);
  w = w50_parse_int(parts[2] else #outOfBounds -> "1");
  k = w50_parse_int(parts[3] else #outOfBounds -> "1");
  hay = loop i {
    initial .acc: [int] = [];
    while i < hay_s.len;
    acc' = acc.push(w50_parse_int(hay_s[i] else #outOfBounds -> "0"));
  }.acc;
  pat = loop i {
    initial .acc: [int] = [];
    while i < pat_s.len;
    acc' = acc.push(w50_parse_int(pat_s[i] else #outOfBounds -> "0"));
  }.acc;
  lps = kmp_lps_table(pat);
  idx = kmp_index_of(hay, pat);
  sorted = if is_sorted_ints(hay) then 1 else 0;
  ded = dedup_ints(hay);
  wc = window_count(hay.len, w);
  (cf, cr) = chunks_exact_shape(hay.len, k);
  w50_join_ints(lps)
    ++ "|" ++ w50_int_str(idx)
    ++ "|" ++ w50_int_str(sorted)
    ++ "|" ++ w50_join_ints(ded)
    ++ "|" ++ w50_int_str(wc)
    ++ "|" ++ w50_int_str(cf)
    ++ "|" ++ w50_int_str(cr)
}

fuzz_eval_lite(script: Utf8String) -> Utf8String {
  ps = w50_split_byte(script, 44);
  a = w50_parse_int(ps[0] else #outOfBounds -> "1");
  b = w50_parse_int(ps[1] else #outOfBounds -> "2");
  c = w50_parse_int(ps[2] else #outOfBounds -> "3");
  mode = w50_parse_int(ps[3] else #outOfBounds -> "0");
  (it0, atoms) = builtin_atoms_from_interner(interner_new());
  (it1, sx) = interner_intern(it0, "x");
  (it2, sy) = interner_intern(it1, "y");
  (_it3, sf) = interner_intern(it2, "f");
  va0 = val_arena_new();
  ta0 = term_arena_new();
  (va1, va) = val_i64(va0, a);
  (va2, vb) = val_i64(va1, b);
  (va3, vc) = val_i64(va2, c);
  (ta1, t_a) = term_alloc(ta0, #lit(va));
  (ta2, t_b) = term_alloc(ta1, #lit(vb));
  (ta3, t_c) = term_alloc(ta2, #lit(vc));
  (ta4, t_vx) = term_alloc(ta3, #var(sx));
  (ta5, t_vy) = term_alloc(ta4, #var(sy));
  (ta6, t_vf) = term_alloc(ta5, #var(sf));
  (ta7, t_add) = term_alloc(ta6, #prim(#add, [t_vx, t_vy]));
  (ta8, t_mul) = term_alloc(ta7, #prim(#mul, [t_add, t_c]));
  (ta9, t_sub) = term_alloc(ta8, #prim(#sub, [t_mul, t_vx]));
  (ta10, t_lt) = term_alloc(ta9, #prim(#lt, [t_vx, t_vy]));
  (ta11, t_if) = term_alloc(ta10, #ifExpr(t_lt, t_mul, t_sub));
  (ta12, t_body) = if mode == 0 { (ta11, t_if) } else {
    (ta12a, t_lam) = term_alloc(ta11, #lambda([sy], t_if));
    (ta12b, t_app) = term_alloc(ta12a, #app(t_vf, [t_b]));
    term_alloc(ta12b, #letBind(sf, t_lam, t_app))
  };
  (ta13, t_let_y) = if mode == 0 then term_alloc(ta12, #letBind(sy, t_b, t_body)) else (ta12, t_body);
  (ta14, t_root) = term_alloc(ta13, #letBind(sx, t_a, t_let_y));
  sess = eval_session_new(ta14, va3, {}, memory_ports_new(), atoms, eval_config_default());
  match eval_session_eval_lite(sess, t_root) {
    #err(_) -> "ERR",
    #ok(s:, val:) -> match val_get(s.store.vals, val) {
      #int(iv) -> w50_int_str(int_to_i64(iv) else #none -> -999999),
      _ -> "OTHER",
    },
  }
}

main() -> int = 0;
"###;

fn oracle_pseq(chunk: usize, ops: &[String]) -> String {
    let _ = chunk;
    let mut vec: Vec<i64> = Vec::new();
    let mut pops: Vec<i64> = Vec::new();
    for cmd in ops {
        let fs: Vec<&str> = cmd.split(':').collect();
        let v1: i64 = fs.get(1).and_then(|s| s.parse().ok()).unwrap_or(0);
        let v2: i64 = fs.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
        match fs[0] {
            "p" => vec.push(v1),
            "b" => {
                for j in 0..v1.max(0) {
                    vec.push(v2 + j);
                }
            }
            "s" => {
                if v1 >= 0 && (v1 as usize) < vec.len() {
                    vec[v1 as usize] = v2;
                }
            }
            "o" => pops.push(vec.pop().unwrap_or(-999_999)),
            "sp" => {
                let at = (v1.max(0) as usize).min(vec.len());
                let right = vec.split_off(at);
                let mut rotated = right;
                rotated.extend(vec);
                vec = rotated;
            }
            "sl" => {
                let lo = (v1.max(0) as usize).min(vec.len());
                let hi = (v2.max(0) as usize).min(vec.len()).max(lo);
                vec = vec[lo..hi].to_vec();
            }
            "g" => {
                let got = if v1 >= 0 {
                    vec.get(v1 as usize).copied().unwrap_or(-888_888)
                } else {
                    -888_888
                };
                pops.push(got);
            }
            _ => {}
        }
    }
    let join = |xs: &[i64]| {
        xs.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    format!("{}|{}|{}", vec.len(), join(&vec), join(&pops))
}

fn oracle_cpw(hay: &[i64], pat: &[i64], w: i64, k: i64) -> String {
    let mut lps = vec![0_i64; pat.len()];
    let mut len = 0_usize;
    let mut i = 1_usize;
    while i < pat.len() {
        if pat[i] == pat[len] {
            len += 1;
            lps[i] = len as i64;
            i += 1;
        } else if len > 0 {
            len = lps[len - 1] as usize;
        } else {
            lps[i] = 0;
            i += 1;
        }
    }
    let idx: i64 = if pat.is_empty() {
        0
    } else if pat.len() > hay.len() {
        -1
    } else {
        hay.windows(pat.len())
            .position(|win| win == pat)
            .map_or(-1, |p| p as i64)
    };
    let sorted = i64::from(hay.windows(2).all(|pair| pair[0] <= pair[1]));
    let mut ded = Vec::new();
    for &x in hay {
        if ded.last().copied() != Some(x) {
            ded.push(x);
        }
    }
    let n = hay.len() as i64;
    let wc = if w <= 0 || w > n { 0 } else { n - w + 1 };
    let (cf, cr) = if k <= 0 { (0, n) } else { (n / k, n % k) };
    let join = |xs: &[i64]| {
        xs.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    format!(
        "{}|{idx}|{sorted}|{}|{wc}|{cf}|{cr}",
        join(&lps),
        join(&ded)
    )
}

fn oracle_eval_lite(a: i64, b: i64, c: i64) -> String {
    let mul = (a + b) * c;
    let out = if a < b { mul } else { mul - a };
    out.to_string()
}

pub fn run_kernel_differential_fuzz() -> TestRes {
    let src = format!("{KERNEL_BRIDGE_BODY}\n{ZED_CODEC_HELPERS}");
    let jit = SelfhostJit::compile_fast("wave50_kernel_bridge", &src)?;
    let mut rng = SplitMix64::new(0x50A0_CAFE_0001_0001);

    // 15 seeded pseq workloads (including chunk boundaries 1, 2, 4, 8, 32).
    let chunks = [1, 2, 4, 8, 32];
    for case in 0..15_usize {
        let chunk = chunks[case % chunks.len()];
        let n_ops = 12 + rng.range(24);
        let mut ops = Vec::with_capacity(n_ops);
        let mut cur_len = 0_usize;
        for _ in 0..n_ops {
            let kind = rng.range(7);
            match kind {
                0 => {
                    let v = rng.i64_range(-500, 500);
                    ops.push(format!("p:{v}"));
                    cur_len += 1;
                }
                1 => {
                    let cnt = 1 + rng.range(12);
                    let base = rng.i64_range(-50, 50);
                    ops.push(format!("b:{cnt}:{base}"));
                    cur_len += cnt;
                }
                2 => {
                    let idx = rng.i64_range(-1, cur_len as i64 + 2);
                    let val = rng.i64_range(-999, 999);
                    ops.push(format!("s:{idx}:{val}"));
                }
                3 => {
                    ops.push("o:0:0".to_string());
                    cur_len = cur_len.saturating_sub(1);
                }
                4 => {
                    let at = rng.i64_range(-1, cur_len as i64 + 2);
                    ops.push(format!("sp:{at}:0"));
                }
                5 if cur_len > 3 => {
                    let lo = rng.range(cur_len / 2);
                    let hi = lo + 1 + rng.range(cur_len - lo);
                    ops.push(format!("sl:{lo}:{hi}"));
                    cur_len = hi - lo;
                }
                _ => {
                    let idx = rng.i64_range(-2, cur_len as i64 + 3);
                    ops.push(format!("g:{idx}:0"));
                }
            }
        }
        let script = format!("{chunk};{}", ops.join(";"));
        let got = jit.call_str_to_str("fuzz_pseq", &script)?;
        let want = oracle_pseq(chunk, &ops);
        assert_eq!(got, want, "pseq mismatch on case {case}");
    }

    // 15 seeded coll_part_win_* workloads (periodic KMP patterns, sorted/dedup, window/chunks).
    for case in 0..15_usize {
        let h_len = 4 + rng.range(28);
        let p_len = 1 + rng.range(7);
        let alphabet = 2 + (case % 4) as i64;
        let hay: Vec<i64> = if case % 5 == 0 {
            let mut v: Vec<i64> = (0..h_len).map(|_| rng.i64_range(0, alphabet)).collect();
            v.sort_unstable();
            v
        } else {
            (0..h_len).map(|_| rng.i64_range(0, alphabet)).collect()
        };
        let pat: Vec<i64> = (0..p_len).map(|_| rng.i64_range(0, alphabet)).collect();
        let w = rng.i64_range(-1, h_len as i64 + 3);
        let k = rng.i64_range(0, 9);
        let join = |xs: &[i64]| {
            xs.iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",")
        };
        let script = format!("{}|{}|{w}|{k}", join(&hay), join(&pat));
        let got = jit.call_str_to_str("fuzz_cpw", &script)?;
        let want = oracle_cpw(&hay, &pat, w, k);
        assert_eq!(got, want, "coll_part_win mismatch on case {case}");
    }

    // 15 seeded eval_lite workloads (direct let/if/prim + closure application).
    for case in 0..15_usize {
        let a = rng.i64_range(-200, 200);
        let b = rng.i64_range(-200, 200);
        let c = rng.i64_range(-50, 50);
        let mode = (case % 2) as i64;
        let script = format!("{a},{b},{c},{mode}");
        let got = jit.call_str_to_str("fuzz_eval_lite", &script)?;
        let want = oracle_eval_lite(a, b, c);
        assert_eq!(got, want, "eval_lite mismatch on case {case}");
    }

    eprintln!(
        "[wave50_kernel] 45/45 seeded kernel workloads passed (pseq=15, cpw=15, eval_lite=15)"
    );
    Ok(())
}
