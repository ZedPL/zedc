//! Wave 50 Persistent `Pam` & `ZSet` Differential Fuzzer (12 seeded PRNG workloads):
//! - `zed/selfhost/rt/pam.zed` + `pam_ord_api.zed` (`Pam` insert/remove/rank/split/join2 +
//!   budget accounting: 6 cases)
//! - `zed/selfhost/rt/zset.zed` + `zset_ops.zed` (`ZSet` consolidate/add/sub/negate/scale/
//!   positive_part/distinct: 6 cases).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::harness::{SelfhostJit, SplitMix64, TestRes, ZED_CODEC_HELPERS};

const RT_PAM_ZSET_BRIDGE_BODY: &str = r###"
import rt.pam.{
  pam_tree_drop,
  pam_tree_len,
  pam_tree_new_size_only,
};
import rt.pam_node_budget.{pam_arena_with_node_bytes, pam_budget_stats};
import rt.pam_ord_api.{
  pam_tree_check_invariants,
  pam_tree_insert_budgeted,
  pam_tree_join2_budgeted,
  pam_tree_lookup,
  pam_tree_rank,
  pam_tree_remove_budgeted,
  pam_tree_split_budgeted,
};
import rt.pam_types.{pam_budget_new};
import rt.word.{word_int};
import rt.zset.{zbatch_from_unsorted, zbatch_weight_of};
import rt.zset_ops.{
  zbatch_add,
  zbatch_distinct_batch,
  zbatch_negate,
  zbatch_positive_part,
  zbatch_scale,
  zbatch_sub,
};
import rt.zset_types.{ZBatch, ZEntry, zbatch_empty};

fuzz_pam(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  pivot = w50_parse_int(lines[0] else #outOfBounds -> "0");
  st = loop i {
    initial .a = pam_arena_with_node_bytes(64);
    initial .t = pam_tree_new_size_only();
    initial .b = pam_budget_new();
    initial .ok = true;
    while i + 1 < lines.len && ok;
    fs = w50_split_byte(lines[i + 1] else #outOfBounds -> "", 58);
    op = fs[0] else #outOfBounds -> "";
    k = w50_parse_int(fs[1] else #outOfBounds -> "0");
    v = w50_parse_int(fs[2] else #outOfBounds -> "0");
    if op == "i" {
      (a1, b1, r) = pam_tree_insert_budgeted(a, t, #int(k), #int(v), b);
      a' = a1;
      b' = b1;
      match r { #pamErr(_) -> { ok' = false; }, nt -> { t' = nt; } };
    } else if op == "r" {
      (a1, b1, r) = pam_tree_remove_budgeted(a, t, #int(k), b);
      a' = a1;
      b' = b1;
      match r { #pamErr(_) -> { ok' = false; }, (nt, _ov) -> { t' = nt; } };
    };
  };
  if !st.ok { "ERR" } else {
    inv1 = match pam_tree_check_invariants(st.a, st.t) { #ok -> 1, _ -> 0 };
    rk = pam_tree_rank(st.a, st.t, #int(pivot));
    lk = match pam_tree_lookup(st.a, st.t, #int(pivot)) { #int(v) -> v, _ -> -999999 };
    (a2, b2, sp) = pam_tree_split_budgeted(st.a, st.t, #int(pivot), st.b);
    match sp {
      #pamErr(_) -> "ERR_SP",
      (tl, _mid, tr) -> {
        (a3, b3, jres) = pam_tree_join2_budgeted(a2, tl, tr, b2);
        match jres {
          #pamErr(_) -> "ERR_JN",
          tj -> {
            inv2 = match pam_tree_check_invariants(a3, tj) { #ok -> 1, _ -> 0 };
            jlen = pam_tree_len(a3, tj);
            af = pam_tree_drop(a3, tj);
            live_b = pam_budget_stats(af, b3).live_bytes;
            w50_int_str(inv1)
              ++ "|" ++ w50_int_str(inv2)
              ++ "|" ++ w50_int_str(rk)
              ++ "|" ++ w50_int_str(lk)
              ++ "|" ++ w50_int_str(jlen)
              ++ "|" ++ w50_int_str(live_b)
          },
        }
      },
    }
  }
}

local parse_zbatch(spec: Utf8String) -> ZBatch {
  if spec.byte_len == 0 { zbatch_empty() } else {
    toks = w50_split_byte(spec, 59);
    es = loop i {
      initial .acc: [ZEntry] = [];
      while i < toks.len;
      fs = w50_split_byte(toks[i] else #outOfBounds -> "", 58);
      k = w50_parse_int(fs[0] else #outOfBounds -> "0");
      v = w50_parse_int(fs[1] else #outOfBounds -> "0");
      w = w50_parse_int(fs[2] else #outOfBounds -> "0");
      acc' = acc.push(ZEntry(key: word_int(k), val: word_int(v), weight: w));
    }.acc;
    match zbatch_from_unsorted(es) { #zsetErr(_) -> zbatch_empty(), z -> z }
  }
}

fuzz_zset(script: Utf8String) -> Utf8String {
  ps = w50_split_byte(script, 124);
  b1 = parse_zbatch(ps[0] else #outOfBounds -> "");
  b2 = parse_zbatch(ps[1] else #outOfBounds -> "");
  scale = w50_parse_int(ps[2] else #outOfBounds -> "1");
  pk = w50_parse_int(ps[3] else #outOfBounds -> "0");
  pv = w50_parse_int(ps[4] else #outOfBounds -> "0");
  sum = match zbatch_add(b1, b2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  diff = match zbatch_sub(sum, b2) { #zsetErr(_) -> zbatch_empty(), z -> z };
  neg = match zbatch_negate(b1) { #zsetErr(_) -> zbatch_empty(), z -> z };
  zero_chk = match zbatch_add(b1, neg) { #zsetErr(_) -> zbatch_empty(), z -> z };
  sc = match zbatch_scale(sum, scale) { #zsetErr(_) -> zbatch_empty(), z -> z };
  pos = zbatch_positive_part(sc);
  dist = zbatch_distinct_batch(sum);
  w50_int_str(sum.entries.len)
    ++ "|" ++ w50_int_str(diff.entries.len)
    ++ "|" ++ w50_int_str(zero_chk.entries.len)
    ++ "|" ++ w50_int_str(pos.entries.len)
    ++ "|" ++ w50_int_str(dist.entries.len)
    ++ "|" ++ w50_int_str(zbatch_weight_of(sum, word_int(pk), word_int(pv)))
}

main() -> int = 0;
"###;

fn oracle_pam(pivot: i64, ops: &[String]) -> String {
    let mut map: BTreeMap<i64, i64> = BTreeMap::new();
    for cmd in ops {
        let fs: Vec<&str> = cmd.split(':').collect();
        let k: i64 = fs.get(1).and_then(|s| s.parse().ok()).unwrap_or(0);
        let v: i64 = fs.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
        match fs[0] {
            "i" => {
                map.insert(k, v);
            }
            "r" => {
                map.remove(&k);
            }
            _ => {}
        }
    }
    let rk = map.keys().filter(|&&k| k < pivot).count();
    let lk = map.get(&pivot).copied().unwrap_or(-999_999);
    let mut joined = map.clone();
    joined.remove(&pivot);
    format!("1|1|{rk}|{lk}|{}|0", joined.len())
}

fn oracle_zset(
    e1: &[(i64, i64, i64)],
    e2: &[(i64, i64, i64)],
    scale: i64,
    pk: i64,
    pv: i64,
) -> String {
    let build = |es: &[(i64, i64, i64)]| {
        let mut m: BTreeMap<(i64, i64), i64> = BTreeMap::new();
        for &(k, v, w) in es {
            *m.entry((k, v)).or_insert(0) += w;
        }
        m.retain(|_, w| *w != 0);
        m
    };
    let b1 = build(e1);
    let b2 = build(e2);
    let mut sum = b1.clone();
    for (k, w) in &b2 {
        *sum.entry(*k).or_insert(0) += *w;
    }
    sum.retain(|_, w| *w != 0);
    let pos_cnt = sum.values().filter(|&&w| w * scale > 0).count();
    let dist_cnt = sum.values().filter(|&&w| w > 0).count();
    let pw = sum.get(&(pk, pv)).copied().unwrap_or(0);
    format!("{}|{}|0|{pos_cnt}|{dist_cnt}|{pw}", sum.len(), b1.len())
}

pub fn run_rt_pam_zset_differential_fuzz() -> TestRes {
    let src = format!("{RT_PAM_ZSET_BRIDGE_BODY}\n{ZED_CODEC_HELPERS}");
    let jit = SelfhostJit::compile("wave50_rt_pam_zset_bridge", &src)?;
    let mut rng = SplitMix64::new(0x50C0_FACE_0004_0004);

    // 6 Pam workloads (insert, remove, rank, lookup, split, join2, invariant + budget live=0).
    for case in 0..6_usize {
        let n_ops = 20 + rng.range(20);
        let mut ops = Vec::with_capacity(n_ops);
        for _ in 0..n_ops {
            let k = rng.i64_range(-20, 20);
            if rng.range(3) != 0 {
                ops.push(format!("i:{k}:{}", rng.i64_range(-500, 500)));
            } else {
                ops.push(format!("r:{k}:0"));
            }
        }
        let pivot = rng.i64_range(-20, 20);
        let script = format!("{pivot};{}", ops.join(";"));
        let got = jit.call_str_to_str("fuzz_pam", &script)?;
        assert_eq!(got, oracle_pam(pivot, &ops), "Pam mismatch on case {case}");
    }

    // 6 ZSet workloads (consolidation, zero-weight cancellation, add/sub/negate/scale/pos/distinct).
    for case in 0..6_usize {
        let mk_es = |r: &mut SplitMix64| -> Vec<(i64, i64, i64)> {
            let n = 8 + r.range(16);
            (0..n)
                .map(|_| (r.i64_range(0, 6), r.i64_range(0, 4), r.i64_range(-3, 4)))
                .collect()
        };
        let e1 = mk_es(&mut rng);
        let e2 = mk_es(&mut rng);
        let scale = rng.i64_range(-3, 4);
        let pk = rng.i64_range(0, 6);
        let pv = rng.i64_range(0, 4);
        let enc = |es: &[(i64, i64, i64)]| {
            es.iter()
                .map(|(k, v, w)| format!("{k}:{v}:{w}"))
                .collect::<Vec<_>>()
                .join(";")
        };
        let script = format!("{}|{}|{scale}|{pk}|{pv}", enc(&e1), enc(&e2));
        let got = jit.call_str_to_str("fuzz_zset", &script)?;
        assert_eq!(
            got,
            oracle_zset(&e1, &e2, scale, pk, pv),
            "ZSet mismatch on case {case}"
        );
    }

    eprintln!("[wave50_rt_pam_zset] 12/12 seeded Pam & ZSet workloads passed (Pam=6, ZSet=6)");
    Ok(())
}
