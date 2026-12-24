//! Wave 50 Persistent RT Collections Differential Fuzzer (38 seeded PRNG workloads):
//! - `zed/selfhost/rt/pmap.zed` + `pmap_remove.zed` (`PMap` AVL insert/remove/snapshot: 13 cases)
//! - `zed/selfhost/rt/pvec.zed` + `pvec_push.zed` + `pvec_pop.zed` (`PVec` 32-way radix: 13 cases)
//! - `zed/selfhost/rt/rope.zed` + `rope_split.zed` (`Rope` concat/split/slice/UTF-8: 12 cases).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::harness::{SelfhostJit, SplitMix64, TestRes, ZED_CODEC_HELPERS};

const RT_PERSIST_BRIDGE_BODY: &str = r###"
import rt.heap.{heap_new, heap_release_live, rt_heap_live_objects};
import rt.heap_raw.{RtHeap};
import rt.pmap.{heap_alloc_pmap_empty, heap_pmap_entries, heap_pmap_insert};
import rt.pmap_remove.{heap_pmap_remove};
import rt.pvec.{heap_alloc_pvec, heap_pvec_set, heap_pvec_to_vec};
import rt.pvec_pop.{heap_pvec_pop};
import rt.pvec_push.{heap_pvec_push};
import rt.rope.{
  heap_alloc_rope_str,
  heap_rope_byte_len,
  heap_rope_char_len,
  heap_rope_concat,
  heap_rope_to_string,
};
import rt.rope_split.{heap_rope_slice_bytes, heap_rope_split_byte};
import rt.word.{Word, word_as_int, word_int};

local w_int(w: Word) -> int = match word_as_int(w) { #none -> -999991, x -> x };
local rel_old(h: RtHeap, old: Word, next: Word) -> RtHeap =
  if old.tag == next.tag && old.payload == next.payload then h else heap_release_live(h, old);

fuzz_pmap(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  match heap_alloc_pmap_empty(heap_new()) {
    #rtErr(_) -> "ERR",
    (h0, m0) -> {
      st = loop i {
        initial .h = h0;
        initial .m = m0;
        initial .ok = true;
        while i < lines.len && ok;
        fs = w50_split_byte(lines[i] else #outOfBounds -> "", 58);
        op = fs[0] else #outOfBounds -> "";
        k = w50_parse_int(fs[1] else #outOfBounds -> "0");
        v = w50_parse_int(fs[2] else #outOfBounds -> "0");
        if op == "i" {
          match heap_pmap_insert(h, m, word_int(k), word_int(v)) {
            #rtErr(_) -> { ok' = false; },
            (h1, m1) -> {
              h2 = rel_old(h1, m, m1);
              h' = h2;
              m' = m1;
            },
          };
        } else if op == "r" {
          match heap_pmap_remove(h, m, word_int(k)) {
            #rtErr(_) -> { ok' = false; },
            (h1, m1, _old) -> {
              h2 = rel_old(h1, m, m1);
              h' = h2;
              m' = m1;
            },
          };
        };
      };
      if !st.ok then "ERR" else match heap_pmap_entries(st.h, st.m) {
        #rtErr(_) -> "ERR",
        ents -> {
          flat = loop i {
            initial .acc: [int] = [];
            while i < ents.len;
            (kw, vw) = ents[i] else #outOfBounds -> (word_int(0), word_int(0));
            a1 = acc.push(w_int(kw));
            acc' = a1.push(w_int(vw));
          }.acc;
          hf = heap_release_live(st.h, st.m);
          w50_int_str(rt_heap_live_objects(hf)) ++ "|" ++ w50_join_ints(flat)
        },
      }
    },
  }
}

fuzz_pvec(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  match heap_alloc_pvec(heap_new(), []) {
    #rtErr(_) -> "ERR",
    (h0, v0) -> {
      st = loop i {
        initial .h = h0;
        initial .v = v0;
        initial .pops: [int] = [];
        initial .ok = true;
        while i < lines.len && ok;
        fs = w50_split_byte(lines[i] else #outOfBounds -> "", 58);
        op = fs[0] else #outOfBounds -> "";
        a = w50_parse_int(fs[1] else #outOfBounds -> "0");
        b = w50_parse_int(fs[2] else #outOfBounds -> "0");
        if op == "p" {
          match heap_pvec_push(h, v, word_int(a)) {
            #rtErr(_) -> { ok' = false; },
            (h1, v1) -> {
              h2 = rel_old(h1, v, v1);
              h' = h2;
              v' = v1;
            },
          };
        } else if op == "s" {
          match heap_pvec_set(h, v, a, word_int(b)) {
            #rtErr(_) -> { h' = h; },
            (h1, v1) -> {
              h2 = rel_old(h1, v, v1);
              h' = h2;
              v' = v1;
            },
          };
        } else if op == "o" {
          match heap_pvec_pop(h, v) {
            #rtErr(_) -> { pops' = pops.push(-999999); },
            (h1, v1, pv) -> {
              h2 = rel_old(h1, v, v1);
              h' = h2;
              v' = v1;
              pops' = pops.push(w_int(pv));
            },
          };
        };
      };
      if !st.ok then "ERR" else match heap_pvec_to_vec(st.h, st.v) {
        #rtErr(_) -> "ERR",
        ws -> {
          xs = loop i {
            initial .acc: [int] = [];
            while i < ws.len;
            acc' = acc.push(w_int(ws[i] else #outOfBounds -> word_int(0)));
          }.acc;
          hf = heap_release_live(st.h, st.v);
          w50_int_str(rt_heap_live_objects(hf))
            ++ "|" ++ w50_join_ints(xs)
            ++ "|" ++ w50_join_ints(st.pops)
        },
      }
    },
  }
}

fuzz_rope(script: Utf8String) -> Utf8String {
  ps = w50_split_byte(script, 124);
  s1 = ps[0] else #outOfBounds -> "";
  s2 = ps[1] else #outOfBounds -> "";
  at = w50_parse_int(ps[2] else #outOfBounds -> "0");
  lo = w50_parse_int(ps[3] else #outOfBounds -> "0");
  hi = w50_parse_int(ps[4] else #outOfBounds -> "0");
  match heap_alloc_rope_str(heap_new(), s1) {
    #rtErr(_) -> "ERR1",
    (h1, r1) -> match heap_alloc_rope_str(h1, s2) {
      #rtErr(_) -> "ERR2",
      (h2, r2) -> match heap_rope_concat(h2, r1, r2) {
        #rtErr(_) -> "ERR3",
        (h3, rc) -> {
          h3b = heap_release_live(heap_release_live(h3, r1), r2);
          match heap_rope_split_byte(h3b, rc, at) {
            #rtErr(_) -> "ERR4",
            (h4, rl, rr) -> {
              h4b = heap_release_live(h4, rc);
              match heap_rope_concat(h4b, rr, rl) {
                #rtErr(_) -> "ERR5",
                (h5, rot) -> {
                  h5b = heap_release_live(heap_release_live(h5, rl), rr);
                  match heap_rope_slice_bytes(h5b, rot, lo, hi) {
                    #rtErr(_) -> "ERR6",
                    (h6, sl) -> {
                      bl = match heap_rope_byte_len(h6, sl) { #rtErr(_) -> -1, x -> x };
                      cl = match heap_rope_char_len(h6, sl) { #rtErr(_) -> -1, x -> x };
                      txt = match heap_rope_to_string(h6, sl) { #rtErr(_) -> "ERR7", s -> s };
                      hf = heap_release_live(heap_release_live(h6, rot), sl);
                      w50_int_str(rt_heap_live_objects(hf))
                        ++ "|" ++ w50_int_str(bl)
                        ++ "|" ++ w50_int_str(cl)
                        ++ "|" ++ txt
                    },
                  }
                },
              }
            },
          }
        },
      },
    },
  }
}

main() -> int = 0;
"###;

fn oracle_pmap(ops: &[String]) -> String {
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
    let mut flat = Vec::with_capacity(map.len() * 2);
    for (k, v) in map {
        flat.push(k.to_string());
        flat.push(v.to_string());
    }
    format!("0|{}", flat.join(","))
}

fn oracle_pvec(ops: &[String]) -> String {
    let mut vec: Vec<i64> = Vec::new();
    let mut pops: Vec<i64> = Vec::new();
    for cmd in ops {
        let fs: Vec<&str> = cmd.split(':').collect();
        let a: i64 = fs.get(1).and_then(|s| s.parse().ok()).unwrap_or(0);
        let b: i64 = fs.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
        match fs[0] {
            "p" => vec.push(a),
            "s" => {
                if a >= 0 && (a as usize) < vec.len() {
                    vec[a as usize] = b;
                }
            }
            "o" => pops.push(vec.pop().unwrap_or(-999_999)),
            _ => {}
        }
    }
    let join = |xs: &[i64]| {
        xs.iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",")
    };
    format!("0|{}|{}", join(&vec), join(&pops))
}

fn oracle_rope(s1: &str, s2: &str, at: usize, lo: usize, hi: usize) -> String {
    let cat = format!("{s1}{s2}");
    let (l, r) = cat.split_at(at.min(cat.len()));
    let rot = format!("{r}{l}");
    let sl = &rot[lo.min(rot.len())..hi.min(rot.len()).max(lo.min(rot.len()))];
    format!("0|{}|{}|{sl}", sl.len(), sl.chars().count())
}

pub fn run_rt_persist_differential_fuzz() -> TestRes {
    let src = format!("{RT_PERSIST_BRIDGE_BODY}\n{ZED_CODEC_HELPERS}");
    let jit = SelfhostJit::compile("wave50_rt_persist_bridge", &src)?;
    let mut rng = SplitMix64::new(0x50C0_FACE_0003_0003);

    // 13 PMap AVL workloads.
    for case in 0..13_usize {
        let n_ops = 18 + rng.range(24);
        let mut ops = Vec::with_capacity(n_ops);
        for _ in 0..n_ops {
            let k = rng.i64_range(-25, 25);
            if rng.range(3) != 0 {
                let v = rng.i64_range(-1000, 1000);
                ops.push(format!("i:{k}:{v}"));
            } else {
                ops.push(format!("r:{k}:0"));
            }
        }
        let got = jit.call_str_to_str("fuzz_pmap", &ops.join(";"))?;
        assert_eq!(got, oracle_pmap(&ops), "PMap mismatch on case {case}");
    }

    // 13 PVec workloads (crossing 32-way radix leaf boundaries 31/32/33/64).
    for case in 0..13_usize {
        let init_pushes = if case % 3 == 0 {
            35
        } else {
            10 + rng.range(30)
        };
        let mut ops = Vec::new();
        let mut len = 0_usize;
        for j in 0..init_pushes {
            ops.push(format!("p:{}:0", rng.i64_range(-200, 200) + j as i64));
            len += 1;
        }
        for _ in 0..14 {
            match rng.range(3) {
                0 => {
                    let idx = rng.i64_range(-1, len as i64 + 2);
                    ops.push(format!("s:{idx}:{}", rng.i64_range(-500, 500)));
                }
                1 => {
                    ops.push("o:0:0".to_string());
                    len = len.saturating_sub(1);
                }
                _ => {
                    ops.push(format!("p:{}:0", rng.i64_range(-500, 500)));
                    len += 1;
                }
            }
        }
        let got = jit.call_str_to_str("fuzz_pvec", &ops.join(";"))?;
        assert_eq!(got, oracle_pvec(&ops), "PVec mismatch on case {case}");
    }

    // 12 Rope workloads (crossing inline SmallStr 14-byte cap and multi-chunk concat/split/slice).
    let alphabet = b"abcdefghijklmnopqrstuvwxyz0123456789";
    for case in 0..12_usize {
        let l1 = if case < 4 {
            case * 5
        } else {
            8 + rng.range(48)
        };
        let l2 = if case < 4 {
            15 - case * 3
        } else {
            8 + rng.range(48)
        };
        let mk = |n: usize, r: &mut SplitMix64| -> String {
            (0..n)
                .map(|_| alphabet[r.range(alphabet.len())] as char)
                .collect()
        };
        let s1 = mk(l1, &mut rng);
        let s2 = mk(l2, &mut rng);
        let total = s1.len() + s2.len();
        let at = rng.range(total + 1);
        let lo = rng.range(total + 1);
        let hi = lo + rng.range(total.saturating_sub(lo) + 1);
        let script = format!("{s1}|{s2}|{at}|{lo}|{hi}");
        let got = jit.call_str_to_str("fuzz_rope", &script)?;
        assert_eq!(
            got,
            oracle_rope(&s1, &s2, at, lo, hi),
            "Rope mismatch on case {case}"
        );
    }

    eprintln!(
        "[wave50_rt_persist] 38/38 seeded persistent RT workloads passed \
         (PMap=13, PVec=13, Rope=12)"
    );
    Ok(())
}
