//! Wave 50 RT Maps & Small-Word Differential Fuzzer (45 seeded PRNG workloads):
//! - `zed/selfhost/rt/map_fast.zed` (`FlatMap` Robin-Hood insert/get/remove/grow: 15 workloads)
//! - `zed/selfhost/hash/fast_map.zed` (`FastHashMap` + `FastHashSet` with heavy tombstone churn:
//!   15 workloads)
//! - `zed/selfhost/rt/word_small.zed` (`SmallStr`/`SmallBytes` inline 0..=14 vs overflow >=15
//!   boundaries: 15 workloads).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::harness::{SelfhostJit, SplitMix64, TestRes, ZED_CODEC_HELPERS};

const RT_MAPS_BRIDGE_BODY: &str = r###"
import hash.fast_map.{
  fast_map_contains,
  fast_map_get,
  fast_map_insert,
  fast_map_len,
  fast_map_new,
  fast_map_remove,
  fast_set_contains,
  fast_set_insert,
  fast_set_len,
  fast_set_new,
  fast_set_remove,
};
import rt.map_fast.{flat_map_empty, flat_map_get, flat_map_insert, flat_map_remove};
import rt.word.{word_as_int, word_int};
import rt.word_small.{
  word_is_small_bytes,
  word_is_small_str,
  word_small_byte_at,
  word_small_bytes,
  word_small_len,
  word_small_str_from_bytes,
  word_unpack_small_bytes,
};

fuzz_flat_map(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  st = loop i {
    initial .tbl = flat_map_empty();
    initial .out: [int] = [];
    while i < lines.len;
    fs = w50_split_byte(lines[i] else #outOfBounds -> "", 58);
    op = fs[0] else #outOfBounds -> "";
    k = w50_parse_int(fs[1] else #outOfBounds -> "0");
    v = w50_parse_int(fs[2] else #outOfBounds -> "0");
    if op == "i" {
      tbl' = flat_map_insert(tbl, word_int(k), word_int(v));
    } else if op == "r" {
      tbl' = flat_map_remove(tbl, word_int(k));
    } else if op == "g" {
      got = match flat_map_get(tbl, word_int(k)) {
        #none -> -777777,
        w -> match word_as_int(w) { #none -> -777776, x -> x },
      };
      out' = out.push(got);
    };
  };
  w50_int_str(st.tbl.len) ++ "|" ++ w50_join_ints(st.out)
}

fuzz_fast_map_tombstone(script: Utf8String) -> Utf8String {
  lines = w50_split_byte(script, 59);
  st = loop i {
    initial .m = fast_map_new();
    initial .s = fast_set_new();
    initial .out: [int] = [];
    while i < lines.len;
    fs = w50_split_byte(lines[i] else #outOfBounds -> "", 58);
    op = fs[0] else #outOfBounds -> "";
    k_str = fs[1] else #outOfBounds -> "";
    v = w50_parse_int(fs[2] else #outOfBounds -> "0");
    k_int = w50_parse_int(k_str);
    if op == "i" {
      m' = fast_map_insert(m, "k" ++ k_str, v);
      s' = fast_set_insert(s, k_int);
    } else if op == "r" {
      m' = fast_map_remove(m, "k" ++ k_str);
      s' = fast_set_remove(s, k_int);
    } else if op == "g" {
      gv = match fast_map_get(m, "k" ++ k_str) { #notFound -> -666666, x -> x };
      cm = if fast_map_contains(m, "k" ++ k_str) then 1 else 0;
      cs = if fast_set_contains(s, k_int) then 1 else 0;
      o1 = out.push(gv);
      o2 = o1.push(cm);
      out' = o2.push(cs);
    };
  };
  w50_int_str(fast_map_len(st.m))
    ++ "|" ++ w50_int_str(fast_set_len(st.s))
    ++ "|" ++ w50_join_ints(st.out)
}

fuzz_small_word(script: Utf8String) -> Utf8String {
  parts = w50_split_byte(script, 124);
  kind = w50_parse_int(parts[0] else #outOfBounds -> "0");
  probe_idx = w50_parse_int(parts[1] else #outOfBounds -> "0");
  raw = parts[2] else #outOfBounds -> "";
  bs = if raw.byte_len == 0 { [] } else {
    toks = w50_split_byte(raw, 44);
    loop i {
      initial .acc: [int] = [];
      while i < toks.len;
      acc' = acc.push(w50_parse_int(toks[i] else #outOfBounds -> "0"));
    }.acc
  };
  packed = if kind == 0 then word_small_str_from_bytes(bs) else word_small_bytes(bs);
  match packed {
    #none -> "OVERFLOW",
    w -> {
      is_s = if word_is_small_str(w) then 1 else 0;
      is_b = if word_is_small_bytes(w) then 1 else 0;
      ln = word_small_len(w);
      unpacked = word_unpack_small_bytes(w);
      at = match word_small_byte_at(w, probe_idx) { #none -> -1, b -> b };
      w50_int_str(is_s)
        ++ "|" ++ w50_int_str(is_b)
        ++ "|" ++ w50_int_str(ln)
        ++ "|" ++ w50_int_str(at)
        ++ "|" ++ w50_join_ints(unpacked)
    },
  }
}

main() -> int = 0;
"###;

fn oracle_flat_map(ops: &[String]) -> String {
    let mut map: BTreeMap<i64, i64> = BTreeMap::new();
    let mut out: Vec<i64> = Vec::new();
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
            "g" => out.push(map.get(&k).copied().unwrap_or(-777_777)),
            _ => {}
        }
    }
    let joined = out
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",");
    format!("{}|{joined}", map.len())
}

fn oracle_fast_map_tombstone(ops: &[String]) -> String {
    let mut map: BTreeMap<String, i64> = BTreeMap::new();
    let mut set: BTreeSet<i64> = BTreeSet::new();
    let mut out: Vec<i64> = Vec::new();
    for cmd in ops {
        let fs: Vec<&str> = cmd.split(':').collect();
        let ks = fs.get(1).copied().unwrap_or("");
        let v: i64 = fs.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
        let ki: i64 = ks.parse().unwrap_or(0);
        let key = format!("k{ks}");
        match fs[0] {
            "i" => {
                map.insert(key, v);
                set.insert(ki);
            }
            "r" => {
                map.remove(&key);
                set.remove(&ki);
            }
            "g" => {
                let gv = map.get(&key).copied().unwrap_or(-666_666);
                let cm = i64::from(map.contains_key(&key));
                let cs = i64::from(set.contains(&ki));
                out.push(gv);
                out.push(cm);
                out.push(cs);
            }
            _ => {}
        }
    }
    let joined = out
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",");
    format!("{}|{}|{joined}", map.len(), set.len())
}

fn oracle_small_word(kind: usize, probe_idx: i64, bytes: &[u8]) -> String {
    if bytes.len() > 14 {
        return "OVERFLOW".to_string();
    }
    let is_s = usize::from(kind == 0);
    let is_b = usize::from(kind != 0);
    let at: i64 = if probe_idx >= 0 && (probe_idx as usize) < bytes.len() {
        i64::from(bytes[probe_idx as usize])
    } else {
        -1
    };
    let joined = bytes
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(",");
    format!("{is_s}|{is_b}|{}|{at}|{joined}", bytes.len())
}

pub fn run_rt_maps_and_small_word_fuzz() -> TestRes {
    let src = format!("{RT_MAPS_BRIDGE_BODY}\n{ZED_CODEC_HELPERS}");
    let jit = SelfhostJit::compile("wave50_rt_maps_bridge", &src)?;
    let mut rng = SplitMix64::new(0x50B0_BEEF_0002_0002);

    // 15 FlatMap workloads exercising Robin-Hood growth (8 -> 16 -> 32 -> 64) & backward-shift.
    for case in 0..15_usize {
        let key_space = 6 + (case % 5) * 10;
        let n_ops = 28 + rng.range(36);
        let mut ops = Vec::with_capacity(n_ops);
        for _ in 0..n_ops {
            let k = rng.i64_range(-((key_space / 2) as i64), (key_space / 2) as i64);
            match rng.range(5) {
                0..=2 => {
                    let v = rng.i64_range(-10_000, 10_000);
                    ops.push(format!("i:{k}:{v}"));
                }
                3 => ops.push(format!("r:{k}:0")),
                _ => ops.push(format!("g:{k}:0")),
            }
        }
        let script = ops.join(";");
        let got = jit.call_str_to_str("fuzz_flat_map", &script)?;
        let want = oracle_flat_map(&ops);
        assert_eq!(got, want, "FlatMap mismatch on case {case}");
    }

    // 15 FastHashMap + FastHashSet heavy tombstone-churn workloads (insert/remove/reinsert waves).
    for case in 0..15_usize {
        let mut ops = Vec::new();
        let wave_keys = 12 + (case % 4) * 8;
        for wave in 0..3_usize {
            let base = (wave * wave_keys) as i64;
            for j in 0..wave_keys {
                let k = base + j as i64;
                let v = rng.i64_range(-5000, 5000);
                ops.push(format!("i:{k}:{v}"));
            }
            for j in 0..wave_keys {
                if (j + case) % 3 != 0 {
                    let k = base + j as i64;
                    ops.push(format!("r:{k}:0"));
                }
            }
            for _ in 0..10 {
                let probe = rng.i64_range(0, (base + wave_keys as i64 + 4).max(1));
                ops.push(format!("g:{probe}:0"));
            }
        }
        let script = ops.join(";");
        let got = jit.call_str_to_str("fuzz_fast_map_tombstone", &script)?;
        let want = oracle_fast_map_tombstone(&ops);
        assert_eq!(
            got, want,
            "FastHashMap tombstone churn mismatch on case {case}"
        );
    }

    // 15 SmallStr / SmallBytes boundary workloads covering 0, 1, 7, 8, 13, 14 (cap), 15, 16, 24.
    let lens: [usize; 15] = [0, 1, 2, 5, 7, 8, 11, 13, 14, 14, 15, 15, 16, 20, 24];
    for (case, &len) in lens.iter().enumerate() {
        let kind = case % 2;
        let bytes: Vec<u8> = (0..len)
            .map(|j| {
                if kind == 0 {
                    // Valid ASCII/UTF-8 bytes for SmallStr.
                    33 + ((rng.next_u64() as usize + j) % 90) as u8
                } else {
                    // Full 0x00..=0xFF range for SmallBytes including 0, 127, 128, 255.
                    match j {
                        0 => 0,
                        1 => 127,
                        2 => 128,
                        3 => 255,
                        _ => (rng.next_u64() & 0xFF) as u8,
                    }
                }
            })
            .collect();
        let probe_idx = rng.i64_range(-1, len as i64 + 2);
        let raw = bytes
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let script = format!("{kind}|{probe_idx}|{raw}");
        let got = jit.call_str_to_str("fuzz_small_word", &script)?;
        let want = oracle_small_word(kind, probe_idx, &bytes);
        assert_eq!(
            got, want,
            "SmallStr/SmallBytes mismatch on case {case} (len={len})"
        );
    }

    eprintln!(
        "[wave50_rt_maps] 45/45 seeded map & small-word workloads passed \
         (FlatMap=15, FastHashMap+tombstone=15, SmallStr/SmallBytes=15)"
    );
    Ok(())
}
