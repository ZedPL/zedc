//! Categories 5 & 6 (40 programs): `EventLoop` two-tier hysteresis backpressure
//! (`#flowing` <-> `#paused` -> `#overLimit`), chronological `(at, seq)` multi-source merge,
//! `LoopGroup` + duplex `BiChannel` non-blocking send/drain, and supervised `#keepChannels` vs
//! `#dropOnRestart` channel handover.

use super::prng::{FuzzProgram, SeedRng, fmt_int_vec};

/// Generates 20 deterministic Zed 4-way programs hammering `EventLoop` two-tier hysteresis
/// backpressure (`#flowing` / `#paused` / `#overLimit`) and chronological `(at, seq)` merging.
pub fn generate_eventloop_backpressure_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let low_water = rng.range_i64(4, 8);
            let high_water = low_water + rng.range_i64(4, 8);
            let hard_cap = high_water + rng.range_i64(4, 10);
            let steps = rng.range_usize(10, 16);
            let deltas: Vec<i64> = (0..steps).map(|_| rng.range_i64(-5, 9)).collect();
            let src_a: Vec<i64> = (0..4).map(|k| k * 3 + rng.range_i64(0, 2)).collect();
            let src_b: Vec<i64> = (0..4).map(|k| k * 3 + rng.range_i64(0, 2)).collect();

            let source = format!(
                r#"
eval_bp(bp: #flowing | #paused | #overLimit, depth: int, lo: int, hi: int, cap: int) -> #flowing | #paused | #overLimit {{
  if depth > cap {{ #overLimit }}
  else if depth >= hi {{ #paused }}
  else if bp == #paused && depth > lo {{ #paused }}
  else if bp == #overLimit && depth > lo {{ #paused }}
  else {{ #flowing }}
}}

bp_code(bp: #flowing | #paused | #overLimit) -> int {{
  if bp == #flowing {{ 1 }} else if bp == #paused {{ 2 }} else {{ 3 }}
}}

merge_chron(a: [int], b: [int]) -> int {{
  st = loop {{
    initial .ia = 0;
    initial .ib = 0;
    initial .seq = 0;
    initial .acc = 0;
    while ia < a.len || ib < b.len;
    va = a[ia] else #outOfBounds -> 999999;
    vb = b[ib] else #outOfBounds -> 999999;
    take_a = ia < a.len && (ib >= b.len || va <= vb);
    picked = if take_a {{ va }} else {{ vb }};
    ia' = if take_a {{ ia + 1 }} else {{ ia }};
    ib' = if take_a {{ ib }} else {{ ib + 1 }};
    seq' = seq + 1;
    acc' = (acc * 31 + picked * 7 + seq') mod 1000003;
  }};
  st.acc
}}

main() -> int {{
  deltas = {deltas};
  st = loop i {{
    initial .depth = 0;
    initial .bp: #flowing | #paused | #overLimit = #flowing;
    initial .score = 0;
    while i < deltas.len;
    d = deltas[i] else #outOfBounds -> 0;
    raw = depth + d;
    clamped = if raw < 0 {{ 0 }} else if raw > {hard_cap} + 2 {{ {hard_cap} + 2 }} else {{ raw }};
    nbp = eval_bp(bp, clamped, {low_water}, {high_water}, {hard_cap});
    kept = if nbp == #overLimit {{ {hard_cap} }} else {{ clamped }};
    depth' = kept;
    bp' = nbp;
    score' = (score * 17 + bp_code(nbp) * 100 + kept) mod 1000003;
  }};
  (st.score + merge_chron({src_a}, {src_b})) mod 1000003
}}
"#,
                deltas = fmt_int_vec(&deltas),
                src_a = fmt_int_vec(&src_a),
                src_b = fmt_int_vec(&src_b),
            );
            FuzzProgram {
                tag: format!("w19_c5_evloop_bp_{i:02}"),
                category: "cat5_eventloop_hysteresis_backpressure",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}

/// Generates 20 deterministic Zed 4-way programs hammering `LoopGroup` duplex `BiChannel`
/// non-blocking `#send` + `rx` drain and supervised `#keepChannels` vs `#dropOnRestart` handover.
pub fn generate_loopgroup_bichannel_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    (0..20)
        .map(|i| {
            let cap = rng.range_i64(4, 10);
            let max_restarts = rng.range_i64(1, 3);
            let keep_mode = if i % 2 == 0 {
                "#keepChannels"
            } else {
                "#dropOnRestart"
            };
            let crash_tick = rng.range_i64(3, 8);
            let ticks = rng.range_i64(12, 20);
            let shards = rng.range_i64(2, 6);

            let source = format!(
                r#"
struct BiChan {{
  a_to_b: int,
  b_to_a: int,
  cap: int,
  closed: bool,
  restarts: int,
  delivered: int,
}}

step_bichan(ch: BiChan, send_a: int, send_b: int, crash: bool, keep: #keepChannels | #dropOnRestart, max_r: int) -> BiChan {{
  if ch.closed {{ ch }}
  else if crash {{
    nr = ch.restarts + 1;
    if nr > max_r || keep == #dropOnRestart {{
      BiChan(a_to_b: 0, b_to_a: 0, cap: ch.cap, closed: true, restarts: nr, delivered: ch.delivered)
    }} else {{
      BiChan(a_to_b: ch.a_to_b, b_to_a: ch.b_to_a, cap: ch.cap, closed: false, restarts: nr, delivered: ch.delivered)
    }}
  }} else {{
    // Non-blocking loop-integrated duplex tick: always drain rx before applying tx backpressure.
    dr_ab = if ch.a_to_b > 2 {{ 2 }} else {{ ch.a_to_b }};
    dr_ba = if ch.b_to_a > 2 {{ 2 }} else {{ ch.b_to_a }};
    rem_ab = ch.a_to_b - dr_ab;
    rem_ba = ch.b_to_a - dr_ba;
    nxt_ab = if rem_ab + send_a > ch.cap {{ ch.cap }} else {{ rem_ab + send_a }};
    nxt_ba = if rem_ba + send_b > ch.cap {{ ch.cap }} else {{ rem_ba + send_b }};
    BiChan(
      a_to_b: nxt_ab,
      b_to_a: nxt_ba,
      cap: ch.cap,
      closed: false,
      restarts: ch.restarts,
      delivered: ch.delivered + dr_ab + dr_ba,
    )
  }}
}}

main() -> int {{
  init = BiChan(a_to_b: 0, b_to_a: 0, cap: {cap}, closed: false, restarts: 0, delivered: 0);
  fin = loop t {{
    initial .ch = init;
    initial .shard_sum = 0;
    while t < {ticks};
    sa = (t mod 3) + 1;
    sb = ((t + 1) mod 3) + 1;
    crash = t == {crash_tick} || t == {crash_tick} + 5;
    ch' = step_bichan(ch, sa, sb, crash, {keep_mode}, {max_restarts});
    shard_sum' = shard_sum + ((t * 7 + ch'.delivered) mod {shards});
  }};
  closed_bit = if fin.ch.closed {{ 1 }} else {{ 0 }};
  fin.ch.delivered * 1000 + fin.ch.restarts * 100 + closed_bit * 10 + (fin.shard_sum mod 10)
}}
"#
            );
            FuzzProgram {
                tag: format!("w19_c6_bichan_ho_{i:02}"),
                category: "cat6_loopgroup_bichannel_handover",
                source,
                audit_elf_deep: i % 5 == 0,
            }
        })
        .collect()
}
