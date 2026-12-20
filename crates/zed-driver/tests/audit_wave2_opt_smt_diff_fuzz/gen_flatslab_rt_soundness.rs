//! Family D (24 seeded programs): `FlatSlab` Borrowed-Input Retain (`#57`) +
//! `zed-rt` Slice R1/R2A Soundness (`#69`, `#70`) — deeply nested records,
//! arrays, ropes (`++`), niched unions, maps, slices, borrowed parameters
//! escaping into returned/recycled aggregates, edge ranges, deep `PamSeq`
//! ropes, and `else #outOfBounds -> arr` restitution chains under
//! `ZED_RT_ASSERT_UNIQUE=1` (`live_objects() == 0`).

use std::fmt::Write as _;

use super::harness::{FamilySummary, SeededRng, assert_4way_program, assert_elf_and_zero_leaks};

fn build_borrowed_escape_record(iters: usize, seed: usize) -> String {
    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        r#"
type OptPair = #some((int, [int])) | #none;
struct Boxed {{ tag: int, xs: [int], note: Utf8String, opt: OptPair }}

escape_borrow(shared: [int], label: Utf8String, k: int) -> Boxed {{
    opt_val = if (k mod 2) == 0 then #some((k, shared)) else #none;
    Boxed(tag: k + {seed}, xs: shared, note: label ++ "_ok", opt: opt_val)
}}

recycle_loop(n: int) -> int {{
    base = [1, 2, 3, {seed}];
    res = loop i {{
        initial .acc = 0;
        initial .cur = Boxed(tag: 0, xs: base, note: "init", opt: #none);
        while i < n;
        next_box = escape_borrow(cur.xs, cur.note, i);
        v = next_box.xs[i mod 4] else #outOfBounds -> 0;
        bonus = match next_box.opt {{
            #some((k, arr)) -> k + arr.len,
            #none -> 1,
        }};
        acc' = acc + v + bonus + next_box.note.len;
        cur' = next_box;
    }};
    res.acc + res.cur.tag
}}

main() -> int = recycle_loop({iters});"#
    );
    s
}

fn build_rope_and_restitution(iters: usize, seed: usize) -> String {
    let mut s = String::with_capacity(1400);
    let _ = writeln!(
        s,
        r#"
build_rope(n: int) -> Utf8String = loop i {{
    initial .r = "seed_{seed}";
    while i < n;
    chunk = if (i mod 2) == 0 then "_a" else "_bb";
    r' = r ++ chunk;
}}.r;

restitution_chain(arr: [int], idx: int) -> [int] {{
    elem = arr[idx] else #outOfBounds -> -1;
    if elem < 0 then arr else arr.push(elem + 1)
}}

run_all(n: int) -> int {{
    r = build_rope(n);
    a0 = [10, 20, 30, {seed}];
    a1 = loop i {{
        initial .xs = a0;
        while i < n;
        probe = if (i mod 3) == 0 then 999 else i mod 3;
        xs' = restitution_chain(xs, probe);
    }}.xs;
    empty_a = (0..<0).len;
    empty_min = (-9223372036854775807..<-9223372036854775807).len;
    sl = a1.slice(0, 3);
    m = Map((#k0, sl.len), (#k1, r.len));
    v0 = m[#k0] else #notFound -> 0;
    v1 = m[#k1] else #notFound -> 0;
    v0 + v1 + empty_a + empty_min + a1.len
}}

main() -> int = run_all({iters});"#
    );
    s
}

fn build_nested_slice_map_program(iters: usize, seed: usize) -> String {
    let mut s = String::with_capacity(1200);
    let _ = writeln!(
        s,
        r#"
struct Node {{ id: int, data: [int], children: [(int, [int])] }}

wrap_borrowed(xs: [int], k: int) -> Node {{
    sub = xs.slice(0, 2);
    Node(id: k, data: xs, children: [(k, sub), (k + 1, xs)])
}}

run_nested(n: int) -> int {{
    seed_arr = [{seed}, {seed} + 1, {seed} + 2, {seed} + 3];
    loop i {{
        initial .acc = 0;
        initial .arr = seed_arr;
        while i < n;
        nd = wrap_borrowed(arr, i);
        v = nd.data[i mod 4] else #outOfBounds -> 0;
        acc' = acc + v + nd.children.len + nd.id;
        arr' = if (i mod 2) == 0 then nd.data else arr.push(i);
    }}.acc
}}

main() -> int = run_nested({iters});"#
    );
    s
}

/// Runs 24 deterministic seeded Family D programs stressing borrowed-input retain,
/// deep ropes, edge ranges, and `#outOfBounds` restitution under `ZED_RT_ASSERT_UNIQUE=1`.
pub fn run_family_d(rng: &mut SeededRng) -> Result<FamilySummary, Box<dyn std::error::Error>> {
    let mut summary = FamilySummary::default();
    for idx in 0..24 {
        let tag = format!("wave2_fam_d_{idx:02}");
        let seed = 1 + rng.gen_range(97);
        let src = match idx % 3 {
            0 => {
                // Exercise all residues mod 4 (1..=15) after BUG-W2-01 fix.
                let iters = 1 + (idx / 3) * 2;
                build_borrowed_escape_record(iters, seed)
            }
            1 => {
                let iters = 6 + (idx % 4) * 2;
                build_rope_and_restitution(iters, seed)
            }
            _ => {
                let iters = 8 + (idx % 4) * 2;
                build_nested_slice_map_program(iters, seed)
            }
        };
        let rep = assert_4way_program(&tag, &src)?;
        let elf_bytes = if idx % 6 == 0 {
            assert_elf_and_zero_leaks(&tag, &src)?
        } else {
            rep.aot_size_bytes
        };
        summary.record(elf_bytes);
    }
    Ok(summary)
}

/// Strict regression check for **BUG-W2-01** (`sroa_theta_aggregates` in
/// `crates/zed-opt/src/inline_small_theta.rs` widening `Atom(Some("none"))` vs
/// `Union`/`Mixed` backedge field facts via `join_theta_field_facts`):
///
/// Strictly asserts `live_objects == 0` and bit-exact 4-way parity
/// (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`) across
/// ALL trip counts `iters = 0..=17` plus the odd-parity `#some` exit case
/// (`iters = 4, 5`) under `ZED_RT_ASSERT_UNIQUE=1`.
pub fn run_bug_w2_01_reproducer() -> Result<(), Box<dyn std::error::Error>> {
    for iters in 0..=17_usize {
        let tag = format!("bug_w2_01_iters_{iters:02}");
        let src = build_borrowed_escape_record(iters, 19);
        let rep = assert_4way_program(&tag, &src)?;
        if iters % 4 == 1 || iters == 0 || iters == 4 || iters == 10 || iters == 17 {
            let elf_bytes = assert_elf_and_zero_leaks(&tag, &src)?;
            assert!(
                elf_bytes < 1_000_000,
                "{tag}: stripped ELF must be < 1 MB, got {elf_bytes}"
            );
        } else {
            assert!(
                rep.aot_size_bytes < 1_000_000,
                "{tag}: stripped ELF must be < 1 MB, got {}",
                rep.aot_size_bytes
            );
        }
    }
    // Odd-parity `#some` exit (`(k mod 2) == 1`) also leaks on `iters = 4`
    // without the Theta SROA field-fact join fix.
    for iters in [4_usize, 5] {
        let tag = format!("bug_w2_01_odd_some_{iters:02}");
        let src =
            build_borrowed_escape_record(iters, 19).replace("(k mod 2) == 0", "(k mod 2) == 1");
        let _ = assert_4way_program(&tag, &src)?;
        let elf_bytes = assert_elf_and_zero_leaks(&tag, &src)?;
        assert!(
            elf_bytes < 1_000_000,
            "{tag}: stripped ELF must be < 1 MB, got {elf_bytes}"
        );
    }
    eprintln!(
        "[BUG-W2-01] FIXED: 0 leaks & bit-exact 4-way <1 MB ELF parity across iters=0..=17 + odd-parity #some"
    );
    Ok(())
}
