//! Family 3 generator: nested block-local `Decl::Method` declarations capturing
//! outer heap (`[int]`, `Map(int, int)`, `Utf8String`), scalar (`int`, `bool`),
//! and mutable/loop-primed bindings, plus shadowing and self/mutually-recursive
//! capturing SCCs.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use super::prng::{FuzzCase, Rng};

const FAMILY: &str = "f3_local_methods";

/// Generates `count` adversarial Family 3 programs stressing block-local `Decl::Method`.
pub fn gen_family3_local_methods(rng: &mut Rng, count: usize) -> Vec<FuzzCase> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let source = match idx % 5 {
            0 => gen_scalar_heap_capture_and_shadowing(rng, idx),
            1 => gen_nested_local_methods_in_blocks_and_lambdas(rng, idx),
            2 => gen_loop_primed_state_with_local_methods(rng, idx),
            3 => gen_self_and_mutual_rec_local_method_scc(rng, idx),
            _ => gen_struct_and_array_receiver_local_methods(rng, idx),
        };
        out.push(FuzzCase {
            name: format!("w28_f3_{idx:02}"),
            family: FAMILY,
            source,
        });
    }
    out
}

fn gen_scalar_heap_capture_and_shadowing(rng: &mut Rng, idx: usize) -> String {
    let x_outer = rng.range_i64(10, 90);
    let y_outer = rng.range_i64(-15, 25);
    let a0 = rng.range_i64(1, 20);
    let a1 = rng.range_i64(1, 20);
    let a2 = rng.range_i64(1, 20);
    let recv = rng.range_i64(3, 19);
    let arg_x = rng.range_i64(2, 11);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F3 case {idx}: scalar+heap capture and param shadowing"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    x = {x_outer};");
    let _ = writeln!(s, "    y = {y_outer};");
    let _ = writeln!(s, "    buf = [{a0}, {a1}, {a2}];");
    let _ = writeln!(
        s,
        "    tbl = Map((0, {a0} + 1), (1, {a1} + 2), (2, {a2} + 3));"
    );
    let _ = writeln!(s, "    tag = \"zedpl\";");
    let _ = writeln!(
        s,
        "    int.blend_shadow(x: int, k: int) -> int = \
         this + x + y + buf[k mod 3] + tbl[k mod 3] + tag.len;"
    );
    let _ = writeln!(s, "    r1 = {recv}.blend_shadow({arg_x}, 0);");
    let _ = writeln!(s, "    r2 = ({recv} + 4).blend_shadow({arg_x} + 1, 1);");
    let _ = writeln!(s, "    r3 = ({recv} + 8).blend_shadow({arg_x} + 2, 2);");
    let _ = writeln!(s, "    r1 + r2 + r3 + x + buf.len + tbl.len");
    let _ = writeln!(s, "}};");
    s
}

fn gen_nested_local_methods_in_blocks_and_lambdas(rng: &mut Rng, idx: usize) -> String {
    let base = rng.range_i64(5, 30);
    let mul = rng.range_i64(2, 5);
    let v0 = rng.range_i64(1, 12);
    let v1 = rng.range_i64(1, 12);
    let flag = rng.coin();

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F3 case {idx}: nested block-local methods inside method and lambda"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    base = {base};");
    let _ = writeln!(s, "    xs = [{v0}, {v1}, {v0} + {v1}];");
    let _ = writeln!(s, "    int.outer_step(d: int) -> int = {{");
    let _ = writeln!(s, "        bias = this + base + xs.len;");
    let _ = writeln!(
        s,
        "        int.inner_scale(k: int) -> int = this * {mul} + k + bias + xs[0];"
    );
    let _ = writeln!(s, "        d.inner_scale(this)");
    let _ = writeln!(s, "    }};");
    let _ = writeln!(s, "    clo = (z: int) -> {{");
    let _ = writeln!(
        s,
        "        int.clo_m(w: int) -> int = this + w + z + base + xs[1];"
    );
    let _ = writeln!(s, "        (z + 2).clo_m(z * 2)");
    let _ = writeln!(s, "    }};");
    let _ = writeln!(
        s,
        "    branch_val = if {flag} {{ \
         int.br_m(u: int) -> int = this + u + base; 7.br_m(3) \
         }} else {{ \
         int.br_m(u: int) -> int = this * 2 + u - base; 7.br_m(3) \
         }};"
    );
    let _ = writeln!(s, "    10.outer_step(4) + clo(6) + branch_val");
    let _ = writeln!(s, "}};");
    s
}

fn gen_loop_primed_state_with_local_methods(rng: &mut Rng, idx: usize) -> String {
    let steps = rng.range_i64(4, 8);
    let seed = rng.range_i64(1, 15);
    let delta = rng.range_i64(2, 7);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F3 case {idx}: loop-primed mutable state + block-local methods"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    seed = {seed};");
    let _ = writeln!(s, "    hist = [{seed}, {seed} + 1, {seed} + 2];");
    let _ = writeln!(s, "    res = loop i {{");
    let _ = writeln!(s, "        initial .acc = seed;");
    let _ = writeln!(s, "        initial .arr = hist;");
    let _ = writeln!(s, "        while i < {steps};");
    let _ = writeln!(s, "        nxt = {{");
    let _ = writeln!(
        s,
        "            int.step_acc(k: int) -> int = this + acc + k + arr.len + (arr[0] else #outOfBounds -> @sentinel 0);"
    );
    let _ = writeln!(s, "            i.step_acc({delta})");
    let _ = writeln!(s, "        }};");
    let _ = writeln!(s, "        acc' = acc + nxt;");
    let _ = writeln!(s, "        arr' = arr.push(nxt mod 19);");
    let _ = writeln!(s, "    }};");
    let _ = writeln!(s, "    res.acc + res.arr.len");
    let _ = writeln!(s, "}};");
    s
}

fn gen_self_and_mutual_rec_local_method_scc(rng: &mut Rng, idx: usize) -> String {
    let n = rng.range_i64(4, 7);
    let offset = rng.range_i64(1, 12);
    let w0 = rng.range_i64(2, 9);
    let w1 = rng.range_i64(2, 9);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F3 case {idx}: self-rec & mutual-rec block-local Decl::Method SCC"
    );
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    offset = {offset};");
    let _ = writeln!(s, "    weights = [{w0}, {w1}];");
    let _ = writeln!(
        s,
        "    int.tri_sum(acc: int) -> int = \
         if this <= 0 then acc + offset + weights.len \
         else (this - 1).tri_sum(acc + this + weights[this mod 2]);"
    );
    let _ = writeln!(
        s,
        "    int.ping(d: int) -> int = \
         if this <= 0 then d + offset else (this - 1).pong(d + 2);"
    );
    let _ = writeln!(
        s,
        "    int.pong(d: int) -> int = \
         if this <= 0 then d + weights[0] else (this - 1).ping(d + 3);"
    );
    let _ = writeln!(s, "    {n}.tri_sum(0) + {n}.ping(1) + ({n} - 1).pong(2)");
    let _ = writeln!(s, "}};");
    s
}

fn gen_struct_and_array_receiver_local_methods(rng: &mut Rng, idx: usize) -> String {
    let x0 = rng.range_i64(3, 25);
    let y0 = rng.range_i64(3, 25);
    let k = rng.range_i64(2, 6);

    let mut s = String::new();
    let _ = writeln!(
        s,
        "// Wave 28 F3 case {idx}: struct and array receiver block-local methods"
    );
    let _ = writeln!(s, "struct Pair {{ a: int, b: int }}");
    let _ = writeln!(s, "main() -> int = {{");
    let _ = writeln!(s, "    k = {k};");
    let _ = writeln!(s, "    bonus = [1, 3, 5, 7];");
    if idx.is_multiple_of(2) {
        let _ = writeln!(
            s,
            "    Pair.score(mult: int) = this.a * mult + this.b * k + bonus.len;"
        );
    } else {
        let _ = writeln!(
            s,
            "    Pair.score(mult: int) -> int = this.a * mult + this.b * k + bonus.len;"
        );
    }
    let _ = writeln!(s, "    p1 = Pair(a: {x0}, b: {y0});");
    let _ = writeln!(s, "    p2 = Pair(a: {x0} + 2, b: {y0} + 5);");
    let _ = writeln!(
        s,
        "    filt = bonus.where((v: int) -> v >= 3).map((v: int) -> v + k);"
    );
    let _ = writeln!(
        s,
        "    p1.score(2) + p2.score(3) + filt.len + (filt[0] else #notFound -> @sentinel 0)"
    );
    let _ = writeln!(s, "}};");
    s
}
