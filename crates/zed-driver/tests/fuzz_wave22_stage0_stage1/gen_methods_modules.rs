//! Categories 7 & 8 (40 programs):
//! - Cat 7 (20): `inst*.method()` — struct receiver methods, chaining, properties, multi-instance.
//! - Cat 8 (20): Multi-module Zed workspaces (`zed.manifest`, `import`, `local` visibility).

use super::prng::{FuzzProgram, ModuleFile, SeedRng};

/// Generates 20 deterministic programs exercising `inst*.method()` receiver methods.
pub fn generate_methods_inst_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let a = rng.range_i64(2, 30);
        let b = rng.range_i64(3, 25);
        let c = rng.range_i64(1, 12);
        let n = rng.range_i64(4, 12);
        let src = match idx % 4 {
            0 => format!(
                r#"struct Counter {{ val: int, step: int }}
Counter.inc(k: int) -> Counter = Counter(val: this.val + this.step * k, step: this.step);
Counter.bump_step(d: int) -> Counter = this with {{ step = this.step + d }};
Counter.score -> int = this.val * 3 + this.step;
main() -> int {{
  inst0 = Counter(val: {a}, step: {c});
  inst1 = inst0.inc(2).bump_step(1).inc(3);
  inst2 = inst1.inc({b} mod 5);
  inst0.score + inst1.score + inst2.score
}}
"#
            ),
            1 => format!(
                r#"struct Vec2 {{ x: int, y: int }}
Vec2.add(other: Vec2) -> Vec2 = Vec2(x: this.x + other.x, y: this.y + other.y);
Vec2.scale(k: int) -> Vec2 = Vec2(x: this.x * k, y: this.y * k);
Vec2.dot(other: Vec2) -> int = this.x * other.x + this.y * other.y;
Vec2.norm_sq -> int = this.dot(this);
main() -> int {{
  inst_a = Vec2(x: {a}, y: {b});
  inst_b = Vec2(x: {c}, y: {c} + 2);
  inst_c = inst_a.add(inst_b).scale(2);
  inst_c.norm_sq + inst_a.dot(inst_b)
}}
"#
            ),
            2 => format!(
                r#"type Mode = #add | #mul | #sub;
struct Acc {{ total: int, count: int }}
Acc.apply(m: Mode, v: int) -> Acc = match m {{
  #add -> Acc(total: this.total + v, count: this.count + 1),
  #mul -> Acc(total: this.total * v, count: this.count + 1),
  #sub -> Acc(total: this.total - v, count: this.count + 1),
}};
Acc.digest -> int = this.total * 10 + this.count;
main() -> int {{
  inst = Acc(total: {a}, count: 0)
    .apply(#add, {b})
    .apply(#mul, {c})
    .apply(#sub, {a} + 1);
  inst.digest
}}
"#
            ),
            _ => format!(
                r#"struct Accum {{ sum: int, weight: int }}
Accum.push_item(v: int) -> Accum = Accum(
  sum: this.sum + v * this.weight,
  weight: this.weight + 1,
);
Accum.run_n(n: int) -> int = loop i {{
  initial .cur = this;
  while i < n;
  cur' = cur.push_item(i + {c});
}}.cur.sum;
main() -> int {{
  inst0 = Accum(sum: {a}, weight: 1);
  inst1 = Accum(sum: {b}, weight: 2);
  inst0.run_n({n}) + inst1.run_n({n} - 1)
}}
"#
            ),
        };
        out.push(FuzzProgram::single(
            "cat7_methods_inst",
            format!("w22_c7_meth_{idx:02}"),
            src,
            idx,
        ));
    }
    out
}

/// Generates 20 deterministic multi-module Zed workspaces exercising `import` and `local` scope.
pub fn generate_modules_programs(rng: &mut SeedRng) -> Vec<FuzzProgram> {
    let mut out = Vec::with_capacity(20);
    for idx in 0..20 {
        let factor = rng.range_i64(2, 9);
        let bias = rng.range_i64(3, 25);
        let a = rng.range_i64(4, 30);
        let b = rng.range_i64(2, 20);
        let n = rng.range_i64(4, 11);
        let (mods, main_src) = match idx % 4 {
            0 => {
                let m1 = ModuleFile {
                    rel_path: "math_ops.zed".to_owned(),
                    source: format!(
                        "FACTOR = {factor};\nlocal secret_bias(x: int) -> int = x + {bias};\nscale_add(x: int, y: int) -> int = (x + y) * FACTOR + secret_bias(x);\n"
                    ),
                };
                let m2 = ModuleFile {
                    rel_path: "geom_ops.zed".to_owned(),
                    source: "import math_ops.{FACTOR, scale_add};\nstruct Box2 { w: int, h: int }\nBox2.area -> int = this.w * this.h;\nBox2.score -> int = scale_add(this.w, this.h) + this.area * FACTOR;\n".to_owned(),
                };
                let main_s = format!(
                    "import geom_ops.{{Box2}};\nimport math_ops.{{scale_add}};\nlocal secret_bias(x: int) -> int = x * 5;\nmain() -> int {{\n  inst = Box2(w: {a}, h: {b});\n  inst.score + scale_add({b}, {a}) + secret_bias({factor})\n}}\n"
                );
                (vec![m1, m2], main_s)
            }
            1 => {
                let m1 = ModuleFile {
                    rel_path: "adt_mod.zed".to_owned(),
                    source: format!(
                        "type Tag = #pos(int) | #neg(int) | #zero;\nclassify(v: int) -> Tag = if v > 0 then #pos(v + {bias}) else if v < 0 then #neg(-v) else #zero;\neval_tag(t: Tag) -> int = match t {{ #pos(x) -> x * {factor}, #neg(x) -> x + 7, #zero -> 1 }};\n"
                    ),
                };
                let main_s = format!(
                    "import adt_mod.{{classify, eval_tag}};\nmain() -> int = eval_tag(classify({a})) + eval_tag(classify(-{b})) + eval_tag(classify(0));\n"
                );
                (vec![m1], main_s)
            }
            2 => {
                let m1 = ModuleFile {
                    rel_path: "coll_mod.zed".to_owned(),
                    source: format!(
                        "build_seq(n: int) -> [int] = for i in 1..=n {{ i * {factor} + {bias} }};\nfilter_sum(xs: [int], lo: int) -> int = loop i {{\n  initial .acc = 0;\n  while i < xs.len;\n  v = xs[i] else #outOfBounds -> 0;\n  if v >= lo {{ acc' = acc + v; }};\n}}.acc;\n"
                    ),
                };
                let main_s = format!(
                    "import coll_mod.{{build_seq, filter_sum}};\nmain() -> int {{\n  xs = build_seq({n});\n  filter_sum(xs, {bias} + {factor}) + xs.len * 10\n}}\n"
                );
                (vec![m1], main_s)
            }
            _ => {
                let m1 = ModuleFile {
                    rel_path: "kv_mod.zed".to_owned(),
                    source: format!(
                        "make_table(n: int) -> Map(int, int) = loop i {{\n  initial .mp = Map();\n  while i < n;\n  mp' = mp.set(i, i * {factor} + {bias});\n}}.mp;\nlookup_or(mp: Map(int, int), k: int, d: int) -> int = mp.get(k) else #notFound -> d;\n"
                    ),
                };
                let m2 = ModuleFile {
                    rel_path: "util_mod.zed".to_owned(),
                    source: "import kv_mod.{lookup_or};\nprobe_pair(mp: Map(int, int), k1: int, k2: int) -> int = lookup_or(mp, k1, -3) + lookup_or(mp, k2, -5);\n".to_owned(),
                };
                let main_s = format!(
                    "import kv_mod.{{make_table}};\nimport util_mod.{{probe_pair}};\nmain() -> int {{\n  t = make_table({n});\n  probe_pair(t, 2, 999) + t.len * 11\n}}\n"
                );
                (vec![m1, m2], main_s)
            }
        };
        out.push(FuzzProgram::multi_module(
            "cat8_modules",
            format!("w22_c8_mod_{idx:02}"),
            main_src,
            mods,
            idx,
        ));
    }
    out
}
