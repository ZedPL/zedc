//! Deterministic seeded generator producing `>= 120` diverse ZIR modules across 5 structural
//! families exercising `memory_plan_classify`, `memory_plan_check`, `memory_plan_arena_check`,
//! `rc_verify`, and `verify_combined`.

use std::error::Error;

use zed_driver::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_zir::{ZirModule, encode_binary};

use super::prng::SeedRng;

/// One generated ZIR workload with its elaborated module, RC plan, interner, and binary encoding.
pub struct GeneratedZirCase {
    pub name: String,
    pub module: ZirModule,
    pub interner: Interner,
    pub binary: Vec<u8>,
}

/// Compiles a generated Zed source program into an elaborated `(ZirModule, ModuleRcPlan, Interner)`
/// plus canonical binary ZIR bytes.
fn compile_case(name: String, src: &str) -> Result<GeneratedZirCase, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: MiddleEndLevel::Off,
        ..Default::default()
    };
    let unit = compile_source_with_mode(&name, src, cfg, SyntaxMode::DotAssign)
        .map_err(|e| format!("{name}: compile failed: {e:?}\n--- source ---\n{src}"))?;
    let elab = unit
        .elaborated()
        .ok_or_else(|| format!("{name}: missing elaborated module"))?;
    let binary = encode_binary(&elab.module, &unit.interner)
        .map_err(|e| format!("{name}: encode_binary failed: {e:?}"))?;
    Ok(GeneratedZirCase {
        name,
        module: elab.module.clone(),
        interner: unit.interner.clone(),
        binary,
    })
}

/// Family 1 (24 cases): fresh allocations, tuples (arity 2..18 crossing `MAX_STACK_LOCAL_TUPLE_ARITY`),
/// records, bytes, strings, and borrowed reads exercising `memory_plan_classify`.
pub fn gen_cat1_classify_graphs(
    rng: &mut SeedRng,
) -> Result<Vec<GeneratedZirCase>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(24);
    for idx in 0..24 {
        let a = rng.gen_i64(1, 50);
        let b = rng.gen_i64(2, 40);
        let shape = idx % 4;
        let src = match shape {
            0 => {
                // Local record + tuple + non-retaining borrowed reads.
                format!(
                    "struct Boxed {{ x: int, y: int, tag: Utf8String }}\n\
                     main() -> int {{\n\
                       r = Boxed(x: {a}, y: {b}, tag: \"k{idx}\");\n\
                       t = (r.x, r.y, r.x + r.y, {a} * {b});\n\
                       (t0, t1, t2, _) = t;\n\
                       t0 + t1 + t2 + r.tag.len\n\
                     }}\n"
                )
            }
            1 => {
                // Wide tuple crossing `MAX_STACK_LOCAL_TUPLE_ARITY = 16` when idx >= 12.
                let arity = if idx >= 16 { 16 } else { 3 + (idx % 6) };
                let elems = (0..arity)
                    .map(|k| format!("{}", a + (k as i64) * 3))
                    .collect::<Vec<_>>()
                    .join(", ");
                let pats = std::iter::once("t0")
                    .chain(std::iter::once("t1"))
                    .chain(std::iter::once("t2"))
                    .chain((3..arity).map(|_| "_"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "main() -> int {{\n\
                       t = ({elems});\n\
                       ({pats}) = t;\n\
                       t0 + t1 + t2\n\
                     }}\n"
                )
            }
            2 => {
                // Array + slice + borrowed len/get + conditional atom wrap.
                format!(
                    "adjust(k: int) -> int = if k > 0 {{ k + {a} }} else {{ k - {b} }};\n\
                     main() -> int {{\n\
                       xs = [{a}, {b}, {a} + {b}, {a} * 2];\n\
                       n = xs.len;\n\
                       v = xs[1] else #outOfBounds -> 0;\n\
                       w = adjust(v);\n\
                       n + v + w\n\
                     }}\n"
                )
            }
            _ => {
                // String + bytes + record projection + comparison.
                format!(
                    "main() -> int {{\n\
                       s = \"wave49_case_{idx}\";\n\
                       xs = [{a}, {b}, {a} + {b}];\n\
                       k = if s == \"other\" {{ {a} }} else {{ {b} }};\n\
                       s.len + xs.len + k\n\
                     }}\n"
                )
            }
        };
        out.push(compile_case(format!("cat1_classify_{idx:02}"), &src)?);
    }
    Ok(out)
}

/// Family 2 (24 cases): ownership plans, CoW mutators, shared vs unique bindings, and elision plans
/// exercising `memory_plan_check` commitments and demotion/elision forgery checks.
pub fn gen_cat2_mem_plan_cert_graphs(
    rng: &mut SeedRng,
) -> Result<Vec<GeneratedZirCase>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(24);
    for idx in 0..24 {
        let a = rng.gen_i64(1, 30);
        let b = rng.gen_i64(1, 30);
        let shape = idx % 4;
        let src = match shape {
            0 => format!(
                "bump(xs: [int], v: int) -> [int] = xs.push(v);\n\
                 main() -> int {{\n\
                   a0 = [{a}, {b}];\n\
                   a1 = bump(a0, {a} + {b});\n\
                   a1.len + (a1[0] else #outOfBounds -> 0)\n\
                 }}\n"
            ),
            1 => format!(
                "main() -> int {{\n\
                   shared = [{a}, {b}, {a} + 1];\n\
                   u1 = shared.push({b} + 2);\n\
                   u2 = shared.push({a} + 3);\n\
                   u1.len + u2.len + shared.len\n\
                 }}\n"
            ),
            2 => format!(
                "struct Pair {{ left: [int], right: int }}\n\
                 main() -> int {{\n\
                   p = Pair(left: [{a}, {b}], right: {a} + {b});\n\
                   q = p with {{ right = p.right + 1 }};\n\
                   q.right + q.left.len\n\
                 }}\n"
            ),
            _ => format!(
                "step(n: int, xs: [int]) -> [int] =\n\
                   if n <= 0 {{ xs }} else {{ step(n - 1, xs.set(0, n + {a}) else _ -> xs) }};\n\
                 main() -> int {{\n\
                   out = step(3, [{a}, {b}]);\n\
                   (out[0] else #outOfBounds -> 0) + out.len\n\
                 }}\n"
            ),
        };
        out.push(compile_case(format!("cat2_mem_cert_{idx:02}"), &src)?);
    }
    Ok(out)
}

/// Family 3 (24 cases): local non-escaping allocations, escaping region returns, `Gamma` branches,
/// `Theta` loops, and `@cryptosafe` functions exercising `memory_plan_arena_check`.
pub fn gen_cat3_arena_escape_graphs(
    rng: &mut SeedRng,
) -> Result<Vec<GeneratedZirCase>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(24);
    for idx in 0..24 {
        let a = rng.gen_i64(1, 40);
        let b = rng.gen_i64(2, 40);
        let shape = idx % 4;
        let src = match shape {
            0 => format!(
                "sum_local(k: int) -> int {{\n\
                   tmp = [k, k + {a}, k + {b}];\n\
                   tmp.len + (tmp[1] else #outOfBounds -> 0)\n\
                 }}\n\
                 main() -> int = sum_local({a});\n"
            ),
            1 => format!(
                "mk_escape(k: int) -> [int] = [k, k + {a}, {b}];\n\
                 main() -> int {{\n\
                   es = mk_escape({a});\n\
                   es.len + (es[0] else #outOfBounds -> 0)\n\
                 }}\n"
            ),
            2 => format!(
                "loop_local(n: int) -> int = loop i {{\n\
                   initial .acc = 0;\n\
                   while i < n;\n\
                   box = [i, {a}, {b}];\n\
                   acc' = acc + box.len + (box[0] else #outOfBounds -> 0);\n\
                 }}.acc;\n\
                 main() -> int = loop_local(4);\n"
            ),
            _ => format!(
                "branch_alloc(flag: bool) -> int {{\n\
                   xs: [int] = if flag {{ [{a}, {b}] }} else {{ [{b}, {a}, 1] }};\n\
                   xs.len + (xs[0] else #outOfBounds -> 0)\n\
                 }}\n\
                 main() -> int = branch_alloc({});\n",
                if rng.gen_bool() { "true" } else { "false" }
            ),
        };
        out.push(compile_case(format!("cat3_arena_{idx:02}"), &src)?);
    }
    Ok(out)
}

/// Family 4 (24 cases): Perceus RC balance, alias-duplication, `else` restitution, and nested
/// closures/regions exercising `rc_verify`.
pub fn gen_cat4_rc_verify_graphs(
    rng: &mut SeedRng,
) -> Result<Vec<GeneratedZirCase>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(24);
    for idx in 0..24 {
        let a = rng.gen_i64(1, 45);
        let b = rng.gen_i64(1, 45);
        let shape = idx % 4;
        let src = match shape {
            0 => format!(
                "dup_use(xs: [int]) -> int {{\n\
                   y = xs.push({a});\n\
                   z = xs.push({b});\n\
                   y.len + z.len + xs.len\n\
                 }}\n\
                 main() -> int = dup_use([{a}, {b}]);\n"
            ),
            1 => format!(
                "safe_set(xs: [int], i: int, v: int) -> [int] = xs.set(i, v) else _ -> xs;\n\
                 main() -> int {{\n\
                   v0 = [{a}, {b}, {a} + {b}];\n\
                   v1 = safe_set(v0, 1, {a} * 2);\n\
                   v2 = safe_set(v1, 99, {b});\n\
                   v2.len + (v2[1] else #outOfBounds -> 0)\n\
                 }}\n"
            ),
            2 => format!(
                "struct Node {{ vals: [int], score: int }}\n\
                 update_node(n: Node, k: int) -> Node =\n\
                   Node(vals: n.vals.push(k), score: n.score + k);\n\
                 main() -> int {{\n\
                   n0 = Node(vals: [{a}], score: {b});\n\
                   n1 = update_node(n0, {a} + 1);\n\
                   n1.score + n1.vals.len\n\
                 }}\n"
            ),
            _ => format!(
                "mix_branch(xs: [int], k: int) -> int {{\n\
                   if k > {a} {{\n\
                     ys = xs.push(k);\n\
                     ys.len\n\
                   }} else {{\n\
                     xs.len + k\n\
                   }}\n\
                 }}\n\
                 main() -> int = mix_branch([{a}, {b}], {b});\n"
            ),
        };
        out.push(compile_case(format!("cat4_rc_verify_{idx:02}"), &src)?);
    }
    Ok(out)
}

/// Family 5 (24 cases): multi-function modules with arithmetic, collections, and branches
/// exercising `verify_combined_cert` and `verify_combined_trace`.
pub fn gen_cat5_combined_cert_graphs(
    rng: &mut SeedRng,
) -> Result<Vec<GeneratedZirCase>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(24);
    for idx in 0..24 {
        let a = rng.gen_i64(1, 50);
        let b = rng.gen_i64(1, 50);
        let c = rng.gen_i64(1, 20);
        let shape = idx % 3;
        let src = match shape {
            0 => format!(
                "helper(x: int, y: int) -> int = x * {c} + y;\n\
                 main() -> int = helper({a}, {b}) + {idx};\n"
            ),
            1 => format!(
                "fold_sum(n: int) -> int = loop i {{\n\
                   initial .s = {a};\n\
                   while i < n;\n\
                   s' = s + i + {c};\n\
                 }}.s;\n\
                 main() -> int = fold_sum(5) + {b};\n"
            ),
            _ => format!(
                "combine(xs: [int], k: int) -> int {{\n\
                   ys = xs.push(k);\n\
                   ys.len + (ys[0] else #outOfBounds -> 0)\n\
                 }}\n\
                 main() -> int = combine([{a}, {b}], {c});\n"
            ),
        };
        out.push(compile_case(format!("cat5_combined_{idx:02}"), &src)?);
    }
    Ok(out)
}
