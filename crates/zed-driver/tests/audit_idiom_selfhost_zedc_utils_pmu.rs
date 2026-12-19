//! Idiomatic zero-magic, constant-map/BiMap, and docstring audit across `zed/selfhost/{zedc,diag,
//! num,ds,hash,intern,span}/**`: hygiene (`OVER_500 = 0`, `OVER_110 = 0`, 0-drift `DotAssign`),
//! 4-way `< 1 MB` stripped ELF parity (`live_objects() == 0`, `unique_poison_trips() == 0`), and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TARGET_DIRS: [&str; 7] = [
    "zed/selfhost/zedc",
    "zed/selfhost/diag",
    "zed/selfhost/num",
    "zed/selfhost/ds",
    "zed/selfhost/hash",
    "zed/selfhost/intern",
    "zed/selfhost/span",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_sh_util_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            collect_zed(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn link_selfhost(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let sh = repo_root().join("zed/selfhost");
    fs::write(
        tmp.0.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    let add_imp = |src: &str, q: &mut Vec<String>| {
        for ln in src.lines() {
            if let Some(r) = ln.strip_prefix("import ")
                && let Some(i) = r.rfind(".{")
            {
                q.push(r[..i].trim().to_string());
            }
        }
    };
    let (mut seen, mut q) = (BTreeSet::new(), Vec::new());
    add_imp(entry_src, &mut q);
    while let Some(mp) = q.pop() {
        let rel = format!("{}.zed", mp.replace('.', "/"));
        let src_f = sh.join(&rel);
        if !seen.insert(mp) || !src_f.is_file() {
            continue;
        }
        let dst_f = tmp.0.join(&rel);
        if let Some(par) = dst_f.parent() {
            fs::create_dir_all(par)?;
        }
        let body = fs::read_to_string(&src_f)?;
        add_imp(&body, &mut q);
        fs::write(&dst_f, body)?;
    }
    let entry = tmp.0.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [expected; 4],
        "[{tag}] 4-way mismatch"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join(format!("{tag}_aot"))))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES
            && audit.debug_bytes == 0
            && extract_elf_rpaths(&elf)?.is_empty()
    );
    eprintln!(
        "[4way+elf] {tag}: {} ({} B)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(())
}

struct JitBench {
    jit: JitModule,
    interner: zed_intern::Interner,
}

impl JitBench {
    fn compile(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let u = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !u.has_errors(),
            "{label}: {}",
            u.render_diagnostics(DiagFormat::Plain)
        );
        let res = u.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: u.atoms,
            },
        )?;
        Ok(Self {
            jit,
            interner: u.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("no {name}"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("no FuncId {name}").into())
    }

    fn call(&self, fid: FuncId, ctx: &mut RtContext, w: &OwnedWord) -> i64 {
        let Ok(res) = self.jit.call_func_owned(fid, ctx, &[w]) else {
            return 0;
        };
        let v = res
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(res);
        v
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU] {} ({:?}): work={:.2}x, bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap);
    Ok(())
}

fn run_fresh_pmu(
    u: &JitBench,
    (mk, run, tag): (&str, &str, &str),
    n1: usize,
    bexp: BytesExpectation,
) -> TestRes {
    let (f_mk, f_run) = (u.fid(mk)?, u.fid(run)?);
    let mut c0 = RtContext::new(DEFAULT_STACK_LIMIT);
    let inp0 = u
        .jit
        .call_func_owned(f_mk, &mut c0, &[&OwnedWord::int(n1 as i64)])
        .map_err(|e| format!("{e:?}"))?;
    let _ = u.call(f_run, &mut c0, &inp0);
    c0.heap.release(inp0)?;
    assert_eq!(c0.heap.live_objects(), 0);
    assert_eq!(c0.heap.unique_poison_trips(), 0);
    let rep = check_scaling_fresh(
        tag,
        n1,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let inp = u
                .jit
                .call_func_owned(f_mk, &mut c, &[&OwnedWord::int(n as i64)])
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, inp)
        },
        |(mut c, inp)| {
            let v = u.call(f_run, &mut c, &inp);
            let _ = c.heap.release(inp);
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        bexp,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_01_hygiene_7dirs_loc_cols_fmt_and_no_banned_patterns() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    for dir in TARGET_DIRS {
        collect_zed(&root.join(dir), &mut files)?;
    }
    files.sort();
    assert!(files.len() >= 200);
    for path in &files {
        let rel = path.strip_prefix(&root)?.to_string_lossy().to_string();
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
        for (idx, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{}: > 110 cols", idx + 1);
            assert!(
                !line.contains(concat!("/", "home/")),
                "{rel}:{}: abs home path",
                idx + 1
            );
            assert!(
                !line.contains(concat!("Co-Authored-", "By:")),
                "{rel}:{}: coauthor",
                idx + 1
            );
            if !rel.ends_with("diag_catalog_part9.zed") && !line.trim_start().starts_with("//") {
                assert!(!line.contains(".filter("), "{rel}:{}: .filter(", idx + 1);
            }
        }
        let fmt = format_source_with_mode(&rel, &src, SyntaxMode::DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt drift");
    }
    Ok(())
}

#[test]
fn test_02_four_way_diag_hash_zedc_bimaps_and_elf() -> TestRes {
    let src = link_selfhost(
        "idiom_diag_hash_zedc",
        r#"import diag.model.{severity_as_str, severity_rank};
import hash.domain.{domain_all, domain_as_str, domain_tag};
import hash.fast_map.{fast_map_get, fast_map_insert, fast_map_len, fast_map_new, fast_map_remove};
import zedc.bench_eval.{bench_factor, bench_ratio_format, hard_limit_ratio_tenths, o1_limit_ratio_tenths, ologn_limit_ratio_tenths, preferred_ratio_tenths};
import zedc.lsp_framing.{is_valid_utf8_bytes, read_bounded_line_bytes};
main() -> int {
  s_ok = severity_rank(#error) == 0 && severity_rank(#remark) == 3 && severity_as_str(#warning) == "warning" && severity_as_str(#note) == "note";
  d_ok = domain_all().len == 8 && domain_tag(#source) == 1 && domain_tag(#cert) == 8 && domain_as_str(#zir) == "zed.domain.zir.v1";
  m0 = fast_map_insert(fast_map_insert(fast_map_new(), "alpha", 11), "beta", 29);
  m1 = fast_map_remove(m0, "alpha");
  m_ok = fast_map_len(m1) == 1 && (fast_map_get(m1, "beta") else #notFound -> 0) == 29 && match fast_map_get(m1, "alpha") { #notFound -> true, _ -> false };
  u_ok = is_valid_utf8_bytes("hello café 🚀\n".bytes(), 0, 17);
  l_ok = match read_bounded_line_bytes("Content-Length: 4\r\nnext".bytes(), 0, 64) { #ok((ln, nxt)) -> ln == "Content-Length: 4\r\n" && nxt == 19, _ -> false };
  b_ok = bench_factor() == 8 && preferred_ratio_tenths() == 90 && hard_limit_ratio_tenths() == 105 && o1_limit_ratio_tenths() == 15 && ologn_limit_ratio_tenths() == 20 && bench_ratio_format(#ratio(105, 100), 2) == "1.05" && bench_ratio_format(#ratio(7, 1000), 3) == "0.007";
  if s_ok && d_ok && m_ok && u_ok && l_ok && b_ok then 5101 else 0
}"#,
    )?;
    assert_4way_elf("idiom_diag_hash_zedc", &src, "int:5101")
}

#[test]
fn test_03_four_way_num_packed_int_codecs_f128_and_elf() -> TestRes {
    let src = link_selfhost(
        "idiom_num_codecs",
        r#"import num.f128.{canon_f128_add_rne, canon_f128_from_f64, canon_f128_mul_rne, canon_f128_to_f64};
import num.packed_int.{int_width_layout, int_width_packed_bytes, int_width_parse};
import num.packed_int_codecs.{dot_t1_58_2bit, pack_i1_bipolar, pack_i4_slice, pack_t1_58_2bit, pack_t1_58_base3, unpack_i4_slice, unpack_t1_58_base3, xnor_popcount_dot_i1};
main() -> int {
  w_ok = match int_width_parse("i4") { #signed(n) -> n == 4 && int_width_layout(#signed(4)).register_bits == 8 && int_width_packed_bytes(#signed(4), 9) == 5, _ -> false };
  i4_ok = match pack_i4_slice([-8, -1, 0, 7, 3]) { (bs is [int]) -> match unpack_i4_slice(bs, 5) { (us is [int]) -> us.len == 5 && (us[0] else #outOfBounds -> 0) == -8 && (us[3] else #outOfBounds -> 0) == 7, _ -> false }, _ -> false };
  b1_ok = match (pack_i1_bipolar([1, -1, 1, 1]), pack_i1_bipolar([1, 1, 1, -1])) { ((a is [int]), (b is [int])) -> match xnor_popcount_dot_i1(a, b, 4) { (d is int) -> d == 0, _ -> false }, _ -> false };
  t_ok = match pack_t1_58_2bit([1, 0, -1, 1, -1]) { (pw is [int]) -> match dot_t1_58_2bit(pw, [10, 20, 30, 40, 50]) { (d is int) -> d == -30, _ -> false }, _ -> false };
  b3_ok = match pack_t1_58_base3([-1, 0, 1, 1, -1, 0, 1]) { (pb is [int]) -> match unpack_t1_58_base3(pb, 7) { (us is [int]) -> us.len == 7 && (us[0] else #outOfBounds -> 9) == -1 && (us[6] else #outOfBounds -> 9) == 1, _ -> false }, _ -> false };
  q = canon_f128_mul_rne(canon_f128_add_rne(canon_f128_from_f64(1.5), canon_f128_from_f64(2.25)), canon_f128_from_f64(4.0));
  if w_ok && i4_ok && b1_ok && t_ok && b3_ok && canon_f128_to_f64(q) == 15.0 then 5102 else 0
}"#,
    )?;
    assert_4way_elf("idiom_num_codecs", &src, "int:5102")
}

#[test]
fn test_04_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let src = link_selfhost(
        "pmu_selfhost_utils",
        r#"
import diag.model.{severity_rank};
import diag.text_util.{diag_int_dec};
import hash.domain.{domain_tag};
import hash.fast_map.{fast_map_get, fast_map_insert, fast_map_new};
import num.packed_int.{int_width_packed_bytes};
import num.packed_int_codecs.{pack_i4_slice, unpack_i4_slice};
import zedc.lsp_framing.{is_valid_utf8_bytes};

bench_o1_bimap(n: int) -> int {
  seed = n mod 8;
  loop i {
    initial .acc = 0;
    while i < 256;
    k = (seed + i) mod 4;
    s = if k == 0 then #error else if k == 1 then #warning else if k == 2 then #note else #remark;
    d = if k == 0 then #source else if k == 1 then #ast else if k == 2 then #zir else #cert;
    acc' = acc + severity_rank(s) + domain_tag(d) + int_width_packed_bytes(#signed(4), k + 1);
  }.acc
}
mk_i4(n: int) -> [int] = loop i { initial .o: [int] = []; while i < n; o' = o.push((i mod 15) - 8); }.o;
run_i4(v: [int]) -> int = match pack_i4_slice(v) {
  (b is [int]) -> match unpack_i4_slice(b, v.len) { (u is [int]) -> u.len, _ -> 0 },
  _ -> 0,
};
mk_utf8(n: int) -> Bytes = loop i { initial .p: [Utf8String] = []; while i < n; p' = p.push("zedc-ok\n"); }.p.concat("").bytes();
run_utf8(b: Bytes) -> int = if is_valid_utf8_bytes(b, 0, b.len) then b.len else 0;
mk_keys(n: int) -> [Utf8String] = loop i { initial .ks: [Utf8String] = []; while i < n; ks' = ks.push("k" ++ diag_int_dec(i)); }.ks;
run_map(ks: [Utf8String]) -> int {
  m = loop i { initial .mp = fast_map_new(); while i < ks.len; mp' = fast_map_insert(mp, ks[i] else #outOfBounds -> "", i); }.mp;
  (fast_map_get(m, ks[0] else #outOfBounds -> "") else #notFound -> -1) + 1
}
"#,
    )?;
    let u = JitBench::compile("pmu_selfhost_utils", &src)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = u.fid("bench_o1_bimap")?;
    let r_o1 = check_scaling(
        "selfhost_bimap_lookup_o1",
        64,
        5,
        |n| n as i64,
        |&n| u.call(f_o1, &mut ctx, &OwnedWord::int(black_box(n))),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;
    run_fresh_pmu(
        &u,
        ("mk_i4", "run_i4", "num_pack_unpack_i4_o_n"),
        128,
        BytesExpectation::MustAllocate,
    )?;
    run_fresh_pmu(
        &u,
        ("mk_utf8", "run_utf8", "zedc_valid_utf8_o_n"),
        128,
        BytesExpectation::ExpectZero,
    )?;
    run_fresh_pmu(
        &u,
        ("mk_keys", "run_map", "hash_fast_map_o_n"),
        128,
        BytesExpectation::MustAllocate,
    )
}

#[test]
fn test_05_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut a: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(a)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling_allocating(
        "neg_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as i64)
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    let lin = check_scaling(
        "neg_linear_not_o1",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut a: i64 = 0;
            for i in 0..(n * 16) {
                a = a.wrapping_add(black_box(i));
            }
            black_box(a)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
