//! Idiomatic zero-magic sweep, strict `ZedDoc`, 4-way `< 1 MB` stripped AOT ELF parity,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for
//! `zed/selfhost/rt/` Ports/Par/Heartbeat/VFS/TLS.

#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{error::Error, fmt::Debug, fs, hint::black_box, process::Command};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::doc_site::{
    DocSiteConfig, DocWorkspace, extract_doc_module_source, format_doc_issue, verify_doc_workspace,
};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, build_aot, compile_source_with_mode, format_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);
const CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};
const EXACT: &str = "abi_ports.zed cancel_group.zed dag_exec_par_fork.zed vfs.zed \
persist_store.zed replay_merkle.zed fuel.zed stack_guard.zed sync_ref.zed worker_env.zed \
rpc_split.zed frame_stream.zed resource.zed test_aspect.zed test_clock.zed";
const PREFIX: &str = "port_ retained_port par_ heartbeat wavefront tls_ pmu_";
const SUBDIRS: &str = "port_io_retained port_mock_cap par_cancel_dag wavefront_full \
vfs persist_store ffi_arena_rt ffi_isolate_handle";

fn ok<T, E: Debug>(r: Result<T, E>) -> T {
    r.unwrap_or_else(|e| unreachable!("{e:?}"))
}
fn clean(c: &RtContext) {
    assert_eq!(
        (c.heap.live_objects(), c.heap.unique_poison_trips()),
        (0, 0)
    );
}
fn root() -> PathBuf {
    let b = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    b.canonicalize().unwrap_or(b)
}

fn scope_files(r: &Path) -> Res<Vec<PathBuf>> {
    let rt = r.join("zed/selfhost/rt");
    let mut out = Vec::new();
    for e in fs::read_dir(&rt)? {
        let p = e?.path();
        let nm = p.file_name().and_then(|x| x.to_str()).unwrap_or("");
        if p.is_file()
            && nm.ends_with(".zed")
            && (EXACT.split_whitespace().any(|x| x == nm)
                || PREFIX.split_whitespace().any(|x| nm.starts_with(x)))
        {
            out.push(p);
        }
    }
    let mut st: Vec<PathBuf> = SUBDIRS.split_whitespace().map(|s| rt.join(s)).collect();
    while let Some(d) = st.pop() {
        for e in fs::read_dir(&d)? {
            let p = e?.path();
            if p.is_dir() {
                st.push(p);
            } else if p.extension().and_then(|x| x.to_str()) == Some("zed") {
                out.push(p);
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn check_fn_len(rel: &str, lines: &[&str]) -> Res {
    let (mut cur, mut depth): (Option<(&str, usize)>, i32) = (None, 0);
    for (i, line) in lines.iter().enumerate() {
        let (ln, tr) = (i + 1, line.trim());
        let d = line.matches('{').count() as i32 - line.matches('}').count() as i32;
        if let Some((nm, s)) = cur {
            depth += d;
            if depth <= 0 {
                if ln - s + 1 > 80 && !nm.starts_with("test_") {
                    return Err(format!("{rel}:{s}: fn `{nm}` > 80 LOC").into());
                }
                cur = None;
            }
        } else if let Some((nm, _)) = tr
            .strip_prefix("local ")
            .or_else(|| tr.strip_prefix("pub "))
            .unwrap_or(tr)
            .split_once('(')
        {
            let id = !nm.is_empty()
                && nm.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && !matches!(nm, "if" | "while" | "match" | "loop" | "import" | "type");
            if id && tr.contains("->") && d > 0 {
                cur = Some((nm, ln));
                depth = d;
            }
        }
    }
    Ok(())
}

fn check_rc2(rel: &str, src: &str) -> Res {
    let sep = |c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.');
    for (i, raw) in src.lines().enumerate() {
        let code = raw.split("//").next().unwrap_or("");
        if let Some(p) = code.find(".set(")
            && let Some(ep) = code[p..].find("else #outOfBounds -> ")
        {
            let rv = code[..p].trim_end().rsplit(sep).next().unwrap_or("");
            let fb = code[p + ep + 21..]
                .trim_start()
                .split(sep)
                .next()
                .unwrap_or("");
            if !rv.is_empty() && rv == fb {
                return Err(format!("{rel}:{}: RC=2 CoW `{rv}`", i + 1).into());
            }
        }
    }
    Ok(())
}

#[test]
fn t01_hygiene_canonfmt_rc2_and_strict_zeddoc() -> Res {
    let r = root();
    let files = scope_files(&r)?;
    assert!(files.len() >= 215, "got {} files", files.len());
    let cfg = DocSiteConfig {
        syntax_mode: DotAssign,
        strict_links: true,
        ..Default::default()
    };
    let mut mods = Vec::with_capacity(files.len());
    for p in &files {
        let rel = p.strip_prefix(&r)?.display().to_string();
        let src = fs::read_to_string(p)?;
        let ls: Vec<&str> = src.lines().collect();
        assert!(ls.len() <= 500, "OVER_500: {rel} ({})", ls.len());
        for (i, l) in ls.iter().enumerate() {
            assert!(l.chars().count() <= 110, "OVER_110: {rel}:{}", i + 1);
            assert!(
                !l.contains(".filter(") && !l.contains(concat!("/", "home/")),
                "BAD:{rel}:{i}"
            );
        }
        check_fn_len(&rel, &ls)?;
        check_rc2(&rel, &src)?;
        assert_eq!(
            format_source_with_mode(&rel, &src, DotAssign)?.formatted,
            src,
            "Fmt: {rel}"
        );
        let mp = rel
            .trim_start_matches("zed/selfhost/")
            .trim_end_matches(".zed")
            .replace('/', ".");
        mods.push(extract_doc_module_source("rt", &mp, &rel, &src, cfg)?);
    }
    assert!(check_rc2("n.zed", "xs' = xs.set(0, 1) else #outOfBounds -> xs;").is_err());
    let mut big = vec!["f(x: int) -> int {"];
    big.extend(std::iter::repeat_n("  y = x;", 82));
    big.push("}");
    assert!(check_fn_len("n.zed", &big).is_err());
    let rep = verify_doc_workspace(&DocWorkspace::from_modules(mods), DotAssign)?;
    if !rep.errors.is_empty() {
        let es: Vec<String> = rep.errors.iter().map(format_doc_issue).collect();
        return Err(format!("Strict ZedDoc ({}):\n{}", es.len(), es.join("\n")).into());
    }
    eprintln!(
        "[rt_ports_par_hygiene] PASS: {} files, items={} links={}",
        files.len(),
        rep.items,
        rep.links_checked
    );
    Ok(())
}

fn link_driver(tag: &str, src: &str) -> Res<String> {
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp = root()
        .join("zed/selfhost")
        .join(format!("_audit_pp_{tag}_{}_{id}.zed", std::process::id()));
    fs::write(&tmp, src)?;
    let ws = load_workspace_from_file(
        &tmp,
        &PackageConfig {
            syntax_mode: DotAssign,
            ..Default::default()
        },
    );
    let _ = fs::remove_file(&tmp);
    let ws = ws?;
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

fn build_jit(tag: &str, src: &str, names: &[&str]) -> Res<(CompiledUnit, JitModule, Vec<FuncId>)> {
    let u = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(
        !u.has_errors() && u.diagnostics.warning_count() == 0,
        "{tag}: {}",
        u.render_diagnostics(DiagFormat::Plain)
    );
    let res = u.residual().ok_or("no residual")?;
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = u
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing `{nm}`"))?;
        let fid = res
            .residual_module
            .funcs
            .iter_enumerated()
            .find_map(|(i, f)| (f.name == sym).then_some(i));
        fids.push(fid.ok_or_else(|| format!("missing `{nm}`"))?);
    }
    let cfg = JitConfig {
        atoms: u.atoms,
        opt_level: OptLevel::Speed,
        ..Default::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((u, jit, fids))
}

fn call_rel(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = ok(jit.call_func_owned(fid, ctx, args));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn verify_4way(tag: &str, entry: &str, exp: i64) -> Res {
    let src = link_driver(tag, entry)?;
    let fnm = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fnm, &src, &OracleConfig::default(), DotAssign)?;
    let want = format!("int:{exp}");
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [&want; 4]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (u, jit, fids) = build_jit(&fnm, &src, &["main"])?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(fids[0], &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(exp));
    ctx.heap.release(out)?;
    clean(&ctx);
    let id = SEQ.fetch_add(1, Ordering::Relaxed);
    let ep = std::env::temp_dir().join(format!("zed_pp_{tag}_{}_{id}.elf", std::process::id()));
    let mut bcfg = BuildConfig::new(&ep);
    bcfg.strip = true;
    let built = build_aot(&u, &bcfg)?;
    let elf = fs::read(&built.binary.path)?;
    assert_eq!(
        check_standalone_elf(
            &elf,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES)
        )?
        .debug_bytes,
        0
    );
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == want);
    eprintln!(
        "[rt_ports_par_4way] {tag}: PASS ({want}), stripped_elf={} B, live=0, poison=0",
        elf.len()
    );
    Ok(())
}

#[test]
fn t02_four_way_stripped_elf_parity_heartbeat_policy_merkle_vfs() -> Res {
    const CASES: &[(&str, &str, i64)] = &[
        (
            "heartbeat_deque_4way",
            "import rt.heartbeat.{canonical_tree_split};\nimport rt.heartbeat_deque.{RawWorkDeque, raw_work_deque_new, raw_work_deque_pop, raw_work_deque_push};\nmain() -> int = match raw_work_deque_new(8, 256) { (dq0 is RawWorkDeque) -> { dq1 = loop i { initial .d = dq0; while i < 16; d' = raw_work_deque_push(d, i + 1) else _ -> d; }.d; st = loop i { initial .d = dq1; initial .sum = 0; while i < 16; (d2, v) = raw_work_deque_pop(d); d' = d2; sum' = match v { #none -> sum, (x is int) -> sum + x }; }; st.sum + canonical_tree_split(16) }, _ -> -1 };",
            144,
        ),
        (
            "port_policy_4way",
            "import rt.port_policy.{deadline_at_ns, deadline_remaining_ns, manual_clock_advance_ns, manual_clock_new, policy_splitmix64};\nmain() -> int { c1 = manual_clock_advance_ns(manual_clock_new(100), 35);\nrem = deadline_remaining_ns(deadline_at_ns(200), c1.monotonic_ns);\nrem + if policy_splitmix64(42) != 0 then 1 else 0 }",
            66,
        ),
        (
            "replay_merkle_4way",
            "import rt.replay_merkle.{compute_replay_genesis, compute_replay_merkle_root};\nmain() -> int { key = loop i { initial .out: [int] = []; while i < 32; out' = out.push(i); }.out;\ng = compute_replay_genesis(true, 1234, key); root = compute_replay_merkle_root([g, g, g, g], key);\nif g.len == 32 && root.len == 32 then 1 else 0 }",
            1,
        ),
        (
            "vfs_path_budget_4way",
            "import rt.vfs.{normalize_vfs_path_bytes, vfs_budget_charge, vfs_budget_new};\nmain() -> int { norm = normalize_vfs_path_bytes([97, 47, 98, 47, 46, 47, 99, 46, 116, 120, 116]) else _ -> [];\nb1 = vfs_budget_charge(vfs_budget_new(1024, 8), 256) else _ -> vfs_budget_new(0, 0);\nnorm.len + if b1.used_bytes == 256 then 100 else 0 }",
            109,
        ),
    ];
    for &(tag, src, exp) in CASES {
        verify_4way(tag, src, exp)?;
    }
    Ok(())
}

fn assert_pmu(rep: &ScalingReport, min_r: f64, be: BytesExpectation) -> Res {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[rt_ports_par_pmu] {} {:?} work={:.2}x bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: min_r })?;
    rep.assert_bytes(be)?;
    assert!(
        rep.work_ratio <= CAP,
        "{} work={:.2}x > {CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    Ok(())
}

#[test]
fn t03_pmu_heartbeat_and_port_policy() -> Res {
    let s1 = link_driver(
        "pmu_hb",
        "import rt.heartbeat_deque.{RawWorkDeque, raw_work_deque_new, raw_work_deque_pop, raw_work_deque_push};\nmk_dq(cap: int) -> RawWorkDeque = raw_work_deque_new(cap, 65536) else _ -> RawWorkDeque(top: 0, bottom: 0, active_idx: 0, max_cap: 0, buffers: []);\nbench_hb(dq0: RawWorkDeque, n: int) -> int { dq1 = loop i { initial .d = dq0; while i < n; d' = raw_work_deque_push(d, i + 1) else _ -> RawWorkDeque(top: 0, bottom: 0, active_idx: 0, max_cap: 0, buffers: []); }.d; loop i { initial .d = dq1; initial .acc = 0; while i < n; (d2, v) = raw_work_deque_pop(d); d' = d2; acc' = match v { #none -> acc, (x is int) -> acc + x }; }.acc }\nmain() -> int = bench_hb(mk_dq(32), 16);",
    )?;
    let (_, hj, hf) = build_jit("pmu_hb", &s1, &["mk_dq", "bench_hb"])?;
    let r1 = check_scaling_fresh(
        "rt_heartbeat_deque_256_to_2048",
        256,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let dq = ok(hj.call_func_owned(hf[0], &mut c, &[&OwnedWord::int(4096)]));
            (c, dq, OwnedWord::int(n as i64))
        },
        |(mut c, dq, a)| {
            let t = call_rel(&hj, hf[1], &mut c, &[&dq, &a]);
            assert!(c.heap.release(dq).is_ok());
            clean(&c);
            t
        },
    )?;
    assert_pmu(&r1, 4.0, BytesExpectation::MustAllocate)?;

    let s2 = link_driver(
        "pmu_pp",
        "import rt.port_policy.{policy_splitmix64};\nbench_mix(n: int) -> int = loop i { initial .acc = 1; while i < n; acc' = policy_splitmix64(acc + i); }.acc;\nmain() -> int = bench_mix(8);",
    )?;
    let (_, pj, pf) = build_jit("pmu_pp", &s2, &["bench_mix"])?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r2 = check_scaling(
        "rt_port_policy_splitmix_512_to_4096",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |a| call_rel(&pj, pf[0], &mut ctx, &[a]),
    )?;
    clean(&ctx);
    assert_pmu(&r2, 4.0, BytesExpectation::MustAllocate)
}

#[test]
fn t04_pmu_replay_merkle_and_vfs() -> Res {
    let s1 = link_driver(
        "pmu_rm",
        "import rt.replay_merkle.{compute_replay_genesis, compute_replay_merkle_root};\nmk_k() -> [int] = loop i { initial .out: [int] = []; while i < 32; out' = out.push(i); }.out;\nmk_ls(n: int) -> [[int]] { g = compute_replay_genesis(true, 99, mk_k()); loop i { initial .ls: [[int]] = []; while i < n; ls' = ls.push(g); }.ls }\nbench_rm(leaves: [[int]], key: [int]) -> int = compute_replay_merkle_root(leaves, key).len;\nmain() -> int = 0;",
    )?;
    let (_, rj, rf) = build_jit("pmu_rm", &s1, &["mk_ls", "mk_k", "bench_rm"])?;
    let r1 = check_scaling_fresh(
        "rt_replay_merkle_root_16_to_128",
        16,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let ls = ok(rj.call_func_owned(rf[0], &mut c, &[&OwnedWord::int(n as i64)]));
            let k = ok(rj.call_func_owned(rf[1], &mut c, &[]));
            (c, ls, k)
        },
        |(mut c, ls, k)| {
            let t = call_rel(&rj, rf[2], &mut c, &[&ls, &k]);
            assert!(c.heap.release(ls).is_ok() && c.heap.release(k).is_ok());
            clean(&c);
            t
        },
    )?;
    assert_pmu(&r1, 4.0, BytesExpectation::MustAllocate)?;

    let s2 = link_driver(
        "pmu_vfs",
        "import rt.vfs.{normalize_vfs_path_bytes};\nmk_p(n: int) -> [int] = loop i { initial .b: [int] = []; while i < n; b2 = if i > 0 then b.push(47) else b; b' = b2.push(97 + (i mod 26)); }.b;\nbench_vfs(raw: [int]) -> int = match normalize_vfs_path_bytes(raw) { (o is [int]) -> o.len, _ -> -1 };\nmain() -> int = bench_vfs([97, 47, 98]);",
    )?;
    let (_, vj, vf) = build_jit("pmu_vfs", &s2, &["mk_p", "bench_vfs"])?;
    let r2 = check_scaling_fresh(
        "rt_vfs_normalize_path_64_to_512",
        64,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let raw = ok(vj.call_func_owned(vf[0], &mut c, &[&OwnedWord::int(n as i64)]));
            (c, raw)
        },
        |(mut c, raw)| {
            let t = call_rel(&vj, vf[1], &mut c, &[&raw]);
            assert!(c.heap.release(raw).is_ok());
            clean(&c);
            t
        },
    )?;
    assert_pmu(&r2, 4.0, BytesExpectation::MustAllocate)
}

#[test]
fn t05_pmu_negative_controls() -> Res {
    let nq = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let na = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| black_box(vec![1u8; n].len() as u64),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
