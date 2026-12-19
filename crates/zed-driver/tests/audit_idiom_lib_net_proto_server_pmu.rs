//! Idiomatic zero-magic audit for
//! `zed/lib/net/{grpc,http2_helpers,http_arena,http_arena_endpoints,http_types,protobuf,rev_bytes_writer,server,server_conn,server_proto,server_shard,tcp_ip_stack,tls13,websocket,wire_bytes_codecs}.zed`:
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! zero live heap objects under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU `1x -> 8x` scaling
//! (`MustAllocate` via `check_scaling_fresh`, `ExpectZero` `O(1)` & `O(n)`, and fail-closed negative
//! controls `WorkLimitExceeded` / `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode;
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_zed_dir(src: &Path, dst: &Path) -> Result<(), Box<dyn Error>> {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let p = ent.path();
        if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, dst.join(ent.file_name()))?;
        }
    }
    Ok(())
}

fn link_net_driver(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_idiom_net_ps_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    let lib_src = repo_root().join("zed/lib");
    fs::create_dir_all(&dir)?;
    fs::copy(lib_src.join("zed.manifest"), dir.join("zed.manifest"))?;
    fs::copy(lib_src.join("net.zed"), dir.join("net.zed"))?;
    copy_zed_dir(&lib_src.join("net"), &dir.join("net"))?;
    if lib_src.join("crypto.zed").exists() {
        fs::copy(lib_src.join("crypto.zed"), dir.join("crypto.zed"))?;
        copy_zed_dir(&lib_src.join("crypto"), &dir.join("crypto"))?;
    }
    let entry = dir.join("_driver.zed");
    fs::write(&entry, entry_src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(!ws.has_errors(), "{tag}: {:?}", ws.diagnostics);
    Ok(link_workspace_to_source(&ws))
}

struct CompiledMod {
    jit: JitModule,
    fids: Vec<(String, FuncId)>,
}

impl CompiledMod {
    fn compile_file(rel_from_repo: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let p = repo_root().join(rel_from_repo);
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{rel_from_repo}: {:?}", ws.diagnostics);
        Self::compile_source(rel_from_repo, &link_workspace_to_source(&ws), names)
    }

    fn compile_driver(tag: &str, entry_src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let src = link_net_driver(tag, entry_src)?;
        Self::compile_source(tag, &src, names)
    }

    fn compile_source(label: &str, src: &str, names: &[&str]) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(label, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            unit.staged.parsed.errors,
            unit.staged.resolved.errors
        );
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let mut fids = Vec::with_capacity(names.len());
        for &nm in names {
            let sym = unit
                .interner
                .get(nm)
                .ok_or_else(|| format!("missing `{nm}`"))?;
            let fid = res
                .residual_module
                .funcs
                .iter_enumerated()
                .find_map(|(id, f)| (f.name == sym).then_some(id))
                .ok_or_else(|| format!("missing residual func `{nm}`"))?;
            fids.push((nm.to_string(), fid));
        }
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, fids })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        self.fids
            .iter()
            .find_map(|(n, id)| (n == name).then_some(*id))
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn call_and_release(jit: &JitModule, fid: FuncId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit
        .call_func_owned(fid, ctx, args)
        .unwrap_or_else(|e| unreachable!("JIT call failed: {e:?}"));
    let tag = out.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload());
    assert!(ctx.heap.release(out).is_ok());
    black_box(tag)
}

fn run_4way_src(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: aot_size={} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    assert!(rep.max_check_executions <= 1);
    Ok(())
}

fn run_4way_driver(tag: &str, entry_src: &str, want: &str) -> TestRes {
    let src = link_net_driver(tag, entry_src)?;
    run_4way_src(tag, &src, want)
}

#[test]
fn audit_4way_idiom_proto_grpc_h2_wire_tcp_tls() -> TestRes {
    run_4way_driver(
        "idiom_proto_grpc_h2_types_4way",
        r#"
import net.grpc.{
  GrpcFrameOut,
  grpc_decode_frame,
  grpc_encode_frame,
  grpc_validate_headers,
};
import net.http2_helpers.{h2_encode_raw_frame, h2_validate_frame_meta};
import net.http_types.{
  HttpHeader,
  http_crc32,
  http_hex_val,
  http_is_tchar,
  http_lower_byte,
  http_status_reason,
  http_str_bytes,
};
import net.protobuf.{proto_make_tag, proto_self_check};
main() -> int {
  ok_pb = if proto_self_check() == 11 then 1 else 0;
  ok_res = match proto_make_tag(19001, 0) { #protoInvalidTag -> 1, _ -> 0 };
  gf = grpc_encode_frame(false, [1, 2, 3], 64) else _ -> [];
  ok_gr = match grpc_decode_frame(gf, 0, 64) {
    GrpcFrameOut(msg:, next_off:) -> if msg.payload.len == 3 && next_off == 8 then 1 else 0,
    _ -> 0,
  };
  hdrs = [
    HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("POST")),
    HttpHeader(name: http_str_bytes("content-type"), value: http_str_bytes("application/grpc+proto")),
    HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/ArenaService/Echo")),
  ];
  ok_gh = match grpc_validate_headers(hdrs) { (#grpcInvalidArgument | #grpcUnimplemented) -> 0, _ -> 1 };
  h2f = h2_encode_raw_frame(0, 1, 1, [9, 8], 16384) else _ -> [];
  ok_h2 = match h2_validate_frame_meta(0, 1, 1, 2) { #ok -> if h2f.len == 11 then 1 else 0, _ -> 0 };
  ok_ht = if http_is_tchar(65) && http_lower_byte(65) == 97 && http_hex_val(70) == 15
    && http_status_reason(200) == "OK" && http_crc32(http_str_bytes("123456789")) == 3421780262 then 1 else 0;
  ok_pb + ok_res * 2 + ok_gr * 4 + ok_gh * 8 + ok_h2 * 16 + ok_ht * 32
}
"#,
        "int:63",
    )?;

    run_4way_driver(
        "idiom_rev_wire_tcp_tls_4way",
        r#"
import net.rev_bytes_writer.{rev_writer_self_check};
import net.tcp_ip_stack.{TCP_ACK, TCP_FIN, TCP_PSH, TCP_RST, TCP_SYN, run_daytime_exchange};
import net.tls13.{tls_self_check};
import net.wire_bytes_codecs.{wire_bytes_codecs_self_check};
main() -> int {
  ok_rw = if rev_writer_self_check() == 42 && wire_bytes_codecs_self_check() == 42 then 1 else 0;
  ex = run_daytime_exchange();
  ok_tcp = if ex[0] == bitOr(TCP_ACK, TCP_SYN)
    && ex[1] == bitOr(bitOr(TCP_ACK, TCP_PSH), TCP_FIN)
    && ex[2] == TCP_ACK
    && ex[3] == bitOr(TCP_ACK, TCP_RST)
    && ex[5] then 1 else 0;
  ok_tls = if tls_self_check() == 11 then 1 else 0;
  ok_rw + ok_tcp * 2 + ok_tls * 4
}
"#,
        "int:7",
    )
}

#[test]
fn audit_4way_idiom_ws_arena_and_server() -> TestRes {
    run_4way_driver(
        "idiom_ws_4way",
        r#"
import net.http_types.{http_str_bytes};
import net.websocket.{WS_TEXT, WsDecodeOut, ws_accept_key, ws_decode_frame, ws_encode_frame};
main() -> int {
  acc = ws_accept_key(http_str_bytes("dGhlIHNhbXBsZSBub25jZQ=="));
  wf = ws_encode_frame(true, WS_TEXT, true, [1, 2, 3, 4], http_str_bytes("hi")) else _ -> [];
  match ws_decode_frame(wf, 0, true, 128) {
    WsDecodeOut(frame:, next_off:) -> if acc.len == 28 && frame.payload.len == 2 && next_off == wf.len then 1 else 0,
    _ -> 0,
  }
}
"#,
        "int:1",
    )?;
    run_4way_driver(
        "idiom_arena_endpoints_4way",
        r#"
import net.http_arena_endpoints.{arena_db_new, arena_router, arena_static_files};
import net.http_types.{http_str_bytes};
import net.router.{RouteMatch, router_match};
main() -> int {
  r = arena_router();
  db = arena_db_new(8);
  st = arena_static_files();
  match router_match(r, 0, http_str_bytes("/baseline11")) {
    RouteMatch(handler_id:) -> if handler_id >= 0 && db.rows.len == 8 && st.len > 0 then 2 else 0,
    _ -> 0,
  }
}
"#,
        "int:2",
    )?;
    run_4way_driver(
        "idiom_server_4way",
        r#"
import net.router.{Router, router_add};
import net.server.{server_accept, server_close, server_drain_write, server_new, server_tick};
import net.server_conn.{server_config_default};
main() -> int {
  s0 = server_new(server_config_default(), router_add(Router(), 0, "/ping", 7), []);
  s1 = server_accept(s0, 1, 100);
  s2 = server_drain_write(s1.server, 1, 1024);
  s3 = server_tick(s2.server, 200);
  s4 = server_close(s3.server, 1);
  if s1.status == #ok && s2.status == #ok && s4.status == #closed && s4.server.total_open_conns == 0 then 4 else 0
}
"#,
        "int:4",
    )
}

#[test]
fn audit_idiom_lib_net_proto_server_pmu_linear() -> TestRes {
    // 1. O(n) MustAllocate: zed/lib/net/protobuf.zed proto_bench_scan_linear (256 -> 2048 fields)
    let pb_mod =
        CompiledMod::compile_file("zed/lib/net/protobuf.zed", &["proto_bench_scan_linear"])?;
    let fid_pb = pb_mod.fid("proto_bench_scan_linear")?;
    let rep_pb = check_scaling_fresh(
        "idiom_proto_bench_scan_linear_256_to_2048",
        256,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&pb_mod.jit, fid_pb, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_pb.metric, WorkMetric::RetiredInstructions));
    rep_pb.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_pb.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_pb.work_ratio <= LINEAR_CAP,
        "proto_bench_scan_linear work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_pb.work_ratio
    );

    // 2. O(n) MustAllocate: zed/lib/net/wire_bytes_codecs.zed wire_bytes_bench_roundtrip_linear
    let wb_mod = CompiledMod::compile_file(
        "zed/lib/net/wire_bytes_codecs.zed",
        &["wire_bytes_bench_roundtrip_linear"],
    )?;
    let fid_wb = wb_mod.fid("wire_bytes_bench_roundtrip_linear")?;
    let rep_wb = check_scaling_fresh(
        "idiom_wire_bytes_roundtrip_128_to_1024",
        128,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let tag = call_and_release(&wb_mod.jit, fid_wb, &mut ctx, &[&arg]);
            assert_eq!(
                (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
                (0, 0)
            );
            tag
        },
    )?;
    assert!(matches!(rep_wb.metric, WorkMetric::RetiredInstructions));
    rep_wb.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_wb.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep_wb.work_ratio <= LINEAR_CAP,
        "wire_bytes_bench_roundtrip_linear work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_wb.work_ratio
    );
    Ok(())
}

#[test]
fn audit_idiom_lib_net_proto_server_pmu_zero_alloc_and_neg_controls() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 3. O(1) ExpectZero: zed/lib/net/http_types.zed http_parse_uint_span on 3-byte prefix
    let ht_mod = CompiledMod::compile_driver(
        "idiom_http_types_o1",
        r#"
import net.http_types.{http_parse_uint_span};
bench_uint_o1(buf: [int]) -> int = http_parse_uint_span(buf, 0, 3) else #badRequest -> -1;
main() -> int = bench_uint_o1([49, 50, 51]);
"#,
        &["bench_uint_o1"],
    )?;
    let fid_ht = ht_mod.fid("bench_uint_o1")?;
    let b_sm = alloc_bytes(&mut ctx, &[b'7'; 64])?;
    let b_lg = alloc_bytes(&mut ctx, &[b'7'; 512])?;
    let rep_o1 = check_scaling(
        "idiom_http_parse_uint_span_o1_zero_alloc",
        64,
        3,
        |n| n == 64,
        |&is_sm| {
            let arg = if is_sm { &b_sm } else { &b_lg };
            let mut acc = 0u64;
            for _ in 0..256 {
                acc ^= call_and_release(&ht_mod.jit, fid_ht, &mut ctx, &[arg]);
            }
            black_box(acc)
        },
    )?;
    ctx.heap.release(b_sm)?;
    ctx.heap.release(b_lg)?;
    assert!(matches!(rep_o1.metric, WorkMetric::RetiredInstructions));
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. O(n) ExpectZero: zed/lib/net/rev_bytes_writer.zed rev_bench_small_zero_alloc (128 -> 1024)
    let rv_mod = CompiledMod::compile_file(
        "zed/lib/net/rev_bytes_writer.zed",
        &["rev_bench_small_zero_alloc"],
    )?;
    let fid_rv = rv_mod.fid("rev_bench_small_zero_alloc")?;
    let rep_rv = check_scaling(
        "idiom_rev_bench_small_zero_alloc_128_to_1024",
        128,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| call_and_release(&rv_mod.jit, fid_rv, &mut ctx, &[arg]),
    )?;
    assert!(matches!(rep_rv.metric, WorkMetric::RetiredInstructions));
    rep_rv.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_rv.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_rv.work_ratio <= LINEAR_CAP,
        "rev_bench_small_zero_alloc work_ratio={:.2} > {LINEAR_CAP:.2}",
        rep_rv.work_ratio
    );

    // 5. Fail-closed negative control 1: WorkLimitExceeded (deliberate O(n^2))
    let neg_quad = check_scaling(
        "idiom_ps_neg_ctrl_quadratic_work_limit",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 6. Fail-closed negative control 2: UnexpectedAllocation under ExpectZero
    let neg_alloc = check_scaling(
        "idiom_ps_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len() as u64)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(())
}
