//! Idiomatic zero-magic sweep audit for `zed/backend/x64_full/{inst,isa_tiers,encode*,decode*}.zed`:
//! zero bare magic constants, `OVER_500 = 0`, 0-drift `zedc fmt`, bit-exact encode/decode round-trips
//! across `baseline`, `v2+`, `v3+`, `v4`, and `v4+`, 4-way differential parity (`< 1 MB` stripped AOT
//! ELF, `0` compiler symbols/DWARF/RPATH, `live_objects() == 0`, `unique_poison_trips() == 0`), and
//! Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

mod ump_pure_zed_backends_support;

use std::error::Error;
use std::fs;
use std::process::Command;

use ump_pure_zed_backends_support::{
    TempDirGuard, link_and_compile_dot, repo_root, stage_backend_driver,
};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
    check_scaling_fresh,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, format_source_with_mode,
    verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const TARGET_FILES: [&str; 7] = [
    "zed/backend/x64_full/inst.zed",
    "zed/backend/x64_full/isa_tiers.zed",
    "zed/backend/x64_full/encode.zed",
    "zed/backend/x64_full/encode_simd.zed",
    "zed/backend/x64_full/decode.zed",
    "zed/backend/x64_full/decode_mem.zed",
    "zed/backend/x64_full/decode_simd.zed",
];

fn has_bare_nonzero_int_literal(line: &str) -> bool {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let is_neg = bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit();
        if bytes[i].is_ascii_digit() || is_neg {
            let prev_ok = i == 0 || {
                let p = bytes[i - 1];
                !(p.is_ascii_alphanumeric() || p == b'_' || p == b'#')
            };
            let start = i;
            if is_neg {
                i += 1;
            }
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let next_ok = i == bytes.len() || {
                let n = bytes[i];
                !(n.is_ascii_alphanumeric() || n == b'_')
            };
            if prev_ok && next_ok && &line[start..i] != "0" {
                return true;
            }
        } else {
            i += 1;
        }
    }
    false
}

fn assert_4way_and_clean_elf(tag: &str, src: &str, cu: &CompiledUnit, expected: &str) -> TestRes {
    let fname = format!("{tag}.zed");
    let rep = verify_differential_with_mode(&fname, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    for tier in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(tier, expected, "[{tag}] 4-way canonical mismatch");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let tmp = TempDirGuard::new(tag)?;
    let bin = tmp.path().join(tag);
    let _ = build_aot(cu, &BuildConfig::new(&bin))?;
    let elf = fs::read(&bin)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] RPATH leaked");
    let run = Command::new(&bin).output()?;
    assert!(run.status.success(), "[{tag}] AOT run failed: {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    eprintln!(
        "[4way+elf] {tag}: canonical={} stripped={} B (< 1 MB), debug=0, syms=0",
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
        let unit = compile_source_with_mode(
            label,
            src,
            CompileConfig::at(MiddleEndLevel::Release),
            DotAssign,
        )?;
        assert!(
            !unit.has_errors(),
            "compile failed for {label}: {}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn fid(&self, name: &str) -> Result<FuncId, Box<dyn Error>> {
        let sym = self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        self.jit
            .func_by_name(sym)
            .ok_or_else(|| format!("missing FuncId `{name}`").into())
    }

    fn build(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> Result<OwnedWord, Box<dyn Error>> {
        let arg = OwnedWord::int(n);
        self.jit
            .call_func_owned(fid, ctx, &[&arg])
            .map_err(|e| format!("setup failed: {e:?}").into())
    }

    fn call_n(&self, fid: FuncId, ctx: &mut RtContext, n: i64) -> i64 {
        let arg = OwnedWord::int(black_box(n));
        self.take_int(self.jit.call_func_owned(fid, ctx, &[&arg]).ok(), ctx)
    }

    fn call_w(&self, fid: FuncId, ctx: &mut RtContext, inp: &OwnedWord) -> i64 {
        self.take_int(self.jit.call_func_owned(fid, ctx, &[inp]).ok(), ctx)
    }

    fn take_int(&self, res: Option<OwnedWord>, ctx: &mut RtContext) -> i64 {
        let Some(w) = res else { return 0 };
        let val = w
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = ctx.heap.release(w);
        val
    }
}

fn assert_pmu(
    rep: &ScalingReport,
    wexp: WorkExpectation,
    bexp: BytesExpectation,
    cap: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var("ZED_BENCH_REQUIRE_PMU").ok().as_deref() == Some("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(wexp)?;
    rep.assert_bytes(bexp)?;
    assert!(
        rep.work_ratio <= cap && rep.bytes_ratio.unwrap_or(0.0) <= cap,
        "{}: exceeded cap {cap:.2}x",
        rep.name
    );
    Ok(())
}

#[test]
fn test_01_hygiene_zero_magic_loc_and_format() -> TestRes {
    for rel in TARGET_FILES {
        let src = fs::read_to_string(repo_root().join(rel))?;
        assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
        assert!(!src.contains(".filter("), "{rel}: uses banned `.filter(`");
        let fmt = format_source_with_mode(rel, &src, DotAssign)?;
        assert_eq!(fmt.formatted, src, "{rel}: not formatted with `zedc fmt`");
        let mut in_body = false;
        for (idx, line) in src.lines().enumerate() {
            let t = line.trim();
            if t.starts_with("//") || t.is_empty() {
                continue;
            }
            if (t.contains('(') && t.contains("->") && !t.starts_with('#'))
                || (t.starts_with("local ") && t.contains('('))
            {
                in_body = true;
            }
            if in_body {
                assert!(
                    !has_bare_nonzero_int_literal(t),
                    "{rel}:{}: bare non-zero integer literal in body: {t}",
                    idx + 1
                );
            }
        }
    }
    Ok(())
}

#[test]
fn test_02_four_way_roundtrip_all_tiers_and_clean_elf() -> TestRes {
    let driver = r#"
import bytes_util.{EXT_OP};
import decode.{decode_inst, decode_stream};
import encode.{encode_inst, encode_inst_into};
import inst.{CC, OP, REG, X64Inst, inst_evex, inst_mem, inst_ri, inst_rr, inst_zero, mk_inst, x64_inst_eq};
import isa_tiers.{
  FEAT, TIER, TIER_BASELINE_MASK, TIER_V2_PLUS_MASK, TIER_V3_PLUS_MASK, TIER_V4_PLUS_MASK,
  TIER_V4_SKYLAKE_MASK, isa_allows_evex_inst, isa_allows_evex_vl, isa_allows_swizzle_u8x16,
  isa_allows_zmm512, isa_inst_is_doit_safe, isa_o1_tier_doit_probe, isa_select_tier,
};
import x64_op_bimap.{x64_op_bimap_self_check};

rt_ok(i: X64Inst) -> bool {
  match encode_inst(i) {
    #invalidInst -> false,
    bs -> match decode_inst(bs, 0) {
      #decodeError -> false,
      res -> res.next_off == bs.len && x64_inst_eq(res.inst, i),
    },
  }
}

stream_ok(xs: [X64Inst]) -> bool {
  enc = loop k {
    initial .buf: [int] = [];
    initial .ok = true;
    while k < xs.len && ok;
    match encode_inst_into(buf, xs[k] else #outOfBounds -> inst_zero(OP[#nop])) {
      #invalidInst -> { ok' = false; },
      b2 -> { buf' = b2; },
    };
  };
  if !enc.ok { false } else {
    match decode_stream(enc.buf) {
      #decodeError -> false,
      dec -> if dec.len != xs.len { false } else {
        loop k {
          initial .ok = true;
          while k < xs.len && ok;
          a = xs[k] else #outOfBounds -> inst_zero(OP[#nop]);
          b = dec[k] else #outOfBounds -> inst_zero(OP[#ud2]);
          if !x64_inst_eq(a, b) { ok' = false; };
        }.ok
      },
    }
  }
}

main() -> int {
  base_insts = [
    inst_rr(OP[#add_rr], REG[#rax], REG[#r15]), inst_rr(OP[#imul_rr], REG[#r12], REG[#rbx]),
    inst_ri(OP[#add_ri], REG[#rsp], 16), inst_ri(OP[#sub_ri], REG[#r11], 4096),
    inst_ri(OP[#shl_ri], REG[#rcx], 7), inst_ri(OP[#movabs], REG[#r14], 1234567890123),
    inst_ri(OP[#mov_ri32], REG[#rdx], -512), inst_ri(OP[#mov_eax_imm32], REG[#rax], 42),
    mk_inst(OP[#setcc], REG[#rsi], 0, 0, 0, CC[#ne], 0, 0),
    mk_inst(OP[#cmovcc], REG[#rdi], REG[#r8], 0, 0, CC[#ge], 0, 0),
    inst_mem(OP[#load_mem], REG[#rax], REG[#rsp], 0), inst_mem(OP[#store_mem], REG[#rbp], REG[#r9], -24),
    inst_mem(OP[#store_zero_mem], REG[#r12], 0, 512), inst_mem(OP[#lea_rip], REG[#r10], 0, 64),
    mk_inst(OP[#load_sib], REG[#r13], REG[#r12], REG[#r14], 3, 0, 128, 0),
    mk_inst(EXT_OP[#lea_sib], REG[#rax], REG[#rbx], REG[#rcx], 2, 0, 0, 0),
    inst_rr(OP[#addsd], 0, 15), inst_rr(OP[#cvtsi2sd], 9, REG[#r10]),
    inst_mem(OP[#movsd_load], 8, REG[#rsp], 8), inst_mem(OP[#movsd_rip], 11, 0, 32),
    inst_zero(OP[#cqo]), inst_zero(OP[#ret]),
  ];
  v2_insts = [
    inst_rr(OP[#popcnt], REG[#rax], REG[#r11]),
    mk_inst(OP[#pclmulqdq], 2, 13, 0, 0, 0, 0, 17),
    inst_rr(OP[#pshufb], 3, 12),
  ];
  v3_insts = [
    inst_rr(OP[#lzcnt], REG[#r8], REG[#rcx]), inst_rr(OP[#tzcnt], REG[#r9], REG[#rdx]),
    mk_inst(OP[#vxorpd], 1, 2, 3, 0, 0, 0, 0), mk_inst(OP[#vxorpd], 9, 10, 11, 0, 0, 0, 0),
    mk_inst(OP[#vfmadd213sd], 4, 5, 14, 0, 0, 0, 0),
    mk_inst(EXT_OP[#bmi_andn], REG[#r8], REG[#r9], REG[#r10], 0, 0, 0, 0),
    inst_rr(EXT_OP[#bmi_blsr], REG[#rax], REG[#r12]),
    mk_inst(EXT_OP[#bmi_bzhi], REG[#rdi], REG[#rsi], REG[#rdx], 0, 0, 0, 0),
    mk_inst(EXT_OP[#bmi_rorx], REG[#r11], REG[#r13], 0, 0, 0, 0, 19),
  ];
  v4_vl = inst_evex(OP[#vgf2p8affineqb], 2, 3, 12, 1, 3, 1, 99);
  v4_vperm = inst_evex(OP[#vpermb], 5, 6, 15, 0, 1, 0, 0);
  v4p_zmm = inst_evex(OP[#vpdpbusd_zmm], 7, 8, 9, 0, 2, 1, 0);
  ok_rt = stream_ok(base_insts) && stream_ok(v2_insts) && stream_ok(v3_insts)
    && rt_ok(v4_vl) && rt_ok(v4_vperm) && rt_ok(v4p_zmm);
  ok_tiers = isa_select_tier(TIER_BASELINE_MASK) == TIER[#baseline]
    && isa_select_tier(TIER_V2_PLUS_MASK) == TIER[#v2_plus] && isa_select_tier(TIER_V3_PLUS_MASK) == TIER[#v3_plus]
    && isa_select_tier(TIER_V4_SKYLAKE_MASK) == TIER[#v3_plus] && isa_allows_evex_vl(TIER_V4_SKYLAKE_MASK)
    && !isa_allows_zmm512(TIER_V4_SKYLAKE_MASK) && isa_select_tier(TIER_V4_PLUS_MASK) == TIER[#v4_plus]
    && isa_allows_zmm512(TIER_V4_PLUS_MASK) && isa_allows_swizzle_u8x16(TIER_V2_PLUS_MASK)
    && isa_allows_evex_inst(bitOr(TIER_V4_SKYLAKE_MASK, FEAT[#gfni]), v4_vl)
    && isa_allows_evex_inst(TIER_V4_PLUS_MASK, v4p_zmm) && !isa_allows_evex_inst(TIER_V4_SKYLAKE_MASK, v4p_zmm)
    && isa_inst_is_doit_safe(OP[#vgf2p8affineqb]) && !isa_inst_is_doit_safe(OP[#idiv_r])
    && isa_o1_tier_doit_probe(3) >= 0 && x64_op_bimap_self_check();
  bad_dec = match decode_inst([72, 129, 192, 5, 0, 0, 0], 0) {
    #decodeError -> true,
    _ -> false,
  };
  if ok_rt && ok_tiers && bad_dec then 6401 else 0
}
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "idiom_x64_p1", driver)?;
    let (linked, cu) = link_and_compile_dot("idiom_x64_p1", &entry)?;
    assert_4way_and_clean_elf("idiom_x64_p1", &linked, &cu, "int:6401")
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_zero_leak() -> TestRes {
    let driver = r#"
import bytes_util.{EXT_OP};
import decode.{decode_stream};
import encode.{encode_inst_into};
import inst.{OP, REG, X64Inst, inst_evex, inst_mem, inst_rr, inst_zero, mk_inst};
import isa_tiers.{isa_o1_tier_doit_probe};

bench_isa_o1(n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < 256;
    acc' = acc + isa_o1_tier_doit_probe(n + i);
  }.acc
}

mk_insts(n: int) -> [X64Inst] {
  loop i {
    initial .out: [X64Inst] = [];
    while i < n;
    k = i mod 6;
    ins = if k == 0 then inst_rr(OP[#add_rr], REG[#rax], REG[#r15])
      else if k == 1 then inst_mem(OP[#load_mem], REG[#r8], REG[#rsp], 16)
      else if k == 2 then inst_rr(OP[#pshufb], 2, 11)
      else if k == 3 then mk_inst(OP[#vfmadd213sd], 1, 2, 12, 0, 0, 0, 0)
      else if k == 4 then mk_inst(EXT_OP[#bmi_rorx], REG[#r9], REG[#r10], 0, 0, 0, 0, 7)
      else inst_evex(OP[#vgf2p8affineqb], 3, 4, 13, 1, 2, 1, 42);
    out' = out.push(ins);
  }.out
}

run_enc_dec(xs: [X64Inst]) -> int {
  buf = loop i {
    initial .b: [int] = [];
    while i < xs.len;
    ins = xs[i] else #outOfBounds -> inst_zero(OP[#nop]);
    b' = encode_inst_into(b, ins) else #invalidInst -> b;
  }.b;
  match decode_stream(buf) {
    #decodeError -> 0,
    dec -> dec.len,
  }
}
"#;
    let (_tmp, entry) = stage_backend_driver("zed/backend/x64_full", "pmu_x64_p1", driver)?;
    let (linked, _cu) = link_and_compile_dot("pmu_x64_p1", &entry)?;
    let jit = JitBench::compile("pmu_x64_p1", &linked)?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let f_o1 = jit.fid("bench_isa_o1")?;
    let r_o1 = check_scaling(
        "x64_part1_isa_o1_probe",
        64,
        5,
        |n| n as i64,
        |&n| jit.call_n(f_o1, &mut ctx, n),
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.unique_poison_trips(), 0);
    assert_pmu(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
    )?;

    let (f_mk, f_run) = (jit.fid("mk_insts")?, jit.fid("run_enc_dec")?);
    let mut chk = RtContext::new(DEFAULT_STACK_LIMIT);
    let inp = jit.build(f_mk, &mut chk, 64)?;
    assert_eq!(jit.call_w(f_run, &mut chk, &inp), 64);
    chk.heap.release(inp)?;
    assert_eq!(chk.heap.live_objects(), 0);
    assert_eq!(chk.heap.unique_poison_trips(), 0);

    let r_lin = check_scaling_fresh(
        "x64_part1_enc_dec_roundtrip_o_n",
        64,
        5,
        |n| {
            let mut c = RtContext::new(DEFAULT_STACK_LIMIT);
            let xs = jit
                .build(f_mk, &mut c, n as i64)
                .unwrap_or_else(|_| OwnedWord::int(0));
            (c, xs)
        },
        |(mut c, xs)| {
            let v = jit.call_w(f_run, &mut c, &xs);
            let _ = c.heap.release(xs);
            black_box(v)
        },
    )?;
    assert_pmu(
        &r_lin,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn test_04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_quad_o_n2",
        64,
        5,
        |n| n as i64,
        |&n| {
            let mut acc: i64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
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
            let mut acc: i64 = 0;
            for i in 0..(n * 16) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc)
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
