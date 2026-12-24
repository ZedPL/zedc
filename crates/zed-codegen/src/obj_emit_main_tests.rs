//! Focused unit tests closing `obj_emit_main` edge branches (invalid entry IDs,
//! stdout/stderr/stdio/log/read port classification, narrow AOT runner selection,
//! and slim-scalar union/const return classification).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PortOp, ZirType,
};

use super::{
    MainShimFlags, build_aot_cli_spec, define_atoms_rodata, emit_main_shim, encode_grant_table,
    entry_ret_is_slim_scalar, module_ports_stdout_stderr_only, select_aot_runner,
};
use crate::CodegenError;
use crate::obj_emit::{AotConfig, AotOutputMode};
use crate::proof_opts::analyze_module_opts;

#[test]
fn obj_emit_main_helpers_cover_port_selection_slim_scalar_and_missing_entry() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let s_stdout = it.intern("stdout");
    let s_stderr = it.intern("stderr");
    let s_stdio = it.intern("stdio");
    let s_log = it.intern("log");

    // 1. `build_aot_cli_spec` & `entry_ret_is_slim_scalar` on invalid `FuncId` and empty results.
    let mut b = ModuleBuilder::new();
    let (fid, _fr, _) = b
        .begin_function(it.intern("main"), &[], true, sp)
        .expect("begin");
    b.set_entry(fid);
    let m_empty = b.finish();
    let rc_empty = ModuleRcPlan::default();
    let opt_empty = analyze_module_opts(&m_empty, &rc_empty, false);
    assert!(build_aot_cli_spec(&m_empty, &rc_empty, FuncId(99), Some(&it)).is_none());
    assert!(!entry_ret_is_slim_scalar(&m_empty, &opt_empty, FuncId(99)));
    assert!(!entry_ret_is_slim_scalar(&m_empty, &opt_empty, fid));
    let mut m_no_reg = m_empty.clone();
    m_no_reg.regions = zed_ds::Arena::default();
    assert!(build_aot_cli_spec(&m_no_reg, &rc_empty, fid, Some(&it)).is_none());
    assert!(!entry_ret_is_slim_scalar(&m_no_reg, &opt_empty, fid));

    let mut bad_caps = zed_rt::PortCaps::default();
    bad_caps.net_connect.insert(zed_rt::port_net::NetGrant {
        host: zed_rt::port_net::HostPattern::ipv4_cidr(std::net::Ipv4Addr::LOCALHOST, 32)
            .expect("cidr"),
        ports: zed_rt::port_net::PortRange { start: 80, end: 10 },
    });
    assert!(matches!(
        encode_grant_table(&bad_caps, &zed_rt::MainLimits::default()),
        Err(CodegenError::UnencodableCaps)
    ));

    // 2. `entry_ret_is_slim_scalar`: union of scalars (true), ASCII vs non-ASCII Str const.
    let mut b_u = ModuleBuilder::new();
    let (fu, ru, _) = b_u
        .begin_function(it.intern("u"), &[], true, sp)
        .expect("begin");
    let (_, cv_u) = b_u
        .emit_const(
            ru,
            ConstVal::Str("ok".to_owned()),
            EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::F64])),
            sp,
        )
        .expect("const");
    b_u.set_region_results(ru, &[cv_u]).expect("res");
    let m_u = b_u.finish();
    assert!(entry_ret_is_slim_scalar(&m_u, &opt_empty, fu));

    let mut b_s = ModuleBuilder::new();
    let (fs, rs, _) = b_s
        .begin_function(it.intern("s"), &[], true, sp)
        .expect("begin");
    let (_, cv_s) = b_s
        .emit_const(
            rs,
            ConstVal::Str("caf\u{00e9}".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )
        .expect("const");
    b_s.set_region_results(rs, &[cv_s]).expect("res");
    let m_s = b_s.finish();
    assert!(!entry_ret_is_slim_scalar(&m_s, &opt_empty, fs));

    // 3. `module_ports_stdout_stderr_only`: stdout/stderr/stdio Push -> true; log Push or Read -> false.
    let s_p = it.intern("p");
    let mk_port = |port, op| {
        let mut bp = ModuleBuilder::new();
        let (f, r, _) = bp
            .begin_function(
                s_p,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
                true,
                sp,
            )
            .expect("begin");
        let (_, u) = bp
            .emit_port_call(r, port, op, &[], &[EdgeFact::typed(ZirType::Unit)], sp)
            .expect("port");
        bp.set_region_results(r, &[u[0]]).expect("res");
        let _ = f;
        bp.finish()
    };
    assert!(module_ports_stdout_stderr_only(
        &mk_port(s_stdout, PortOp::Push),
        Some(&it)
    ));
    assert!(module_ports_stdout_stderr_only(
        &mk_port(s_stderr, PortOp::Push),
        Some(&it)
    ));
    assert!(module_ports_stdout_stderr_only(
        &mk_port(s_stdio, PortOp::Push),
        Some(&it)
    ));
    assert!(!module_ports_stdout_stderr_only(
        &mk_port(s_log, PortOp::Push),
        Some(&it)
    ));
    assert!(!module_ports_stdout_stderr_only(
        &mk_port(s_stdout, PortOp::Read),
        Some(&it)
    ));

    // 4. `select_aot_runner`: cover all 5 runner return arms.
    let cfg = AotConfig {
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let pure_non_slim = MainShimFlags {
        has_foreign_imports: false,
        uses_ports: false,
        ports_stdout_stderr_only: true,
        ret_is_slim_scalar: false,
    };
    assert_eq!(
        select_aot_runner(&cfg, pure_non_slim, false, false),
        "zed_aot_run_pure"
    );
    assert_eq!(
        select_aot_runner(&cfg, pure_non_slim, true, false),
        "zed_aot_run_scalar"
    );
    let pure_slim = MainShimFlags {
        ret_is_slim_scalar: true,
        ..pure_non_slim
    };
    assert_eq!(
        select_aot_runner(&cfg, pure_slim, false, false),
        "zed_aot_run_pure_imm"
    );
    assert_eq!(
        select_aot_runner(&cfg, pure_slim, true, false),
        "zed_aot_run_stdout_imm"
    );
    assert_eq!(
        select_aot_runner(&cfg, pure_slim, false, true),
        "zed_aot_run"
    );
    let mut cfg_log = cfg.clone();
    cfg_log.port_caps.log = true;
    let log_flags = MainShimFlags {
        has_foreign_imports: false,
        uses_ports: true,
        ports_stdout_stderr_only: false,
        ret_is_slim_scalar: true,
    };
    assert_eq!(
        select_aot_runner(&cfg_log, log_flags, false, false),
        "zed_aot_run"
    );
    let foreign_flags = MainShimFlags {
        has_foreign_imports: true,
        ..pure_slim
    };
    assert_eq!(
        select_aot_runner(&cfg, foreign_flags, false, false),
        "zed_aot_run"
    );
    let mut cfg_stdout = cfg.clone();
    cfg_stdout.port_caps.stdout = true;
    assert_eq!(
        select_aot_runner(&cfg_stdout, log_flags, false, false),
        "zed_aot_run_stdout_imm"
    );
    let mut cfg_stdin = cfg.clone();
    cfg_stdin.port_caps.stdin = true;
    assert_eq!(
        select_aot_runner(&cfg_stdin, log_flags, false, false),
        "zed_aot_run_scalar"
    );
    let cfg_silent = AotConfig {
        output_mode: AotOutputMode::Silent,
        ..AotConfig::default()
    };
    assert_eq!(
        select_aot_runner(&cfg_silent, pure_non_slim, false, false),
        "zed_aot_run_pure_imm"
    );

    // 5. `emit_module_object` with `emit_main = false` (hits line 417) and `entry = None` (MissingEntry).
    let mut m_no_entry = m_u;
    let rc_no_entry = zed_zir::plan_module_rc(&m_no_entry).expect("rc");
    let cfg_no_main = AotConfig {
        emit_main: false,
        ..AotConfig::default()
    };
    assert!(
        crate::obj_emit::emit_module_object(
            &m_no_entry,
            &rc_no_entry,
            None,
            Some(&it),
            &cfg_no_main
        )
        .is_ok()
    );
    m_no_entry.entry = None;
    let res_no_entry =
        crate::obj_emit::emit_module_object(&m_no_entry, &rc_no_entry, None, Some(&it), &cfg);
    assert!(matches!(res_no_entry, Err(CodegenError::MissingEntry)));
}

#[test]
fn obj_emit_main_propagates_module_declaration_and_definition_errors() {
    use cranelift_module::{Linkage, Module, default_libcall_names};
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use zed_rt::ExitReclaimPolicy;

    let mk_mod = || {
        let isa = crate::ssa_vec_backends::isa_for_module_with_backends(
            AotConfig::default().opt_level,
            true,
            &zed_zir::ZirModule::default(),
            None,
        )
        .expect("isa");
        let b = ObjectBuilder::new(isa, "t", default_libcall_names()).expect("obj builder");
        ObjectModule::new(b)
    };

    // 1. Duplicate `define_atoms_rodata` -> `define_data` error (line 421).
    let mut m1 = mk_mod();
    let atoms = crate::abi_map::AtomTable::default();
    assert!(define_atoms_rodata(&mut m1, atoms).is_ok());
    assert!(define_atoms_rodata(&mut m1, atoms).is_err());

    // 2. Conflicting symbol kind (function vs data) on `"zed_atoms_table"` -> `declare_data` error (line 417).
    let mut m2 = mk_mod();
    let _ = m2.declare_function("zed_atoms_table", Linkage::Local, &m2.make_signature());
    assert!(define_atoms_rodata(&mut m2, atoms).is_err());

    // 3. Conflicting symbol kind on `"zed_aot_cli_spec"`, runner, and `"main"`, plus duplicate `"main"`.
    let cfg = AotConfig::default();
    let flags = MainShimFlags {
        has_foreign_imports: false,
        uses_ports: false,
        ports_stdout_stderr_only: true,
        ret_is_slim_scalar: true,
    };
    let spec = crate::rt_cli::AotCliSpec {
        entry_arity: 1,
        param0_owned: 0,
        args_sym: u32::MAX,
        env_sym: u32::MAX,
        stderr_sym: u32::MAX,
        stdin_sym: u32::MAX,
        stdout_sym: u32::MAX,
        reserved: 0,
    };
    let mut m3 = mk_mod();
    let w3 = m3
        .declare_function("entry_w", Linkage::Local, &m3.make_signature())
        .expect("w");
    let _ = m3.declare_function("zed_aot_cli_spec", Linkage::Local, &m3.make_signature());
    assert!(
        emit_main_shim(
            &mut m3,
            w3,
            Span::synthetic(),
            Some(spec),
            &cfg,
            ExitReclaimPolicy::default(),
            flags,
        )
        .is_err()
    );

    let mut m4 = mk_mod();
    let w4 = m4
        .declare_function("entry_w", Linkage::Local, &m4.make_signature())
        .expect("w");
    let _ = m4.declare_data("zed_aot_run_pure_imm", Linkage::Local, false, false);
    assert!(
        emit_main_shim(
            &mut m4,
            w4,
            Span::synthetic(),
            None,
            &cfg,
            ExitReclaimPolicy::default(),
            flags,
        )
        .is_err()
    );

    let mut m5 = mk_mod();
    let w5 = m5
        .declare_function("entry_w", Linkage::Local, &m5.make_signature())
        .expect("w");
    let _ = m5.declare_data("main", Linkage::Local, false, false);
    assert!(
        emit_main_shim(
            &mut m5,
            w5,
            Span::synthetic(),
            None,
            &cfg,
            ExitReclaimPolicy::default(),
            flags,
        )
        .is_err()
    );

    let mut m6 = mk_mod();
    let w6 = m6
        .declare_function("entry_w", Linkage::Local, &m6.make_signature())
        .expect("w");
    assert!(
        emit_main_shim(
            &mut m6,
            w6,
            Span::synthetic(),
            None,
            &cfg,
            ExitReclaimPolicy::default(),
            flags,
        )
        .is_ok()
    );
    assert!(
        emit_main_shim(
            &mut m6,
            w6,
            Span::synthetic(),
            None,
            &cfg,
            ExitReclaimPolicy::default(),
            flags,
        )
        .is_err()
    );
}
