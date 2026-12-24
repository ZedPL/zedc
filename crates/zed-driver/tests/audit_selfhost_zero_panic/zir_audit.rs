//! Static ZIR totality & surviving dynamic-panic/trap/OOB/unreachable scanner.
//!
//! Walks lowered RVSDG [`ZirModule`] regions iteratively and classifies:
//! - unproved fallible indexing, division, cast, or patch ops whose output
//!   [`EdgeFact`] still carries a failure atom in its [`ZirType`],
//! - surviving runtime [`NodeKind::ElseHandle`] failure-atom handlers,
//! - explicit panic/trap/failure atom materializations,
//! - statically unreachable (`is_bottom`) value edges and runtime-guarded frame plans.

use std::fmt::Write as _;

use zed_intern::{Interner, SymId};
use zed_span::{SourceMap, Span};
use zed_zir::{ConstVal, FrameBoundsProof, NodeId, NodeKind, PrimOp, ValueId, ZirModule, ZirType};

/// Failure/trap atom names tracked by the static totality audit.
pub const FAILURE_ATOMS: &[&str] = &[
    "outOfBounds",
    "divByZero",
    "intOverflow",
    "empty",
    "notFound",
    "notFinite",
    "badEncoding",
    "collision",
    "skippedByBreak",
    "unreachable",
    "panic",
    "trap",
];

/// Classification of one surviving potential-panic / unproved-totality ZIR site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirFindingKind {
    /// Fallible primop whose output `EdgeFact` still admits a failure atom.
    UnprovedFallibleOp,
    /// Surviving runtime `ElseHandle` failure-atom handler in lowered ZIR.
    SurvivingElseHandle,
    /// Explicit failure/trap atom constant or `AtomWrap`.
    FailureAtomMaterialized,
    /// Value edge whose abstract domain is statically unreachable (`is_bottom`).
    UnreachableBottomValue,
    /// Frame window access still marked `FrameBoundsProof::RuntimeGuarded`.
    RuntimeGuardedFrame,
}

impl ZirFindingKind {
    /// Short machine-readable tag for structured inventory tables.
    #[must_use]
    pub const fn tag(self) -> &'static str {
        match self {
            Self::UnprovedFallibleOp => "UNPROVED_OP",
            Self::SurvivingElseHandle => "ELSE_HANDLE",
            Self::FailureAtomMaterialized => "FAIL_ATOM",
            Self::UnreachableBottomValue => "BOTTOM_VAL",
            Self::RuntimeGuardedFrame => "GUARDED_FRAME",
        }
    }
}

/// One resolved ZIR finding with function name, source location, and detail.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirFinding {
    pub kind: ZirFindingKind,
    pub func: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub detail: String,
}

/// Compact zero-allocation counter summary produced by [`scan_zir_counts`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ZirAuditCounts {
    pub funcs_scanned: usize,
    pub nodes_scanned: usize,
    pub proved_total_fallible_ops: usize,
    pub unproved_fallible_ops: usize,
    pub surviving_else_handles: usize,
    pub failure_atoms_materialized: usize,
    pub unreachable_bottom_values: usize,
    pub runtime_guarded_frames: usize,
}

impl ZirAuditCounts {
    /// Total surviving dynamic failure/trap/OOB/unreachable sites.
    #[must_use]
    pub const fn total_potential_panic_sites(self) -> usize {
        self.unproved_fallible_ops
            + self.surviving_else_handles
            + self.failure_atoms_materialized
            + self.unreachable_bottom_values
            + self.runtime_guarded_frames
    }
}

/// Full detailed audit output for one lowered [`ZirModule`].
#[derive(Clone, Debug, Default)]
pub struct ZirAuditReport {
    pub counts: ZirAuditCounts,
    pub findings: Vec<ZirFinding>,
}

/// Returns `true` if `op` can dynamically raise a failure atom when unproved.
#[must_use]
pub const fn is_fallible_primop(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayGet
            | PrimOp::ArraySet
            | PrimOp::ArrayPop
            | PrimOp::BytesGet
            | PrimOp::BytesSetAt
            | PrimOp::BytesGetU32Le
            | PrimOp::BytesGetU64Le
            | PrimOp::BytesWithCap
            | PrimOp::BytesPush
            | PrimOp::BytesPushU32Le
            | PrimOp::BytesPushU64Le
            | PrimOp::BytesAppendSlice
            | PrimOp::BytesShiftRange
            | PrimOp::StrCharAt
            | PrimOp::StrByteAt
            | PrimOp::StrFromBytes
            | PrimOp::RangeGet
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::MapGet
            | PrimOp::MapInverse
            | PrimOp::CastToInt
            | PrimOp::CollPatch
    )
}

fn is_failure_atom(sym: SymId, interner: &Interner) -> bool {
    interner
        .resolve(sym)
        .is_some_and(|s| FAILURE_ATOMS.contains(&s))
}

fn zir_type_has_failure_atom(ty: &ZirType, interner: &Interner) -> bool {
    match ty {
        ZirType::Atom(Some(sym)) => is_failure_atom(*sym, interner),
        ZirType::Atom(None) => true,
        ZirType::Union(arms) => arms.iter().any(|a| zir_type_has_failure_atom(a, interner)),
        _ => false,
    }
}

fn node_outputs_admit_failure(module: &ZirModule, nid: NodeId, interner: &Interner) -> bool {
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    outs.iter().any(|&vid| {
        module
            .edge_fact(vid)
            .is_some_and(|ef| zir_type_has_failure_atom(&ef.ty, interner))
    })
}

fn value_is_bottom(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .and_then(|ef| ef.domain.as_ref())
        .is_some_and(|d| d.is_bottom)
}

/// Zero-allocation linear scan over all nodes, values, and frame plans of `module`.
///
/// Designed for both regression checks and Core-0 hardware-PMU `1x -> 8x`
/// scaling verification under `BytesExpectation::ExpectZero`.
#[must_use]
pub fn scan_zir_counts(module: &ZirModule, interner: &Interner) -> ZirAuditCounts {
    let mut c = ZirAuditCounts {
        funcs_scanned: module.funcs.len(),
        nodes_scanned: module.nodes.len(),
        ..ZirAuditCounts::default()
    };
    for (nid, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Prim(op) if is_fallible_primop(op) => {
                if node_outputs_admit_failure(module, nid, interner) {
                    c.unproved_fallible_ops += 1;
                } else {
                    c.proved_total_fallible_ops += 1;
                }
            }
            NodeKind::Prim(PrimOp::AtomWrap(sym)) if is_failure_atom(sym, interner) => {
                c.failure_atoms_materialized += 1;
            }
            NodeKind::Const(cid) => {
                if let Some(ConstVal::Atom(sym)) = module.consts.get(cid)
                    && is_failure_atom(*sym, interner)
                {
                    c.failure_atoms_materialized += 1;
                }
            }
            NodeKind::ElseHandle { .. } => {
                c.surviving_else_handles += 1;
            }
            _ => {}
        }
    }
    for (vid, _) in module.values.iter_enumerated() {
        if value_is_bottom(module, vid) {
            c.unreachable_bottom_values += 1;
        }
    }
    for fp in &module.frame_plans {
        for acc in &fp.access_sites {
            if matches!(acc.bounds, FrameBoundsProof::RuntimeGuarded) {
                c.runtime_guarded_frames += 1;
            }
        }
    }
    c
}

fn span_loc(sources: &SourceMap, span: Span) -> (String, u32, u32) {
    let file = sources
        .file_name(span.file)
        .unwrap_or("<unknown>")
        .to_string();
    let lc = sources.line_col(span.file, span.start);
    match lc {
        Some(pos) => (file, pos.line, pos.col),
        None => (file, 0, 0),
    }
}

fn push_region_children(module: &ZirModule, kind: NodeKind, stack: &mut Vec<zed_zir::RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::DagSchedule { chunks, .. } => {
            stack.extend_from_slice(module.gamma_branches(chunks).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}

/// Scans `module` and collects exact per-site `(func, file, line, col, detail)`
/// findings for structured inventory reporting.
#[must_use]
pub fn scan_zir_detailed(
    module: &ZirModule,
    interner: &Interner,
    sources: &SourceMap,
    max_findings: usize,
) -> ZirAuditReport {
    let counts = scan_zir_counts(module, interner);
    let mut findings = Vec::new();
    let mut stack = Vec::new();

    for fdef in module.funcs.values() {
        let fname = interner.resolve(fdef.name).unwrap_or("<anon>").to_string();
        stack.clear();
        stack.push(fdef.body);
        while let Some(rid) = stack.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                if findings.len() < max_findings {
                    record_node_finding(
                        module,
                        interner,
                        sources,
                        &fname,
                        nid,
                        node.kind,
                        &mut findings,
                    );
                }
                push_region_children(module, node.kind, &mut stack);
            }
        }
    }
    collect_extra_findings(module, sources, max_findings, &mut findings);
    ZirAuditReport { counts, findings }
}

fn collect_extra_findings(
    module: &ZirModule,
    sources: &SourceMap,
    max_findings: usize,
    out: &mut Vec<ZirFinding>,
) {
    for (vid, _) in module.values.iter_enumerated() {
        if out.len() >= max_findings {
            return;
        }
        if value_is_bottom(module, vid) {
            out.push(ZirFinding {
                kind: ZirFindingKind::UnreachableBottomValue,
                func: "<module>".to_string(),
                file: "<zir>".to_string(),
                line: 0,
                col: 0,
                detail: format!("ValueId({}) is_bottom", vid.0),
            });
        }
    }
    for (idx, fp) in module.frame_plans.iter().enumerate() {
        for acc in &fp.access_sites {
            if out.len() >= max_findings {
                return;
            }
            if matches!(acc.bounds, FrameBoundsProof::RuntimeGuarded) {
                let (file, line, col) = module
                    .node_spans
                    .first()
                    .map_or_else(|| ("<zir>".to_string(), 0, 0), |sp| span_loc(sources, *sp));
                out.push(ZirFinding {
                    kind: ZirFindingKind::RuntimeGuardedFrame,
                    func: format!("frame_plan#{idx}"),
                    file,
                    line,
                    col,
                    detail: "FrameBoundsProof::RuntimeGuarded".to_string(),
                });
            }
        }
    }
}

fn record_node_finding(
    module: &ZirModule,
    interner: &Interner,
    sources: &SourceMap,
    fname: &str,
    nid: NodeId,
    kind: NodeKind,
    out: &mut Vec<ZirFinding>,
) {
    let span = module.node_spans.get(nid.0 as usize).copied();
    let (file, line, col) = span.map_or_else(
        || ("<synthetic>".to_string(), 0, 0),
        |sp| span_loc(sources, sp),
    );
    match kind {
        NodeKind::Prim(op) if is_fallible_primop(op) => {
            if node_outputs_admit_failure(module, nid, interner) {
                out.push(ZirFinding {
                    kind: ZirFindingKind::UnprovedFallibleOp,
                    func: fname.to_string(),
                    file,
                    line,
                    col,
                    detail: format!("PrimOp::{op:?}"),
                });
            }
        }
        NodeKind::Prim(PrimOp::AtomWrap(sym)) if is_failure_atom(sym, interner) => {
            let atom = interner.resolve(sym).unwrap_or("?");
            out.push(ZirFinding {
                kind: ZirFindingKind::FailureAtomMaterialized,
                func: fname.to_string(),
                file,
                line,
                col,
                detail: format!("AtomWrap(#{atom})"),
            });
        }
        NodeKind::Const(cid) => {
            if let Some(ConstVal::Atom(sym)) = module.consts.get(cid)
                && is_failure_atom(*sym, interner)
            {
                let atom = interner.resolve(*sym).unwrap_or("?");
                out.push(ZirFinding {
                    kind: ZirFindingKind::FailureAtomMaterialized,
                    func: fname.to_string(),
                    file,
                    line,
                    col,
                    detail: format!("Const(#{atom})"),
                });
            }
        }
        NodeKind::ElseHandle { arms, .. } => {
            let mut tags = String::new();
            for (idx, arm) in module.else_arms(arms).unwrap_or(&[]).iter().enumerate() {
                if idx > 0 {
                    tags.push(',');
                }
                let _ = write!(tags, "#{}", interner.resolve(arm.atom).unwrap_or("?"));
            }
            out.push(ZirFinding {
                kind: ZirFindingKind::SurvivingElseHandle,
                func: fname.to_string(),
                file,
                line,
                col,
                detail: format!("ElseHandle({tags})"),
            });
        }
        _ => {}
    }
}
