//! Target-aware interleaved `Check <-> PE` compilation entrypoints folding
//! `target_os()` and `target_isa()` at stratum `S0` for an explicit
//! [`zed_zir::TargetPlatform`].

#![forbid(unsafe_code)]

use zed_check::{IntrinsicCheckConfig, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, SyntaxMode};
use zed_zir::TargetPlatform;

use crate::pipeline::{
    CoreStageOpts, PostCheckHook, StagePostCheckMode, compile_parsed_unit_core_for_target,
};
use crate::{StageError, StageLimits, StagedUnit};

pub(crate) fn compile_parsed_unit_core(
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    source: Option<&str>,
    opts: CoreStageOpts,
    interner: &mut Interner,
    post_check_hook: Option<PostCheckHook<'_>>,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
) -> Result<StagedUnit, StageError> {
    compile_parsed_unit_core_for_target(
        parsed,
        resolved,
        source,
        opts,
        TargetPlatform::host(),
        interner,
        post_check_hook,
        taint_cfg,
    )
}

/// Compiles `source` through the interleaved `Check <-> PE` DAG for an explicit
/// [`TargetPlatform`] (`target_os()` / `target_isa()` folded at `S0`).
pub fn compile_unit_interleaved_for_target(
    file: FileId,
    source: &str,
    target_platform: TargetPlatform,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    compile_unit_interleaved_with_taint_target_and_hook(
        file,
        source,
        IntrinsicCheckConfig::default(),
        interner,
        limits,
        SyntaxMode::DotAssign,
        None,
        target_platform,
        None,
    )
}

/// Full target-aware interleaved compilation entrypoint invoked by `zed-driver`.
#[expect(
    clippy::too_many_arguments,
    reason = "target-aware interleaved compilation threads file, source, configs, interner, limits, mode, taint, target platform, and optional hook"
)]
pub fn compile_unit_interleaved_with_taint_target_and_hook(
    file: FileId,
    source: &str,
    intrinsic_cfg: IntrinsicCheckConfig,
    interner: &mut Interner,
    limits: StageLimits,
    mode: SyntaxMode,
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
    target_platform: TargetPlatform,
    post_check_hook: Option<PostCheckHook<'_>>,
) -> Result<StagedUnit, StageError> {
    let prof = zed_ds::PhaseProfiler::from_env();
    let start = intrinsic_cfg.trusted_prelude_start;
    let parsed = {
        let _g = prof.phase("stage.parse_linked");
        zed_syntax::parse_module_with_prelude(file, source, interner, mode, start)
    };
    let resolved = {
        let _g = prof.phase("stage.resolve_linked");
        let prelude = standard_prelude_with_collections(interner);
        resolve_unit(&parsed.arena, &parsed.top_decls, interner, &prelude)
    };
    compile_parsed_unit_core_for_target(
        parsed,
        resolved,
        Some(source),
        (intrinsic_cfg, limits, true, StagePostCheckMode::Full),
        target_platform,
        interner,
        post_check_hook,
        taint_cfg,
    )
}
