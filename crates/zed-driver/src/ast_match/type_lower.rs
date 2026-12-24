//! Surface Zed type lowering and signature parameter-list parsing (Ch. VI.6 §6.5).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::IntWidth;
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId, Type as SurfType, TypeId as SurfTypeId};
use zed_syntax::parse_type;
use zed_types::{TypeArena, TypeId, TypeNode, intern_int_width};

use super::pattern_lex::{SlotQuant, lex_pattern};
use super::{PatError, SlotConstraint};

/// One parameter slot in a compiled type-signature pattern.
#[derive(Clone, Debug)]
pub enum SigParamPat {
    /// Concrete or single-slot type pattern (e.g. `Utf8String`, `${t_in:type}`, `Map($k, $v)`).
    Single {
        /// Optional named slot (without `$`) if this parameter is a bare slot.
        slot_name: Option<String>,
        /// Raw type expression text.
        raw_ty: String,
    },
    /// Variadic parameter sequence (`$...pre`, `${...params{1..=3}}`).
    Variadic {
        /// Slot name (without `$`, or `"_"` for anonymous).
        name: String,
        /// Anonymous wildcard flag.
        anonymous: bool,
        /// Cardinality bounds.
        quant: SlotQuant,
    },
}

/// Lowers a surface Zed type expression string into a [`TypeId`] inside `arena`.
pub(crate) fn lower_type_str(
    src: &str,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<TypeId, PatError> {
    let mut ast_interner = Interner::new();
    let (ast, tid, errors) = parse_type(FileId(0), src.trim(), &mut ast_interner);
    if !errors.is_empty() {
        return Err(PatError::new(
            "E_PAT_SYNTAX",
            format!("invalid type expression `{src}`: {:?}", errors[0]),
        ));
    }
    Ok(lower_surf_type(&ast, &ast_interner, tid, arena, interner))
}

fn lower_surf_type(
    ast: &AstArena,
    ast_int: &Interner,
    tid: SurfTypeId,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> TypeId {
    let Some(ty) = ast.ty(tid) else {
        return arena.any;
    };
    match ty {
        SurfType::Infer | SurfType::Hole | SurfType::Error => arena.any,
        SurfType::Name(path) => {
            let name = path.last().map_or("", |s| ast_int.resolve_or_empty(*s));
            lower_named_type(name, arena)
        }
        SurfType::Atom(sym) => {
            let name = ast_int.resolve_or_empty(*sym);
            let s = interner.intern(name);
            arena.intern(TypeNode::Atom(s))
        }
        SurfType::AtomApply { name, args } => {
            let s = interner.intern(ast_int.resolve_or_empty(*name));
            let elems: Vec<TypeId> = args
                .iter()
                .map(|a| lower_surf_type(ast, ast_int, a.ty, arena, interner))
                .collect();
            let payload = if elems.len() == 1 {
                elems[0]
            } else {
                arena.intern(TypeNode::Tuple(elems.into_boxed_slice()))
            };
            arena.intern(TypeNode::AtomPayload { tag: s, payload })
        }
        SurfType::Or(parts) => {
            let ids: Vec<TypeId> = parts
                .iter()
                .map(|&p| lower_surf_type(ast, ast_int, p, arena, interner))
                .collect();
            arena.union(ids)
        }
        SurfType::And(parts) => {
            let ids: Vec<TypeId> = parts
                .iter()
                .map(|&p| lower_surf_type(ast, ast_int, p, arena, interner))
                .collect();
            arena.inter(ids)
        }
        SurfType::Diff { base, without } => {
            let la = lower_surf_type(ast, ast_int, *base, arena, interner);
            let lb = lower_surf_type(ast, ast_int, *without, arena, interner);
            arena.diff(la, lb)
        }
        SurfType::Not(inner) => {
            let li = lower_surf_type(ast, ast_int, *inner, arena, interner);
            arena.neg(li)
        }
        SurfType::Tuple(elems) => {
            let ids: Vec<TypeId> = elems
                .iter()
                .map(|&e| lower_surf_type(ast, ast_int, e, arena, interner))
                .collect();
            arena.intern(TypeNode::Tuple(ids.into_boxed_slice()))
        }
        SurfType::Array(elem) => {
            let le = lower_surf_type(ast, ast_int, *elem, arena, interner);
            arena.intern(TypeNode::Array {
                elem: le,
                len: None,
            })
        }
        SurfType::Arrow { params, ret, .. } => {
            let ps: Vec<TypeId> = params
                .iter()
                .map(|p| lower_surf_type(ast, ast_int, p.ty, arena, interner))
                .collect();
            let r = lower_surf_type(ast, ast_int, *ret, arena, interner);
            arena.intern(TypeNode::Fn {
                params: ps.into_boxed_slice(),
                ret: r,
            })
        }
        SurfType::Apply { path, args } => {
            let nm = path.last().map_or("", |s| ast_int.resolve_or_empty(*s));
            lower_apply_type(nm, args, ast, ast_int, arena, interner)
        }
        _ => arena.any,
    }
}

fn lower_apply_type(
    nm: &str,
    args: &[zed_syntax::ast::TypeArg],
    ast: &AstArena,
    ast_int: &Interner,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> TypeId {
    if nm == "Map" && args.len() == 2 {
        let k = lower_surf_type(ast, ast_int, args[0].ty, arena, interner);
        let v = lower_surf_type(ast, ast_int, args[1].ty, arena, interner);
        let never = arena.never;
        return arena.intern(TypeNode::Morphism {
            guarantee: never,
            permission: k,
            val: v,
            finite: true,
        });
    }
    if nm == "Set" && args.len() == 1 {
        let e = lower_surf_type(ast, ast_int, args[0].ty, arena, interner);
        return arena.intern(TypeNode::Set(e));
    }
    if nm == "BiMap" && args.len() == 2 {
        let k = lower_surf_type(ast, ast_int, args[0].ty, arena, interner);
        let v = lower_surf_type(ast, ast_int, args[1].ty, arena, interner);
        return arena.intern(TypeNode::BiMap {
            key: k,
            val: v,
            total: false,
        });
    }
    lower_named_type(nm, arena)
}

fn lower_named_type(name: &str, arena: &mut TypeArena) -> TypeId {
    match name {
        "_" | "Any" | "any" => arena.any,
        "never" | "Never" => arena.never,
        "unit" | "Unit" => arena.unit,
        "bool" | "Bool" => arena.bool_ty,
        "int" | "Int" => arena.int_ty,
        "rat" | "Rat" => arena.rat_ty,
        "f16" => arena.f16_ty,
        "bf16" => arena.bf16_ty,
        "f32" => arena.f32_ty,
        "f64" => arena.f64_ty,
        "Utf8String" | "string" | "String" | "str" => arena.str_ty,
        "Bytes" | "bytes" => arena.bytes_ty,
        "i8" => intern_int_width(arena, IntWidth::Signed(8)),
        "i16" => intern_int_width(arena, IntWidth::Signed(16)),
        "i32" => intern_int_width(arena, IntWidth::Signed(32)),
        "i64" => intern_int_width(arena, IntWidth::Signed(64)),
        "u8" => intern_int_width(arena, IntWidth::Unsigned(8)),
        "u16" => intern_int_width(arena, IntWidth::Unsigned(16)),
        "u32" => intern_int_width(arena, IntWidth::Unsigned(32)),
        "u64" => intern_int_width(arena, IntWidth::Unsigned(64)),
        _ => arena.any,
    }
}

/// Splits a top-level `params -> ret` signature string outside brackets/parens.
pub(super) fn split_top_level_arrow(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b'-' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Splits top-level comma-separated signature parameters into [`SigParamPat`]s.
pub(super) fn parse_sig_params(
    inner: &str,
    constraints: &BTreeMap<String, SlotConstraint>,
) -> Result<Vec<SigParamPat>, PatError> {
    if inner.trim().is_empty() {
        return Ok(Vec::new());
    }
    let parts = split_top_level(inner, b',');
    let mut out = Vec::with_capacity(parts.len());
    for part in parts {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if p.starts_with('$') {
            let lexed = lex_pattern(p, &BTreeMap::new(), &[], &[])?;
            if lexed.tokens.len() == 1
                && let Some(spec) = lexed.slots.first()
            {
                let mut quant = spec.quant;
                if let Some(c) = constraints.get(&spec.name) {
                    if let Some(lo) = c.min {
                        quant.min = lo;
                        quant.variadic = true;
                    }
                    if let Some(hi) = c.max {
                        quant.max = Some(hi);
                        quant.variadic = true;
                    }
                }
                if quant.variadic {
                    out.push(SigParamPat::Variadic {
                        name: spec.name.clone(),
                        anonymous: spec.anonymous,
                        quant,
                    });
                } else {
                    out.push(SigParamPat::Single {
                        slot_name: if spec.anonymous {
                            None
                        } else {
                            Some(spec.name.clone())
                        },
                        raw_ty: "_".to_owned(),
                    });
                }
                continue;
            }
        }
        out.push(SigParamPat::Single {
            slot_name: None,
            raw_ty: p.to_owned(),
        });
    }
    Ok(out)
}

/// Splits a string by `delim` at brace/paren/bracket depth 0.
pub(super) fn split_top_level(s: &str, delim: u8) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for i in 0..bytes.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b if b == delim && depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

/// Returns true if a declaration is marked `local` (non-exported).
pub(super) fn is_local_decl(arena: &AstArena, did: DeclId) -> bool {
    match arena.decl(did) {
        Some(
            Decl::Function { local, .. }
            | Decl::Method { local, .. }
            | Decl::Struct { local, .. }
            | Decl::Interface { local, .. }
            | Decl::TypeAlias { local, .. }
            | Decl::Bind { local, .. },
        ) => *local,
        Some(Decl::Annotated { decl, .. }) => is_local_decl(arena, *decl),
        _ => false,
    }
}
