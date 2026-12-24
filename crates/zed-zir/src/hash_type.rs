//! Zero-allocation leaf fast-path and scratch-reusing iterative [`ZirType`]
//! BLAKE3 hasher for [`super::hash_edge_fact`].

use zed_hash::Hasher;
use zed_intern::Interner;

use crate::facts::ZirType;

fn try_hash_leaf_type(h: &mut Hasher, ty: &ZirType, interner: &Interner) -> bool {
    match ty {
        ZirType::Unknown => h.write_tag(0),
        ZirType::Unit => h.write_tag(1),
        ZirType::Bool => h.write_tag(2),
        ZirType::Int => h.write_tag(3),
        ZirType::Rat => h.write_tag(4),
        ZirType::F64 => h.write_tag(5),
        ZirType::F32 => h.write_tag(6),
        ZirType::Str => h.write_tag(7),
        ZirType::Bytes => h.write_tag(8),
        ZirType::Atom(opt) => h.write_variant(9, |h| {
            h.write_option(opt.as_ref(), |h, &s| {
                h.write_str(interner.resolve_or_empty(s));
            });
        }),
        ZirType::State(sym) => {
            h.write_variant(10, |h| h.write_str(interner.resolve_or_empty(*sym)));
        }
        _ => return false,
    }
    true
}

/// Hashes a [`ZirType`] iteratively using an explicit stack (zero native recursion).
pub fn hash_type(h: &mut Hasher, root: &ZirType, interner: &Interner) {
    let mut stack = Vec::new();
    hash_type_with_scratch(h, root, interner, &mut stack);
}

/// Hashes a [`ZirType`] iteratively reusing `stack` (zero per-call heap allocs
/// on leaves and already-sorted `Record` types).
pub(crate) fn hash_type_with_scratch<'a>(
    h: &mut Hasher,
    root: &'a ZirType,
    interner: &Interner,
    stack: &mut Vec<&'a ZirType>,
) {
    if try_hash_leaf_type(h, root, interner) {
        return;
    }
    stack.clear();
    stack.push(root);
    while let Some(ty) = stack.pop() {
        if try_hash_leaf_type(h, ty, interner) {
            continue;
        }
        match ty {
            ZirType::Tuple(elems) => {
                h.write_tag(11);
                h.write_u64(elems.len() as u64);
                stack.extend(elems.iter().rev());
            }
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => {
                h.write_tag(match ty {
                    ZirType::Array(_) => 12,
                    ZirType::Set(_) => 17,
                    _ => 18,
                });
                stack.push(elem);
            }
            ZirType::Function { params, results } => {
                h.write_tag(13);
                h.write_u64(params.len() as u64);
                h.write_u64(results.len() as u64);
                stack.extend(results.iter().rev());
                stack.extend(params.iter().rev());
            }
            ZirType::Union(alts) => {
                h.write_tag(14);
                h.write_u64(alts.len() as u64);
                stack.extend(alts.iter().rev());
            }
            ZirType::Record(fields) => {
                h.write_tag(15);
                h.write_u64(fields.len() as u64);
                let sorted = fields.len() <= 1
                    || fields.windows(2).all(|w| {
                        interner.resolve_or_empty(w[0].0) <= interner.resolve_or_empty(w[1].0)
                    });
                if sorted {
                    for (name, _) in fields {
                        h.write_str(interner.resolve_or_empty(*name));
                    }
                    for (_, fty) in fields.iter().rev() {
                        stack.push(fty);
                    }
                } else {
                    let mut ordered: Vec<(&str, &ZirType)> = fields
                        .iter()
                        .map(|(name, fty)| (interner.resolve_or_empty(*name), fty))
                        .collect();
                    ordered.sort_by(|a, b| a.0.cmp(b.0));
                    for (name_str, _) in &ordered {
                        h.write_str(name_str);
                    }
                    for (_, fty) in ordered.into_iter().rev() {
                        stack.push(fty);
                    }
                }
            }
            ZirType::Map(k, v) => {
                h.write_tag(16);
                stack.push(v);
                stack.push(k);
            }
            _ => {}
        }
    }
}
