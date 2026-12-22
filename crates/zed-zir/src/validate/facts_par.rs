//! Parallel `edge_facts` domain, cost, and `ZirType` well-formedness validation
//! for [`super::check_tables_and_facts`].

use zed_ds::Id;
use zed_hash::FastHashSet;

use crate::error::ZirError;
use crate::facts::{AliasClass, EdgeFact, ZirType};
use crate::ir::{ValueId, ZirModule};

const MIN_PARALLEL_FACTS: usize = 8192;

fn validate_thread_count() -> usize {
    if let Ok(raw) = std::env::var("ZED_CODEGEN_THREADS")
        && let Ok(n) = raw.trim().parse::<usize>()
    {
        return n.max(1);
    }
    std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(16)
}

fn is_leaf_type(ty: &ZirType) -> bool {
    !matches!(
        ty,
        ZirType::Record(_)
            | ZirType::Tuple(_)
            | ZirType::Union(_)
            | ZirType::Array(_)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Map(_, _)
            | ZirType::Function { .. }
    )
}

fn check_type_well_formed<'a>(
    vid: ValueId,
    root: &'a ZirType,
    stack: &mut Vec<&'a ZirType>,
    seen: &mut FastHashSet<zed_intern::SymId>,
) -> Result<(), ZirError> {
    if is_leaf_type(root) {
        return Ok(());
    }
    stack.clear();
    stack.push(root);
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Record(fields) => {
                let strictly_sorted =
                    fields.len() <= 1 || fields.windows(2).all(|w| w[0].0 < w[1].0);
                if strictly_sorted {
                    for (_, fty) in fields {
                        if !is_leaf_type(fty) {
                            stack.push(fty);
                        }
                    }
                    continue;
                }
                let dup = if fields.len() > 8 {
                    seen.clear();
                    seen.reserve(fields.len());
                    fields.iter().any(|(sym, fty)| {
                        if !is_leaf_type(fty) {
                            stack.push(fty);
                        }
                        !seen.insert(*sym)
                    })
                } else {
                    fields.iter().enumerate().any(|(i, (sym, fty))| {
                        if !is_leaf_type(fty) {
                            stack.push(fty);
                        }
                        fields[..i].iter().any(|(prev, _)| prev == sym)
                    })
                };
                if dup {
                    return Err(ZirError::InvalidEdgeFact {
                        value: vid,
                        reason: "record type contains duplicate field name",
                    });
                }
            }
            ZirType::Tuple(items) | ZirType::Union(items) => {
                for item in items {
                    if !is_leaf_type(item) {
                        stack.push(item);
                    }
                }
            }
            ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => {
                if !is_leaf_type(elem) {
                    stack.push(elem);
                }
            }
            ZirType::Map(k, v) => {
                if !is_leaf_type(k) {
                    stack.push(k);
                }
                if !is_leaf_type(v) {
                    stack.push(v);
                }
            }
            ZirType::Function { params, results } => {
                for p in params {
                    if !is_leaf_type(p) {
                        stack.push(p);
                    }
                }
                for r in results {
                    if !is_leaf_type(r) {
                        stack.push(r);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn check_fact_slice(
    facts: &[EdgeFact],
    base_idx: usize,
    region_count: usize,
) -> Result<(), ZirError> {
    let mut type_stack: Vec<&ZirType> = Vec::new();
    let mut field_seen: FastHashSet<zed_intern::SymId> = FastHashSet::default();
    for (off, fact) in facts.iter().enumerate() {
        let vid = ValueId(u32::try_from(base_idx + off).unwrap_or(u32::MAX));
        if let AliasClass::Region(rid) = fact.alias
            && rid.index() >= region_count
        {
            return Err(ZirError::RegionOutOfBounds {
                region: rid,
                count: region_count,
            });
        }
        let bad_fact = fact
            .domain
            .as_ref()
            .and_then(|dom| {
                if dom
                    .interval
                    .as_ref()
                    .is_some_and(|iv| iv.is_inverted() && !dom.is_bottom)
                {
                    Some("inverted integer interval on non-bottom domain")
                } else if dom.congruence.as_ref().is_some_and(|c| !c.is_valid()) {
                    Some("invalid congruence modulus or remainder")
                } else if dom
                    .finite_set
                    .as_ref()
                    .is_some_and(|v| v.windows(2).any(|w| w[0] >= w[1]))
                {
                    Some("finite_set must be strictly ascending without duplicates")
                } else {
                    None
                }
            })
            .or_else(|| (!fact.cost.is_valid()).then_some("invalid WorkSpan cost hint"));
        if let Some(reason) = bad_fact {
            return Err(ZirError::InvalidEdgeFact { value: vid, reason });
        }
        check_type_well_formed(vid, &fact.ty, &mut type_stack, &mut field_seen)?;
    }
    Ok(())
}

/// Validates every [`EdgeFact`] in `module.edge_facts`, splitting across CPU cores
/// deterministically when the table is large.
pub(super) fn check_edge_facts_parallel(module: &ZirModule) -> Result<(), ZirError> {
    let total = module.edge_facts.len();
    let region_count = module.regions.len();
    let threads = validate_thread_count();
    if total < MIN_PARALLEL_FACTS || threads <= 1 {
        return check_fact_slice(&module.edge_facts, 0, region_count);
    }
    let chunk_size = total.div_ceil(threads).max(4096);
    let chunks: Vec<(usize, &[EdgeFact])> = module
        .edge_facts
        .chunks(chunk_size)
        .enumerate()
        .map(|(ci, sl)| (ci * chunk_size, sl))
        .collect();
    let results: Vec<Result<(), ZirError>> = std::thread::scope(|s| {
        let handles: Vec<_> = chunks
            .iter()
            .map(|&(base, slice)| s.spawn(move || check_fact_slice(slice, base, region_count)))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or(Ok(())))
            .collect()
    });
    for res in results {
        res?;
    }
    Ok(())
}
