//! Deterministic, zero-lock multi-core parallel helpers built on [`std::thread::scope`].
//!
//! All helpers preserve exact input index ordering (`0..items.len()`), return the
//! first error in deterministic index order, avoid hidden global state and locks,
//! and honor `ZED_COMPILE_JOBS` (falling back to `ZED_CODEGEN_THREADS`, then
//! [`std::thread::available_parallelism`]).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

/// Primary environment variable overriding compiler worker parallelism.
pub const ENV_COMPILE_JOBS: &str = "ZED_COMPILE_JOBS";

/// Legacy environment variable alias overriding compiler/codegen worker count.
pub const ENV_CODEGEN_THREADS: &str = "ZED_CODEGEN_THREADS";

/// Resolves the effective worker thread count from `ZED_COMPILE_JOBS`,
/// `ZED_CODEGEN_THREADS`, or [`std::thread::available_parallelism`] (minimum `1`).
#[must_use]
pub fn compile_jobs() -> usize {
    let primary = std::env::var(ENV_COMPILE_JOBS).ok();
    let fallback = std::env::var(ENV_CODEGEN_THREADS).ok();
    let avail = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1);
    parse_jobs_override(primary.as_deref(), fallback.as_deref(), avail)
}

/// Resolves [`compile_jobs`] capped to at most `max_workers` (minimum `1`).
#[must_use]
pub fn compile_jobs_capped(max_workers: usize) -> usize {
    compile_jobs().min(max_workers.max(1))
}

/// Pure worker-count resolver taking optional env overrides and available cores.
#[must_use]
pub fn parse_jobs_override(primary: Option<&str>, fallback: Option<&str>, avail: usize) -> usize {
    for raw in [primary, fallback].into_iter().flatten() {
        if let Ok(n) = raw.trim().parse::<usize>() {
            return n.max(1);
        }
    }
    avail.max(1)
}

/// Maps `f` over `items` across [`compile_jobs`] threads using lock-free atomic
/// work stealing, returning outputs in exact deterministic `0..items.len()` order.
pub fn par_map_ordered<T, R, E, F>(items: &[T], min_items: usize, f: F) -> Result<Vec<R>, E>
where
    T: Sync,
    R: Send,
    E: Send,
    F: Fn(&T) -> Result<R, E> + Sync,
{
    par_map_ordered_with_jobs(items, compile_jobs(), min_items, f)
}

/// Maps `f` over `items` using an explicit `jobs` worker budget, returning outputs
/// in exact deterministic `0..items.len()` order and propagating the lowest-index error.
pub fn par_map_ordered_with_jobs<T, R, E, F>(
    items: &[T],
    jobs: usize,
    min_items: usize,
    f: F,
) -> Result<Vec<R>, E>
where
    T: Sync,
    R: Send,
    E: Send,
    F: Fn(&T) -> Result<R, E> + Sync,
{
    let n = items.len();
    if n == 0 {
        return Ok(Vec::new());
    }
    if n < min_items.max(2) || jobs <= 1 {
        let mut out = Vec::with_capacity(n);
        for item in items {
            out.push(f(item)?);
        }
        return Ok(out);
    }
    let workers = jobs.min(n);
    let next = AtomicUsize::new(0);
    let batches: Vec<Vec<(usize, Result<R, E>)>> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                let next_ref = &next;
                let f_ref = &f;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        if idx >= n {
                            break;
                        }
                        local.push((idx, f_ref(&items[idx])));
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(batch) => batch,
                Err(payload) => std::panic::resume_unwind(payload),
            })
            .collect()
    });
    reassemble_ordered(n, batches)
}

/// Maps `f` over `items` with per-worker reusable scratch state `S` and greedy
/// longest-processing-time (LPT) partitioning, preserving exact `0..items.len()` order.
pub fn par_map_lpt_stateful<T, S, R, E, W, Init, F>(
    items: Vec<T>,
    weight: W,
    jobs: usize,
    min_items: usize,
    init_state: Init,
    f: F,
) -> Result<Vec<R>, E>
where
    T: Send,
    R: Send,
    E: Send,
    W: Fn(&T) -> usize,
    Init: Fn() -> S + Sync,
    F: Fn(&mut S, T) -> Result<R, E> + Sync,
{
    let n = items.len();
    if n == 0 {
        return Ok(Vec::new());
    }
    if n < min_items.max(2) || jobs <= 1 {
        let mut state = init_state();
        let mut out = Vec::with_capacity(n);
        for item in items {
            out.push(f(&mut state, item)?);
        }
        return Ok(out);
    }
    let workers = jobs.min(n);
    let mut indexed: Vec<(usize, usize, T)> = items
        .into_iter()
        .enumerate()
        .map(|(i, item)| (i, weight(&item), item))
        .collect();
    indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let mut buckets: Vec<Vec<(usize, T)>> = (0..workers).map(|_| Vec::new()).collect();
    let mut loads = vec![0usize; workers];
    for (idx, w, item) in indexed {
        let best = loads
            .iter()
            .enumerate()
            .min_by_key(|&(_, &load)| load)
            .map_or(0, |(bi, _)| bi);
        loads[best] = loads[best].saturating_add(w.max(1));
        buckets[best].push((idx, item));
    }
    let batches: Vec<Vec<(usize, Result<R, E>)>> = std::thread::scope(|s| {
        let init_ref = &init_state;
        let f_ref = &f;
        let handles: Vec<_> = buckets
            .into_iter()
            .map(|bucket| {
                s.spawn(move || {
                    let mut state = init_ref();
                    let mut local = Vec::with_capacity(bucket.len());
                    for (idx, item) in bucket {
                        local.push((idx, f_ref(&mut state, item)));
                    }
                    local
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(batch) => batch,
                Err(payload) => std::panic::resume_unwind(payload),
            })
            .collect()
    });
    reassemble_ordered(n, batches)
}

/// Evaluates `f(base_index, chunk)` over fixed-size chunks of `items` in parallel,
/// returning chunk results in exact ascending chunk order regardless of `jobs`.
pub fn par_chunks_ordered_with_jobs<T, R, E, F>(
    items: &[T],
    chunk_size: usize,
    jobs: usize,
    f: F,
) -> Result<Vec<R>, E>
where
    T: Sync,
    R: Send,
    E: Send,
    F: Fn(usize, &[T]) -> Result<R, E> + Sync,
{
    let step = chunk_size.max(1);
    let chunks: Vec<(usize, &[T])> = items
        .chunks(step)
        .enumerate()
        .map(|(ci, slice)| (ci * step, slice))
        .collect();
    par_map_ordered_with_jobs(&chunks, jobs, 2, |&(base, slice)| f(base, slice))
}

fn reassemble_ordered<R, E>(
    n: usize,
    batches: Vec<Vec<(usize, Result<R, E>)>>,
) -> Result<Vec<R>, E> {
    let mut slots: Vec<Option<Result<R, E>>> = (0..n).map(|_| None).collect();
    for batch in batches {
        for (idx, res) in batch {
            if let Some(slot) = slots.get_mut(idx) {
                *slot = Some(res);
            }
        }
    }
    let mut out = Vec::with_capacity(n);
    for res in slots.into_iter().flatten() {
        out.push(res?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_jobs_override_precedence_and_floor() {
        assert_eq!(parse_jobs_override(Some("4"), Some("8"), 16), 4);
        assert_eq!(parse_jobs_override(Some("0"), Some("8"), 16), 1);
        assert_eq!(parse_jobs_override(Some("bad"), Some("6"), 16), 6);
        assert_eq!(parse_jobs_override(None, Some(" 3 "), 16), 3);
        assert_eq!(parse_jobs_override(None, None, 12), 12);
        assert_eq!(parse_jobs_override(None, None, 0), 1);
        assert!(compile_jobs() >= 1);
        assert!(compile_jobs_capped(4) <= 4);
    }

    #[test]
    fn par_map_and_lpt_are_deterministic_across_thread_counts() {
        let data: Vec<u64> = (0..64).collect();
        let serial: Vec<u64> =
            par_map_ordered_with_jobs(&data, 1, 2, |&x| Ok::<_, usize>(x * x + 7)).expect("serial");
        let par4: Vec<u64> =
            par_map_ordered_with_jobs(&data, 4, 2, |&x| Ok::<_, usize>(x * x + 7)).expect("par4");
        assert_eq!(serial, par4);

        let lpt1: Vec<u64> = par_map_lpt_stateful(
            data.clone(),
            |&x| usize::try_from(x % 11).unwrap_or(1),
            1,
            2,
            || 7u64,
            |bias, x| Ok::<_, usize>(x * x + *bias),
        )
        .expect("lpt1");
        let lpt4: Vec<u64> = par_map_lpt_stateful(
            data,
            |&x| usize::try_from(x % 11).unwrap_or(1),
            4,
            2,
            || 7u64,
            |bias, x| Ok::<_, usize>(x * x + *bias),
        )
        .expect("lpt4");
        assert_eq!(lpt1, serial);
        assert_eq!(lpt4, serial);
    }

    #[test]
    fn par_map_propagates_lowest_index_error_and_chunks_order() {
        let items: Vec<usize> = (0..32).collect();
        let err1 =
            par_map_ordered_with_jobs(
                &items,
                1,
                2,
                |&x| {
                    if x == 9 || x == 21 { Err(x) } else { Ok(x) }
                },
            );
        let err4 =
            par_map_ordered_with_jobs(
                &items,
                4,
                2,
                |&x| {
                    if x == 9 || x == 21 { Err(x) } else { Ok(x) }
                },
            );
        assert_eq!(err1, Err(9));
        assert_eq!(err4, Err(9));

        let c1 = par_chunks_ordered_with_jobs(&items, 5, 1, |base, sl| {
            Ok::<_, ()>((base, sl.iter().sum::<usize>()))
        })
        .expect("c1");
        let c4 = par_chunks_ordered_with_jobs(&items, 5, 4, |base, sl| {
            Ok::<_, ()>((base, sl.iter().sum::<usize>()))
        })
        .expect("c4");
        assert_eq!(c1, c4);
        assert_eq!(c1.len(), 7);
    }
}
