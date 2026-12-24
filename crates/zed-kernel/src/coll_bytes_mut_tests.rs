//! Unit tests for `coll_bytes_mut` reference semantics and error paths.

#![forbid(unsafe_code)]

use zed_intern::Interner;

use super::*;

fn atoms() -> BuiltinAtoms {
    let mut i = Interner::new();
    BuiltinAtoms::from_interner(&mut i)
}
fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}
fn uv(n: u64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn bytes_mut_roundtrip_and_oob() -> Result<(), KernelError> {
    let mut fam = FamilyArena::default();
    let a = atoms();
    let oob = Value::atom(a.out_of_bounds);
    let b0 = eval_bytes_mut_prim(&fam, Prim::BytesWithCap, vec![iv(32)], a)?;
    assert_eq!(b0, Value::Bytes(vec![]));
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesWithCap, vec![iv(-1)], a)?,
        oob
    );
    let b1 = eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![b0, iv(0xAB)], a)?;
    let b2 = eval_bytes_mut_prim(&fam, Prim::BytesPushU32Le, vec![b1, uv(0x0403_0201)], a)?;
    let big = 0xFE00_1122_3344_5566u64;
    let b3 = eval_bytes_mut_prim(&fam, Prim::BytesPushU64Le, vec![b2, uv(big)], a)?;
    let built = fam.pbytes.build_from_vec(vec![9, 8, 7, 6]);
    let pb = Value::Lazy(fam.alloc_pbytes(built));
    let b4 = eval_bytes_mut_prim(
        &fam,
        Prim::BytesAppendSlice,
        vec![b3, pb.clone(), iv(1), iv(3)],
        a,
    )?;
    // Lazy PBytes as slot 0 + shift OOB edge cases
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesPush,
            vec![pb.clone(), Value::atom(a.out_of_bounds)],
            a
        )?,
        oob
    );
    let b5 = eval_bytes_mut_prim(&fam, Prim::BytesSetAt, vec![b4, iv(0), iv(0xCD)], a)?;
    let b6 = eval_bytes_mut_prim(
        &fam,
        Prim::BytesShiftRange,
        vec![b5, iv(1), iv(2), iv(4)],
        a,
    )?;
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesGetU32Le, vec![b6.clone(), iv(2)], a)?,
        uv(0x0403_0201)
    );
    let b_u64 = eval_bytes_mut_prim(
        &fam,
        Prim::BytesPushU64Le,
        vec![Value::Bytes(vec![]), uv(big)],
        a,
    )?;
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesGetU64Le, vec![b_u64, iv(0)], a)?,
        uv(big)
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![b6.clone(), iv(256)], a)?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesPushU32Le,
            vec![b6.clone(), uv(u64::from(u32::MAX) + 1)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesPushU64Le, vec![b6.clone(), iv(-1)], a)?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesSetAt, vec![b6.clone(), iv(99), iv(1)], a)?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesSetAt, vec![b6.clone(), iv(-1), iv(1)], a)?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![b6.clone(), iv(0), iv(99), iv(2)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![b6.clone(), iv(99), iv(0), iv(2)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![b6.clone(), iv(-1), iv(0), iv(1)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![b6.clone(), b6.clone(), iv(3), iv(1)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![b6.clone(), b6.clone(), iv(-1), iv(1)],
            a
        )?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesGetU32Le, vec![b6.clone(), iv(99)], a)?,
        oob
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesGetU64Le, vec![b6, iv(-1)], a)?,
        oob
    );
    Ok(())
}

#[test]
fn bytes_mut_atoms_and_errors() -> Result<(), KernelError> {
    let fam = FamilyArena::default();
    let a = atoms();
    let err = Value::atom(a.out_of_bounds);
    let bs = Value::Bytes(vec![1, 2, 3, 4]);
    let bt = Value::Bool(true);
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesWithCap, vec![err.clone()], a)?,
        err
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![err.clone(), iv(1)], a)?,
        err
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![bs.clone(), err.clone(), iv(0), iv(1)],
            a
        )?,
        err
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesSetAt,
            vec![bs.clone(), err.clone(), iv(1)],
            a
        )?,
        err
    );
    assert_eq!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![bs.clone(), err.clone(), iv(0), iv(1)],
            a
        )?,
        err
    );
    assert_eq!(
        eval_bytes_mut_prim(&fam, Prim::BytesGetU32Le, vec![bs.clone(), err.clone()], a)?,
        err
    );

    // Arity & type error paths across every UMP-8 bytes helper
    for prim in [
        Prim::BytesWithCap,
        Prim::BytesPush,
        Prim::BytesAppendSlice,
        Prim::BytesSetAt,
        Prim::BytesShiftRange,
        Prim::BytesGetU32Le,
        Prim::Add,
    ] {
        assert!(eval_bytes_mut_prim(&fam, prim, vec![], a).is_err());
    }
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesWithCap, vec![bt.clone()], a).is_err());
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![bt.clone(), iv(1)], a).is_err());
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![bs.clone(), bt.clone()], a).is_err());
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesPush, vec![err, bt.clone()], a).is_err());
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![bt.clone(), bs.clone(), iv(0), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![bs.clone(), bt.clone(), iv(0), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![bs.clone(), bs.clone(), bt.clone(), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesAppendSlice,
            vec![bs.clone(), bs.clone(), iv(0), bt.clone()],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(&fam, Prim::BytesSetAt, vec![bt.clone(), iv(0), iv(1)], a).is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesSetAt,
            vec![bs.clone(), bt.clone(), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesSetAt,
            vec![bs.clone(), iv(0), bt.clone()],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![bt.clone(), iv(0), iv(0), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![bs.clone(), bt.clone(), iv(0), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![bs.clone(), iv(0), bt.clone(), iv(1)],
            a
        )
        .is_err()
    );
    assert!(
        eval_bytes_mut_prim(
            &fam,
            Prim::BytesShiftRange,
            vec![bs.clone(), iv(0), iv(0), bt.clone()],
            a
        )
        .is_err()
    );
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesGetU32Le, vec![bt.clone(), iv(0)], a).is_err());
    assert!(eval_bytes_mut_prim(&fam, Prim::BytesGetU32Le, vec![bs, bt], a).is_err());
    Ok(())
}
