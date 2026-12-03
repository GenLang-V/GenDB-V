//! Translation between two sorted text dictionaries (`base_tables::TCol::Dk`): for every entry of dictionary A, the
//! code of the equal entry of dictionary B, or `NO_ENTRY` when B has no such entry (and for A's NULL code, the
//! entry count). One merge walk over both sorted entry lists (`lex_cmp_slice` per step). Proof: B's entries before
//! the walk position are below A's current entry; an equal entry is found at the position, and a greater one there
//! leaves none equal after it (`lemma_dk_order`, transitivity of `lex_cmp`).
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use crate::spec::text::lex_cmp;
use crate::agent::storage_access::base_tables::*;
use crate::agent::values::sql_values::lex_cmp_slice;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

/// The translation of an entry that B does not hold (and of A's NULL code).
pub const NO_ENTRY: u32 = 0xffff_ffff;

pub open spec fn dmap_one(e: u32, d: int, ao: Seq<u64>, ab: Seq<u8>, bo: Seq<u64>, bb: Seq<u8>) -> bool {
    if e == NO_ENTRY {
        forall|f: int| 0 <= f < bo.len() - 1 ==> #[trigger] dk_entry(bo, bb, f) != dk_entry(ao, ab, d)
    } else {
        &&& (e as int) < bo.len() - 1
        &&& dk_entry(bo, bb, e as int) == dk_entry(ao, ab, d)
    }
}

pub open spec fn dmap_ok(m: Seq<u32>, ao: Seq<u64>, ab: Seq<u8>, bo: Seq<u64>, bb: Seq<u8>) -> bool {
    &&& m.len() == ao.len()
    &&& ao.len() >= 1
    &&& m[ao.len() - 1] == NO_ENTRY
    &&& forall|d: int| 0 <= d < ao.len() - 1 ==> dmap_one(#[trigger] m[d], d, ao, ab, bo, bb)
}

pub fn entry_of<'s>(offs: &[u64], bytes: &'s [u8], d: usize) -> (s: &'s [u8])
    requires
        dk_dict_wf(offs@, bytes@),
        d < offs@.len() - 1,
    ensures
        s@ == dk_entry(offs@, bytes@, d as int),
{
    let lo = offs[d];
    let hi = offs[d + 1];
    let _n = bytes.len();
    slice_subrange(bytes, lo as usize, hi as usize)
}

pub fn dk_map(ao: &[u64], ab: &[u8], bo: &[u64], bb: &[u8]) -> (m: Vec<u32>)
    requires
        dk_dict_wf(ao@, ab@),
        dk_dict_wf(bo@, bb@),
        bo@.len() < NO_ENTRY,
    ensures
        dmap_ok(m@, ao@, ab@, bo@, bb@),
{
    let na = ao.len() - 1;
    let nb = bo.len() - 1;
    let mut m: Vec<u32> = Vec::with_capacity(na + 1);
    let mut j: usize = 0;
    let mut i: usize = 0;
    while i < na
        invariant
            na == ao@.len() - 1,
            nb == bo@.len() - 1,
            dk_dict_wf(ao@, ab@),
            dk_dict_wf(bo@, bb@),
            bo@.len() < NO_ENTRY,
            i <= na,
            j <= nb,
            m@.len() == i,
            forall|d: int| 0 <= d < i ==> dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@),
            i < na ==> forall|f: int| 0 <= f < j ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), dk_entry(ao@, ab@, i as int)) < 0,
        decreases na - i,
    {
        let a = entry_of(ao, ab, i);
        let ghost ai = dk_entry(ao@, ab@, i as int);
        let mut c: i8 = 1;
        let mut go = true;
        while go && j < nb
            invariant
                na == ao@.len() - 1,
                nb == bo@.len() - 1,
                dk_dict_wf(ao@, ab@),
                dk_dict_wf(bo@, bb@),
                i < na,
                j <= nb,
                a@ == ai,
                ai == dk_entry(ao@, ab@, i as int),
                !go ==> j < nb && c as int == lex_cmp(dk_entry(bo@, bb@, j as int), ai) && c >= 0,
                forall|f: int| 0 <= f < j ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), ai) < 0,
            decreases nb - j + (if go { 1int } else { 0int }),
        {
            let b = entry_of(bo, bb, j);
            c = lex_cmp_slice(b, a);
            if c >= 0 {
                go = false;
            } else {
                j = j + 1;
            }
        }
        let e: u32 = if !go && c == 0 {
            proof {
                lemma_lex_cmp_zero(dk_entry(bo@, bb@, j as int), ai);
            }
            j as u32
        } else {
            proof {
                assert forall|f: int| 0 <= f < nb implies #[trigger] dk_entry(bo@, bb@, f) != ai by {
                    let bf = dk_entry(bo@, bb@, f);
                    if f < j {
                        lemma_lex_cmp_zero(bf, ai);
                    } else {
                        // j < nb and B[j] > A[i]; B[f] >= B[j]
                        assert(!go);
                        let bj = dk_entry(bo@, bb@, j as int);
                        assert(lex_cmp(bj, ai) > 0);
                        if f > j {
                            lemma_dk_order(bo@, bb@, j as int, f);
                            if bf == ai {
                                assert(lex_cmp(bj, bf) < 0);
                            }
                        } else {
                            lemma_lex_cmp_zero(bj, ai);
                        }
                    }
                }
            }
            NO_ENTRY
        };
        let ghost m0 = m@;
        m.push(e);
        proof {
            assert forall|d: int| 0 <= d < i + 1 implies dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@) by {
                if d < i {
                    assert(m@[d] == m0[d]);
                }
            }
            if i + 1 < na {
                let an = dk_entry(ao@, ab@, i + 1);
                lemma_dk_order(ao@, ab@, i as int, i + 1);
                assert forall|f: int| 0 <= f < j implies lex_cmp(#[trigger] dk_entry(bo@, bb@, f), an) < 0 by {
                    let bf = dk_entry(bo@, bb@, f);
                    assert(lex_cmp(bf, ai) < 0);
                    assert(lex_cmp(ai, an) < 0);
                    lemma_lex_cmp_trans(bf, ai, an);
                    lemma_lex_cmp_zero(bf, an);
                    if bf == an {
                        lemma_lex_cmp_antisym(ai, an);
                    }
                }
            }
        }
        i = i + 1;
    }
    let ghost m1 = m@;
    m.push(NO_ENTRY);
    proof {
        assert forall|d: int| 0 <= d < ao@.len() - 1 implies dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@) by {
            assert(m@[d] == m1[d]);
        }
    }
    m
}

} // verus!
