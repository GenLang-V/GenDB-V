//! Flat columns of a block list on the calling thread by whole-slice appends (`chunked_tuple_lists::chunks_flat` when its
//! columns are not filled by worker tasks): each block's slot column is one contiguous run of its storage (a strided
//! block keeps slot `j` at `data[j * stride .. j * stride + cnt]`, a column block in `cols[j][0 .. cnt]`), so the flat
//! column is the blocks' runs appended in order (`extend_from_slice`, a memory copy), with no zero fill and no
//! per-entry indexed store. Meaning: the same as `chunked_tuple_lists::FlatTask::post` (entry `offs[B] + R` is slot `slot` of
//! tuple `R` of block `B`).
use vstd::prelude::*;
use std::sync::Arc;
use vstd::slice::slice_subrange;
use crate::agent::joins::chunked_tuple_lists::{
    Blk, blk_wf, bcnt, bval, lemma_slot_lt, bat, offs_ok, bsv, bpos, ocell, FlatTask
};
use crate::gendb_entry::parallel::WorkerTask;

verus! {

fn blk_run(b: &Blk, slot: usize, Ghost(ns): Ghost<int>) -> (s: &[u32])
    requires blk_wf(*b, ns), slot < ns,
    ensures
        s@.len() == bcnt(*b),
        forall|r: int| 0 <= r < bcnt(*b) ==> #[trigger] s@[r] == bval(*b, slot as int, r),
{
    match b {
        Blk::S { data, stride, cnt } => {
            let st = *stride;
            let c = *cnt;
            if st == 0 {
                proof { assert(c == 0); }
                return slice_subrange(data.as_slice(), 0, 0);
            }
            let dl = data.len();
            proof {
                lemma_slot_lt(slot as int, ns, st as int, 0, data@.len() as int);
                assert(slot * st + st <= ns * st);
                assert(ns * st <= data@.len());
                assert(slot * st + c <= dl);
            }
            let off = slot * st;
            let s = slice_subrange(data.as_slice(), off, off + c);
            proof {
                assert forall|r: int| 0 <= r < c implies #[trigger] s@[r] == bval(*b, slot as int, r) by {
                    assert(s@[r] == data@[off + r]);
                    assert(bat(data@, st as int, slot as int, r) == data@[slot * st + r]);
                }
            }
            s
        },
        Blk::C { cols, cnt } => {
            let c = *cnt;
            proof { assert(cols@[slot as int]@.len() >= c); }
            let s = slice_subrange(cols[slot].as_slice(), 0, c);
            proof {
                assert forall|r: int| 0 <= r < c implies #[trigger] s@[r] == bval(*b, slot as int, r) by {
                    assert(s@[r] == cols@[slot as int]@[r]);
                }
            }
            s
        },
    }
}

pub fn flat_extend(bs: &Vec<Arc<Blk>>, offs: &Vec<usize>, slot: usize, ns: usize) -> (o: Vec<u32>)
    requires
        offs_ok(bsv(bs@), offs@),
        slot < ns,
        forall|B: int| 0 <= B < bs@.len() ==> #[trigger] blk_wf(bsv(bs@)[B], ns as int),
    ensures
        o@.len() == offs@[bs@.len() as int],
        forall|B: int, R: int| #[trigger] bpos(bsv(bs@), B, R) ==> ocell(o@, offs@[B] as int, R) == bval(bsv(bs@)[B], slot as int, R),
{
    let ghost bv = bsv(bs@);
    let nb = bs.len();
    let total = offs[nb];
    let mut o: Vec<u32> = Vec::with_capacity(total);
    let mut bi: usize = 0;
    while bi < nb
        invariant
            nb == bs@.len(),
            bv == bsv(bs@),
            offs_ok(bv, offs@),
            slot < ns,
            forall|B: int| 0 <= B < nb ==> #[trigger] blk_wf(bv[B], ns as int),
            bi <= nb,
            o@.len() == offs@[bi as int],
            forall|B: int, R: int| #[trigger] bpos(bv, B, R) && B < bi ==> ocell(o@, offs@[B] as int, R) == bval(bv[B], slot as int, R),
        decreases nb - bi,
    {
        let b: &Blk = &*bs[bi];
        proof {
            assert(bv[bi as int] == *b);
            assert(blk_wf(bv[bi as int], ns as int));
            assert(offs@[bi + 1] as int == offs@[bi as int] + bcnt(bv[bi as int]));
        }
        let s = blk_run(b, slot, Ghost(ns as int));
        let ghost before = o@;
        o.extend_from_slice(s);
        proof {
            assert forall|j: int| 0 <= j < s@.len() implies #[trigger] o@[before.len() + j] == s@[j] by {
                assert(vstd::pervasive::cloned::<u32>(s@[j], o@[before.len() + j]));
            }
            assert(o@ =~= before + s@);
            assert forall|B: int, R: int| #[trigger] bpos(bv, B, R) && B < bi + 1 implies
                ocell(o@, offs@[B] as int, R) == bval(bv[B], slot as int, R) by {
                if B < bi {
                    assert(offs@[B + 1] as int == offs@[B] + bcnt(bv[B]));
                    assert(offs@[B + 1] <= offs@[bi as int]);
                    assert(o@[offs@[B] + R] == before[offs@[B] + R]);
                } else {
                    assert(B == bi);
                    assert(o@[offs@[B] + R] == s@[R]);
                }
            }
        }
        bi = bi + 1;
    }
    o
}

pub fn run_flat_ext(tasks: Vec<FlatTask>) -> (outs: Vec<Vec<u32>>)
    requires forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        outs@.len() == tasks@.len(),
        forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let n = tasks.len();
    let mut outs: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == tasks@.len(),
            i <= n,
            outs@.len() == i,
            forall|j: int| 0 <= j < n ==> #[trigger] tasks@[j].pre(),
            forall|j: int| 0 <= j < i ==> #[trigger] tasks@[j].post(outs@[j]),
        decreases n - i,
    {
        let t = &tasks[i];
        proof { assert(t.pre()); }
        let o = flat_extend(&*t.bs, &*t.offs, t.slot, t.ns);
        outs.push(o);
        proof {
            assert(tasks@[i as int].post(outs@[i as int]));
        }
        i = i + 1;
    }
    outs
}

} // verus!
