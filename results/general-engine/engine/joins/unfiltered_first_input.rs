//! The first input of a join without a filter of its own (every row a candidate), as blocks of consecutive row ids
//! filled by worker tasks: no serial list of all its rows (a list of 40M ids costs ~60 ms on one thread), the join
//! loop starts over blocks.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{setup_ok, cand_ok, unit_set, good, lemma_good_shaped, lemma_cand_lt};
use crate::agent::joins::chunked_tuple_lists::{
    Blk, offs_ok, blk_wf, bpos, bval, bsv, bcnt, chunks_exact, sl_ok, btup, lemma_offs_find
};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::relations::tuple_lists::single_tuple;

verus! {

/// Fills `out` with the ids `lo, lo + 1, ...`.
pub struct IotaTask {
    pub lo: usize,
    pub out: Vec<u32>,
}

impl WorkerTask for IotaTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        self.lo + self.out@.len() < NULL_ID
    }

    open spec fn post(&self, o: Vec<u32>) -> bool {
        &&& o@.len() == self.out@.len()
        &&& forall|r: int| 0 <= r < o@.len() ==> #[trigger] o@[r] as int == self.lo + r
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, (self.lo as u64).saturating_add(self.out.len() as u64))
    }

    fn run(self) -> (o: Vec<u32>) {
        let IotaTask { lo, out } = self;
        let mut out = out;
        let n = out.len();
        let mut r: usize = 0;
        while r < n
            invariant
                lo + n < NULL_ID,
                n == out@.len(),
                r <= n,
                forall|r2: int| 0 <= r2 < r ==> #[trigger] out@[r2] as int == lo + r2,
            decreases n - r,
        {
            out[r] = (lo + r) as u32;
            r = r + 1;
        }
        out
    }
}

/// Blocks of one slot holding the ids `0 .. len` in order: block `B` holds `offs[B] .. offs[B + 1]`.
pub open spec fn iota_blks(bs: Seq<Blk>, offs: Seq<usize>, len: int) -> bool {
    &&& offs_ok(bs, offs)
    &&& offs[bs.len() as int] == len
    &&& forall|B: int| 0 <= B < bs.len() ==> #[trigger] blk_wf(bs[B], 1)
    &&& forall|B: int, R: int| #[trigger] bpos(bs, B, R) ==> bval(bs[B], 0, R) as int == offs[B] + R
}

/// The ids `0 .. len` as about `workers` blocks filled by worker tasks (`None`: a failed worker join).
pub fn iota_blocks(len: usize, workers: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<Arc<Blk>>, Ghost<Seq<usize>>)>)
    requires
        2 <= workers <= MAX_WORKERS,
        len < NULL_ID,
    ensures
        r matches Some((bs, offs)) ==> iota_blks(bsv(bs@), offs@, len as int),
{
    let seg: usize = len / workers + 1;
    let mut tasks: Vec<IotaTask> = Vec::new();
    let ghost mut offs: Seq<usize> = seq![0usize];
    let mut lo: usize = 0;
    while lo < len && tasks.len() < workers
        invariant
            2 <= workers <= MAX_WORKERS,
            len < NULL_ID,
            seg >= 1,
            lo <= len,
            tasks@.len() <= workers,
            offs.len() == tasks@.len() + 1,
            offs[0] == 0,
            offs[tasks@.len() as int] == lo,
            forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre() && tasks@[t].lo == offs[t]
                && offs[t + 1] as int == offs[t] + tasks@[t].out@.len() && tasks@[t].out@.len() > 0,
        decreases len - lo,
    {
        let n: usize = if len - lo < seg { len - lo } else { seg };
        let out: Vec<u32> = vec![0u32; n];
        let ghost t0 = tasks@;
        tasks.push(IotaTask { lo, out });
        proof {
            offs = offs.push((lo + n) as usize);
            assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() && tasks@[t].lo == offs[t]
                && offs[t + 1] as int == offs[t] + tasks@[t].out@.len() && tasks@[t].out@.len() > 0 by {
                if t < t0.len() { assert(tasks@[t] == t0[t]); }
            }
        }
        lo = lo + n;
    }
    if lo < len {
        return None;
    }
    let ghost ts = tasks@;
    let nt = tasks.len();
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost ov = outs@;
    let mut outs = outs;
    let mut bs: Vec<Arc<Blk>> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while outs.len() > 0
        invariant
            nt == ts.len(),
            ov.len() == nt,
            i + outs@.len() == nt,
            outs@ == ov.subrange(i as int, nt as int),
            bs@.len() == i,
            offs.len() == nt + 1,
            forall|t: int| 0 <= t < nt ==> (#[trigger] ts[t]).post(ov[t]) && ts[t].lo == offs[t]
                && offs[t + 1] as int == offs[t] + ts[t].out@.len(),
            forall|B: int| 0 <= B < i ==> blk_of(*#[trigger] bs@[B], ov[B]),
        decreases outs@.len(),
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[i as int]);
            assert(outs@ =~= ov.subrange(i + 1, nt as int));
        }
        let c = o.len();
        let mut cols: Vec<Vec<u32>> = Vec::with_capacity(1);
        cols.push(o);
        let ghost b0 = bs@;
        let b = Blk::C { cols, cnt: c };
        proof { assert(blk_of(b, ov[i as int])); }
        bs.push(Arc::new(b));
        proof {
            assert forall|B: int| 0 <= B < i + 1 implies blk_of(*#[trigger] bs@[B], ov[B]) by {
                if B < i { assert(bs@[B] == b0[B]); }
            }
        }
        i = i + 1;
    }
    proof {
        let bv = bsv(bs@);
        assert forall|B: int| 0 <= B < bv.len() implies #[trigger] offs[B + 1] as int == offs[B] + bcnt(bv[B]) by {
            assert(ts[B].post(ov[B]));
            assert(blk_of(*bs@[B], ov[B]));
        }
        assert forall|B1: int, B2: int| 0 <= B1 <= B2 <= bv.len() implies #[trigger] offs[B1] <= #[trigger] offs[B2] by {
            lemma_offs_mono(bv, offs, B1, B2);
        }
        assert(offs_ok(bv, offs));
        assert forall|B: int| 0 <= B < bv.len() implies #[trigger] blk_wf(bv[B], 1) by {
            assert(blk_of(*bs@[B], ov[B]));
        }
        assert forall|B: int, R: int| #[trigger] bpos(bv, B, R) implies bval(bv[B], 0, R) as int == offs[B] + R by {
            assert(ts[B].post(ov[B]));
            assert(blk_of(*bs@[B], ov[B]));
        }
    }
    Some((bs, Ghost(offs)))
}

pub open spec fn blk_of(b: Blk, o: Vec<u32>) -> bool {
    b matches Blk::C { cols, cnt } && cols@.len() == 1 && cols@[0] == o && cnt as int == o@.len()
}

proof fn lemma_offs_mono(bs: Seq<Blk>, offs: Seq<usize>, B1: int, B2: int)
    requires
        offs.len() == bs.len() + 1,
        forall|B: int| 0 <= B < bs.len() ==> #[trigger] offs[B + 1] as int == offs[B] + bcnt(bs[B]),
        forall|B: int| 0 <= B < bs.len() ==> bcnt(#[trigger] bs[B]) >= 0,
        0 <= B1 <= B2 <= bs.len(),
    ensures
        offs[B1] <= offs[B2],
    decreases B2 - B1,
{
    if B1 < B2 {
        lemma_offs_mono(bs, offs, B1, B2 - 1);
        let B = B2 - 1;
        assert(offs[B + 1] as int == offs[B] + bcnt(bs[B]));
    }
}

pub proof fn lemma_iota_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, x0: int,
    bs: Seq<Blk>, offs: Seq<usize>, len: int, sl: Seq<usize>)
    requires
        setup_ok(db, env, pv, ms),
        0 <= x0 < env.inputs@.len(),
        len == input_len(db, &env.inputs@[x0]),
        forall|id: u32| 0 <= id < len ==> #[trigger] cand_ok(db, env, pv, ms, x0, id),
        iota_blks(bs, offs, len),
        sl.len() == env.inputs@.len(),
        sl[x0] == 0,
    ensures
        chunks_exact(db, env, pv, ms, unit_set(env.inputs@.len(), x0), bs, sl, 1),
{
    let n = env.inputs@.len();
    let u = unit_set(n, x0);
    assert(sl_ok(sl, u, 1));
    assert forall|B: int, R: int| bpos(bs, B, R) implies #[trigger] btup(bs[B], sl, u, R) == single_tuple(n, x0, (offs[B] + R) as u32) by {
        assert(btup(bs[B], sl, u, R) =~= single_tuple(n, x0, (offs[B] + R) as u32));
    }
    assert forall|B: int, R: int| bpos(bs, B, R) implies good(db, env, pv, ms, u, #[trigger] btup(bs[B], sl, u, R)) by {
        assert(offs[B + 1] as int == offs[B] + bcnt(bs[B]));
        assert(offs[B + 1] <= offs[bs.len() as int]);
        let id = (offs[B] + R) as u32;
        assert(cand_ok(db, env, pv, ms, x0, id));
    }
    assert forall|B1: int, R1: int, B2: int, R2: int| bpos(bs, B1, R1) && bpos(bs, B2, R2) && (B1 != B2 || R1 != R2) implies
        #[trigger] btup(bs[B1], sl, u, R1) != #[trigger] btup(bs[B2], sl, u, R2) by {
        let g1 = offs[B1] + R1;
        let g2 = offs[B2] + R2;
        assert(offs[B1 + 1] as int == offs[B1] + bcnt(bs[B1]));
        assert(offs[B2 + 1] as int == offs[B2] + bcnt(bs[B2]));
        if B1 < B2 {
            assert(offs[B1 + 1] <= offs[B2]);
        } else if B2 < B1 {
            assert(offs[B2 + 1] <= offs[B1]);
        }
        assert(g1 != g2);
        assert(offs[B1 + 1] <= offs[bs.len() as int]);
        assert(offs[B2 + 1] <= offs[bs.len() as int]);
        assert(single_tuple(n, x0, g1 as u32)[x0] == g1 as u32);
        assert(single_tuple(n, x0, g2 as u32)[x0] == g2 as u32);
    }
    assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, u, t) implies
        exists|B: int, R: int| bpos(bs, B, R) && btup(bs[B], sl, u, R) == t by {
        lemma_good_shaped(db, env, pv, ms, u, t);
        assert(t =~= single_tuple(n, x0, t[x0]));
        assert(cand_ok(db, env, pv, ms, x0, t[x0]));
        lemma_cand_lt(db, env, pv, ms, x0, t[x0]);
        let g = t[x0] as int;
        assert(offs[0] <= g < offs[bs.len() as int]);
        let B = lemma_offs_find(bs, offs, g, 0);
        let R = g - offs[B];
        assert(btup(bs[B], sl, u, R) == single_tuple(n, x0, (offs[B] + R) as u32));
    }
}

} // verus!
