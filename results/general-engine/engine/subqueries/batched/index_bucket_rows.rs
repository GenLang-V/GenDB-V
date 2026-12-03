//! The rows of the key-index buckets of an integer set's members, on worker tasks (`candidate_row_answers::by_index` cut into
//! chunks of the set's key range). A count pass gives each chunk's number of rows; the calling thread allocates
//! each chunk's buffer; a fill pass writes the rows (in key order, each bucket in increasing row order). Only the
//! rows' bounds are stated: which rows are candidates does not matter for soundness (`candidate_row_answers`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::agent::storage_access::key_indexes::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::TaskBuffer;

verus! {

/// Set members `lo + d` for `d` in `d0 .. d1` (`bits[d]`): their buckets' rows in the index `kx` of `rows`, counted
/// (`count_only`) or written into `out`.
pub struct BixTask {
    pub bits: Arc<Vec<bool>>,
    pub lo: i64,
    pub kx: KIx,
    pub rows: Ghost<Seq<Row>>,
    pub c: Ghost<int>,
    pub d0: usize,
    pub d1: usize,
    pub count_only: bool,
    pub out: TaskBuffer<u32>,
}

impl WorkerTask for BixTask {
    /// The buffer, the number of rows, whether the task completed, and its first key offset.
    type Output = (TaskBuffer<u32>, usize, bool, usize);

    open spec fn pre(&self) -> bool {
        &&& kix_ok(self.kx, self.rows@, self.c@)
        &&& self.d0 <= self.d1 <= (*self.bits)@.len()
        &&& self.out.wf()
        &&& self.out.view().len() == 0
    }

    open spec fn post(&self, o: (TaskBuffer<u32>, usize, bool, usize)) -> bool {
        &&& o.0.wf()
        &&& o.3 == self.d0
        &&& forall|y: int| 0 <= y < o.0.view().len() ==> (#[trigger] o.0.view()[y] as int) < self.rows@.len()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.d0 as u64, self.d1 as u64)
    }

    fn run(self) -> (o: (TaskBuffer<u32>, usize, bool, usize)) {
        let BixTask { bits, lo, kx, rows, c, d0, d1, count_only, out } = self;
        let mut out = out;
        let bl: &Vec<bool> = &*bits;
        let mut cnt: usize = 0;
        let mut ok = true;
        let mut d: usize = d0;
        while d < d1
            invariant
                kix_ok(kx, rows@, c@),
                d0 <= d <= d1 <= bl@.len(),
                out.wf(),
                forall|y: int| 0 <= y < out.view().len() ==> (#[trigger] out.view()[y] as int) < rows@.len(),
            decreases d1 - d,
        {
            if bl[d] {
                let xv: i128 = lo as i128 + d as i128;
                if xv > i64::MAX as i128 {
                    ok = false;
                    d = d1;
                } else {
                    let (b, e) = kix_range(&kx, xv as i64, rows, c);
                    if count_only {
                        if cnt > usize::MAX - (e - b) {
                            ok = false;
                            d = d1;
                        } else {
                            cnt = cnt + (e - b);
                            d = d + 1;
                        }
                    } else {
                        let mut p = b;
                        while p < e
                            invariant
                                kix_ok(kx, rows@, c@),
                                kix_facts(kx, rows@, c@, xv as int),
                                (b as int, e as int) == kbounds(kx, xv as int),
                                b <= p <= e,
                                e <= rows@.len(),
                                out.wf(),
                                forall|y: int| 0 <= y < out.view().len() ==> (#[trigger] out.view()[y] as int) < rows@.len(),
                            decreases e - p,
                        {
                            proof {
                                assert(kx.sorted || e <= kx.perm@.len());
                            }
                            let r = kix_row_exec(&kx, p);
                            proof {
                                assert(0 <= kix_row(kx, p as int) < rows@.len());
                                assert(rows@.len() < u32::MAX);
                            }
                            if out.len() >= out.slots() {
                                ok = false;
                                p = e;
                            } else {
                                let ghost v0 = out.view();
                                out.push(r as u32);
                                proof {
                                    assert forall|y: int| 0 <= y < out.view().len() implies (#[trigger] out.view()[y] as int) < rows@.len() by {
                                        if y < v0.len() { assert(out.view()[y] == v0[y]); }
                                    }
                                }
                                p = p + 1;
                            }
                        }
                        if !ok {
                            d = d1;
                        } else {
                            d = d + 1;
                        }
                    }
                }
            } else {
                d = d + 1;
            }
        }
        (out, cnt, ok, d0)
    }
}

/// The rows of the buckets of the members of `bits` (keys `lo + d`) in the index `kx` of `rows`, on up to `workers`
/// tasks, in key order (`None`: one worker, a small set, more than `cap` rows, or the workers failed).
pub fn bix_rows(bits: &Vec<bool>, lo: i64, kx: KIx, cap: usize, workers: usize, dispatch: &mut Dispatch,
    Ghost(rows): Ghost<Seq<Row>>, Ghost(c): Ghost<int>) -> (r: Option<Vec<u32>>)
    requires
        kix_ok(kx, rows, c),
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(ids) ==> ids@.len() <= cap
            && forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < rows.len(),
{
    let nb = bits.len();
    if workers < 2 || nb < 0x10000 {
        return None;
    }
    let mut copy: Vec<bool> = Vec::with_capacity(nb);
    copy.extend_from_slice(bits.as_slice());
    let shared = Arc::new(copy);
    let nt = workers;
    proof {
        assert(nb / nt <= nb) by (nonlinear_arith) requires nt >= 1;
    }
    if nb / nt >= usize::MAX - 1 {
        return None;
    }
    let chunk = nb / nt + 1;
    // Chunk bounds, then the count pass (tasks in reverse chunk order: popping gives chunk 0 first).
    let mut bnd: Vec<usize> = Vec::new();
    let mut s: usize = 0;
    while s < nb
        invariant
            nb == shared@.len(),
            s <= nb,
            chunk >= 1,
            forall|q: int| 0 <= q < bnd@.len() ==> (#[trigger] bnd@[q]) < nb,
        decreases nb - s,
    {
        bnd.push(s);
        s = if nb - s > chunk { s + chunk } else { nb };
    }
    let nc = bnd.len();
    if nc == 0 || nc > MAX_WORKERS {
        return None;
    }
    let mut tasks: Vec<BixTask> = Vec::new();
    let mut q = nc;
    while q > 0
        invariant
            kix_ok(kx, rows, c),
            nb == shared@.len(),
            nc == bnd@.len(),
            nc <= MAX_WORKERS,
            q <= nc,
            tasks@.len() == nc - q,
            forall|z: int| 0 <= z < bnd@.len() ==> (#[trigger] bnd@[z]) < nb,
            forall|z: int| 0 <= z < tasks@.len() ==> (#[trigger] tasks@[z]).pre() && tasks@[z].rows@ == rows,
        decreases q,
    {
        q = q - 1;
        let d0 = bnd[q];
        let d1 = if q + 1 < nc { bnd[q + 1] } else { nb };
        if d1 < d0 {
            return None;
        }
        let task = BixTask { bits: shared.clone(), lo, kx, rows: Ghost(rows), c: Ghost(c), d0, d1, count_only: true,
            out: TaskBuffer::new(0, 0u32) };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|z: int| 0 <= z < tasks@.len() implies (#[trigger] tasks@[z]).pre() && tasks@[z].rows@ == rows by {
                if z < t0.len() { assert(tasks@[z] == t0[z]); }
            }
        }
    }
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut outs = outs;
    let mut counts: Vec<usize> = Vec::new();
    let mut total: usize = 0;
    while outs.len() > 0
        invariant
            total <= cap,
        decreases outs@.len(),
    {
        let o = match outs.pop() {
            Some(o) => o,
            None => { return None; },
        };
        let (_, cnt, ok, _) = o;
        if !ok || cnt > cap - total {
            return None;
        }
        total = total + cnt;
        counts.push(cnt);
    }
    if counts.len() != nc {
        return None;
    }
    // The fill pass, each chunk's buffer holding its count.
    let mut tasks: Vec<BixTask> = Vec::new();
    let mut q = nc;
    while q > 0
        invariant
            kix_ok(kx, rows, c),
            nb == shared@.len(),
            nc == bnd@.len(),
            nc == counts@.len(),
            nc <= MAX_WORKERS,
            q <= nc,
            tasks@.len() == nc - q,
            forall|z: int| 0 <= z < bnd@.len() ==> (#[trigger] bnd@[z]) < nb,
            forall|z: int| 0 <= z < tasks@.len() ==> (#[trigger] tasks@[z]).pre() && tasks@[z].rows@ == rows,
        decreases q,
    {
        q = q - 1;
        let d0 = bnd[q];
        let d1 = if q + 1 < nc { bnd[q + 1] } else { nb };
        if d1 < d0 {
            return None;
        }
        let task = BixTask { bits: shared.clone(), lo, kx, rows: Ghost(rows), c: Ghost(c), d0, d1, count_only: false,
            out: TaskBuffer::new(counts[q], 0u32) };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|z: int| 0 <= z < tasks@.len() implies (#[trigger] tasks@[z]).pre() && tasks@[z].rows@ == rows by {
                if z < t0.len() { assert(tasks@[z] == t0[z]); }
            }
        }
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut outs = outs;
    let ghost w0 = outs@;
    let mut ids: Vec<u32> = Vec::with_capacity(total);
    while outs.len() > 0
        invariant
            w0.len() == ts.len(),
            forall|z: int| 0 <= z < ts.len() ==> #[trigger] ts[z].post(w0[z]),
            forall|z: int| 0 <= z < ts.len() ==> (#[trigger] ts[z]).rows@ == rows,
            outs@.len() <= w0.len(),
            outs@ == w0.subrange(0, outs@.len() as int),
            ids@.len() <= cap,
            forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < rows.len(),
            forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j],
        decreases outs@.len(),
    {
        let ghost z = outs@.len() - 1;
        let o = match outs.pop() {
            Some(o) => o,
            None => { return None; },
        };
        proof {
            assert(o == w0[z]);
            assert(ts[z].post(w0[z]));
            assert(outs@ =~= w0.subrange(0, outs@.len() as int));
        }
        let (buf, _, ok, _) = o;
        if !ok {
            return None;
        }
        let part = buf.into_vec();
        let m = part.len();
        if m > cap - ids.len() {
            return None;
        }
        // Rows in increasing order across chunks.
        let mut y: usize = 0;
        while y < m
            invariant
                m == part@.len(),
                y <= m,
                ids@.len() + (m - y) <= cap,
                forall|i: int| 0 <= i < part@.len() ==> (#[trigger] part@[i] as int) < rows.len(),
                forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < rows.len(),
                forall|i: int, j: int| 0 <= i < j < ids@.len() ==> ids@[i] < ids@[j],
            decreases m - y,
        {
            let v = part[y];
            let l = ids.len();
            if l > 0 && v <= ids[l - 1] {
                return None;
            }
            let ghost i0 = ids@;
            ids.push(v);
            proof {
                assert forall|i: int, j: int| 0 <= i < j < ids@.len() implies ids@[i] < ids@[j] by {
                    if j < l { assert(ids@[i] == i0[i] && ids@[j] == i0[j]); } else if i < l - 1 {
                        assert(i0[i] < i0[l - 1]);
                    }
                }
            }
            y = y + 1;
        }
    }
    Some(ids)
}

} // verus!
