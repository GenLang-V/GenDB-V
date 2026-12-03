//! Key indexes of base-table columns as the engine reads them (from any storage that provides one): the rows whose
//! integer key is `v` are, in increasing row order, the rows of positions `kbounds(ix, v)` (positions are rows
//! themselves when the column is stored sorted, else `perm[p]`).
use vstd::prelude::*;
use crate::spec::value::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};

verus! {

/// A key index of one column: borrowed slices, no copy.
#[derive(Clone, Copy)]
pub struct KIx {
    /// The smallest key.
    pub lo: i64,
    /// The column is sorted ascending: positions are rows, `perm` is empty.
    pub sorted: bool,
    /// Bucket starts, one more than the keys `lo .. lo + starts.len() - 1`.
    pub starts: &'static [u32],
    /// The rows by key (stable), when not sorted.
    pub perm: &'static [u32],
    /// `starts.len()` (slice lengths are not read inside worker tasks).
    pub ns: usize,
}

pub open spec fn kix_row(ix: KIx, p: int) -> int {
    if ix.sorted { p } else { ix.perm@[p] as int }
}

pub open spec fn kbounds(ix: KIx, v: int) -> (int, int) {
    if ix.lo <= v && v < ix.lo + ix.starts@.len() - 1 {
        (ix.starts@[v - ix.lo] as int, ix.starts@[v - ix.lo + 1] as int)
    } else {
        (0, 0)
    }
}

pub open spec fn kix_facts(ix: KIx, rows: Seq<Row>, c: int, v: int) -> bool {
    let (b, e) = kbounds(ix, v);
    &&& 0 <= b <= e <= rows.len()
    &&& (ix.sorted || e <= ix.perm@.len())
    &&& forall|p: int| b <= p < e ==> 0 <= #[trigger] kix_row(ix, p) < rows.len() && rows[kix_row(ix, p)][c] == Val::Int(v)
    &&& forall|p: int, q: int| b <= p < q < e ==> #[trigger] kix_row(ix, p) < #[trigger] kix_row(ix, q)
    &&& forall|i: int| 0 <= i < rows.len() && #[trigger] rows[i][c] == Val::Int(v)
            ==> exists|p: int| b <= p < e && #[trigger] kix_row(ix, p) == i
}

pub open spec fn kix_ok(ix: KIx, rows: Seq<Row>, c: int) -> bool {
    &&& 1 <= ix.starts@.len() <= u32::MAX
    &&& ix.ns == ix.starts@.len()
    &&& rows.len() < u32::MAX
    &&& forall|v: int| #[trigger] kix_facts(ix, rows, c, v)
}

pub fn kix_range(ix: &KIx, v: i64, Ghost(rows): Ghost<Seq<Row>>, Ghost(c): Ghost<int>) -> (r: (usize, usize))
    requires
        kix_ok(*ix, rows, c),
    ensures
        r.0 <= r.1 <= rows.len(),
        (r.0 as int, r.1 as int) == kbounds(*ix, v as int),
        kix_facts(*ix, rows, c, v as int),
    no_unwind
{
    proof {
        assert(kix_facts(*ix, rows, c, v as int));
    }
    let d = v as i128 - ix.lo as i128;
    if d < 0 || d >= (ix.ns - 1) as i128 {
        return (0, 0);
    }
    let j = d as usize;
    let b = ix.starts[j];
    let e = ix.starts[j + 1];
    (b as usize, e as usize)
}

pub fn kix_row_exec(ix: &KIx, p: usize) -> (r: usize)
    requires
        ix.sorted || p < ix.perm@.len(),
    ensures
        r as int == kix_row(*ix, p as int),
    no_unwind
{
    if ix.sorted { p } else { ix.perm[p] as usize }
}

/// Every key of the index's range has exactly `w` rows and the column is sorted.
pub open spec fn kix_unif(ix: KIx, w: int) -> bool {
    &&& ix.sorted
    &&& w >= 1
    &&& forall|i: int| 0 <= i < ix.starts@.len() ==> #[trigger] ix.starts@[i] as int == w * i
}

fn unif_run(st: &'static [u32], w: u64, lo: usize, hi: usize) -> (r: bool)
    requires
        lo <= hi <= st@.len(),
        st@.len() <= u32::MAX,
        w <= u32::MAX,
    ensures
        r ==> forall|i: int| lo <= i < hi ==> #[trigger] st@[i] as int == w * i,
    no_unwind
{
    proof { assert(w * lo <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith) requires w <= u32::MAX, lo <= u32::MAX; }
    let mut x: u64 = w * (lo as u64);
    let mut i: usize = lo;
    while i < hi
        invariant
            lo <= i <= hi,
            hi <= st@.len(),
            w <= u32::MAX,
            x == w * i,
            forall|j: int| lo <= j < i ==> #[trigger] st@[j] as int == w * j,
        decreases hi - i,
    {
        if st[i] as u64 != x {
            return false;
        }
        let ghost x0 = x;
        x = x + w;
        proof { assert(x == w * (i + 1)) by (nonlinear_arith) requires x == x0 + w, x0 == w * i; }
        i = i + 1;
    }
    true
}

/// A range of the starts checked on a worker (`kix_unif_check`).
pub struct UTask {
    pub st: &'static [u32],
    pub w: u64,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for UTask {
    type Output = bool;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= self.st@.len()
        &&& self.st@.len() <= u32::MAX
        &&& self.w <= u32::MAX
    }

    open spec fn post(&self, o: bool) -> bool {
        o ==> forall|i: int| self.lo <= i < self.hi ==> #[trigger] self.st@[i] as int == self.w * i
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: bool) {
        unif_run(self.st, self.w, self.lo, self.hi)
    }
}

/// The width `w` of a uniform index (`kix_unif`), `0` when it is not one: two sampled starts, then one pass over
/// the starts (on up to `workers` tasks when they are many).
pub fn kix_unif_check(ix: &KIx, workers: usize, dispatch: &mut Dispatch) -> (w: usize)
    requires
        ix.ns == ix.starts@.len(),
        ix.ns <= u32::MAX,
        1 <= workers <= MAX_WORKERS,
    ensures
        w > 0 ==> kix_unif(*ix, w as int),
{
    let n = ix.ns;
    if !ix.sorted || n < 2 {
        return 0;
    }
    let st = ix.starts;
    if st[0] != 0 || st[1] == 0 {
        return 0;
    }
    let w: u64 = st[1] as u64;
    let n1 = (n - 1) as u64;
    let h = n / 2;
    proof {
        assert(w * n1 <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith) requires w <= u32::MAX, n1 <= u32::MAX;
        assert(w * h <= (u32::MAX as int) * (u32::MAX as int)) by (nonlinear_arith) requires w <= u32::MAX, h <= u32::MAX;
    }
    if st[n - 1] as u64 != w * n1 || st[h] as u64 != w * (h as u64) {
        return 0;
    }
    let parts: usize = if n >= 0x10_0000 { workers } else { 1 };
    if parts == 1 {
        return if unif_run(st, w, 0, n) { w as usize } else { 0 };
    }
    let chunk = if n / parts < n { n / parts + 1 } else { n };
    let mut tasks: Vec<UTask> = Vec::new();
    let mut cur: usize = 0;
    let mut t: usize = 0;
    while t < parts
        invariant
            n == st@.len(),
            n <= u32::MAX,
            w <= u32::MAX,
            cur <= n,
            t <= parts,
            parts <= MAX_WORKERS,
            tasks@.len() == t,
            forall|q: int| 0 <= q < t ==> (#[trigger] tasks@[q]).pre() && tasks@[q].st == st && tasks@[q].w == w,
            forall|q: int| 0 <= q < t ==> (#[trigger] tasks@[q]).lo == if q == 0 { 0 } else { tasks@[q - 1].hi as int },
            t > 0 ==> tasks@[t - 1].hi == cur,
            t == 0 ==> cur == 0,
        decreases parts - t,
    {
        let hi = if t + 1 == parts || n - cur < chunk { n } else { cur + chunk };
        tasks.push(UTask { st, w, lo: cur, hi });
        cur = hi;
        t = t + 1;
    }
    if cur != n {
        return 0;
    }
    let ghost tg = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return 0; },
    };
    let mut q: usize = 0;
    while q < parts
        invariant
            parts == tg.len(),
            outs@.len() == parts,
            parts >= 1,
            q <= parts,
            forall|q2: int| 0 <= q2 < parts ==> #[trigger] tg[q2].post(outs@[q2]),
            forall|q2: int| 0 <= q2 < parts ==> (#[trigger] tg[q2]).st == st && tg[q2].w == w,
            forall|q2: int| 0 <= q2 < parts ==> (#[trigger] tg[q2]).lo == if q2 == 0 { 0 } else { tg[q2 - 1].hi as int },
            forall|i: int| 0 <= i < (if q == 0 { 0 } else { tg[q - 1].hi as int }) ==> #[trigger] st@[i] as int == w * i,
        decreases parts - q,
    {
        if !outs[q] {
            return 0;
        }
        proof {
            assert(tg[q as int].post(outs@[q as int]));
            assert forall|i: int| 0 <= i < tg[q as int].hi as int implies #[trigger] st@[i] as int == w * i by {
                if i >= tg[q as int].lo as int {
                    assert(tg[q as int].st@[i] as int == tg[q as int].w * i);
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert(tg[parts - 1].hi == n);
    }
    w as usize
}

/// The positions of key `v` of a uniform index of width `w` without reading its starts (`kbounds`).
pub fn kix_range_unif(ix: &KIx, w: usize, v: i64) -> (r: (usize, usize))
    requires
        1 <= ix.starts@.len() <= u32::MAX,
        ix.ns == ix.starts@.len(),
        kix_unif(*ix, w as int),
    ensures
        (r.0 as int, r.1 as int) == kbounds(*ix, v as int),
    no_unwind
{
    let d = v as i128 - ix.lo as i128;
    if d < 0 || d >= (ix.ns - 1) as i128 {
        return (0, 0);
    }
    let j = d as usize;
    proof {
        assert(ix.starts@[j as int] as int == w * j);
        assert(ix.starts@[j + 1] as int == w * (j + 1));
        assert(w * (j + 1) == w * j + w) by (nonlinear_arith);
    }
    let b = w * j;
    (b, b + w)
}

} // verus!
