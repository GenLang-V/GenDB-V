//! A key index over many rows built on worker tasks (`PIx`). The integer keys `col[ids[j]]` of rows `j` are read in
//! chunks (one task per chunk, also giving each chunk's least and greatest key); the key range is cut into one
//! partition per task; each chunk counts its rows per partition, then scatters them (row and key offset) into one
//! segment per partition; each partition task chains the rows of its segments (a head slot per key value of the
//! partition, a `next` link per row, the rows' ids in increasing order). Links are stored plus one (0: none). The
//! counts are only capacities: a task fails when they are exceeded or not reached, and the build then returns `None`.
//! Buffers are allocated as fresh mappings (`zeros_u32`): the tasks touch their pages in parallel instead of the
//! calling thread clearing reused heap memory. A lookup walks the chain of the key's slot in its partition.
use vstd::prelude::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::agent::storage_access::typed_column_reads::{TyCol, tycol_wf, ty_raw, ty_get};
use std::sync::Arc;
use crate::agent::support::zeroed_buffers::FRESH_ROW_INDEX_BYTES;

verus! {

/// Key ranges above this are not indexed.
pub const PIX_RANGE_MAX: i128 = 0x1000_0000;

/// Rows per key chunk task (at least).
pub const PIX_CHUNK: usize = 65536;

// ------------------------------------------------------------------------------------------- buffers

/// `n` zeros of a fresh mapping (allocated at least `FRESH_ROW_INDEX_BYTES` long, then cut to `n`).
pub fn zeros_u32(n: usize) -> (v: Vec<u32>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0u32),
{
    let big = if n < FRESH_ROW_INDEX_BYTES / 4 { FRESH_ROW_INDEX_BYTES / 4 } else { n };
    let mut v: Vec<u32> = vec![0u32; big];
    v.truncate(n);
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0u32 by {}
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0u32));
    }
    v
}

/// `n` zeros of a fresh mapping (see `zeros_u32`).
pub fn zeros_i64(n: usize) -> (v: Vec<i64>)
    ensures v@ == Seq::new(n as nat, |_i: int| 0i64),
{
    let big = if n < FRESH_ROW_INDEX_BYTES / 8 { FRESH_ROW_INDEX_BYTES / 8 } else { n };
    let mut v: Vec<i64> = vec![0i64; big];
    v.truncate(n);
    proof {
        assert forall|i: int| 0 <= i < n implies #[trigger] v@[i] == 0i64 by {}
        assert(v@ =~= Seq::new(n as nat, |_i: int| 0i64));
    }
    v
}

// ------------------------------------------------------------------------------------------- the index

/// Local row `t` is on the chain starting at the link `cur` (link `m + 1` names local row `m`; 0 ends the chain).
pub open spec fn pchain(next: Seq<u32>, cur: u32, t: int) -> bool
    decreases cur,
{
    if cur == 0 || cur as int > next.len() {
        false
    } else if cur as int - 1 == t {
        true
    } else {
        let nx = next[cur as int - 1];
        if nx != 0 && nx < cur { pchain(next, nx, t) } else { false }
    }
}

/// One partition: the rows (global ids, increasing) whose keys lie in `plo .. plo + w`, chained per key value.
pub struct PPart {
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub rows: Vec<u32>,
}

pub open spec fn part_wf(p: PPart, keys: Seq<i64>, plo: int, w: int) -> bool {
    let len = p.rows@.len();
    &&& p.head@.len() == w
    &&& p.next@.len() == len
    &&& len < u32::MAX
    &&& forall|m: int| 0 <= m < len ==> (#[trigger] p.next@[m]) as int <= m
    &&& forall|s: int| 0 <= s < w ==> (#[trigger] p.head@[s]) as int <= len
    &&& forall|m: int| 0 <= m < len ==> (#[trigger] p.rows@[m] as int) < keys.len()
            && plo <= keys[p.rows@[m] as int] < plo + w
            && pchain(p.next@, p.head@[keys[p.rows@[m] as int] - plo], m)
    &&& forall|s: int, t: int| 0 <= s < w && #[trigger] pchain(p.next@, p.head@[s], t) ==>
            0 <= t < len && keys[p.rows@[t] as int] == plo + s
    &&& forall|m1: int, m2: int| 0 <= m1 < m2 < len ==> #[trigger] p.rows@[m1] < #[trigger] p.rows@[m2]
    &&& forall|j: int| 0 <= j < keys.len() && plo <= #[trigger] keys[j] < plo + w ==>
            exists|m: int| 0 <= m < len && #[trigger] p.rows@[m] as int == j
}

/// The index: partition `b` holds the keys `lo + b * wid .. lo + (b + 1) * wid`; `keys` are the rows' keys.
pub struct PIx {
    pub lo: i64,
    pub wid: u64,
    pub parts: Vec<PPart>,
    pub keys: Ghost<Seq<i64>>,
}

pub open spec fn pix_wf(ix: PIx) -> bool {
    let keys = ix.keys@;
    &&& 1 <= ix.wid <= PIX_RANGE_MAX
    &&& 1 <= ix.parts@.len() <= MAX_WORKERS
    &&& keys.len() < u32::MAX
    &&& forall|j: int| 0 <= j < keys.len() ==>
            ix.lo as int <= #[trigger] keys[j] < ix.lo as int + ix.parts@.len() * ix.wid
    &&& forall|b: int| 0 <= b < ix.parts@.len() ==>
            part_wf(#[trigger] ix.parts@[b], keys, ix.lo as int + b * ix.wid, ix.wid as int)
}

/// The rows of key `x`, decreasing: all of them, each of key `x`.
pub open spec fn rows_of_key(keys: Seq<i64>, x: int, rows: Seq<u32>) -> bool {
    &&& forall|y: int| 0 <= y < rows.len() ==> (#[trigger] rows[y] as int) < keys.len() && keys[rows[y] as int] == x
    &&& forall|y1: int, y2: int| 0 <= y1 < y2 < rows.len() ==> #[trigger] rows[y1] > #[trigger] rows[y2]
    &&& forall|j: int| 0 <= j < keys.len() && keys[j] == x ==> exists|y: int| 0 <= y < rows.len() && #[trigger] rows[y] as int == j
}

proof fn lemma_slot(d: int, wid: int, np: int)
    requires 0 <= d < np * wid, wid >= 1, np >= 1,
    ensures
        0 <= d / wid < np,
        0 <= d - (d / wid) * wid < wid,
{
    assert(0 <= d / wid) by (nonlinear_arith) requires d >= 0, wid >= 1;
    assert((d / wid) * wid <= d) by (nonlinear_arith) requires d >= 0, wid >= 1;
    assert(d < (d / wid) * wid + wid) by (nonlinear_arith) requires d >= 0, wid >= 1;
    assert(d / wid < np) by (nonlinear_arith) requires d < np * wid, d >= 0, wid >= 1, d < (d / wid) * wid + wid;
}

pub fn pix_rows(ix: &PIx, x: i64) -> (r: Vec<u32>)
    requires pix_wf(*ix),
    ensures rows_of_key(ix.keys@, x as int, r@),
{
    let ghost keys = ix.keys@;
    let mut out: Vec<u32> = Vec::new();
    let np = ix.parts.len();
    let d: i128 = x as i128 - ix.lo as i128;
    proof {
        assert(np * ix.wid <= 64 * PIX_RANGE_MAX) by (nonlinear_arith) requires np <= 64, ix.wid <= PIX_RANGE_MAX;
    }
    if d < 0 || d >= np as i128 * ix.wid as i128 {
        proof {
            assert forall|j: int| 0 <= j < keys.len() && keys[j] == x implies
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == j by {
                assert(ix.lo as int <= keys[j] < ix.lo as int + np * ix.wid);
            }
        }
        return out;
    }
    proof { lemma_slot(d as int, ix.wid as int, np as int); }
    let b = (d / ix.wid as i128) as usize;
    let s = (d - (b as i128) * (ix.wid as i128)) as usize;
    let part = &ix.parts[b];
    let ghost plo = ix.lo as int + b * ix.wid;
    proof {
        assert(part_wf(ix.parts@[b as int], keys, plo, ix.wid as int));
        assert(x as int == plo + s);
    }
    let start = part.head[s];
    let mut cur = start;
    while cur != 0
        invariant
            part_wf(*part, keys, plo, ix.wid as int),
            s < part.head@.len(),
            x as int == plo + s,
            start == part.head@[s as int],
            cur as int <= part.rows@.len(),
            cur != 0 ==> pchain(part.next@, start, cur as int - 1),
            forall|t: int| pchain(part.next@, cur, t) ==> #[trigger] pchain(part.next@, start, t),
            forall|t: int| #[trigger] pchain(part.next@, start, t) && !pchain(part.next@, cur, t) ==>
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == part.rows@[t] as int,
            forall|y: int| 0 <= y < out@.len() ==> (#[trigger] out@[y] as int) < keys.len() && keys[out@[y] as int] == x,
            forall|y1: int, y2: int| 0 <= y1 < y2 < out@.len() ==> #[trigger] out@[y1] > #[trigger] out@[y2],
            cur != 0 ==> forall|y: int| 0 <= y < out@.len() ==> #[trigger] out@[y] > part.rows@[cur as int - 1],
        decreases cur,
    {
        let m = (cur - 1) as usize;
        let ghost o0 = out@;
        let row = part.rows[m];
        proof {
            assert(keys[part.rows@[m as int] as int] == plo + s);
        }
        out.push(row);
        let nx = part.next[m];
        proof {
            assert(part.next@[m as int] as int <= m);
            assert forall|t: int| #[trigger] pchain(part.next@, cur, t) == (t == m as int || pchain(part.next@, nx, t)) by {}
            assert forall|t: int| #[trigger] pchain(part.next@, start, t) && !pchain(part.next@, nx, t) implies
                exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == part.rows@[t] as int by {
                if pchain(part.next@, cur, t) {
                    assert(t == m as int);
                    assert(out@[o0.len() as int] as int == part.rows@[t] as int);
                } else {
                    let y = choose|y: int| 0 <= y < o0.len() && #[trigger] o0[y] as int == part.rows@[t] as int;
                    assert(out@[y] == o0[y]);
                }
            }
            assert forall|t: int| pchain(part.next@, nx, t) implies #[trigger] pchain(part.next@, start, t) by {
                assert(pchain(part.next@, cur, t));
            }
            assert forall|y: int| 0 <= y < out@.len() implies (#[trigger] out@[y] as int) < keys.len() && keys[out@[y] as int] == x by {
                if y < o0.len() { assert(out@[y] == o0[y]); }
            }
            assert forall|y1: int, y2: int| 0 <= y1 < y2 < out@.len() implies #[trigger] out@[y1] > #[trigger] out@[y2] by {
                if y2 < o0.len() { assert(out@[y1] == o0[y1] && out@[y2] == o0[y2]); } else { assert(out@[y1] == o0[y1]); }
            }
            if nx != 0 {
                assert(pchain(part.next@, nx, nx as int - 1));
                assert(pchain(part.next@, start, nx as int - 1));
                assert(part.rows@[nx as int - 1] < part.rows@[m as int]);
                assert forall|y: int| 0 <= y < out@.len() implies #[trigger] out@[y] > part.rows@[nx as int - 1] by {
                    if y < o0.len() { assert(out@[y] == o0[y]); }
                }
            }
        }
        cur = nx;
    }
    proof {
        assert forall|j: int| 0 <= j < keys.len() && keys[j] == x implies
            exists|y: int| 0 <= y < out@.len() && #[trigger] out@[y] as int == j by {
            assert(plo <= keys[j] < plo + ix.wid);
            let m = choose|m: int| 0 <= m < part.rows@.len() && #[trigger] part.rows@[m] as int == j;
            assert(pchain(part.next@, part.head@[keys[part.rows@[m] as int] - plo], m));
            assert(pchain(part.next@, start, m));
            assert(!pchain(part.next@, 0u32, m));
        }
    }
    out
}

// ------------------------------------------------------------------------------------------- phase 1: keys

/// The keys `col[ids[i]]` of rows `lo .. hi` of an id list, with their least and greatest value.
pub struct KTask {
    pub ids: Arc<Vec<u32>>,
    pub col: TyCol,
    pub lo: usize,
    pub hi: usize,
    pub n: usize,
    pub out: Vec<i64>,
}

pub open spec fn kout(ids: Seq<u32>, col: TyCol, lo: int, hi: int, out: Seq<i64>, ok: bool, mn: i64, mx: i64) -> bool {
    &&& out.len() == hi - lo
    &&& ok ==> forall|i: int| lo <= i < hi ==> (#[trigger] ids[i] as int) < col.n
    &&& ok ==> forall|i: int| lo <= i < hi ==> #[trigger] out[i - lo] as int == ty_raw(col.data, ids[i] as int)
    &&& ok ==> forall|q: int| 0 <= q < out.len() ==> mn <= #[trigger] out[q] <= mx
}

impl WorkerTask for KTask {
    type Output = (Vec<i64>, bool, i64, i64);

    open spec fn pre(&self) -> bool {
        &&& self.lo < self.hi <= self.n
        &&& self.n == (*self.ids)@.len()
        &&& self.out@.len() == self.hi - self.lo
        &&& tycol_wf(self.col)
        &&& !(self.col.data is W128)
    }

    open spec fn post(&self, o: (Vec<i64>, bool, i64, i64)) -> bool {
        kout((*self.ids)@, self.col, self.lo as int, self.hi as int, o.0@, o.1, o.2, o.3)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: (Vec<i64>, bool, i64, i64)) {
        let KTask { ids, col, lo, hi, n, out } = self;
        let mut out = out;
        let ir: &Vec<u32> = &*ids;
        let mut mn: i64 = i64::MAX;
        let mut mx: i64 = i64::MIN;
        let mut ok = true;
        let mut i = lo;
        while i < hi && ok
            invariant
                lo <= i <= hi <= n,
                n == ir@.len(),
                out@.len() == hi - lo,
                tycol_wf(col),
                !(col.data is W128),
                forall|y: int| lo <= y < i ==> (#[trigger] ir@[y] as int) < col.n,
                forall|y: int| lo <= y < i ==> #[trigger] out@[y - lo] as int == ty_raw(col.data, ir@[y] as int),
                forall|q: int| 0 <= q < i - lo ==> mn <= #[trigger] out@[q] <= mx,
            decreases hi - i + (if ok { 1int } else { 0int }),
        {
            let id = ir[i] as usize;
            if id >= col.n {
                ok = false;
                continue;
            }
            let v = ty_get(&col, id);
            if v < i64::MIN as i128 || v > i64::MAX as i128 {
                ok = false;
                continue;
            }
            let k = v as i64;
            let ghost before = out@;
            put(&mut out, i - lo, k);
            if k < mn { mn = k; }
            if k > mx { mx = k; }
            proof {
                assert forall|y: int| lo <= y < i + 1 implies (#[trigger] ir@[y] as int) < col.n by {
                    if y == i as int { assert(ir@[y] as int == id as int); }
                }
                assert forall|y: int| lo <= y < i + 1 implies #[trigger] out@[y - lo] as int == ty_raw(col.data, ir@[y] as int) by {
                    if y < i { assert(out@[y - lo] == before[y - lo]); }
                }
                assert forall|q: int| 0 <= q < i + 1 - lo implies mn <= #[trigger] out@[q] <= mx by {
                    if q < i - lo { assert(out@[q] == before[q]); }
                }
            }
            i = i + 1;
        }
        if !ok {
            return (out, false, mn, mx);
        }
        (out, true, mn, mx)
    }
}

// ------------------------------------------------------------------------------------------- phase 2: counts

/// The rows of chunk `c` per partition (capacities only: no claim about their values).
pub struct CTask {
    pub chunks: Arc<Vec<Vec<i64>>>,
    pub c: usize,
    pub lo: i64,
    pub wid: u64,
    pub np: usize,
    pub cnt: Vec<u32>,
}

impl WorkerTask for CTask {
    type Output = (Vec<u32>, bool);

    open spec fn pre(&self) -> bool {
        &&& self.c < (*self.chunks)@.len()
        &&& self.cnt@.len() == self.np
        &&& 1 <= self.wid
    }

    open spec fn post(&self, o: (Vec<u32>, bool)) -> bool {
        o.0@.len() == self.np
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (o: (Vec<u32>, bool)) {
        let CTask { chunks, c, lo, wid, np, cnt } = self;
        let mut cnt = cnt;
        let ch: &Vec<i64> = &(*chunks)[c];
        let len = ch.len();
        let mut ok = true;
        let mut q: usize = 0;
        while q < len && ok
            invariant
                len == ch@.len(),
                q <= len,
                cnt@.len() == np,
                1 <= wid,
            decreases len - q + (if ok { 1int } else { 0int }),
        {
            let d: i128 = ch[q] as i128 - lo as i128;
            if d < 0 || d > u64::MAX as i128 {
                ok = false;
                continue;
            }
            let bq: u64 = (d as u64) / wid;
            if bq >= np as u64 {
                ok = false;
                continue;
            }
            let b = bq as usize;
            let v = cnt[b];
            if v >= u32::MAX - 1 {
                ok = false;
                continue;
            }
            put(&mut cnt, b, v + 1);
            q = q + 1;
        }
        (cnt, ok)
    }
}

// ------------------------------------------------------------------------------------------- chunks

/// Chunk `c` holds the keys of rows `starts[c] ..` (`starts[c + 1]` ends it; `starts[nc] == keys.len()`).
pub open spec fn chunks_ok(chunks: Seq<Vec<i64>>, starts: Seq<usize>, keys: Seq<i64>) -> bool {
    &&& starts.len() == chunks.len() + 1
    &&& starts[0] == 0
    &&& starts[chunks.len() as int] == keys.len()
    &&& forall|c: int| 0 <= c < chunks.len() ==> #[trigger] starts[c] + chunks[c]@.len() == starts[c + 1]
    &&& forall|c: int, q: int| 0 <= c < chunks.len() && 0 <= q < chunks[c]@.len() ==>
            #[trigger] chunks[c]@[q] == keys[starts[c] + q]
}

proof fn lemma_pchain_frame(next: Seq<u32>, next2: Seq<u32>, cur: u32, t: int, m: int)
    requires
        next.len() == next2.len(),
        forall|y: int| 0 <= y < m && y < next.len() ==> #[trigger] next[y] == next2[y],
        forall|y: int| 0 <= y < m && y < next.len() ==> #[trigger] next[y] as int <= y,
        cur as int <= m,
    ensures pchain(next2, cur, t) == pchain(next, cur, t),
    decreases cur,
{
    if cur != 0 && cur as int <= next.len() && cur as int - 1 != t {
        let nx = next[cur as int - 1];
        assert(next2[cur as int - 1] == nx);
        if nx != 0 && nx < cur {
            lemma_pchain_frame(next, next2, nx, t, m);
        }
    }
}

/// The state after the rows below `p` (of which `m` are in the partition).
pub open spec fn pstate(head: Seq<u32>, next: Seq<u32>, rows: Seq<u32>, keys: Seq<i64>, plo: int, w: int, p: int, m: int) -> bool {
    &&& head.len() == w
    &&& 0 <= m <= next.len()
    &&& next.len() == rows.len()
    &&& forall|y: int| 0 <= y < m ==> (#[trigger] next[y]) as int <= y
    &&& forall|s: int| 0 <= s < w ==> (#[trigger] head[s]) as int <= m
    &&& forall|y: int| 0 <= y < m ==> (#[trigger] rows[y] as int) < p
            && plo <= keys[rows[y] as int] < plo + w
            && pchain(next, head[keys[rows[y] as int] - plo], y)
    &&& forall|s: int, t: int| 0 <= s < w && #[trigger] pchain(next, head[s], t) ==>
            0 <= t < m && keys[rows[t] as int] == plo + s
    &&& forall|m1: int, m2: int| 0 <= m1 < m2 < m ==> #[trigger] rows[m1] < #[trigger] rows[m2]
    &&& forall|j: int| 0 <= j < p && plo <= #[trigger] keys[j] < plo + w ==>
            exists|y: int| 0 <= y < m && #[trigger] rows[y] as int == j
}

proof fn lemma_skip(head: Seq<u32>, next: Seq<u32>, rows: Seq<u32>, keys: Seq<i64>, plo: int, w: int, p: int, p2: int, m: int)
    requires
        pstate(head, next, rows, keys, plo, w, p, m),
        p <= p2,
        forall|j: int| p <= j < p2 ==> !(plo <= #[trigger] keys[j] < plo + w),
    ensures
        pstate(head, next, rows, keys, plo, w, p2, m),
{
    assert forall|j: int| 0 <= j < p2 && plo <= #[trigger] keys[j] < plo + w implies
        exists|y: int| 0 <= y < m && #[trigger] rows[y] as int == j by {
        if j >= p {
            assert(!(plo <= keys[j] < plo + w));
        }
    }
}

proof fn lemma_insert(head0: Seq<u32>, next0: Seq<u32>, rows0: Seq<u32>, keys: Seq<i64>, plo: int, w: int, j: int, m: int, s: int)
    requires
        pstate(head0, next0, rows0, keys, plo, w, j, m),
        m < next0.len(),
        m + 1 < u32::MAX,
        0 <= s < w,
        0 <= j < keys.len(),
        j < u32::MAX,
        keys[j] == plo + s,
    ensures
        pstate(head0.update(s, (m + 1) as u32), next0.update(m, head0[s]), rows0.update(m, j as u32), keys, plo, w, j + 1, m + 1),
{
    let h = head0[s];
    let head = head0.update(s, (m + 1) as u32);
    let next = next0.update(m, h);
    let rows = rows0.update(m, j as u32);
    assert forall|cur: u32, t: int| cur as int <= m implies #[trigger] pchain(next, cur, t) == pchain(next0, cur, t) by {
        lemma_pchain_frame(next0, next, cur, t, m);
    }
    assert forall|t: int| #[trigger] pchain(next, (m + 1) as u32, t) == (t == m || pchain(next0, h, t)) by {
        if t != m {
            assert(next[m] == h);
            if h != 0 {
                assert(pchain(next, h, t) == pchain(next0, h, t));
            } else {
                assert(!pchain(next0, h, t));
            }
        }
    }
    assert forall|y: int| 0 <= y < m + 1 implies (#[trigger] next[y]) as int <= y by {
        if y < m { assert(next[y] == next0[y]); }
    }
    assert forall|s2: int| 0 <= s2 < w implies (#[trigger] head[s2]) as int <= m + 1 by {
        if s2 != s { assert(head[s2] == head0[s2]); }
    }
    assert forall|y: int| 0 <= y < m + 1 implies (#[trigger] rows[y] as int) < j + 1
        && plo <= keys[rows[y] as int] < plo + w
        && pchain(next, head[keys[rows[y] as int] - plo], y) by {
        if y < m {
            assert(rows[y] == rows0[y]);
            let sy = keys[rows[y] as int] - plo;
            assert(pchain(next0, head0[sy], y));
            if sy == s {
                assert(head[sy] == (m + 1) as u32);
                assert(head0[sy] == h);
            } else {
                assert(head[sy] == head0[sy]);
            }
        } else {
            assert(rows[y] as int == j);
            assert(head[s] == (m + 1) as u32);
        }
    }
    assert forall|s2: int, t: int| 0 <= s2 < w && #[trigger] pchain(next, head[s2], t) implies
        0 <= t < m + 1 && keys[rows[t] as int] == plo + s2 by {
        if s2 == s {
            assert(head[s2] == (m + 1) as u32);
            if t != m {
                assert(pchain(next0, h, t));
                assert(head0[s2] == h);
                assert(rows[t] == rows0[t]);
            } else {
                assert(rows[t] as int == j);
            }
        } else {
            assert(head[s2] == head0[s2]);
            assert(pchain(next0, head0[s2], t));
            assert(rows[t] == rows0[t]);
        }
    }
    assert forall|m1: int, m2: int| 0 <= m1 < m2 < m + 1 implies #[trigger] rows[m1] < #[trigger] rows[m2] by {
        assert(rows[m1] == rows0[m1]);
        if m2 < m { assert(rows[m2] == rows0[m2]); }
    }
    assert forall|j2: int| 0 <= j2 < j + 1 && plo <= #[trigger] keys[j2] < plo + w implies
        exists|y: int| 0 <= y < m + 1 && #[trigger] rows[y] as int == j2 by {
        if j2 < j {
            let y = choose|y: int| 0 <= y < m && #[trigger] rows0[y] as int == j2;
            assert(rows[y] == rows0[y]);
        } else {
            assert(rows[m] as int == j2);
        }
    }
}

// ------------------------------------------------------------------------------------------- phase 3: scatter

/// Positions `x0 .. x1` of a chunk's scattered rows: increasing rows of `s0 .. s1` with keys in `plo .. plo + w`
/// (the offsets `key - lo` beside them), and every such row of the chunk.
pub open spec fn seg_ok(srow: Seq<u32>, soff: Seq<u32>, x0: int, x1: int, keys: Seq<i64>, lo: int, plo: int, w: int,
    s0: int, s1: int) -> bool {
    &&& 0 <= x0 <= x1 <= srow.len()
    &&& soff.len() == srow.len()
    &&& forall|x: int| x0 <= x < x1 ==> s0 <= (#[trigger] srow[x]) as int && (srow[x] as int) < s1
            && plo <= keys[srow[x] as int] < plo + w
            && soff[x] as int == keys[srow[x] as int] - lo
    &&& forall|xa: int, xb: int| x0 <= xa < xb < x1 ==> #[trigger] srow[xa] < #[trigger] srow[xb]
    &&& forall|j: int| s0 <= j < s1 && plo <= #[trigger] keys[j] < plo + w ==>
            exists|x: int| x0 <= x < x1 && #[trigger] srow[x] as int == j
}

/// Segment `b` (`bnd[b] .. bnd[b + 1]`) of a chunk holds its rows of partition `b`.
pub open spec fn scat_seg(srow: Seq<u32>, soff: Seq<u32>, bnd: Seq<usize>, b: int, keys: Seq<i64>, lo: int, wid: int,
    s0: int, s1: int) -> bool {
    seg_ok(srow, soff, bnd[b] as int, bnd[b + 1] as int, keys, lo, lo + b * wid, wid, s0, s1)
}

/// Segment `b` filled up to its cursor with the chunk's rows below `p`.
pub open spec fn cur_seg(cur: Seq<usize>, srow: Seq<u32>, soff: Seq<u32>, bnd: Seq<usize>, b: int, keys: Seq<i64>,
    lo: int, wid: int, s0: int, p: int) -> bool {
    &&& bnd[b] <= cur[b] <= bnd[b + 1]
    &&& seg_ok(srow, soff, bnd[b] as int, cur[b] as int, keys, lo, lo + b * wid, wid, s0, p)
}

pub open spec fn bnd_mono(bnd: Seq<usize>) -> bool {
    forall|b1: int, b2: int| 0 <= b1 <= b2 < bnd.len() ==> #[trigger] bnd[b1] <= #[trigger] bnd[b2]
}

proof fn lemma_div(d: int, w: int)
    requires d >= 0, w >= 1,
    ensures 0 <= d / w, (d / w) * w <= d < (d / w) * w + w,
{
    assert(0 <= d / w) by (nonlinear_arith) requires d >= 0, w >= 1;
    assert((d / w) * w <= d) by (nonlinear_arith) requires d >= 0, w >= 1;
    assert(d < (d / w) * w + w) by (nonlinear_arith) requires d >= 0, w >= 1;
}

proof fn lemma_part_disjoint(k: int, lo: int, w: int, b1: int, b2: int)
    requires
        w >= 1, 0 <= b1, 0 <= b2,
        lo + b1 * w <= k < lo + b1 * w + w,
        lo + b2 * w <= k < lo + b2 * w + w,
    ensures b1 == b2,
{
    if b1 < b2 {
        assert(b1 * w + w <= b2 * w) by (nonlinear_arith) requires b1 < b2, w >= 1;
    } else if b2 < b1 {
        assert(b2 * w + w <= b1 * w) by (nonlinear_arith) requires b2 < b1, w >= 1;
    }
}

proof fn lemma_scatter(cur: Seq<usize>, srow: Seq<u32>, soff: Seq<u32>, bnd: Seq<usize>, keys: Seq<i64>, lo: int, wid: int,
    np: int, s0: int, p: int, b0: int)
    requires
        cur.len() == np,
        bnd.len() == np + 1,
        bnd_mono(bnd),
        bnd[np] == srow.len(),
        soff.len() == srow.len(),
        forall|b: int| 0 <= b < np ==> #[trigger] cur_seg(cur, srow, soff, bnd, b, keys, lo, wid, s0, p),
        0 <= b0 < np,
        cur[b0] < bnd[b0 + 1],
        wid >= 1,
        0 <= s0 <= p < keys.len(),
        p < u32::MAX,
        lo + b0 * wid <= keys[p] < lo + b0 * wid + wid,
        0 <= keys[p] - lo <= u32::MAX,
    ensures
        forall|b: int| 0 <= b < np ==> #[trigger] cur_seg(cur.update(b0, (cur[b0] + 1) as usize),
            srow.update(cur[b0] as int, p as u32), soff.update(cur[b0] as int, (keys[p] - lo) as u32), bnd, b, keys, lo, wid, s0, p + 1),
{
    let x = cur[b0] as int;
    let cur2 = cur.update(b0, (cur[b0] + 1) as usize);
    let srow2 = srow.update(x, p as u32);
    let soff2 = soff.update(x, (keys[p] - lo) as u32);
    assert(cur_seg(cur, srow, soff, bnd, b0, keys, lo, wid, s0, p));
    assert(bnd[b0 + 1] <= bnd[np]);
    assert(x < srow.len());
    assert forall|b: int| 0 <= b < np implies #[trigger] cur_seg(cur2, srow2, soff2, bnd, b, keys, lo, wid, s0, p + 1) by {
        assert(cur_seg(cur, srow, soff, bnd, b, keys, lo, wid, s0, p));
        let plo = lo + b * wid;
        let x0 = bnd[b] as int;
        if b == b0 {
            let x1 = cur2[b] as int;
            assert(x1 == x + 1);
            assert forall|xx: int| x0 <= xx < x1 implies s0 <= (#[trigger] srow2[xx]) as int && (srow2[xx] as int) < p + 1
                && plo <= keys[srow2[xx] as int] < plo + wid
                && soff2[xx] as int == keys[srow2[xx] as int] - lo by {
                if xx < x {
                    assert(srow2[xx] == srow[xx] && soff2[xx] == soff[xx]);
                } else {
                    assert(xx == x);
                    assert(srow2[xx] == p as u32);
                    assert(srow2[xx] as int == p);
                    assert(soff2[xx] == (keys[p] - lo) as u32);
                }
            }
            assert forall|xa: int, xb: int| x0 <= xa < xb < x1 implies #[trigger] srow2[xa] < #[trigger] srow2[xb] by {
                assert(srow2[xa] == srow[xa]);
                if xb < x { assert(srow2[xb] == srow[xb]); }
            }
            assert forall|j: int| s0 <= j < p + 1 && plo <= #[trigger] keys[j] < plo + wid implies
                exists|xx: int| x0 <= xx < x1 && #[trigger] srow2[xx] as int == j by {
                if j < p {
                    let xx = choose|xx: int| x0 <= xx < x && #[trigger] srow[xx] as int == j;
                    assert(srow2[xx] == srow[xx]);
                } else {
                    assert(srow2[x] as int == j);
                }
            }
        } else {
            let x1 = cur[b] as int;
            assert(cur2[b] == cur[b]);
            // The segment of `b` lies before or after that of `b0`.
            if b < b0 {
                assert(bnd[b + 1] <= bnd[b0]);
            } else {
                assert(bnd[b0 + 1] <= bnd[b]);
            }
            assert forall|xx: int| x0 <= xx < x1 implies s0 <= (#[trigger] srow2[xx]) as int && (srow2[xx] as int) < p + 1
                && plo <= keys[srow2[xx] as int] < plo + wid
                && soff2[xx] as int == keys[srow2[xx] as int] - lo by {
                assert(srow2[xx] == srow[xx] && soff2[xx] == soff[xx]);
            }
            assert forall|xa: int, xb: int| x0 <= xa < xb < x1 implies #[trigger] srow2[xa] < #[trigger] srow2[xb] by {
                assert(srow2[xa] == srow[xa] && srow2[xb] == srow[xb]);
            }
            assert forall|j: int| s0 <= j < p + 1 && plo <= #[trigger] keys[j] < plo + wid implies
                exists|xx: int| x0 <= xx < x1 && #[trigger] srow2[xx] as int == j by {
                if j < p {
                    let xx = choose|xx: int| x0 <= xx < x1 && #[trigger] srow[xx] as int == j;
                    assert(srow2[xx] == srow[xx]);
                } else {
                    lemma_part_disjoint(keys[p] as int, lo, wid, b, b0);
                }
            }
        }
    }
}

/// The rows of chunk `c` (rows `base ..`) scattered into its segments, one per partition.
pub struct STask {
    pub chunks: Arc<Vec<Vec<i64>>>,
    pub c: usize,
    pub base: usize,
    pub lo: i64,
    pub wid: u64,
    pub np: usize,
    pub bnd: Vec<usize>,
    pub cur: Vec<usize>,
    pub srow: Vec<u32>,
    pub soff: Vec<u32>,
    pub keys: Ghost<Seq<i64>>,
}

impl WorkerTask for STask {
    type Output = (Vec<u32>, Vec<u32>, bool);

    open spec fn pre(&self) -> bool {
        let ch = (*self.chunks)@[self.c as int]@;
        &&& self.c < (*self.chunks)@.len()
        &&& forall|q: int| 0 <= q < ch.len() ==> #[trigger] ch[q] == self.keys@[self.base + q]
        &&& self.base + ch.len() <= self.keys@.len()
        &&& self.keys@.len() < u32::MAX
        &&& 1 <= self.wid <= PIX_RANGE_MAX
        &&& 1 <= self.np <= MAX_WORKERS
        &&& self.bnd@.len() == self.np + 1
        &&& self.cur@.len() == self.np
        &&& bnd_mono(self.bnd@)
        &&& self.bnd@[0] == 0
        &&& self.bnd@[self.np as int] == self.srow@.len()
        &&& self.soff@.len() == self.srow@.len()
        &&& forall|b: int| 0 <= b < self.np ==> #[trigger] self.cur@[b] == self.bnd@[b]
    }

    open spec fn post(&self, o: (Vec<u32>, Vec<u32>, bool)) -> bool {
        let len = (*self.chunks)@[self.c as int]@.len();
        o.2 ==> forall|b: int| 0 <= b < self.np ==> #[trigger] scat_seg(o.0@, o.1@, self.bnd@, b, self.keys@,
            self.lo as int, self.wid as int, self.base as int, self.base + len)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (o: (Vec<u32>, Vec<u32>, bool)) {
        let STask { chunks, c, base, lo, wid, np, bnd, cur, srow, soff, keys } = self;
        let mut cur = cur;
        let mut srow = srow;
        let mut soff = soff;
        let ch: &Vec<i64> = &(*chunks)[c];
        let len = ch.len();
        let ghost kg = keys@;
        proof {
            assert forall|b: int| 0 <= b < np implies #[trigger] cur_seg(cur@, srow@, soff@, bnd@, b, kg, lo as int, wid as int,
                base as int, base as int) by {
                assert(bnd@[b] <= bnd@[b + 1]);
            }
        }
        let mut ok = true;
        let mut q: usize = 0;
        while q < len && ok
            invariant
                len == ch@.len(),
                forall|q2: int| 0 <= q2 < len ==> #[trigger] ch@[q2] == kg[base + q2],
                base + len <= kg.len(),
                kg.len() < u32::MAX,
                1 <= wid <= PIX_RANGE_MAX,
                1 <= np <= MAX_WORKERS,
                q <= len,
                bnd@.len() == np + 1,
                cur@.len() == np,
                bnd_mono(bnd@),
                bnd@[np as int] == srow@.len(),
                soff@.len() == srow@.len(),
                ok ==> forall|b: int| 0 <= b < np ==> #[trigger] cur_seg(cur@, srow@, soff@, bnd@, b, kg, lo as int, wid as int,
                    base as int, base + q),
            decreases len - q + (if ok { 1int } else { 0int }),
        {
            let k = ch[q];
            let d: i128 = k as i128 - lo as i128;
            if d < 0 || d > u32::MAX as i128 {
                ok = false;
                continue;
            }
            let bq: u64 = (d as u64) / wid;
            if bq >= np as u64 {
                ok = false;
                continue;
            }
            let b0 = bq as usize;
            let x = cur[b0];
            if x >= bnd[b0 + 1] {
                ok = false;
                continue;
            }
            proof {
                assert(cur_seg(cur@, srow@, soff@, bnd@, b0 as int, kg, lo as int, wid as int, base as int, base + q));
                assert(bnd@[b0 + 1] <= bnd@[np as int]);
                lemma_div(d as int, wid as int);
                assert(k == kg[base + q]);
                lemma_scatter(cur@, srow@, soff@, bnd@, kg, lo as int, wid as int, np as int, base as int, base + q, b0 as int);
            }
            let ghost cur0 = cur@;
            let ghost srow0 = srow@;
            let ghost soff0 = soff@;
            let ghost p = base + q;
            put(&mut srow, x, (base + q) as u32);
            put(&mut soff, x, d as u32);
            put(&mut cur, b0, x + 1);
            q = q + 1;
            proof {
                // The lemma's state after row `p` is the loop's state at the new `q` (`base + q == p + 1`).
                assert(cur@ == cur0.update(b0 as int, (cur0[b0 as int] + 1) as usize));
                assert(srow@ == srow0.update(cur0[b0 as int] as int, p as u32));
                assert(soff@ == soff0.update(cur0[b0 as int] as int, (kg[p] - lo) as u32));
                assert forall|b: int| 0 <= b < np implies #[trigger] cur_seg(cur@, srow@, soff@, bnd@, b, kg, lo as int, wid as int,
                    base as int, base + q) by {
                    assert(base + q == p + 1);
                    assert(cur_seg(cur0.update(b0 as int, (cur0[b0 as int] + 1) as usize), srow0.update(cur0[b0 as int] as int, p as u32),
                        soff0.update(cur0[b0 as int] as int, (kg[p] - lo) as u32), bnd@, b, kg, lo as int, wid as int, base as int, p + 1));
                }
            }
        }
        let ghost ok1 = ok;
        let mut b: usize = 0;
        while b < np && ok
            invariant
                b <= np,
                bnd@.len() == np + 1,
                cur@.len() == np,
                ok ==> ok1,
                ok1 ==> forall|b2: int| 0 <= b2 < np ==> #[trigger] cur_seg(cur@, srow@, soff@, bnd@, b2, kg, lo as int, wid as int,
                    base as int, base + len),
                ok ==> forall|b2: int| 0 <= b2 < b ==> #[trigger] cur@[b2] == bnd@[b2 + 1],
            decreases np - b + (if ok { 1int } else { 0int }),
        {
            if cur[b] != bnd[b + 1] {
                ok = false;
            } else {
                b = b + 1;
            }
        }
        proof {
            if ok {
                assert forall|b2: int| 0 <= b2 < np implies #[trigger] scat_seg(srow@, soff@, bnd@, b2, kg, lo as int, wid as int,
                    base as int, base + len) by {
                    assert(cur_seg(cur@, srow@, soff@, bnd@, b2, kg, lo as int, wid as int, base as int, base + len));
                    assert(cur@[b2] == bnd@[b2 + 1]);
                }
            }
        }
        (srow, soff, ok)
    }
}

// ------------------------------------------------------------------------------------------- phase 4: chains

/// The partition `b` (keys `lo + poff .. lo + poff + wid`, `poff == b * wid`): its segment of every chunk chained.
pub struct PTask {
    pub srows: Arc<Vec<Vec<u32>>>,
    pub soffs: Arc<Vec<Vec<u32>>>,
    pub bnds: Arc<Vec<Vec<usize>>>,
    pub starts: Arc<Vec<usize>>,
    pub b: usize,
    pub lo: Ghost<int>,
    pub poff: u64,
    pub wid: u64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub rows: Vec<u32>,
    pub keys: Ghost<Seq<i64>>,
}

/// The chunks' segments of partition `b` (chunk `c` holds rows `starts[c] .. starts[c + 1]`).
pub open spec fn segs_ok(srows: Seq<Vec<u32>>, soffs: Seq<Vec<u32>>, bnds: Seq<Vec<usize>>, starts: Seq<usize>, b: int,
    keys: Seq<i64>, lo: int, wid: int) -> bool {
    &&& srows.len() == soffs.len()
    &&& bnds.len() == srows.len()
    &&& starts.len() == srows.len() + 1
    &&& starts[0] == 0
    &&& starts[srows.len() as int] == keys.len()
    &&& forall|c: int| 0 <= c < srows.len() ==> #[trigger] starts[c] <= starts[c + 1]
    &&& forall|c: int| 0 <= c < srows.len() ==> b + 1 < (#[trigger] bnds[c])@.len()
            && scat_seg(srows[c]@, soffs[c]@, bnds[c]@, b, keys, lo, wid, starts[c] as int, starts[c + 1] as int)
}

impl WorkerTask for PTask {
    type Output = (PPart, bool);

    open spec fn pre(&self) -> bool {
        &&& segs_ok((*self.srows)@, (*self.soffs)@, (*self.bnds)@, (*self.starts)@, self.b as int, self.keys@, self.lo@,
                self.wid as int)
        &&& self.keys@.len() < u32::MAX
        &&& 1 <= self.wid <= PIX_RANGE_MAX
        &&& self.poff as int == self.b * self.wid
        &&& self.head@.len() == self.wid
        &&& forall|s: int| 0 <= s < self.head@.len() ==> #[trigger] self.head@[s] == 0
        &&& self.next@.len() == self.rows@.len()
        &&& self.rows@.len() < u32::MAX - 1
    }

    open spec fn post(&self, o: (PPart, bool)) -> bool {
        o.1 ==> part_wf(o.0, self.keys@, self.lo@ + self.poff, self.wid as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (o: (PPart, bool)) {
        let PTask { srows, soffs, bnds, starts, b, lo, poff, wid, head, next, rows, keys } = self;
        let mut head = head;
        let mut next = next;
        let mut rows = rows;
        let srs: &Vec<Vec<u32>> = &*srows;
        let sos: &Vec<Vec<u32>> = &*soffs;
        let bds: &Vec<Vec<usize>> = &*bnds;
        let st: &Vec<usize> = &*starts;
        let ghost kg = keys@;
        let ghost w = wid as int;
        let ghost plo = lo@ + poff;
        let nc = srs.len();
        let cap = rows.len();
        let mut m: usize = 0;
        proof {
            assert forall|s: int, t: int| 0 <= s < w && #[trigger] pchain(next@, head@[s], t) implies
                0 <= t < 0 && kg[rows@[t] as int] == plo + s by {
                assert(head@[s] == 0);
            }
            assert(pstate(head@, next@, rows@, kg, plo, w, 0, 0));
        }
        let mut ok = true;
        let mut c: usize = 0;
        while c < nc && ok
            invariant
                nc == srs@.len(),
                segs_ok(srs@, sos@, bds@, st@, b as int, kg, lo@, w),
                plo == lo@ + b * w,
                poff as int == b * w,
                kg.len() < u32::MAX,
                c <= nc,
                cap == rows@.len(),
                cap < u32::MAX - 1,
                w == wid as int,
                1 <= wid <= PIX_RANGE_MAX,
                head@.len() == w,
                next@.len() == cap,
                ok ==> pstate(head@, next@, rows@, kg, plo, w, st@[c as int] as int, m as int),
            decreases nc - c + (if ok { 1int } else { 0int }),
        {
            let sr: &Vec<u32> = &srs[c];
            let so: &Vec<u32> = &sos[c];
            let bd: &Vec<usize> = &bds[c];
            let nb = bd.len();
            proof {
                assert(b + 1 < bds@[c as int]@.len());
                assert(b + 1 < nb);
                assert(scat_seg(srs@[c as int]@, sos@[c as int]@, bds@[c as int]@, b as int, kg, lo@, w, st@[c as int] as int,
                    st@[c + 1] as int));
                assert(st@[c as int] <= st@[c + 1]);
                lemma_starts_mono(st@, kg, c as int + 1, nc as int);
            }
            let x0 = bd[b];
            let x1 = bd[b + 1];
            let ghost s0 = st@[c as int] as int;
            let ghost s1 = st@[c + 1] as int;
            let ghost mut pg: int = s0;
            let mut x = x0;
            while x < x1 && ok
                invariant
                    *sr == srs@[c as int],
                    *so == sos@[c as int],
                    seg_ok(sr@, so@, x0 as int, x1 as int, kg, lo@, plo, w, s0, s1),
                    s1 <= kg.len(),
                    plo == lo@ + b * w,
                    poff as int == b * w,
                    kg.len() < u32::MAX,
                    x0 <= x <= x1,
                    x == x0 ==> pg == s0,
                    x > x0 ==> pg == sr@[x - 1] as int + 1,
                    s0 <= pg <= s1,
                    cap == rows@.len(),
                    cap < u32::MAX - 1,
                    w == wid as int,
                    1 <= wid <= PIX_RANGE_MAX,
                    head@.len() == w,
                    next@.len() == cap,
                    ok ==> pstate(head@, next@, rows@, kg, plo, w, pg, m as int),
                decreases x1 - x + (if ok { 1int } else { 0int }),
            {
                let j = sr[x];
                let off = so[x];
                if m >= cap {
                    ok = false;
                    continue;
                }
                proof {
                    assert(s0 <= sr@[x as int] < s1);
                    assert(plo <= kg[j as int] < plo + w);
                    assert(off as int == kg[j as int] - lo@);
                    // Rows `pg .. j` of the chunk are not in the partition (they would precede `j` in the segment).
                    assert forall|j2: int| pg <= j2 < j implies !(plo <= #[trigger] kg[j2] < plo + w) by {
                        if plo <= kg[j2] < plo + w {
                            let xx = choose|xx: int| x0 <= xx < x1 && #[trigger] sr@[xx] as int == j2;
                            if xx < x {
                                if xx < x - 1 { assert(sr@[xx] < sr@[x - 1]); }
                            } else if xx > x {
                                assert(sr@[x as int] < sr@[xx]);
                            }
                        }
                    }
                    lemma_skip(head@, next@, rows@, kg, plo, w, pg, j as int, m as int);
                }
                let s = (off as u64 - poff) as usize;
                let h = head[s];
                proof {
                    lemma_insert(head@, next@, rows@, kg, plo, w, j as int, m as int, s as int);
                }
                put(&mut next, m, h);
                put(&mut rows, m, j);
                put(&mut head, s, (m + 1) as u32);
                m = m + 1;
                proof { pg = j as int + 1; }
                x = x + 1;
            }
            proof {
                if ok {
                    assert forall|j2: int| pg <= j2 < s1 implies !(plo <= #[trigger] kg[j2] < plo + w) by {
                        if plo <= kg[j2] < plo + w {
                            let xx = choose|xx: int| x0 <= xx < x1 && #[trigger] sr@[xx] as int == j2;
                            if xx < x - 1 { assert(sr@[xx] < sr@[x - 1]); }
                        }
                    }
                    lemma_skip(head@, next@, rows@, kg, plo, w, pg, s1, m as int);
                }
            }
            c = c + 1;
        }
        if !ok || m != cap {
            let part = PPart { head, next, rows };
            return (part, false);
        }
        let part = PPart { head, next, rows };
        proof {
            assert(st@[nc as int] == kg.len());
            assert(part_wf(part, kg, plo, w));
        }
        (part, true)
    }
}

proof fn lemma_starts_mono(starts: Seq<usize>, keys: Seq<i64>, c: int, nc: int)
    requires
        starts.len() == nc + 1,
        starts[nc] == keys.len(),
        forall|c2: int| 0 <= c2 < nc ==> #[trigger] starts[c2] <= starts[c2 + 1],
        0 <= c <= nc,
    ensures starts[c] <= keys.len(),
    decreases nc - c,
{
    if c < nc {
        assert(starts[c] <= starts[c + 1]);
        lemma_starts_mono(starts, keys, c + 1, nc);
    }
}

proof fn lemma_starts_le(chunks: Seq<Vec<i64>>, starts: Seq<usize>, keys: Seq<i64>, c: int)
    requires chunks_ok(chunks, starts, keys), 0 <= c <= chunks.len(),
    ensures starts[c] <= keys.len(),
    decreases chunks.len() - c,
{
    if c < chunks.len() {
        assert(starts[c] + chunks[c]@.len() == starts[c + 1]);
        lemma_starts_le(chunks, starts, keys, c + 1);
    }
}

// ------------------------------------------------------------------------------------------- the build

/// The key index of the keys `col[ids[j]]` of every row `j`, on up to `workers` tasks (`None`: too few rows or
/// workers, a key range above `PIX_RANGE_MAX`, an id outside the column, or the workers failed).
pub fn par_index(ids: &Vec<u32>, col: TyCol, workers: usize, dispatch: &mut Dispatch) -> (r: Option<PIx>)
    requires
        1 <= workers <= MAX_WORKERS,
        tycol_wf(col),
        !(col.data is W128),
    ensures
        r matches Some(ix) ==> pix_wf(ix) && ix.keys@.len() == ids@.len()
            && (forall|i: int| 0 <= i < ids@.len() ==> (#[trigger] ids@[i] as int) < col.n)
            && (forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ix.keys@[i] as int == ty_raw(col.data, ids@[i] as int)),
{
    let n = ids.len();
    if n < 2 * PIX_CHUNK || n >= (u32::MAX - 2) as usize || workers < 2 {
        return None;
    }
    // Phase 1: the keys, in chunks.
    let mut idc: Vec<u32> = Vec::with_capacity(n);
    idc.extend_from_slice(ids.as_slice());
    proof {
        assert forall|j: int| 0 <= j < ids@.len() implies #[trigger] idc@[j] == ids@[j] by {
            assert(vstd::pervasive::cloned::<u32>(ids@[j], idc@[j]));
        }
        assert(idc@ =~= ids@);
    }
    let ghost ig = ids@;
    let mut nt: usize = n / PIX_CHUNK;
    if nt > workers {
        nt = workers;
    }
    let size = n / nt;
    proof {
        assert(size * nt <= n) by (nonlinear_arith) requires size == n / nt, nt >= 1, n >= 0;
        assert(size >= 1) by (nonlinear_arith) requires size == n / nt, nt >= 1, n >= nt;
    }
    let ia = Arc::new(idc);
    let mut tasks: Vec<KTask> = Vec::with_capacity(nt);
    let mut i: usize = 0;
    while i < nt
        invariant
            i <= nt,
            2 <= nt <= MAX_WORKERS,
            size >= 1,
            size * nt <= n,
            n == ig.len(),
            (*ia)@ == ig,
            tycol_wf(col),
            !(col.data is W128),
            tasks@.len() == i,
            forall|y: int| 0 <= y < i ==> {
                &&& (#[trigger] tasks@[y]).pre()
                &&& (*tasks@[y].ids)@ == ig
                &&& tasks@[y].col == col
                &&& tasks@[y].lo == y * size
                &&& tasks@[y].hi == if y + 1 == nt { n as int } else { (y + 1) * size }
            },
        decreases nt - i,
    {
        proof {
            assert(i * size <= n) by (nonlinear_arith) requires i < nt, size * nt <= n, size >= 0;
            assert((i + 1) * size == i * size + size) by (nonlinear_arith);
            if i + 1 < nt {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 < nt, size * nt <= n, size >= 0;
            } else {
                assert((i + 1) * size <= n) by (nonlinear_arith) requires i + 1 == nt, size * nt <= n, size >= 0;
            }
        }
        let lo = i * size;
        let hi = if i + 1 == nt { n } else { lo + size };
        let out: Vec<i64> = zeros_i64(hi - lo);
        let task = KTask { ids: ia.clone(), col, lo, hi, n, out };
        tasks.push(task);
        i = i + 1;
    }
    let ghost tg = tasks@;
    let mut outs: Vec<(Vec<i64>, bool, i64, i64)> = match fork_join(dispatch, tasks) {
        Ok(v) => v,
        Err(_) => { return None; },
    };
    proof {
        assert(outs@.len() == nt);
        assert forall|y: int| 0 <= y < nt implies #[trigger] tg[y].post(outs@[y]) by {}
    }
    // The chunks in order, their first rows, the least and greatest key.
    let mut chunks: Vec<Vec<i64>> = Vec::with_capacity(nt);
    let mut starts: Vec<usize> = Vec::with_capacity(nt + 1);
    starts.push(0);
    let ghost mut gk: Seq<i64> = Seq::empty();
    let mut lo: i64 = i64::MAX;
    let mut hi: i64 = i64::MIN;
    let mut pos: usize = 0;
    let mut y: usize = 0;
    let ghost outs0 = outs@;
    while y < nt
        invariant
            2 <= nt <= MAX_WORKERS,
            size >= 1,
            size * nt <= n,
            n == ig.len(),
            outs0.len() == nt,
            tg.len() == nt,
            y <= nt,
            outs@ == outs0.subrange(y as int, nt as int),
            forall|z: int| 0 <= z < nt ==> {
                &&& #[trigger] tg[z].post(outs0[z])
                &&& (*tg[z].ids)@ == ig
                &&& tg[z].col == col
                &&& tg[z].lo == z * size
                &&& tg[z].hi == if z + 1 == nt { n as int } else { (z + 1) * size }
            },
            pos == gk.len(),
            y < nt ==> pos == y * size,
            y == nt ==> pos == n,
            chunks@.len() == y,
            chunks_ok(chunks@, starts@, gk),
            y > 0 ==> lo <= hi,
            forall|j: int| 0 <= j < gk.len() ==> lo <= #[trigger] gk[j] <= hi,
            forall|j: int| 0 <= j < gk.len() ==> (#[trigger] ig[j] as int) < col.n,
            forall|j: int| 0 <= j < gk.len() ==> #[trigger] gk[j] as int == ty_raw(col.data, ig[j] as int),
        decreases nt - y,
    {
        let (o, ok, mn, mx) = outs.remove(0);
        proof {
            assert(outs0[y as int] == (o, ok, mn, mx));
            assert(outs@ =~= outs0.subrange(y as int + 1, nt as int));
            assert(tg[y as int].post(outs0[y as int]));
            assert((y + 1) * size == y * size + size) by (nonlinear_arith);
            if y + 1 < nt {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 < nt, size * nt <= n, size >= 0;
            } else {
                assert((y + 1) * size <= n) by (nonlinear_arith) requires y + 1 == nt, size * nt <= n, size >= 0;
            }
        }
        if !ok {
            return None;
        }
        let len = o.len();
        let ghost g0 = gk;
        let ghost c0 = chunks@;
        let ghost s0 = starts@;
        let ghost t = tg[y as int];
        proof {
            assert(len == t.hi - t.lo);
            assert(len >= 1);
            assert(mn <= o@[0] <= mx);
        }
        if mn < lo { lo = mn; }
        if mx > hi { hi = mx; }
        proof {
            assert forall|j: int| 0 <= j < g0.len() + len implies lo <= #[trigger] (g0 + o@)[j] <= hi by {
                if j >= g0.len() { assert((g0 + o@)[j] == o@[j - g0.len()]); } else { assert((g0 + o@)[j] == g0[j]); }
            }
            assert forall|j: int| 0 <= j < g0.len() + len implies (#[trigger] ig[j] as int) < col.n by {
                if j >= g0.len() { assert(t.lo <= j < t.hi); }
            }
            assert forall|j: int| 0 <= j < g0.len() + len implies #[trigger] (g0 + o@)[j] as int == ty_raw(col.data, ig[j] as int) by {
                if j >= g0.len() {
                    assert(t.lo <= j < t.hi);
                    assert((g0 + o@)[j] == o@[j - t.lo]);
                } else {
                    assert((g0 + o@)[j] == g0[j]);
                }
            }
            gk = g0 + o@;
        }
        chunks.push(o);
        pos = pos + len;
        starts.push(pos);
        proof {
            assert forall|c: int| 0 <= c < chunks@.len() implies #[trigger] starts@[c] + chunks@[c]@.len() == starts@[c + 1] by {
                if c < c0.len() {
                    assert(chunks@[c] == c0[c]);
                    assert(starts@[c] == s0[c]);
                    assert(starts@[c + 1] == s0[c + 1]);
                }
            }
            assert forall|c: int, q: int| 0 <= c < chunks@.len() && 0 <= q < chunks@[c]@.len() implies
                #[trigger] chunks@[c]@[q] == gk[starts@[c] + q] by {
                if c < c0.len() {
                    assert(chunks@[c] == c0[c]);
                    assert(starts@[c] == s0[c]);
                    lemma_starts_le(c0, s0, g0, c + 1);
                    assert(s0[c] + c0[c]@.len() == s0[c + 1]);
                    assert(gk[starts@[c] + q] == g0[starts@[c] + q]);
                } else {
                    assert(starts@[c] == g0.len());
                }
            }
            if y + 1 < nt {
                assert(pos == (y + 1) * size);
            }
        }
        y = y + 1;
    }
    let range: i128 = hi as i128 - lo as i128 + 1;
    if range > PIX_RANGE_MAX {
        return None;
    }
    let mut np: usize = workers;
    if np as i128 > range {
        np = range as usize;
    }
    if hi as i128 + np as i128 > i64::MAX as i128 {
        return None;
    }
    let wid128: i128 = (range + np as i128 - 1) / np as i128;
    proof {
        let ri = range as int;
        let pi = np as int;
        let wi = wid128 as int;
        assert(wi == (ri + pi - 1) / pi);
        assert(pi * wi <= ri + pi - 1) by (nonlinear_arith) requires wi == (ri + pi - 1) / pi, pi >= 1, ri >= 1;
        assert(wi >= 1) by (nonlinear_arith) requires wi == (ri + pi - 1) / pi, ri >= pi, pi >= 1;
        assert(wi <= ri) by (nonlinear_arith) requires wi == (ri + pi - 1) / pi, ri >= pi, pi >= 1;
        assert(pi * wi >= ri) by (nonlinear_arith) requires wi == (ri + pi - 1) / pi, pi >= 1;
    }
    let wid = wid128 as u64;
    let ghost keys = gk;
    proof {
        assert forall|j: int| 0 <= j < keys.len() implies lo as int <= #[trigger] keys[j] < lo as int + np * wid by {}
    }
    // Phase 2: capacities per partition.
    let ca = Arc::new(chunks);
    let sa = Arc::new(starts);
    let mut ctasks: Vec<CTask> = Vec::with_capacity(nt);
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            (*ca)@.len() == nt,
            nt <= MAX_WORKERS,
            1 <= wid,
            ctasks@.len() == c,
            forall|z: int| 0 <= z < c ==> (#[trigger] ctasks@[z]).pre() && ctasks@[z].np == np,
        decreases nt - c,
    {
        let cnt: Vec<u32> = vec![0u32; np];
        ctasks.push(CTask { chunks: ca.clone(), c, lo, wid, np, cnt });
        c = c + 1;
    }
    let ghost ctg = ctasks@;
    let couts: Vec<(Vec<u32>, bool)> = match fork_join(dispatch, ctasks) {
        Ok(v) => v,
        Err(_) => { return None; },
    };
    proof {
        assert forall|z: int| 0 <= z < nt implies (#[trigger] couts@[z]).0@.len() == np by {
            assert(ctg[z].post(couts@[z]));
        }
    }
    let mut caps: Vec<usize> = Vec::with_capacity(np);
    let mut b: usize = 0;
    while b < np
        invariant
            b <= np,
            couts@.len() == nt,
            forall|z: int| 0 <= z < nt ==> (#[trigger] couts@[z]).0@.len() == np,
            nt <= MAX_WORKERS,
            caps@.len() == b,
            forall|z: int| 0 <= z < b ==> (#[trigger] caps@[z]) < (u32::MAX - 1) as usize,
        decreases np - b,
    {
        let mut tot: u64 = 0;
        let mut z: usize = 0;
        while z < nt
            invariant
                z <= nt,
                b < np,
                couts@.len() == nt,
                forall|z2: int| 0 <= z2 < nt ==> (#[trigger] couts@[z2]).0@.len() == np,
                nt <= MAX_WORKERS,
                tot <= z * (u32::MAX as u64),
            decreases nt - z,
        {
            if !couts[z].1 {
                return None;
            }
            proof {
                assert(z * (u32::MAX as u64) <= 64 * (u32::MAX as u64)) by (nonlinear_arith) requires z <= 64;
                assert((z + 1) * (u32::MAX as u64) == z * (u32::MAX as u64) + u32::MAX) by (nonlinear_arith);
            }
            tot = tot + couts[z].0[b] as u64;
            z = z + 1;
        }
        if tot >= (u32::MAX - 1) as u64 {
            return None;
        }
        caps.push(tot as usize);
        b = b + 1;
    }
    // Segment bounds of every chunk (prefix sums of its counts; `curs` the first cursors).
    let mut bnds: Vec<Vec<usize>> = Vec::with_capacity(nt);
    let mut bnds2: Vec<Vec<usize>> = Vec::with_capacity(nt);
    let mut curs: Vec<Vec<usize>> = Vec::with_capacity(nt);
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            1 <= np <= MAX_WORKERS,
            couts@.len() == nt,
            forall|z: int| 0 <= z < nt ==> (#[trigger] couts@[z]).0@.len() == np,
            bnds@.len() == c,
            bnds2@.len() == c,
            curs@.len() == c,
            forall|z: int| 0 <= z < c ==> {
                &&& (#[trigger] bnds@[z])@.len() == np + 1
                &&& bnd_mono(bnds@[z]@)
                &&& bnds@[z]@[0] == 0
                &&& bnds2@[z]@ == bnds@[z]@
                &&& curs@[z]@.len() == np
                &&& forall|b2: int| 0 <= b2 < np ==> #[trigger] curs@[z]@[b2] == bnds@[z]@[b2]
            },
        decreases nt - c,
    {
        let mut bv: Vec<usize> = Vec::with_capacity(np + 1);
        let mut bv2: Vec<usize> = Vec::with_capacity(np + 1);
        let mut cv: Vec<usize> = Vec::with_capacity(np);
        bv.push(0);
        bv2.push(0);
        let mut acc: usize = 0;
        let mut b: usize = 0;
        while b < np
            invariant
                b <= np,
                1 <= np <= MAX_WORKERS,
                c < nt,
                couts@.len() == nt,
                forall|z: int| 0 <= z < nt ==> (#[trigger] couts@[z]).0@.len() == np,
                bv@.len() == b + 1,
                bv2@ == bv@,
                cv@.len() == b,
                bv@[0] == 0,
                bv@[b as int] == acc,
                bnd_mono(bv@),
                forall|b2: int| 0 <= b2 < b ==> #[trigger] cv@[b2] == bv@[b2],
            decreases np - b,
        {
            let v = couts[c].0[b] as usize;
            if v > usize::MAX - acc {
                return None;
            }
            cv.push(acc);
            acc = acc + v;
            let ghost bv0 = bv@;
            bv.push(acc);
            bv2.push(acc);
            proof {
                assert forall|b1: int, b2: int| 0 <= b1 <= b2 < bv@.len() implies #[trigger] bv@[b1] <= #[trigger] bv@[b2] by {
                    if b2 == b + 1 {
                        if b1 < b + 1 {
                            assert(bv0[b1] <= bv0[b as int]);
                        }
                    } else {
                        assert(bv@[b1] == bv0[b1] && bv@[b2] == bv0[b2]);
                    }
                }
                assert forall|b2: int| 0 <= b2 < b + 1 implies #[trigger] cv@[b2] == bv@[b2] by {
                    if b2 < b { assert(bv@[b2] == bv0[b2]); }
                }
            }
            b = b + 1;
        }
        bnds.push(bv);
        bnds2.push(bv2);
        curs.push(cv);
        c = c + 1;
    }
    // Phase 3: every chunk's rows scattered into its segments.
    let mut stasks: Vec<STask> = Vec::with_capacity(nt);
    let ghost bg = bnds@;
    let ghost cg = curs@;
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            nt <= MAX_WORKERS,
            1 <= np <= MAX_WORKERS,
            1 <= wid <= PIX_RANGE_MAX,
            chunks_ok((*ca)@, (*sa)@, keys),
            (*ca)@.len() == nt,
            keys.len() < u32::MAX,
            bg.len() == nt,
            cg.len() == nt,
            bnds@ == bg.subrange(c as int, nt as int),
            curs@ == cg.subrange(c as int, nt as int),
            forall|z: int| 0 <= z < nt ==> {
                &&& (#[trigger] bg[z])@.len() == np + 1
                &&& bnd_mono(bg[z]@)
                &&& bg[z]@[0] == 0
                &&& cg[z]@.len() == np
                &&& forall|b2: int| 0 <= b2 < np ==> #[trigger] cg[z]@[b2] == bg[z]@[b2]
            },
            stasks@.len() == c,
            forall|z: int| 0 <= z < c ==> (#[trigger] stasks@[z]).pre() && stasks@[z].c == z && stasks@[z].chunks == ca
                && stasks@[z].base == (*sa)@[z] && stasks@[z].lo == lo && stasks@[z].wid == wid && stasks@[z].np == np
                && stasks@[z].bnd@ == bg[z]@ && stasks@[z].keys@ == keys,
        decreases nt - c,
    {
        let bnd = bnds.remove(0);
        let cur = curs.remove(0);
        proof {
            assert(bnd == bg[c as int]);
            assert(cur == cg[c as int]);
            assert(bnds@ =~= bg.subrange(c as int + 1, nt as int));
            assert(curs@ =~= cg.subrange(c as int + 1, nt as int));
            assert((*sa)@[c as int] + (*ca)@[c as int]@.len() == (*sa)@[c + 1]);
            lemma_starts_le((*ca)@, (*sa)@, keys, c as int + 1);
        }
        let base = sa[c];
        let total = bnd[np];
        let srow: Vec<u32> = zeros_u32(total);
        let soff: Vec<u32> = zeros_u32(total);
        let task = STask { chunks: ca.clone(), c, base, lo, wid, np, bnd, cur, srow, soff, keys: Ghost(keys) };
        proof {
            assert forall|q: int| 0 <= q < (*ca)@[c as int]@.len() implies #[trigger] (*ca)@[c as int]@[q] == keys[base + q] by {}
        }
        stasks.push(task);
        c = c + 1;
    }
    let ghost stg = stasks@;
    let mut souts: Vec<(Vec<u32>, Vec<u32>, bool)> = match fork_join(dispatch, stasks) {
        Ok(v) => v,
        Err(_) => { return None; },
    };
    let ghost souts0 = souts@;
    proof {
        assert forall|z: int| 0 <= z < nt implies #[trigger] stg[z].post(souts0[z]) by {}
    }
    let mut srows: Vec<Vec<u32>> = Vec::with_capacity(nt);
    let mut soffs: Vec<Vec<u32>> = Vec::with_capacity(nt);
    let mut c: usize = 0;
    while c < nt
        invariant
            c <= nt,
            souts0.len() == nt,
            stg.len() == nt,
            souts@ == souts0.subrange(c as int, nt as int),
            chunks_ok((*ca)@, (*sa)@, keys),
            (*ca)@.len() == nt,
            forall|z: int| 0 <= z < nt ==> #[trigger] stg[z].post(souts0[z]) && stg[z].c == z && stg[z].chunks == ca
                && stg[z].base == (*sa)@[z] && stg[z].lo == lo && stg[z].wid == wid && stg[z].np == np
                && stg[z].bnd@ == bg[z]@ && stg[z].keys@ == keys,
            srows@.len() == c,
            soffs@.len() == c,
            forall|z: int, b2: int| 0 <= z < c && 0 <= b2 < np ==> #[trigger] scat_seg(srows@[z]@, soffs@[z]@, bg[z]@, b2,
                keys, lo as int, wid as int, (*sa)@[z] as int, (*sa)@[z + 1] as int),
        decreases nt - c,
    {
        let (sr, so, ok) = souts.remove(0);
        proof {
            assert(souts0[c as int] == (sr, so, ok));
            assert(souts@ =~= souts0.subrange(c as int + 1, nt as int));
            assert(stg[c as int].post(souts0[c as int]));
            assert((*sa)@[c as int] + (*ca)@[c as int]@.len() == (*sa)@[c + 1]);
        }
        if !ok {
            return None;
        }
        let ghost r0 = srows@;
        let ghost f0 = soffs@;
        srows.push(sr);
        soffs.push(so);
        proof {
            assert forall|z: int, b2: int| 0 <= z < c + 1 && 0 <= b2 < np implies #[trigger] scat_seg(srows@[z]@, soffs@[z]@,
                bg[z]@, b2, keys, lo as int, wid as int, (*sa)@[z] as int, (*sa)@[z + 1] as int) by {
                if z < c {
                    assert(srows@[z] == r0[z] && soffs@[z] == f0[z]);
                } else {
                    assert(srows@[z] == sr && soffs@[z] == so);
                    assert(stg[z].post(souts0[z]));
                }
            }
        }
        c = c + 1;
    }
    // Phase 4: the chains of every partition.
    let ra = Arc::new(srows);
    let fa = Arc::new(soffs);
    let ba = Arc::new(bnds2);
    proof {
        assert forall|c2: int| 0 <= c2 < nt implies #[trigger] (*sa)@[c2] <= (*sa)@[c2 + 1] by {
            assert((*sa)@[c2] + (*ca)@[c2]@.len() == (*sa)@[c2 + 1]);
        }
        assert forall|b2: int| 0 <= b2 < np implies #[trigger] segs_ok((*ra)@, (*fa)@, (*ba)@, (*sa)@, b2, keys, lo as int, wid as int) by {
            assert forall|c2: int| 0 <= c2 < nt implies b2 + 1 < (#[trigger] (*ba)@[c2])@.len()
                && scat_seg((*ra)@[c2]@, (*fa)@[c2]@, (*ba)@[c2]@, b2, keys, lo as int, wid as int, (*sa)@[c2] as int, (*sa)@[c2 + 1] as int) by {
                assert((*ba)@[c2]@ == bg[c2]@);
            }
            assert forall|c2: int| 0 <= c2 < nt implies #[trigger] (*sa)@[c2] <= (*sa)@[c2 + 1] by {
                assert((*sa)@[c2] + (*ca)@[c2]@.len() == (*sa)@[c2 + 1]);
            }
        }
    }
    let mut ptasks: Vec<PTask> = Vec::with_capacity(np);
    let mut b: usize = 0;
    while b < np
        invariant
            b <= np,
            np <= MAX_WORKERS,
            caps@.len() == np,
            forall|z: int| 0 <= z < np ==> (#[trigger] caps@[z]) < (u32::MAX - 1) as usize,
            forall|b2: int| 0 <= b2 < np ==> #[trigger] segs_ok((*ra)@, (*fa)@, (*ba)@, (*sa)@, b2, keys, lo as int, wid as int),
            keys.len() < u32::MAX,
            1 <= wid <= PIX_RANGE_MAX,
            lo as int + np * wid <= i64::MAX + 1,
            ptasks@.len() == b,
            forall|z: int| 0 <= z < b ==> (#[trigger] ptasks@[z]).pre() && ptasks@[z].keys@ == keys
                && ptasks@[z].lo@ == lo as int && ptasks@[z].poff as int == z * wid && ptasks@[z].wid == wid,
        decreases np - b,
    {
        proof {
            assert(b * wid + wid <= np * wid) by (nonlinear_arith) requires b < np, wid >= 1;
            assert(segs_ok((*ra)@, (*fa)@, (*ba)@, (*sa)@, b as int, keys, lo as int, wid as int));
        }
        let poff = b as u64 * wid;
        let head: Vec<u32> = zeros_u32(wid as usize);
        let next: Vec<u32> = zeros_u32(caps[b]);
        let rows: Vec<u32> = zeros_u32(caps[b]);
        proof {
            assert forall|s: int| 0 <= s < head@.len() implies #[trigger] head@[s] == 0 by {}
        }
        ptasks.push(PTask { srows: ra.clone(), soffs: fa.clone(), bnds: ba.clone(), starts: sa.clone(), b, lo: Ghost(lo as int),
            poff, wid, head, next, rows, keys: Ghost(keys) });
        b = b + 1;
    }
    let ghost ptg = ptasks@;
    let mut pouts: Vec<(PPart, bool)> = match fork_join(dispatch, ptasks) {
        Ok(v) => v,
        Err(_) => { return None; },
    };
    let ghost pouts0 = pouts@;
    proof {
        assert forall|z: int| 0 <= z < np implies #[trigger] ptg[z].post(pouts0[z]) by {}
    }
    let mut parts: Vec<PPart> = Vec::with_capacity(np);
    let mut z: usize = 0;
    while z < np
        invariant
            z <= np,
            pouts0.len() == np,
            ptg.len() == np,
            pouts@ == pouts0.subrange(z as int, np as int),
            forall|z2: int| 0 <= z2 < np ==> #[trigger] ptg[z2].post(pouts0[z2]) && ptg[z2].keys@ == keys
                && ptg[z2].lo@ == lo as int && ptg[z2].poff as int == z2 * wid && ptg[z2].wid == wid,
            parts@.len() == z,
            forall|z2: int| 0 <= z2 < z ==> part_wf(#[trigger] parts@[z2], keys, lo as int + z2 * wid, wid as int),
        decreases np - z,
    {
        let (p, ok) = pouts.remove(0);
        proof {
            assert(pouts0[z as int] == (p, ok));
            assert(pouts@ =~= pouts0.subrange(z as int + 1, np as int));
            assert(ptg[z as int].post(pouts0[z as int]));
        }
        if !ok {
            return None;
        }
        parts.push(p);
        z = z + 1;
    }
    let ix = PIx { lo, wid, parts, keys: Ghost(keys) };
    proof {
        assert(pix_wf(ix));
    }
    Some(ix)
}

} // verus!
