//! Splitter keys for the range partitions, chosen before the scan from a strided sample of the rows that pass the
//! WHERE filter.
//!
//! Each range task (`SampleTask`, in parallel) probes its share of `PROBES` evenly spaced rows, and denser rounds
//! while fewer than its share of `SAMPLE_MIN` probes qualify (a selective binding), up to its share of `PROBES_MAX`. Its distinct keys go into a sample table with how often each was
//! met. A key met once is evidence of more groups than the sample saw: then the splitters are evenly spaced keys of
//! the sorted sample, as many as the sample allows up to `MAX_PARTS - 1`. A sample whose every key repeats (a few
//! groups) gives no splitters: one partition. The sample decides only the work split; any splitters are correct.
use vstd::prelude::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::link::query::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::table::*;
use crate::agent::hash::*;
use crate::agent::merge::*;
use crate::agent::part::*;
use crate::agent::sort::*;

verus! {

/// Rows probed in the first round over all tasks, and at most in one round.
pub const PROBES: usize = 4096;
pub const PROBES_MAX: usize = 65536;
/// Qualifying probes over all tasks below which a denser round follows.
pub const SAMPLE_MIN: usize = 256;
/// Most distinct keys in the sample.
pub const SAMPLE_MAX: usize = 65536;
/// Most range partitions.
pub const MAX_PARTS: usize = 64;

/// Appends the qualifying rows among about `m` evenly spaced rows of `[lo, hi)`.
fn probe_range(c: &Cols, lo: usize, hi: usize, limit: i32, m: usize, rows: &mut Vec<usize>)
    requires
        cols_wf(*c), lo <= hi <= c.n, 1 <= m,
        forall|k: int| 0 <= k < old(rows)@.len() ==> #[trigger] old(rows)@[k] < c.n,
    ensures
        forall|k: int| 0 <= k < final(rows)@.len() ==> #[trigger] final(rows)@[k] < c.n,
{
    let len = hi - lo;
    if len == 0 {
        return;
    }
    let stride0 = len / m;
    let stride = if stride0 == 0 { 1 } else { stride0 };
    let mut r = lo + stride / 2;
    let mut i: usize = 0;
    while i < m && r < hi
        invariant
            cols_wf(*c), lo <= hi <= c.n, stride >= 1, i <= m,
            forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k] < c.n,
        decreases m - i,
    {
        if c.ship[r] <= limit {
            rows.push(r);
        }
        i = i + 1;
        if hi - r <= stride {
            r = hi;
        } else {
            r = r + stride;
        }
    }
}

/// Samples rows `[lo, hi)`: about `m` evenly spaced probes, then rounds four times denser (up to `mmax` probes)
/// while fewer than `want` probes qualify. Returns the qualifying probed rows of the last round.
pub struct SampleTask {
    pub c: Cols,
    pub lo: usize,
    pub hi: usize,
    pub limit: i32,
    pub m: usize,
    pub mmax: usize,
    pub want: usize,
}

impl WorkerTask for SampleTask {
    type Output = Vec<usize>;

    open spec fn pre(&self) -> bool {
        &&& cols_wf(self.c)
        &&& self.lo <= self.hi <= self.c.n
        &&& 1 <= self.m <= self.mmax
    }

    open spec fn post(&self, out: Vec<usize>) -> bool {
        forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] < self.c.n
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<usize>) {
        let SampleTask { c, lo, hi, limit, m, mmax, want } = self;
        sample_range(c, lo, hi, limit, m, mmax, want)
    }
}

fn sample_range(c: Cols, lo: usize, hi: usize, limit: i32, m0: usize, mmax: usize, want: usize) -> (rows: Vec<usize>)
    requires cols_wf(c), lo <= hi <= c.n, 1 <= m0 <= mmax,
    ensures forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k] < c.n,
{
    let mut rows: Vec<usize> = Vec::new();
    let mut m = m0;
    probe_range(&c, lo, hi, limit, m, &mut rows);
    while rows.len() < want && m < mmax && m < hi - lo
        invariant
            cols_wf(c), lo <= hi <= c.n, 1 <= m <= mmax,
            forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k] < c.n,
        decreases mmax - m,
    {
        m = if m > mmax / 4 { mmax } else { m * 4 };
        rows.clear();
        probe_range(&c, lo, hi, limit, m, &mut rows);
    }
    rows
}

/// Enters the keys of the sampled rows into the sample table `st`; `cnt` counts how often each key was met.
fn sample_keys(c: &Cols, rows: &Vec<usize>, st: &mut Table, cnt: &mut Vec<u32>)
    requires
        cols_wf(*c),
        index_ok(*c, *old(st)), keys_distinct(*c, old(st).g.slots@),
        old(cnt)@.len() == old(st).g.slots@.len(),
        forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k] < c.n,
    ensures
        index_ok(*c, *final(st)), keys_distinct(*c, final(st).g.slots@),
        final(cnt)@.len() == final(st).g.slots@.len(),
{
    let nr = rows.len();
    let mut i: usize = 0;
    while i < nr
        invariant
            cols_wf(*c), nr == rows@.len(), i <= nr,
            forall|k: int| 0 <= k < rows@.len() ==> #[trigger] rows@[k] < c.n,
            index_ok(*c, *st), keys_distinct(*c, st.g.slots@),
            cnt@.len() == st.g.slots@.len(),
        decreases nr - i,
    {
        let r = rows[i];
        proof {
            assert(rows@[i as int] < c.n);
            lemma_row_texts(*c, r as int);
            vstd::slice::axiom_spec_len(c.rf_offsets);
            vstd::slice::axiom_spec_len(c.ls_offsets);
            vstd::slice::axiom_spec_len(c.rf_bytes);
            vstd::slice::axiom_spec_len(c.ls_bytes);
        }
        let a0 = c.rf_offsets[r] as usize;
        let a1 = c.rf_offsets[r + 1] as usize;
        let b0 = c.ls_offsets[r] as usize;
        let b1 = c.ls_offsets[r + 1] as usize;
        proof {
            assert(a0 as int == c.rf_offsets@[r as int] && a1 as int == c.rf_offsets@[r + 1]);
            assert(b0 as int == c.ls_offsets@[r as int] && b1 as int == c.ls_offsets@[r + 1]);
        }
        let found = if a1 - a0 == 1 && b1 - b0 == 1 {
            find_short(c, st, c.rf_bytes, a0, c.ls_bytes, b0).0
        } else {
            let h = hash_key(c.rf_bytes, a0, a1, c.ls_bytes, b0, b1);
            find_long(c, st, c.rf_bytes, a0, a1, c.ls_bytes, b0, b1, h)
        };
        match found {
            Some(s) => {
                let k = cnt[s];
                if k < 0xffff_ffff {
                    cnt.set(s, k + 1);
                }
            },
            None => {
                if st.g.slots.len() < SAMPLE_MAX {
                    let h = hash_key(c.rf_bytes, a0, a1, c.ls_bytes, b0, b1);
                    let b = new_acc(r, true);
                    let ghost s0 = st.g.slots@;
                    insert(c, st, b, c.rf_bytes, a0, a1, c.ls_bytes, b0, b1, h);
                    cnt.push(1);
                    proof {
                        let s1 = st.g.slots@;
                        assert forall|x: int| 0 <= x < s1.len() implies (#[trigger] s1[x]).rep < c.n by {
                            if x < s0.len() { assert(s1[x] == s0[x]); } else { assert(s1[x] == b); }
                        }
                        assert forall|x: int, y: int| 0 <= x < s1.len() && 0 <= y < s1.len() && x != y implies
                            slot_key(*c, #[trigger] s1[x]) != slot_key(*c, #[trigger] s1[y]) by {
                            if x < s0.len() && y < s0.len() {
                                assert(s1[x] == s0[x] && s1[y] == s0[y]);
                            } else if x < s0.len() {
                                assert(s1[x] == s0[x] && s1[y] == b);
                            } else {
                                assert(s1[y] == s0[y] && s1[x] == b);
                            }
                        }
                    }
                }
            },
        }
        i = i + 1;
    }
}

/// Splitter rows for the range partitions, from the sampled rows of every task.
pub fn sample_splitters(c: &Cols, samples: &Vec<Vec<usize>>) -> (r: (Groups, Ghost<Seq<usize>>))
    requires
        cols_wf(*c),
        forall|t: int, k: int| 0 <= t < samples@.len() && 0 <= k < samples@[t]@.len() ==> #[trigger] samples@[t]@[k] < c.n,
    ensures spl_ok(*c, r.1@, r.0), r.1@.len() < MAX_PARTS,
{
    let mut st = new_table();
    let mut cnt: Vec<u32> = Vec::new();
    proof {
        assert(keys_distinct(*c, st.g.slots@));
    }
    let nt = samples.len();
    let mut t: usize = 0;
    while t < nt
        invariant
            cols_wf(*c), nt == samples@.len(), t <= nt,
            forall|t: int, k: int| 0 <= t < samples@.len() && 0 <= k < samples@[t]@.len() ==> #[trigger] samples@[t]@[k] < c.n,
            index_ok(*c, st), keys_distinct(*c, st.g.slots@), cnt@.len() == st.g.slots@.len(),
        decreases nt - t,
    {
        proof {
            assert forall|k: int| 0 <= k < samples@[t as int]@.len() implies #[trigger] samples@[t as int]@[k] < c.n by {}
        }
        sample_keys(c, &samples[t], &mut st, &mut cnt);
        t = t + 1;
    }
    // Keys met once: evidence of groups the sample did not see.
    let d = st.g.slots.len();
    let mut once: usize = 0;
    let mut s: usize = 0;
    while s < d
        invariant d == cnt@.len(), s <= d, once <= s,
        decreases d - s,
    {
        if cnt[s] == 1 {
            once = once + 1;
        }
        s = s + 1;
    }
    let want = if once == 0 || d < 2 { 1 } else if d < MAX_PARTS { d } else { MAX_PARTS };
    if want == 1 {
        proof {
            reveal(pf_sorted);
        }
        return (new_groups(), Ghost(Seq::empty()));
    }
    // Every `step`-th key of the sorted sample: at most `want - 1` splitters.
    let ord = sort_slots(c, &st.g);
    let m = ord.len();
    let step = if m / want == 0 { 1 } else { m / want };
    let mut spl = new_groups();
    let ghost mut pf: Seq<usize> = Seq::empty();
    let gs = &st.g;
    let kb = gs.kb.as_slice();
    let ghost mut qs: Seq<int> = Seq::empty();
    let mut i: usize = step;
    while i < m && spl.slots.len() + 1 < want
        invariant
            cols_wf(*c), groups_ok(*c, *gs), keys_distinct(*c, gs.slots@), kb@ == gs.kb@,
            ord@.len() == m, in_slots(gs.slots@, ord@), sorted_slots(*c, gs.slots@, ord@),
            step >= 1, want <= MAX_PARTS,
            groups_ok(*c, spl),
            spl.slots@.len() == pf.len(),
            pf.len() < want,
            qs.len() == pf.len(),
            forall|j: int| 0 <= j < pf.len() ==> (#[trigger] spl.slots@[j]).rep == pf[j],
            forall|j: int| 0 <= j < qs.len() ==> 0 <= #[trigger] qs[j] < i && qs[j] < m
                && pf[j] == gs.slots@[ord@[qs[j]] as int].rep,
            forall|j: int, l: int| 0 <= j < l < qs.len() ==> #[trigger] qs[j] < #[trigger] qs[l],
        decreases m - i,
    {
        let s = ord[i];
        proof {
            assert(group_at(*c, *gs, s as int));
        }
        let ka = gs.keys[s];
        let ghost sp0 = spl.slots@;
        push_group(c, &mut spl, gs.slots[s], kb, ka.o, ka.m, kb, ka.m, ka.e, ka.h);
        proof {
            pf = pf.push(gs.slots@[s as int].rep);
            qs = qs.push(i as int);
            assert forall|j: int| 0 <= j < pf.len() implies (#[trigger] spl.slots@[j]).rep == pf[j] by {
                if j < sp0.len() { assert(spl.slots@[j] == sp0[j]); }
            }
        }
        i = if m - i > step { i + step } else { m };
    }
    proof {
        assert forall|j: int| 0 <= j < pf.len() implies (#[trigger] pf[j]) < c.n by {
            assert(ord@[qs[j]] < gs.slots@.len());
        }
        reveal(pf_sorted);
        assert forall|j: int, l: int| 0 <= j < l < pf.len() implies kcmp_row(*c, text_at(rf_view(*c), #[trigger] pf[j] as int),
            text_at(ls_view(*c), pf[j] as int), #[trigger] pf[l] as int) < 0 by {
            assert(qs[j] < qs[l]);
            assert(key_lt(*c, gs.slots@, ord@[qs[j]], ord@[qs[l]]));
        }
        assert(pf_ok(*c, pf));
    }
    (spl, Ghost(pf))
}

} // verus!
