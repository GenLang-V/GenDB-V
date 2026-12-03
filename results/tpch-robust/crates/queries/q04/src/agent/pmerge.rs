//! Many groups: the range tables merge by key ranges in parallel (`pmerge`).
//!
//! Splitter keys come from a sample of the groups of all range tables (`pick_splitters`); partition `p` holds the
//! keys whose binary search among the splitters ends at `p` (`gpart`), so equal keys meet in one partition and the
//! partitions concatenate in key order when the splitters are sorted (the order is checked, not assumed). `TagTask`s
//! give each group of each range table its partition; `PartMerge` task `p` merges the groups of partition `p` of all
//! tables (the table of `key_filter(q, pkeys(p))`), sorts them and builds their column parts; the calling thread
//! concatenates the partitions (`concat_parts`): a table of `q`, with its column parts when every partition was in
//! order and the partition boundaries are in order.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::text::lex_cmp;
use crate::spec::order::*;
use crate::spec::value::*;
use crate::spec::limits::int8_max;
use crate::bridge::order::{keys_ok, key_ok, all_keys_ok, lemma_keys_cmp_trans};
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::results::text_column;
use crate::agent::cols::*;
use crate::agent::lists::*;
use crate::agent::table::*;
use crate::agent::gtab::*;
use crate::agent::normal::*;
use crate::agent::output::*;
use crate::agent::plan::{BTab, btabs_ok};

verus! {

/// A group table (`reps`, `counts`) with, optionally, its column parts in priority order.
pub struct GOut {
    pub reps: Vec<usize>,
    pub counts: Vec<u64>,
    pub cols: Option<(Vec<usize>, Vec<u8>, Vec<i64>)>,
}

/// `g` is the table of the row list `p`; its column parts (if any) are its rows in priority order.
pub open spec fn gout_ok(o: OCols, g: GOut, p: Seq<usize>) -> bool {
    &&& g.reps@.len() == g.counts@.len()
    &&& tbl_ok(o, g.reps@, g.counts@, g.reps@.len() as int, p)
    &&& (g.cols matches Some(c) ==> cols_ok(o, g.reps@, g.counts@, c.0@, c.1@, c.2@)
            && sorted_by(ast_order_keys(), table_rows(o, g.reps@, g.counts@)))
}

/// The binary search of key `kb` among the splitter keys `[lo, hi)`: the partition of `kb`.
pub open spec fn bpart(o: OCols, spl: Seq<usize>, kb: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo >= hi {
        lo
    } else {
        let m = lo + (hi - lo) / 2;
        if lex_cmp(prio(o, spl[m] as int), kb) <= 0 { bpart(o, spl, kb, m + 1, hi) } else { bpart(o, spl, kb, lo, m) }
    }
}

pub open spec fn gpart(o: OCols, spl: Seq<usize>, kb: Seq<u8>) -> int {
    bpart(o, spl, kb, 0, spl.len() as int)
}

/// The keys of partition `p`.
pub open spec fn pkeys(o: OCols, spl: Seq<usize>, p: int) -> spec_fn(Seq<u8>) -> bool {
    |kb: Seq<u8>| gpart(o, spl, kb) == p
}

proof fn lemma_bpart_range(o: OCols, spl: Seq<usize>, kb: Seq<u8>, lo: int, hi: int)
    requires lo <= hi,
    ensures lo <= bpart(o, spl, kb, lo, hi) <= hi,
    decreases hi - lo,
{
    if lo < hi {
        let m = lo + (hi - lo) / 2;
        lemma_bpart_range(o, spl, kb, m + 1, hi);
        lemma_bpart_range(o, spl, kb, lo, m);
    }
}

/// The partition of the priority bytes `[a, b)` (key `kb`).
fn part_of(o: &OCols, spl: &Vec<usize>, a: usize, b: usize, Ghost(kb): Ghost<Seq<u8>>) -> (r: usize)
    requires
        ocols_wf(*o),
        forall|i: int| 0 <= i < spl@.len() ==> #[trigger] spl@[i] < o.no,
        a <= b <= o.pbytes@.len(),
        o.pbytes@.subrange(a as int, b as int) == kb,
    ensures
        r as int == gpart(*o, spl@, kb),
        r <= spl@.len(),
{
    let mut lo: usize = 0;
    let mut hi: usize = spl.len();
    while lo < hi
        invariant
            ocols_wf(*o),
            forall|i: int| 0 <= i < spl@.len() ==> #[trigger] spl@[i] < o.no,
            a <= b <= o.pbytes@.len(),
            o.pbytes@.subrange(a as int, b as int) == kb,
            lo <= hi <= spl@.len(),
            bpart(*o, spl@, kb, lo as int, hi as int) == gpart(*o, spl@, kb),
        decreases hi - lo,
    {
        let m = lo + (hi - lo) / 2;
        let (c, d) = prio_extent(o, spl[m]);
        let cmp = bytes_lex(o, c, d, a, b);
        if cmp <= 0 {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    lo
}

/// Up to `np - 1` splitter rows: keys of a sample of the groups of all tables, sorted (the order is not claimed).
fn pick_splitters(o: &OCols, tabs: &Vec<BTab>, total: usize, np: usize) -> (spl: Vec<usize>)
    requires
        ocols_wf(*o),
        forall|t: int| 0 <= t < tabs@.len() ==> reps_ok(*o, (#[trigger] tabs@[t]).tab.reps@, tabs@[t].tab.reps@.len() as int),
        2 <= np <= 256,
        total <= 0x1000_0000,
    ensures
        spl@.len() < np,
        forall|i: int| 0 <= i < spl@.len() ==> #[trigger] spl@[i] < o.no,
{
    let want = 16 * np;
    let stride = if total / want > 1 { total / want } else { 1 };
    let mut smp: Vec<usize> = Vec::new();
    let nt = tabs.len();
    let mut c: usize = 0;
    let mut t: usize = 0;
    while t < nt
        invariant
            nt == tabs@.len(),
            forall|t: int| 0 <= t < tabs@.len() ==> reps_ok(*o, (#[trigger] tabs@[t]).tab.reps@, tabs@[t].tab.reps@.len() as int),
            forall|i: int| 0 <= i < smp@.len() ==> #[trigger] smp@[i] < o.no,
            1 <= stride <= 0x1000_0000,
        decreases nt - t,
    {
        let reps = &tabs[t].tab.reps;
        let n = reps.len();
        // The next sampled group of this table: the global group count `c` reaches a multiple of `stride`.
        let mut g: usize = (stride - c % stride) % stride;
        while g < n
            invariant
                n == reps@.len(),
                reps_ok(*o, reps@, n as int),
                forall|i: int| 0 <= i < smp@.len() ==> #[trigger] smp@[i] < o.no,
                stride >= 1,
            decreases n - g,
        {
            smp.push(reps[g]);
            g = if n - g > stride { g + stride } else { n };
        }
        c = (c % stride + n % stride) % stride;
        t = t + 1;
    }
    let ns = smp.len();
    let mut spl: Vec<usize> = Vec::new();
    if ns == 0 {
        return spl;
    }
    let perm = sort_groups(o, &smp);
    let mut i: usize = 1;
    while i < np
        invariant
            ns == smp@.len(),
            ns == perm@.len(),
            ns > 0,
            np <= 256,
            forall|x: int| 0 <= x < ns ==> #[trigger] perm@[x] < ns,
            forall|x: int| 0 <= x < ns ==> #[trigger] smp@[x] < o.no,
            forall|x: int| 0 <= x < spl@.len() ==> #[trigger] spl@[x] < o.no,
            1 <= i <= np,
            spl@.len() == i - 1,
        decreases np - i,
    {
        assert((i as u128) * (ns as u128) <= 256 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires i < 256, ns <= 0xFFFF_FFFF_FFFF_FFFFu128;
        let xm: u128 = (i as u128) * (ns as u128);
        let x128: u128 = xm / (np as u128);
        assert(x128 < ns) by (nonlinear_arith) requires xm as int == (i as int) * (ns as int), x128 as int == (xm as int) / (np as int), i < np, ns > 0, np > 0;
        let x = x128 as usize;
        spl.push(smp[perm[x]]);
        i = i + 1;
    }
    spl
}

/// The tags of range table `t`: the partition of each group's key.
pub open spec fn tag_row_ok(o: OCols, tabs: Seq<BTab>, spl: Seq<usize>, t: int, v: Seq<u8>) -> bool {
    &&& v.len() == tabs[t].tab.reps@.len()
    &&& forall|g: int| 0 <= g < v.len() ==> (#[trigger] v[g]) as int == gpart(o, spl, tkey(o, tabs[t].tab.reps@, g))
}

/// The tags of all range tables.
pub open spec fn tags_ok(o: OCols, tabs: Seq<BTab>, tags: Seq<Vec<u8>>, spl: Seq<usize>) -> bool {
    &&& tags.len() == tabs.len()
    &&& forall|t: int| 0 <= t < tabs.len() ==> tag_row_ok(o, tabs, spl, t, (#[trigger] tags[t])@)
}

/// The tags of range tables `[t0, t1)`.
pub struct TagTask {
    pub o: OCols,
    pub tabs: Arc<Vec<BTab>>,
    pub spl: Arc<Vec<usize>>,
    pub t0: usize,
    pub t1: usize,
}

impl WorkerTask for TagTask {
    type Output = Vec<Vec<u8>>;

    open spec fn pre(&self) -> bool {
        &&& ocols_wf(self.o)
        &&& self.t0 <= self.t1 <= (*self.tabs)@.len()
        &&& forall|t: int| 0 <= t < (*self.tabs)@.len() ==> reps_ok(self.o, (#[trigger] (*self.tabs)@[t]).tab.reps@, (*self.tabs)@[t].tab.reps@.len() as int)
        &&& (*self.spl)@.len() < 256
        &&& forall|i: int| 0 <= i < (*self.spl)@.len() ==> #[trigger] (*self.spl)@[i] < self.o.no
    }

    open spec fn post(&self, out: Vec<Vec<u8>>) -> bool {
        &&& out@.len() == self.t1 - self.t0
        &&& forall|j: int| 0 <= j < out@.len() ==> tag_row_ok(self.o, (*self.tabs)@, (*self.spl)@, self.t0 + j, (#[trigger] out@[j])@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t0 as u64, self.t1 as u64)
    }

    fn run(self) -> (out: Vec<Vec<u8>>) {
        let o = self.o;
        let tabs = &*self.tabs;
        let spl = &*self.spl;
        let ghost tv = tabs@;
        let mut out: Vec<Vec<u8>> = Vec::new();
        let mut t = self.t0;
        while t < self.t1
            invariant
                ocols_wf(o),
                tv == tabs@,
                self.t0 <= t <= self.t1 <= tv.len(),
                forall|t: int| 0 <= t < tv.len() ==> reps_ok(o, (#[trigger] tv[t]).tab.reps@, tv[t].tab.reps@.len() as int),
                spl@.len() < 256,
                forall|i: int| 0 <= i < spl@.len() ==> #[trigger] spl@[i] < o.no,
                out@.len() == t - self.t0,
                forall|j: int| 0 <= j < out@.len() ==> tag_row_ok(o, tv, spl@, self.t0 + j, (#[trigger] out@[j])@),
            decreases self.t1 - t,
        {
            let reps = &tabs[t].tab.reps;
            let n = reps.len();
            proof {
                assert(reps_ok(o, tv[t as int].tab.reps@, n as int));
            }
            let mut tg: Vec<u8> = Vec::with_capacity(n);
            let mut g: usize = 0;
            while g < n
                invariant
                    ocols_wf(o),
                    n == reps@.len(),
                    reps_ok(o, reps@, n as int),
                    spl@.len() < 256,
                    forall|i: int| 0 <= i < spl@.len() ==> #[trigger] spl@[i] < o.no,
                    g <= n,
                    tg@.len() == g,
                    forall|x: int| 0 <= x < g ==> (#[trigger] tg@[x]) as int == gpart(o, spl@, tkey(o, reps@, x)),
                decreases n - g,
            {
                let (a, b) = prio_extent(&o, reps[g]);
                let k = part_of(&o, spl, a, b, Ghost(tkey(o, reps@, g as int)));
                tg.push(k as u8);
                g = g + 1;
            }
            let ghost o0 = out@;
            out.push(tg);
            proof {
                assert forall|j: int| 0 <= j < out@.len() implies tag_row_ok(o, tv, spl@, self.t0 + j, (#[trigger] out@[j])@) by {
                    if j < o0.len() {
                        assert(out@[j] == o0[j]);
                    }
                }
            }
            t = t + 1;
        }
        out
    }
}

/// The keys of the first `s` groups of a table that are also in `ks`.
pub open spec fn kand(o: OCols, reps2: Seq<usize>, s: int, ks: spec_fn(Seq<u8>) -> bool) -> spec_fn(Seq<u8>) -> bool {
    |kb: Seq<u8>| ks(kb) && in_tbl(o, reps2, s, kb)
}

/// A filtered merge in progress: `p1` and the rows of `p2` whose keys are in `ks` and among the first `s` keys of
/// table 2.
pub open spec fn mf(o: OCols, p1: Seq<usize>, p2: Seq<usize>, reps2: Seq<usize>, s: int, ks: spec_fn(Seq<u8>) -> bool) -> Seq<usize> {
    p1 + key_filter(o, p2, kand(o, reps2, s, ks))
}

/// One step of a filtered merge: nothing changes for a key outside `ks`; otherwise as `lemma_merged_step`.
proof fn lemma_mf_step(o: OCols, p1: Seq<usize>, p2: Seq<usize>, reps2: Seq<usize>, counts2: Seq<u64>, ng2: int, s: int,
    ks: spec_fn(Seq<u8>) -> bool)
    requires tbl_ok(o, reps2, counts2, ng2, p2), 0 <= s < ng2,
    ensures ({
        let pa = mf(o, p1, p2, reps2, s, ks);
        let pb = mf(o, p1, p2, reps2, s + 1, ks);
        let kb = tkey(o, reps2, s);
        &&& !ks(kb) ==> pb == pa
        &&& ks(kb) ==> {
            &&& forall|x: Seq<u8>| #[trigger] cnt_list(o, pb, x) == cnt_list(o, pa, x) + if x == kb { counts2[s] as int } else { 0 }
            &&& forall|x: usize| pa.contains(x) ==> pb.contains(x)
            &&& forall|m: int| 0 <= m < pb.len() ==> pa.contains(#[trigger] pb[m]) || prio(o, pb[m] as int) == kb
            &&& pb.contains(reps2[s])
        }
        &&& pb.len() <= p1.len() + p2.len()
    }),
{
    lemma_tbl_facts(o, reps2, counts2, ng2, p2);
    let fa = kand(o, reps2, s, ks);
    let fb = kand(o, reps2, s + 1, ks);
    let kb = tkey(o, reps2, s);
    let pa = mf(o, p1, p2, reps2, s, ks);
    let pb = mf(o, p1, p2, reps2, s + 1, ks);
    assert forall|x: Seq<u8>| #[trigger] fb(x) == (fa(x) || (x == kb && ks(kb))) by {
        if in_tbl(o, reps2, s + 1, x) {
            let t = choose|t: int| 0 <= t < s + 1 && tkey(o, reps2, t) == x;
            if t < s {
                assert(in_tbl(o, reps2, s, x));
            }
        }
        if in_tbl(o, reps2, s, x) {
            let t = choose|t: int| 0 <= t < s && tkey(o, reps2, t) == x;
            assert(in_tbl(o, reps2, s + 1, x));
        }
        if x == kb {
            assert(in_tbl(o, reps2, s + 1, x));
        }
    }
    assert(!fa(kb)) by {
        if in_tbl(o, reps2, s, kb) {
            let t = choose|t: int| 0 <= t < s && tkey(o, reps2, t) == kb;
        }
    }
    lemma_key_filter_len(o, p2, fb);
    if !ks(kb) {
        assert(fb =~= fa);
    } else {
        assert forall|x: Seq<u8>| #[trigger] cnt_list(o, pb, x) == cnt_list(o, pa, x) + if x == kb { counts2[s] as int } else { 0 } by {
            lemma_cnt_append(o, p1, key_filter(o, p2, fa), x);
            lemma_cnt_append(o, p1, key_filter(o, p2, fb), x);
            lemma_cnt_key_filter(o, p2, fa, x);
            lemma_cnt_key_filter(o, p2, fb, x);
        }
        assert forall|x: usize| pa.contains(x) implies pb.contains(x) by {
            lemma_contains_concat(p1, key_filter(o, p2, fa), x);
            lemma_contains_concat(p1, key_filter(o, p2, fb), x);
            lemma_key_filter_contains(o, p2, fa, x);
            lemma_key_filter_contains(o, p2, fb, x);
        }
        assert forall|m: int| 0 <= m < pb.len() implies pa.contains(#[trigger] pb[m]) || prio(o, pb[m] as int) == kb by {
            let x = pb[m];
            lemma_contains_concat(p1, key_filter(o, p2, fa), x);
            lemma_contains_concat(p1, key_filter(o, p2, fb), x);
            lemma_key_filter_contains(o, p2, fa, x);
            lemma_key_filter_contains(o, p2, fb, x);
            assert(pb.contains(x));
        }
        let a = reps2[s];
        lemma_key_filter_contains(o, p2, fb, a);
        lemma_contains_concat(p1, key_filter(o, p2, fb), a);
    }
}

/// Key filters that agree on every key of the list are equal.
proof fn lemma_key_filter_agree(o: OCols, s: Seq<usize>, f: spec_fn(Seq<u8>) -> bool, g: spec_fn(Seq<u8>) -> bool)
    requires forall|m: int| 0 <= m < s.len() ==> f(prio(o, #[trigger] s[m] as int)) == g(prio(o, s[m] as int)),
    ensures key_filter(o, s, f) == key_filter(o, s, g),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|m: int| 0 <= m < d.len() implies f(prio(o, #[trigger] d[m] as int)) == g(prio(o, d[m] as int)) by {
            assert(d[m] == s[m]);
        }
        lemma_key_filter_agree(o, d, f, g);
        assert(s[s.len() - 1] == s.last());
    }
}

/// A key filter of a concatenation.
proof fn lemma_key_filter_append(o: OCols, a: Seq<usize>, b: Seq<usize>, ks: spec_fn(Seq<u8>) -> bool)
    ensures key_filter(o, a + b, ks) == key_filter(o, a, ks) + key_filter(o, b, ks),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(key_filter(o, a, ks) + key_filter(o, b, ks) =~= key_filter(o, a, ks));
    } else {
        lemma_key_filter_append(o, a, b.drop_last(), ks);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let fa = key_filter(o, a, ks);
        let fb = key_filter(o, b.drop_last(), ks);
        if ks(prio(o, b.last() as int)) {
            assert(fa + fb.push(b.last()) =~= (fa + fb).push(b.last()));
        }
    }
}

/// The ends of a filtered merge.
proof fn lemma_mf_ends(o: OCols, p1: Seq<usize>, p2: Seq<usize>, reps2: Seq<usize>, counts2: Seq<u64>, ng2: int,
    ks: spec_fn(Seq<u8>) -> bool)
    requires tbl_ok(o, reps2, counts2, ng2, p2),
    ensures
        mf(o, p1, p2, reps2, 0, ks) == p1,
        mf(o, p1, p2, reps2, ng2, ks) == p1 + key_filter(o, p2, ks),
{
    lemma_tbl_facts(o, reps2, counts2, ng2, p2);
    assert(kand(o, reps2, 0, ks) =~= (|kb: Seq<u8>| false));
    lemma_key_filter_none(o, p2);
    assert(p1 + Seq::<usize>::empty() =~= p1);
    assert forall|m: int| 0 <= m < p2.len() implies kand(o, reps2, ng2, ks)(prio(o, #[trigger] p2[m] as int)) == ks(prio(o, p2[m] as int)) by {
        assert(in_tbl(o, reps2, ng2, prio(o, p2[m] as int)));
    }
    lemma_key_filter_agree(o, p2, kand(o, reps2, ng2, ks), ks);
}

/// Adds the groups of partition `p` of table 2 (the table of `p2`, tags `tg`) to `acc` (the table of `p1`).
#[verifier::spinoff_prover]
fn pm_add(o: &OCols, acc: &mut GTab, t2: &GTab, tg: &Vec<u8>, Ghost(p1): Ghost<Seq<usize>>, Ghost(p2): Ghost<Seq<usize>>,
    Ghost(spl): Ghost<Seq<usize>>, p: usize)
    requires
        ocols_wf(*o),
        gt_ok(*o, *old(acc), p1),
        gt_ok(*o, *t2, p2),
        p1.len() + p2.len() <= o.no,
        tg@.len() == t2.reps@.len(),
        forall|g: int| 0 <= g < tg@.len() ==> (#[trigger] tg@[g]) as int == gpart(*o, spl, tkey(*o, t2.reps@, g)),
    ensures
        gt_ok(*o, *final(acc), p1 + key_filter(*o, p2, pkeys(*o, spl, p as int))),
{
    let ghost ks = pkeys(*o, spl, p as int);
    let ghost reps2 = t2.reps@;
    let ng = t2.reps.len();
    proof {
        lemma_mf_ends(*o, p1, p2, reps2, t2.counts@, ng as int, ks);
        lemma_tbl_facts(*o, reps2, t2.counts@, ng as int, p2);
    }
    let mut s: usize = 0;
    while s < ng
        invariant
            ocols_wf(*o),
            ng == reps2.len(),
            reps2 == t2.reps@,
            gt_ok(*o, *t2, p2),
            reps_ok(*o, reps2, ng as int),
            tg@.len() == ng,
            forall|g: int| 0 <= g < ng ==> (#[trigger] tg@[g]) as int == gpart(*o, spl, tkey(*o, reps2, g)),
            ks == pkeys(*o, spl, p as int),
            p1.len() + p2.len() <= o.no,
            s <= ng,
            gt_ok(*o, *acc, mf(*o, p1, p2, reps2, s as int, ks)),
        decreases ng - s,
    {
        let ghost pa = mf(*o, p1, p2, reps2, s as int, ks);
        let ghost pb = mf(*o, p1, p2, reps2, s + 1, ks);
        let ghost kb = tkey(*o, reps2, s as int);
        proof {
            lemma_mf_step(*o, p1, p2, reps2, t2.counts@, ng as int, s as int, ks);
        }
        if tg[s] as usize == p {
            proof {
                assert(ks(kb));
                lemma_tbl_facts(*o, reps2, t2.counts@, ng as int, p2);
                lemma_cnt_le(*o, pb, kb);
            }
            let r2 = t2.reps[s];
            let (a, b) = prio_extent(o, r2);
            gt_put(o, acc, r2, a, b, t2.counts[s], t2.gh[s], Ghost(pa), Ghost(pb));
        } else {
            proof {
                assert(!ks(kb));
            }
        }
        s = s + 1;
    }
}

/// The table of the rows of `[0, tabs.last().hi)` whose keys are in partition `p`.
fn pm_merge(o: &OCols, Ghost(l): Ghost<LCols>, Ghost(w): Ghost<Win>, tabs: &Vec<BTab>, tags: &Vec<Vec<u8>>,
    Ghost(spl): Ghost<Seq<usize>>, p: usize) -> (r: GTab)
    requires
        ocols_wf(*o),
        tabs@.len() >= 1,
        btabs_ok(l, *o, w, tabs@),
        tabs@[0].lo == 0,
        tags_ok(*o, tabs@, tags@, spl),
    ensures
        gt_ok(*o, r, key_filter(*o, q_list(l, *o, w, 0, tabs@[tabs@.len() - 1].hi as int), pkeys(*o, spl, p as int))),
{
    let ghost ks = pkeys(*o, spl, p as int);
    let mut acc = gt_new(Ghost(*o));
    let nt = tabs.len();
    let mut hi: usize = 0;
    proof {
        assert(q_list(l, *o, w, 0, 0) == Seq::<usize>::empty());
        assert(key_filter(*o, Seq::<usize>::empty(), ks) == Seq::<usize>::empty());
    }
    let mut t: usize = 0;
    while t < nt
        invariant
            ocols_wf(*o),
            nt == tabs@.len(),
            btabs_ok(l, *o, w, tabs@),
            tabs@[0].lo == 0,
            tags_ok(*o, tabs@, tags@, spl),
            ks == pkeys(*o, spl, p as int),
            t <= nt,
            hi <= o.no,
            t > 0 ==> hi == tabs@[t - 1].hi,
            t == 0 ==> hi == 0,
            gt_ok(*o, acc, key_filter(*o, q_list(l, *o, w, 0, hi as int), ks)),
        decreases nt - t,
    {
        let tb = &tabs[t];
        let ghost p1 = key_filter(*o, q_list(l, *o, w, 0, hi as int), ks);
        let ghost p2 = q_list(l, *o, w, tb.lo as int, tb.hi as int);
        proof {
            if t > 0 {
                assert(tabs@[t - 1].hi == tabs@[(t - 1) + 1].lo);
            }
            assert(hi == tb.lo);
            assert(gt_ok(*o, tb.tab, p2));
            lemma_q_list(l, *o, w, 0, hi as int);
            lemma_q_list(l, *o, w, tb.lo as int, tb.hi as int);
            lemma_key_filter_len(*o, q_list(l, *o, w, 0, hi as int), ks);
            assert(tag_row_ok(*o, tabs@, spl, t as int, tags@[t as int]@));
        }
        pm_add(o, &mut acc, &tb.tab, &tags[t], Ghost(p1), Ghost(p2), Ghost(spl), p);
        proof {
            lemma_key_filter_append(*o, q_list(l, *o, w, 0, hi as int), p2, ks);
            lemma_q_list_split(l, *o, w, 0, hi as int, tb.hi as int);
        }
        hi = tb.hi;
        t = t + 1;
    }
    acc
}

/// Partition `p` of the range tables: its table sorted, with its column parts when its groups are in order.
pub struct PartMerge {
    pub l: Ghost<LCols>,
    pub w: Ghost<Win>,
    pub o: OCols,
    pub tabs: Arc<Vec<BTab>>,
    pub tags: Arc<Vec<Vec<u8>>>,
    pub spl: Ghost<Seq<usize>>,
    pub p: usize,
}

impl WorkerTask for PartMerge {
    type Output = GOut;

    open spec fn pre(&self) -> bool {
        &&& ocols_wf(self.o)
        &&& (*self.tabs)@.len() >= 1
        &&& btabs_ok(self.l@, self.o, self.w@, (*self.tabs)@)
        &&& (*self.tabs)@[0].lo == 0
        &&& (*self.tabs)@[(*self.tabs)@.len() - 1].hi == self.o.no
        &&& tags_ok(self.o, (*self.tabs)@, (*self.tags)@, self.spl@)
    }

    open spec fn post(&self, out: GOut) -> bool {
        gout_ok(self.o, out, key_filter(self.o, q_list(self.l@, self.o, self.w@, 0, self.o.no as int), pkeys(self.o, self.spl@, self.p as int)))
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: GOut) {
        let o = self.o;
        let ghost q = key_filter(o, q_list(self.l@, o, self.w@, 0, o.no as int), pkeys(o, self.spl@, self.p as int));
        let t = pm_merge(&o, self.l, self.w, &*self.tabs, &*self.tags, self.spl, self.p);
        let (reps, counts) = sort_table(&o, t.reps, t.counts, Ghost(q));
        proof {
            lemma_tbl_facts(o, reps@, counts@, reps@.len() as int, q);
        }
        let cols = if rows_in_order(&o, &reps, Ghost(counts@)) { build_parts(&o, &reps, &counts) } else { None };
        GOut { reps, counts, cols }
    }
}

/// The partition facts of a concatenation of partitions `[0, k)`: the groups of the rows of `q` whose keys lie in a
/// partition below `k`.
pub open spec fn below_ok(o: OCols, q: Seq<usize>, spl: Seq<usize>, k: int, reps: Seq<usize>, counts: Seq<u64>) -> bool {
    &&& reps.len() == counts.len()
    &&& forall|s: int| 0 <= s < reps.len() ==> (#[trigger] reps[s]) < o.no && q.contains(reps[s])
            && gpart(o, spl, tkey(o, reps, s)) < k && counts[s] as int == cnt_list(o, q, tkey(o, reps, s))
    &&& forall|s: int, t: int| 0 <= s < reps.len() && 0 <= t < reps.len() && s != t ==> tkey(o, reps, s) != tkey(o, reps, t)
    &&& forall|m: int| 0 <= m < q.len() && gpart(o, spl, prio(o, (#[trigger] q[m]) as int)) < k
            ==> in_tbl(o, reps, reps.len() as int, prio(o, q[m] as int))
}

/// Appending the table of partition `k` extends the partition facts to `k + 1`.
proof fn lemma_below_step(o: OCols, q: Seq<usize>, spl: Seq<usize>, k: int, r0: Seq<usize>, c0: Seq<u64>, r1: Seq<usize>,
    c1: Seq<u64>)
    requires
        below_ok(o, q, spl, k, r0, c0),
        r1.len() == c1.len(),
        tbl_ok(o, r1, c1, r1.len() as int, key_filter(o, q, pkeys(o, spl, k))),
    ensures below_ok(o, q, spl, k + 1, r0 + r1, c0 + c1),
{
    let ks = pkeys(o, spl, k);
    let qk = key_filter(o, q, ks);
    let n0 = r0.len() as int;
    let n1 = r1.len() as int;
    let r = r0 + r1;
    let c = c0 + c1;
    lemma_tbl_facts(o, r1, c1, n1, qk);
    assert forall|s: int| 0 <= s < r.len() implies (#[trigger] r[s]) < o.no && q.contains(r[s])
        && gpart(o, spl, tkey(o, r, s)) < k + 1 && c[s] as int == cnt_list(o, q, tkey(o, r, s)) by {
        if s < n0 {
            assert(r[s] == r0[s] && c[s] == c0[s]);
            assert(tkey(o, r, s) == tkey(o, r0, s));
        } else {
            let x = s - n0;
            assert(r[s] == r1[x] && c[s] == c1[x]);
            assert(tkey(o, r, s) == tkey(o, r1, x));
            assert(qk.contains(r1[x]));
            lemma_key_filter_contains(o, q, ks, r1[x]);
            lemma_cnt_key_filter(o, q, ks, tkey(o, r1, x));
        }
    }
    assert forall|s: int, t: int| 0 <= s < r.len() && 0 <= t < r.len() && s != t implies tkey(o, r, s) != tkey(o, r, t) by {
        if s < n0 && t < n0 {
            assert(r[s] == r0[s] && r[t] == r0[t]);
        } else if s >= n0 && t >= n0 {
            assert(r[s] == r1[s - n0] && r[t] == r1[t - n0]);
        } else {
            // One key lies in a partition below `k`, the other in partition `k`.
            let (u, v) = if s < n0 { (s, t) } else { (t, s) };
            assert(r[u] == r0[u]);
            assert(tkey(o, r, u) == tkey(o, r0, u));
            assert(r[v] == r1[v - n0]);
            assert(qk.contains(r1[v - n0]));
            lemma_key_filter_contains(o, q, ks, r1[v - n0]);
        }
    }
    assert forall|m: int| 0 <= m < q.len() && gpart(o, spl, prio(o, (#[trigger] q[m]) as int)) < k + 1
        implies in_tbl(o, r, r.len() as int, prio(o, q[m] as int)) by {
        let kb = prio(o, q[m] as int);
        if gpart(o, spl, kb) < k {
            assert(in_tbl(o, r0, n0, kb));
            let g = choose|g: int| 0 <= g < n0 && tkey(o, r0, g) == kb;
            assert(r[g] == r0[g]);
            assert(tkey(o, r, g) == kb);
        } else {
            assert(q.contains(q[m]));
            lemma_key_filter_contains(o, q, ks, q[m]);
            let j = choose|j: int| 0 <= j < qk.len() && qk[j] == q[m];
            assert(in_tbl(o, r1, n1, prio(o, qk[j] as int)));
            let g = choose|g: int| 0 <= g < n1 && tkey(o, r1, g) == kb;
            assert(r[n0 + g] == r1[g]);
            assert(tkey(o, r, n0 + g) == kb);
        }
    }
}

/// Group rows have well-formed ORDER BY keys.
proof fn lemma_rows_keys_ok(o: OCols, r: Seq<usize>, c: Seq<u64>)
    requires r.len() == c.len(),
    ensures all_keys_ok(ast_order_keys(), seq![3int], table_rows(o, r, c)),
{
    let keys = ast_order_keys();
    let fams = seq![3int];
    let u = table_rows(o, r, c);
    assert forall|t: int| 0 <= t < u.len() implies keys_ok(keys, fams, #[trigger] u[t]) by {
        assert forall|i: int| 0 <= i < keys.len() implies #[trigger] key_ok(keys[i], fams[i], u[t]) by {
            assert(u[t][0] == Val::Text(prio(o, r[t] as int)));
        }
    }
}

/// Sorted rows followed by sorted rows not below the last of them are sorted.
#[verifier::spinoff_prover]
proof fn lemma_sorted_concat(o: OCols, r0: Seq<usize>, c0: Seq<u64>, r1: Seq<usize>, c1: Seq<u64>)
    requires
        r0.len() == c0.len(),
        r1.len() == c1.len(),
        sorted_by(ast_order_keys(), table_rows(o, r0, c0)),
        sorted_by(ast_order_keys(), table_rows(o, r1, c1)),
        r0.len() > 0 && r1.len() > 0 ==> lex_cmp(prio(o, r0.last() as int), prio(o, r1[0] as int)) <= 0,
    ensures sorted_by(ast_order_keys(), table_rows(o, r0 + r1, c0 + c1)),
{
    let keys = ast_order_keys();
    let fams = seq![3int];
    let u0 = table_rows(o, r0, c0);
    let u1 = table_rows(o, r1, c1);
    let n0 = r0.len() as int;
    assert(table_rows(o, r0 + r1, c0 + c1) =~= u0 + u1);
    lemma_rows_keys_ok(o, r0, c0);
    lemma_rows_keys_ok(o, r1, c1);
    if n0 > 0 && r1.len() > 0 {
        lemma_keys_cmp_rows(o, r0[n0 - 1], c0[n0 - 1], r1[0], c1[0]);
        assert(keys_cmp(keys, u0[n0 - 1], u1[0]) <= 0);
    }
    let u = u0 + u1;
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies keys_cmp(keys, #[trigger] u[i], #[trigger] u[j]) <= 0 by {
        if j < n0 {
            assert(u[i] == u0[i] && u[j] == u0[j]);
        } else if i >= n0 {
            assert(u[i] == u1[i - n0] && u[j] == u1[j - n0]);
        } else {
            let a = u0[n0 - 1];
            let b = u1[0];
            assert(u[i] == u0[i]);
            assert(u[j] == u1[j - n0]);
            assert(keys_ok(keys, fams, u0[i]) && keys_ok(keys, fams, a));
            assert(keys_ok(keys, fams, b) && keys_ok(keys, fams, u1[j - n0]));
            if i < n0 - 1 {
                assert(keys_cmp(keys, u0[i], u0[n0 - 1]) <= 0);
                lemma_keys_cmp_trans(keys, fams, u0[i], a, b);
            }
            assert(keys_cmp(keys, u0[i], b) <= 0);
            if j > n0 {
                assert(keys_cmp(keys, u1[0], u1[j - n0]) <= 0);
                lemma_keys_cmp_trans(keys, fams, u0[i], b, u1[j - n0]);
            }
        }
    }
}

/// Column parts followed by column parts (offsets moved by the bytes before them) are the parts of both tables.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_cols_concat(o: OCols, r0: Seq<usize>, c0: Seq<u64>, f0: Seq<usize>, b0: Seq<u8>, v0: Seq<i64>,
    r1: Seq<usize>, c1: Seq<u64>, f1: Seq<usize>, b1: Seq<u8>, v1: Seq<i64>, f: Seq<usize>)
    requires
        cols_ok(o, r0, c0, f0, b0, v0),
        cols_ok(o, r1, c1, f1, b1, v1),
        f.len() == f0.len() + r1.len(),
        forall|i: int| 0 <= i < f0.len() ==> #[trigger] f[i] == f0[i],
        forall|i: int| 0 <= i < r1.len() ==> #[trigger] f[f0.len() + i] == b0.len() + f1[i + 1],
    ensures cols_ok(o, r0 + r1, c0 + c1, f, b0 + b1, v0 + v1),
{
    let n0 = r0.len() as int;
    let n1 = r1.len() as int;
    let r = r0 + r1;
    let c = c0 + c1;
    let b = b0 + b1;
    let v = v0 + v1;
    let base = b0.len() as int;
    // Offset `n0 + x` of the result is `base + f1[x]`, also for `x == 0` (`f1[0] == 0`, `f0[n0] == base`).
    assert forall|x: int| 0 <= x <= n1 implies #[trigger] f[n0 + x] == base + f1[x] by {
        if x == 0 {
            assert(f[n0] == f0[n0]);
        } else {
            assert(f[f0.len() + (x - 1)] == base + f1[(x - 1) + 1]);
        }
    }
    assert(f[0] == f0[0]);
    assert(f[n0 + n1] == base + f1[n1]);
    assert forall|x: int| 0 <= x < n0 + n1 implies #[trigger] f[x] <= f[x + 1] && f[x + 1] <= b.len() by {
        if x < n0 {
            assert(f[x] == f0[x]);
            if x + 1 < f0.len() {
                assert(f[x + 1] == f0[x + 1]);
            }
        } else {
            assert(f[n0 + (x - n0)] == base + f1[x - n0]);
            assert(f[n0 + (x - n0 + 1)] == base + f1[x - n0 + 1]);
            assert(f1[x - n0] <= f1[x - n0 + 1]);
        }
    }
    assert forall|x: int| 0 <= x < n0 + n1 implies b.subrange(f[x] as int, #[trigger] f[x + 1] as int) == prio(o, r[x] as int) by {
        if x < n0 {
            assert(f[x] == f0[x] && f[x + 1] == f0[x + 1]);
            assert(b.subrange(f0[x] as int, f0[x + 1] as int) =~= b0.subrange(f0[x] as int, f0[x + 1] as int));
            assert(r[x] == r0[x]);
        } else {
            let y = x - n0;
            assert(f[n0 + y] == base + f1[y]);
            assert(f[n0 + (y + 1)] == base + f1[y + 1]);
            assert(f1[y] <= f1[y + 1] && f1[y + 1] <= b1.len());
            assert(b.subrange(base + f1[y], base + f1[y + 1]) =~= b1.subrange(f1[y] as int, f1[y + 1] as int));
            assert(r[x] == r1[y]);
        }
    }
    assert forall|x: int| 0 <= x < n0 + n1 implies (#[trigger] c[x]) <= int8_max() && v[x] as int == c[x] as int by {
        if x < n0 {
            assert(c[x] == c0[x] && v[x] == v0[x]);
        } else {
            assert(c[x] == c1[x - n0] && v[x] == v1[x - n0]);
        }
    }
}

/// The partition tables concatenated: the table of `q`; with column parts when every partition has them and the
/// partition boundaries are in priority order.
fn concat_parts(o: &OCols, Ghost(q): Ghost<Seq<usize>>, Ghost(spl): Ghost<Seq<usize>>, outs: Vec<GOut>) -> (r: GOut)
    requires
        ocols_wf(*o),
        outs@.len() == spl.len() + 1,
        forall|k: int| 0 <= k < outs@.len() ==> gout_ok(*o, #[trigger] outs@[k], key_filter(*o, q, pkeys(*o, spl, k))),
    ensures gout_ok(*o, r, q),
{
    let np = outs.len();
    let ghost ov = outs@;
    let mut rest = outs;
    let mut reps: Vec<usize> = Vec::new();
    let mut counts: Vec<u64> = Vec::new();
    let (mut offs, mut bytes) = text_column();
    let mut cv: Vec<i64> = Vec::new();
    let mut ok = true;
    proof {
        assert(sorted_by(ast_order_keys(), table_rows(*o, reps@, counts@)));
        assert(cols_ok(*o, reps@, counts@, offs@, bytes@, cv@));
        assert forall|m: int| 0 <= m < q.len() implies gpart(*o, spl, prio(*o, (#[trigger] q[m]) as int)) >= 0 by {
            lemma_bpart_range(*o, spl, prio(*o, q[m] as int), 0, spl.len() as int);
        }
        assert(below_ok(*o, q, spl, 0, reps@, counts@));
    }
    let mut k: usize = 0;
    while k < np
        invariant
            ocols_wf(*o),
            np == ov.len(),
            np == spl.len() + 1,
            forall|j: int| 0 <= j < ov.len() ==> gout_ok(*o, #[trigger] ov[j], key_filter(*o, q, pkeys(*o, spl, j))),
            k <= np,
            rest@ == ov.subrange(k as int, np as int),
            below_ok(*o, q, spl, k as int, reps@, counts@),
            ok ==> cols_ok(*o, reps@, counts@, offs@, bytes@, cv@) && sorted_by(ast_order_keys(), table_rows(*o, reps@, counts@)),
        decreases np - k,
    {
        let mut g = rest.remove(0);
        proof {
            assert(g == ov[k as int]);
            assert(rest@ =~= ov.subrange(k + 1, np as int));
            assert(gout_ok(*o, g, key_filter(*o, q, pkeys(*o, spl, k as int))));
            lemma_tbl_facts(*o, g.reps@, g.counts@, g.reps@.len() as int, key_filter(*o, q, pkeys(*o, spl, k as int)));
            lemma_tbl_facts(*o, g.reps@, g.counts@, g.reps@.len() as int, key_filter(*o, q, pkeys(*o, spl, k as int)));
        }
        let ghost (r0, c0, f0, b0, v0) = (reps@, counts@, offs@, bytes@, cv@);
        let ghost (r1, c1) = (g.reps@, g.counts@);
        if ok {
            match g.cols {
                Some(_) => {},
                None => {
                    ok = false;
                },
            }
        }
        // The boundary: the last key so far is not above the first key of partition `k`.
        if ok && reps.len() > 0 && g.reps.len() > 0 {
            let (a, b) = prio_extent(o, reps[reps.len() - 1]);
            let (c, d) = prio_extent(o, g.reps[0]);
            if bytes_lex(o, a, b, c, d) > 0 {
                ok = false;
            }
        }
        if ok {
            match g.cols {
                Some((gf, mut gb, mut gv)) => {
                    let ghost (f1, b1, v1) = (gf@, gb@, gv@);
                    let base = bytes.len();
                    bytes.append(&mut gb);
                    cv.append(&mut gv);
                    let blen = bytes.len();
                    let n1 = g.reps.len();
                    let mut x: usize = 0;
                    while x < n1
                        invariant
                            n1 == r1.len(),
                            cols_ok(*o, r1, c1, f1, b1, v1),
                            gf@ == f1,
                            base == b0.len(),
                            bytes@ == b0 + b1,
                            blen == bytes@.len(),
                            x <= n1,
                            offs@.len() == f0.len() + x,
                            forall|i: int| 0 <= i < f0.len() ==> #[trigger] offs@[i] == f0[i],
                            forall|i: int| 0 <= i < x ==> #[trigger] offs@[f0.len() + i] == b0.len() + f1[i + 1],
                        decreases n1 - x,
                    {
                        let ghost o0 = offs@;
                        assert(f1[x as int] <= f1[x + 1] && f1[x + 1] <= b1.len());
                        offs.push(base + gf[x + 1]);
                        proof {
                            assert forall|i: int| 0 <= i < f0.len() implies #[trigger] offs@[i] == f0[i] by {
                                assert(offs@[i] == o0[i]);
                            }
                            assert forall|i: int| 0 <= i < x + 1 implies #[trigger] offs@[f0.len() + i] == b0.len() + f1[i + 1] by {
                                if i < x {
                                    assert(offs@[f0.len() + i] == o0[f0.len() + i]);
                                }
                            }
                        }
                        x = x + 1;
                    }
                    proof {
                        lemma_cols_concat(*o, r0, c0, f0, b0, v0, r1, c1, f1, b1, v1, offs@);
                        lemma_sorted_concat(*o, r0, c0, r1, c1);
                    }
                },
                None => {},
            }
        }
        reps.append(&mut g.reps);
        counts.append(&mut g.counts);
        proof {
            lemma_below_step(*o, q, spl, k as int, r0, c0, r1, c1);
            assert(reps@ == r0 + r1);
        }
        k = k + 1;
    }
    proof {
        let n = reps@.len() as int;
        reveal(tbl_ok);
        assert forall|m: int| 0 <= m < q.len() implies in_tbl(*o, reps@, n, prio(*o, (#[trigger] q[m]) as int)) by {
            lemma_bpart_range(*o, spl, prio(*o, q[m] as int), 0, spl.len() as int);
        }
        assert(tbl_ok(*o, reps@, counts@, n, q));
    }
    let cols = if ok { Some((offs, bytes, cv)) } else { None };
    GOut { reps, counts, cols }
}

/// Run `j` of `n` items cut into `k` equal runs starts at `tbound(j)`.
pub open spec fn tbound(j: int, n: int, k: int) -> int {
    j * n / k
}

proof fn lemma_tbound(j: int, n: int, k: int)
    requires 0 <= j < k <= n,
    ensures
        0 <= tbound(j, n, k) <= tbound(j + 1, n, k) <= n,
{
    assert(j * n / k <= (j + 1) * n / k) by (nonlinear_arith) requires 0 <= j, 0 < k, 0 <= n;
    assert((j + 1) * n / k <= n) by (nonlinear_arith) requires j + 1 <= k, 0 < k, 0 <= n;
    assert(0 <= j * n / k) by (nonlinear_arith) requires 0 <= j, 0 < k, 0 <= n;
}

/// Partition count for `total` groups: about 2048 groups each, at most `2 * workers` and 256.
pub fn gpart_count(total: usize, workers: usize) -> (np: usize)
    ensures 2 <= np <= 256,
{
    let cap = if workers < 128 { 2 * workers } else { 256 };
    let want = total / 2048;
    let np = if want < cap { want } else { cap };
    if np < 2 { 2 } else { np }
}

/// The range tables merged by key-range partitions in parallel: the table of all rows `[0, no)`.
pub fn pmerge(Ghost(l): Ghost<LCols>, o: &OCols, Ghost(w): Ghost<Win>, tabs: Vec<BTab>, total: usize, workers: usize,
    dispatch: &mut Dispatch) -> (r: Result<GOut, WorkerFailure>)
    requires
        ocols_wf(*o),
        tabs@.len() >= 1,
        btabs_ok(l, *o, w, tabs@),
        tabs@[0].lo == 0,
        tabs@[tabs@.len() - 1].hi == o.no,
        total <= 0x1000_0000,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok(g) ==> gout_ok(*o, g, q_list(l, *o, w, 0, o.no as int)),
{
    let np = gpart_count(total, workers);
    proof {
        assert forall|t: int| 0 <= t < tabs@.len() implies reps_ok(*o, (#[trigger] tabs@[t]).tab.reps@, tabs@[t].tab.reps@.len() as int) by {
            assert(gt_ok(*o, tabs@[t].tab, q_list(l, *o, w, tabs@[t].lo as int, tabs@[t].hi as int)));
            lemma_tbl_facts(*o, tabs@[t].tab.reps@, tabs@[t].tab.counts@, tabs@[t].tab.reps@.len() as int,
                q_list(l, *o, w, tabs@[t].lo as int, tabs@[t].hi as int));
        }
    }
    let spl = pick_splitters(o, &tabs, total, np);
    let ghost sv = spl@;
    let nt = tabs.len();
    let ntt = if nt < workers { nt } else { workers };
    let tabs = Arc::new(tabs);
    let spl = Arc::new(spl);
    let ghost tv = (*tabs)@;
    // About one tag task per worker, over equal runs of tables.
    let mut ttasks: Vec<TagTask> = Vec::new();
    let mut k: usize = 0;
    while k < ntt
        invariant
            ocols_wf(*o),
            nt == tv.len(),
            1 <= ntt <= nt,
            ntt <= 64,
            tv == (*tabs)@,
            sv == (*spl)@,
            sv.len() < 256,
            forall|i: int| 0 <= i < sv.len() ==> #[trigger] sv[i] < o.no,
            forall|t: int| 0 <= t < tv.len() ==> reps_ok(*o, (#[trigger] tv[t]).tab.reps@, tv[t].tab.reps@.len() as int),
            k <= ntt,
            ttasks@.len() == k,
            forall|j: int| 0 <= j < k ==> (#[trigger] ttasks@[j]).t0 == tbound(j, nt as int, ntt as int)
                && ttasks@[j].t1 == tbound(j + 1, nt as int, ntt as int) && ttasks@[j].pre()
                && ttasks@[j].o == *o && (*ttasks@[j].tabs)@ == tv && (*ttasks@[j].spl)@ == sv,
        decreases ntt - k,
    {
        proof {
            lemma_tbound(k as int, nt as int, ntt as int);
        }
        assert((k as u128) * (nt as u128) <= 65 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires k <= 64, nt <= 0xFFFF_FFFF_FFFF_FFFFu128;
        assert(((k + 1) as u128) * (nt as u128) <= 65 * 0xFFFF_FFFF_FFFF_FFFFu128) by (nonlinear_arith)
            requires k + 1 <= 65, nt <= 0xFFFF_FFFF_FFFF_FFFFu128;
        let a0: u128 = (k as u128) * (nt as u128) / (ntt as u128);
        let a1: u128 = ((k + 1) as u128) * (nt as u128) / (ntt as u128);
        assert(a0 as int == tbound(k as int, nt as int, ntt as int));
        assert(a1 as int == tbound(k + 1, nt as int, ntt as int));
        let t0 = a0 as usize;
        let t1 = a1 as usize;
        ttasks.push(TagTask { o: *o, tabs: tabs.clone(), spl: spl.clone(), t0, t1 });
        k = k + 1;
    }
    let ghost ttv = ttasks@;
    let mut touts = match fork_join(dispatch, ttasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost ov = touts@;
    let mut tags: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < ntt
        invariant
            nt == tv.len(),
            1 <= ntt <= nt,
            ov.len() == ntt,
            forall|j: int| 0 <= j < ntt ==> (#[trigger] ttv[j]).post(ov[j]),
            forall|j: int| 0 <= j < ntt ==> (#[trigger] ttv[j]).t0 == tbound(j, nt as int, ntt as int)
                && ttv[j].t1 == tbound(j + 1, nt as int, ntt as int) && (*ttv[j].tabs)@ == tv && (*ttv[j].spl)@ == sv
                && ttv[j].o == *o,
            k <= ntt,
            touts@ == ov.subrange(k as int, ntt as int),
            tags@.len() == tbound(k as int, nt as int, ntt as int),
            forall|t: int| 0 <= t < tags@.len() ==> tag_row_ok(*o, tv, sv, t, (#[trigger] tags@[t])@),
        decreases ntt - k,
    {
        let mut x = touts.remove(0);
        proof {
            assert(x == ov[k as int]);
            assert(touts@ =~= ov.subrange(k + 1, ntt as int));
            assert(ttv[k as int].post(ov[k as int]));
            lemma_tbound(k as int, nt as int, ntt as int);
        }
        let ghost (g0, x0) = (tags@, x@);
        tags.append(&mut x);
        proof {
            assert forall|t: int| 0 <= t < tags@.len() implies tag_row_ok(*o, tv, sv, t, (#[trigger] tags@[t])@) by {
                if t < g0.len() {
                    assert(tags@[t] == g0[t]);
                } else {
                    let j = t - g0.len();
                    assert(tags@[t] == x0[j]);
                    assert(tag_row_ok(*o, tv, sv, tbound(k as int, nt as int, ntt as int) + j, x0[j]@));
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert(tbound(ntt as int, nt as int, ntt as int) == nt) by (nonlinear_arith) requires ntt >= 1;
        assert(tags_ok(*o, tv, tags@, sv));
    }
    let tags = Arc::new(tags);
    let npart = spl.len() + 1;
    let mut ptasks: Vec<PartMerge> = Vec::new();
    let mut p: usize = 0;
    while p < npart
        invariant
            ocols_wf(*o),
            tv == (*tabs)@,
            tv.len() >= 1,
            btabs_ok(l, *o, w, tv),
            tv[0].lo == 0,
            tv[tv.len() - 1].hi == o.no,
            tags_ok(*o, tv, (*tags)@, sv),
            npart == sv.len() + 1,
            p <= npart,
            ptasks@.len() == p,
            forall|j: int| 0 <= j < p ==> (#[trigger] ptasks@[j]).p == j && ptasks@[j].pre() && ptasks@[j].o == *o
                && ptasks@[j].l@ == l && ptasks@[j].w@ == w && ptasks@[j].spl@ == sv,
        decreases npart - p,
    {
        ptasks.push(PartMerge { l: Ghost(l), w: Ghost(w), o: *o, tabs: tabs.clone(), tags: tags.clone(), spl: Ghost(sv), p });
        p = p + 1;
    }
    let ghost ptv = ptasks@;
    let outs = match fork_join(dispatch, ptasks) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let ghost q = q_list(l, *o, w, 0, o.no as int);
    proof {
        assert forall|k: int| 0 <= k < outs@.len() implies gout_ok(*o, #[trigger] outs@[k], key_filter(*o, q, pkeys(*o, sv, k))) by {
            assert(ptv[k].post(outs@[k]));
        }
    }
    Ok(concat_parts(o, Ghost(q), Ghost(sv), outs))
}

} // verus!
