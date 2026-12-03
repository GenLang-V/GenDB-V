//! `dictionary_translation::dk_map` on worker tasks: the translation of every code of sorted dictionary A into sorted dictionary B
//! (the code of B's equal entry, or `NO_ENTRY`), in ranges of A's entries, each range merging from the first entry
//! of B not below its first entry (binary search, `dictionary_search::dk_find`). Small dictionaries (or one worker) take the
//! serial merge. Same result spec (`dictionary_translation::dmap_ok`).
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::agent::storage_access::base_tables::*;
use crate::agent::storage_access::dictionary_translation::*;
use crate::agent::storage_access::dictionary_search::{dk_find, dk_sign};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::work::put;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

/// Entries of A from which the merge runs on worker tasks.
pub const PMAP_MIN: usize = 0x8000;

/// Fewest entries of A per task.
pub const PMAP_SEG: usize = 0x2000;

pub fn ecmp(bo: &[u64], bb: &[u8], j: usize, ao: &[u64], ab: &[u8], i: usize, Ghost(nbo): Ghost<int>, Ghost(nao): Ghost<int>) -> (r: i8)
    requires
        dk_dict_wf(ao@, ab@),
        dk_dict_wf(bo@, bb@),
        ab@.len() <= usize::MAX,
        bb@.len() <= usize::MAX,
        nao == ao@.len(),
        nbo == bo@.len(),
        i + 1 < nao,
        j + 1 < nbo,
    ensures
        r as int == lex_cmp(dk_entry(bo@, bb@, j as int), dk_entry(ao@, ab@, i as int)),
    no_unwind
{
    proof {
        assert(bo@[j as int] <= bo@[j + 1]);
        assert(bo@[j + 1] <= bb@.len());
        assert(ao@[i as int] <= ao@[i + 1]);
        assert(ao@[i + 1] <= ab@.len());
    }
    let b0 = bo[j] as usize;
    let b1 = bo[j + 1] as usize;
    let a0 = ao[i] as usize;
    let a1 = ao[i + 1] as usize;
    let ghost eb = dk_entry(bo@, bb@, j as int);
    let ghost ea = dk_entry(ao@, ab@, i as int);
    let nb = b1 - b0;
    let na = a1 - a0;
    proof {
        assert(ea.len() == na && eb.len() == nb);
        assert(ea.subrange(0, na as int) =~= ea);
        assert(eb.subrange(0, nb as int) =~= eb);
    }
    let mut k: usize = 0;
    while k < nb && k < na
        invariant
            b0 + nb == b1, b1 <= bb@.len(),
            a0 + na == a1, a1 <= ab@.len(),
            eb == bb@.subrange(b0 as int, b1 as int),
            ea == ab@.subrange(a0 as int, a1 as int),
            eb == dk_entry(bo@, bb@, j as int),
            ea == dk_entry(ao@, ab@, i as int),
            eb.len() == nb,
            ea.len() == na,
            k <= nb,
            k <= na,
            lex_cmp(eb.subrange(k as int, nb as int), ea.subrange(k as int, na as int)) == lex_cmp(eb, ea),
        decreases nb - k,
    {
        let u = bb[b0 + k];
        let v = ab[a0 + k];
        let ghost sb = eb.subrange(k as int, nb as int);
        let ghost sa = ea.subrange(k as int, na as int);
        assert(sb.len() > 0 && sa.len() > 0);
        assert(sb[0] == u && sa[0] == v);
        if u < v {
            assert(lex_cmp(sb, sa) == -1);
            return -1;
        }
        if u > v {
            assert(lex_cmp(sb, sa) == 1);
            return 1;
        }
        assert(sb.drop_first() =~= eb.subrange(k + 1, nb as int));
        assert(sa.drop_first() =~= ea.subrange(k + 1, na as int));
        k = k + 1;
    }
    let ghost sb = eb.subrange(k as int, nb as int);
    let ghost sa = ea.subrange(k as int, na as int);
    if k == nb {
        if k == na {
            assert(sb.len() == 0 && sa.len() == 0);
            0
        } else {
            assert(sb.len() == 0 && sa.len() > 0);
            -1
        }
    } else {
        assert(sb.len() > 0 && sa.len() == 0);
        1
    }
}

/// The translations of A's entries `lo .. hi` into `out[d - lo]`, merging from entry `j0` of B (every entry of B
/// before it is below A's entry `lo`; `no_unwind`).
pub fn pmap_range(ao: &[u64], ab: &[u8], bo: &[u64], bb: &[u8], na: usize, nb: usize, lo: usize, hi: usize, j0: usize,
    out: &mut Vec<u32>)
    requires
        dk_dict_wf(ao@, ab@),
        dk_dict_wf(bo@, bb@),
        ab@.len() <= usize::MAX,
        bb@.len() <= usize::MAX,
        bo@.len() < NO_ENTRY,
        na == ao@.len() - 1,
        nb == bo@.len() - 1,
        lo <= hi <= na,
        j0 <= nb,
        old(out)@.len() == hi - lo,
        lo < hi ==> forall|f: int| 0 <= f < j0 ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), dk_entry(ao@, ab@, lo as int)) < 0,
    ensures
        final(out)@.len() == hi - lo,
        forall|d: int| lo <= d < hi ==> dmap_one(#[trigger] final(out)@[d - lo], d, ao@, ab@, bo@, bb@),
    no_unwind
{
    let ghost nao = (na + 1) as int;
    let ghost nbo = (nb + 1) as int;
    let mut j: usize = j0;
    let mut i: usize = lo;
    while i < hi
        invariant
            dk_dict_wf(ao@, ab@),
            dk_dict_wf(bo@, bb@),
            ab@.len() <= usize::MAX,
            bb@.len() <= usize::MAX,
            bo@.len() < NO_ENTRY,
            na == ao@.len() - 1,
            nb == bo@.len() - 1,
            nao == ao@.len(),
            nbo == bo@.len(),
            lo <= i <= hi,
            hi <= na,
            j <= nb,
            out@.len() == hi - lo,
            forall|d: int| lo <= d < i ==> dmap_one(#[trigger] out@[d - lo], d, ao@, ab@, bo@, bb@),
            i < hi ==> forall|f: int| 0 <= f < j ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), dk_entry(ao@, ab@, i as int)) < 0,
        decreases hi - i,
    {
        let ghost ai = dk_entry(ao@, ab@, i as int);
        let mut c: i8 = 1;
        let mut go = true;
        while go && j < nb
            invariant
                dk_dict_wf(ao@, ab@),
                dk_dict_wf(bo@, bb@),
                ab@.len() <= usize::MAX,
                bb@.len() <= usize::MAX,
                na == ao@.len() - 1,
                nb == bo@.len() - 1,
                nao == ao@.len(),
                nbo == bo@.len(),
                i < hi,
                hi <= na,
                j <= nb,
                ai == dk_entry(ao@, ab@, i as int),
                !go ==> j < nb && c as int == lex_cmp(dk_entry(bo@, bb@, j as int), ai) && c >= 0,
                forall|f: int| 0 <= f < j ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), ai) < 0,
            decreases nb - j + (if go { 1int } else { 0int }),
        {
            c = ecmp(bo, bb, j, ao, ab, i, Ghost(nbo), Ghost(nao));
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
        let ghost m0 = out@;
        put(out, i - lo, e);
        proof {
            assert(dmap_one(e, i as int, ao@, ab@, bo@, bb@));
            assert forall|d: int| lo <= d < i + 1 implies dmap_one(#[trigger] out@[d - lo], d, ao@, ab@, bo@, bb@) by {
                if d < i {
                    assert(out@[d - lo] == m0[d - lo]);
                }
            }
            if i + 1 < hi {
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
}

/// One range of A's entries.
pub struct PmTask {
    pub ao: &'static [u64],
    pub ab: &'static [u8],
    pub bo: &'static [u64],
    pub bb: &'static [u8],
    pub na: usize,
    pub nb: usize,
    pub lo: usize,
    pub hi: usize,
    pub j0: usize,
    pub out: Vec<u32>,
}

impl WorkerTask for PmTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        &&& dk_dict_wf(self.ao@, self.ab@)
        &&& dk_dict_wf(self.bo@, self.bb@)
        &&& self.ab@.len() <= usize::MAX
        &&& self.bb@.len() <= usize::MAX
        &&& self.bo@.len() < NO_ENTRY
        &&& self.na == self.ao@.len() - 1
        &&& self.nb == self.bo@.len() - 1
        &&& self.lo <= self.hi <= self.na
        &&& self.j0 <= self.nb
        &&& self.out@.len() == self.hi - self.lo
        &&& self.lo < self.hi ==> forall|f: int| 0 <= f < self.j0 ==>
                lex_cmp(#[trigger] dk_entry(self.bo@, self.bb@, f), dk_entry(self.ao@, self.ab@, self.lo as int)) < 0
    }

    open spec fn post(&self, o: Vec<u32>) -> bool {
        &&& o@.len() == self.hi - self.lo
        &&& forall|d: int| self.lo <= d < self.hi ==> dmap_one(#[trigger] o@[d - self.lo], d, self.ao@, self.ab@, self.bo@, self.bb@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Vec<u32>) {
        let PmTask { ao, ab, bo, bb, na, nb, lo, hi, j0, out } = self;
        let mut out = out;
        pmap_range(ao, ab, bo, bb, na, nb, lo, hi, j0, &mut out);
        out
    }
}

/// The first entry of B not below entry `lo` of A.
pub fn start_of(ao: &[u64], ab: &[u8], bo: &[u64], bb: &[u8], lo: usize) -> (j0: usize)
    requires
        dk_dict_wf(ao@, ab@),
        dk_dict_wf(bo@, bb@),
        lo < ao@.len() - 1,
    ensures
        j0 <= bo@.len() - 1,
        forall|f: int| 0 <= f < j0 ==> lex_cmp(#[trigger] dk_entry(bo@, bb@, f), dk_entry(ao@, ab@, lo as int)) < 0,
{
    let a = entry_of(ao, ab, lo);
    let (j0, eh) = dk_find(bo, bb, a);
    proof {
        assert forall|f: int| 0 <= f < j0 implies lex_cmp(#[trigger] dk_entry(bo@, bb@, f), dk_entry(ao@, ab@, lo as int)) < 0 by {
            assert(lex_cmp(dk_entry(bo@, bb@, f), a@) == dk_sign(j0 as int, eh as int, f));
        }
    }
    j0
}

pub open spec fn tk_ok(tasks: Seq<PmTask>, t: int, ao: &'static [u64], ab: &'static [u8], bo: &'static [u64], bb: &'static [u8], na: usize, lo: usize) -> bool {
    &&& tasks[t].pre()
    &&& tasks[t].ao == ao && tasks[t].ab == ab && tasks[t].bo == bo && tasks[t].bb == bb
    &&& (t == 0 ==> tasks[t].lo == 0)
    &&& (t + 1 < tasks.len() ==> tasks[t].hi == tasks[t + 1].lo)
    &&& (t + 1 == tasks.len() ==> tasks[t].hi == lo)
}

#[verifier::spinoff_prover]
pub fn dk_map_par(ao: &'static [u64], ab: &'static [u8], bo: &'static [u64], bb: &'static [u8], workers: usize,
    dispatch: &mut Dispatch) -> (m: Vec<u32>)
    requires
        dk_dict_wf(ao@, ab@),
        dk_dict_wf(bo@, bb@),
        bo@.len() < NO_ENTRY,
        1 <= workers <= MAX_WORKERS,
    ensures
        dmap_ok(m@, ao@, ab@, bo@, bb@),
{
    let na = ao.len() - 1;
    let nb = bo.len() - 1;
    let _abl = ab.len();
    let _bbl = bb.len();
    if workers < 2 || na < PMAP_MIN {
        return dk_map(ao, ab, bo, bb);
    }
    let s0: usize = na / workers + 1;
    let seg: usize = if s0 < PMAP_SEG { PMAP_SEG } else { s0 };
    let mut tasks: Vec<PmTask> = Vec::new();
    let mut lo: usize = 0;
    while lo < na
        invariant
            dk_dict_wf(ao@, ab@),
            dk_dict_wf(bo@, bb@),
            ab@.len() <= usize::MAX,
            bb@.len() <= usize::MAX,
            bo@.len() < NO_ENTRY,
            na == ao@.len() - 1,
            nb == bo@.len() - 1,
            seg >= 1,
            lo <= na,
            tasks@.len() == 0 ==> lo == 0,
            forall|t: int| 0 <= t < tasks@.len() ==> #[trigger] tk_ok(tasks@, t, ao, ab, bo, bb, na, lo),
        decreases na - lo,
    {
        let hi: usize = if na - lo < seg { na } else { lo + seg };
        let j0 = start_of(ao, ab, bo, bb, lo);
        let out: Vec<u32> = vec![0u32; hi - lo];
        let ghost t0 = tasks@;
        let task = PmTask { ao, ab, bo, bb, na, nb, lo, hi, j0, out };
        proof {
            assert(task.pre());
        }
        tasks.push(task);
        proof {
            assert forall|t: int| 0 <= t < tasks@.len() implies #[trigger] tk_ok(tasks@, t, ao, ab, bo, bb, na, hi) by {
                if t < t0.len() {
                    assert(tk_ok(t0, t, ao, ab, bo, bb, na, lo));
                    assert(tasks@[t] == t0[t]);
                    if t + 1 < t0.len() {
                        assert(tasks@[t + 1] == t0[t + 1]);
                    }
                }
            }
        }
        lo = hi;
    }
    let nt = tasks.len();
    if nt > workers {
        return dk_map(ao, ab, bo, bb);
    }
    let ghost ts = tasks@;
    proof {
        assert forall|i: int| 0 <= i < nt implies #[trigger] ts[i].pre() by {
            assert(tk_ok(ts, i, ao, ab, bo, bb, na, lo));
        }
    }
    let outs: Vec<Vec<u32>> = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return dk_map(ao, ab, bo, bb); },
    };
    let mut m: Vec<u32> = Vec::with_capacity(na + 1);
    let mut q: usize = 0;
    proof {
        assert(nt > 0);
    }
    while q < nt
        invariant
            dk_dict_wf(ao@, ab@),
            dk_dict_wf(bo@, bb@),
            na == ao@.len() - 1,
            q <= nt,
            nt == ts.len(),
            outs@.len() == nt,
            nt > 0,
            lo == na,
            forall|t: int| 0 <= t < nt ==> #[trigger] tk_ok(ts, t, ao, ab, bo, bb, na, lo),
            forall|t: int| 0 <= t < nt ==> #[trigger] ts[t].post(outs@[t]),
            q == 0 ==> m@.len() == 0,
            q > 0 ==> m@.len() == ts[q - 1].hi,
            forall|d: int| 0 <= d < m@.len() ==> dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@),
        decreases nt - q,
    {
        let o = &outs[q];
        proof {
            assert(ts[q as int].post(outs@[q as int]));
            assert(tk_ok(ts, q as int, ao, ab, bo, bb, na, lo));
            if q > 0 {
                assert(tk_ok(ts, q - 1, ao, ab, bo, bb, na, lo));
                assert(ts[q - 1].hi == ts[q as int].lo);
            }
            assert(m@.len() == ts[q as int].lo);
        }
        let ghost lo_q: int = ts[q as int].lo as int;
        let len = o.len();
        let mut k: usize = 0;
        while k < len
            invariant
                len == o@.len(),
                k <= len,
                m@.len() == lo_q + k,
                forall|d: int| 0 <= d < m@.len() ==> dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@),
                forall|d: int| lo_q <= d < lo_q + len ==> dmap_one(#[trigger] o@[d - lo_q], d, ao@, ab@, bo@, bb@),
            decreases len - k,
        {
            let ghost mk = m@;
            m.push(o[k]);
            proof {
                assert forall|d: int| 0 <= d < m@.len() implies dmap_one(#[trigger] m@[d], d, ao@, ab@, bo@, bb@) by {
                    if d < mk.len() {
                        assert(m@[d] == mk[d]);
                    } else {
                        assert(m@[d] == o@[d - lo_q]);
                    }
                }
            }
            k = k + 1;
        }
        proof {
            assert(m@.len() == ts[q as int].hi);
        }
        q = q + 1;
    }
    proof {
        assert(tk_ok(ts, nt - 1, ao, ab, bo, bb, na, lo));
        assert(m@.len() == na);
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
