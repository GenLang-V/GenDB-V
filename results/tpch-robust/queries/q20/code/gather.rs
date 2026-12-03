//! The answer's two text columns in a given row order (`gather_all`): row `k` of the result is row `s[k]` of the
//! input columns. For a large answer with more than one worker, tasks build the columns of even splits of `s`
//! (`GatherTask`, `gather`), which are then appended in split order (`col_append`); else one serial pass.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::results::text_column;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::agent::out::{nm, rng, offs_ok, col_holds, col_push, lemma_col_empty};
use crate::agent::common::split::*;

verus! {

/// An empty text column with room for `nr` values of `nbytes` bytes in all (no growth while it is filled).
pub fn text_column_cap(nr: usize, nbytes: usize) -> (r: (Vec<usize>, Vec<u8>))
    ensures r.0@ == seq![0usize], r.1@ == Seq::<u8>::empty(),
{
    let mut o: Vec<usize> = Vec::with_capacity(if nr < usize::MAX { nr + 1 } else { nr });
    o.push(0);
    let b: Vec<u8> = Vec::with_capacity(nbytes);
    proof { assert(o@ =~= seq![0usize]); }
    (o, b)
}

/// `a + b`, or `usize::MAX` when it does not fit (a size hint).
pub fn sat_add(a: usize, b: usize) -> usize {
    if a > usize::MAX - b { usize::MAX } else { a + b }
}


/// The texts `nm(b, o, s[k])` for `k` in `lo .. hi`.
pub open spec fn picked(b: Seq<u8>, o: Seq<usize>, s: Seq<usize>, lo: int, hi: int) -> Seq<Seq<u8>> {
    Seq::new((hi - lo) as nat, |k: int| nm(b, o, s[lo + k] as int))
}

/// One piece of both columns: the columns of rows `s[lo..hi]`, holding the texts `picked`.
pub type Piece = (Vec<usize>, Vec<u8>, Vec<usize>, Vec<u8>, bool);

pub open spec fn piece_ok(p: Piece, b0: Seq<u8>, o0: Seq<usize>, b1: Seq<u8>, o1: Seq<usize>, s: Seq<usize>, lo: int, hi: int) -> bool {
    p.4 ==> col_holds(p.0@, p.1@, picked(b0, o0, s, lo, hi)) && col_holds(p.2@, p.3@, picked(b1, o1, s, lo, hi))
}

/// The columns of rows `s[lo..hi]` (`.4` false only when a size would not fit `usize`).
pub fn gather(b0: &Vec<u8>, o0: &Vec<usize>, b1: &Vec<u8>, o1: &Vec<usize>, n: usize, s: &Vec<usize>, lo: usize, hi: usize) -> (r: Piece)
    requires
        offs_ok(b0@, o0@, n as int), offs_ok(b1@, o1@, n as int), lo <= hi <= s@.len(),
        forall|k: int| lo <= k < hi ==> #[trigger] s@[k] < n,
    ensures piece_ok(r, b0@, o0@, b1@, o1@, s@, lo as int, hi as int),
{
    let (mut no, mut nb) = text_column();
    let (mut ao, mut ab) = text_column();
    let ghost mut names: Seq<Seq<u8>> = Seq::empty();
    let ghost mut addrs: Seq<Seq<u8>> = Seq::empty();
    proof {
        lemma_col_empty(no@, nb@);
        lemma_col_empty(ao@, ab@);
        assert(names =~= picked(b0@, o0@, s@, lo as int, lo as int));
        assert(addrs =~= picked(b1@, o1@, s@, lo as int, lo as int));
    }
    let mut t = lo;
    while t < hi
        invariant
            offs_ok(b0@, o0@, n as int), offs_ok(b1@, o1@, n as int), lo <= t <= hi <= s@.len(),
            forall|k: int| lo <= k < hi ==> #[trigger] s@[k] < n,
            col_holds(no@, nb@, names), col_holds(ao@, ab@, addrs),
            names == picked(b0@, o0@, s@, lo as int, t as int), addrs == picked(b1@, o1@, s@, lo as int, t as int),
        decreases hi - t,
    {
        let u = s[t];
        proof {
            assert(s@[t as int] < n);
            assert(rng(o0@, b0@.len() as int, u as int));
            assert(rng(o1@, b1@.len() as int, u as int));
        }
        let (s0, e0, s1, e1) = (o0[u], o0[u + 1], o1[u], o1[u + 1]);
        if nb.len() > usize::MAX - (e0 - s0) || ab.len() > usize::MAX - (e1 - s1) {
            return (no, nb, ao, ab, false);
        }
        col_push(&mut no, &mut nb, b0.as_slice(), s0, e0, Ghost(names));
        col_push(&mut ao, &mut ab, b1.as_slice(), s1, e1, Ghost(addrs));
        proof {
            names = names.push(b0@.subrange(s0 as int, e0 as int));
            addrs = addrs.push(b1@.subrange(s1 as int, e1 as int));
            assert(names =~= picked(b0@, o0@, s@, lo as int, t + 1));
            assert(addrs =~= picked(b1@, o1@, s@, lo as int, t + 1));
        }
        t = t + 1;
    }
    (no, nb, ao, ab, true)
}

/// Column `(offs, bytes)` followed by the column `(po, pb)`.
pub fn col_append(offs: &mut Vec<usize>, bytes: &mut Vec<u8>, po: &Vec<usize>, pb: &Vec<u8>, Ghost(ts): Ghost<Seq<Seq<u8>>>,
    Ghost(pt): Ghost<Seq<Seq<u8>>>)
    requires col_holds(old(offs)@, old(bytes)@, ts), col_holds(po@, pb@, pt), old(bytes)@.len() + pb@.len() <= usize::MAX,
    ensures col_holds(final(offs)@, final(bytes)@, ts + pt), final(bytes)@.len() == old(bytes)@.len() + pb@.len(),
{
    proof { reveal(col_holds); }
    let ghost (o0, b0) = (offs@, bytes@);
    let base = bytes.len();
    bytes.extend_from_slice(pb.as_slice());
    proof {
        assert forall|i: int| b0.len() <= i < bytes@.len() implies #[trigger] bytes@[i] == pb@[i - b0.len()] by {
            assert(vstd::pervasive::cloned(pb@[i - b0.len()], bytes@[i]));
        }
        assert(bytes@ =~= b0 + pb@);
    }
    let m = po.len();
    let ghost c = o0.len() - 1;
    let mut i: usize = 1;
    proof {
        assert(po@[0] == 0 && o0[c] == base);
    }
    while i < m
        invariant
            m == po@.len(), m == pt.len() + 1, 1 <= i <= m, col_holds(po@, pb@, pt), base == b0.len(), bytes@ == b0 + pb@,
            base + pb@.len() <= usize::MAX, c == o0.len() - 1, c >= 0,
            offs@.len() == o0.len() + i - 1,
            forall|j: int| 0 <= j < o0.len() ==> #[trigger] offs@[j] == o0[j],
            forall|j: int| 0 <= j < i ==> #[trigger] offs@[c + j] == base + po@[j],
        decreases m - i,
    {
        proof {
            reveal(col_holds);
            assert(po@[i - 1] <= po@[i as int] && po@[i as int] <= pb@.len());
        }
        let ghost before = offs@;
        offs.push(base + po[i]);
        proof {
            assert forall|j: int| 0 <= j < o0.len() implies #[trigger] offs@[j] == o0[j] by { assert(offs@[j] == before[j]); }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] offs@[c + j] == base + po@[j] by {
                if j < i { assert(offs@[c + j] == before[c + j]); }
            }
        }
        i = i + 1;
    }
    proof {
        reveal(col_holds);
        let t2 = ts + pt;
        assert(offs@.len() == t2.len() + 1);
        assert(offs@[c + (m - 1)] == base + po@[m - 1]);
        assert(offs@[0] == o0[0]);
        assert forall|k: int| 0 <= k < t2.len() implies #[trigger] offs@[k] <= offs@[k + 1] && offs@[k + 1] <= bytes@.len() by {
            if k < ts.len() {
                assert(offs@[k] == o0[k] && offs@[k + 1] == o0[k + 1]);
            } else {
                let j = k - ts.len();
                assert(offs@[c + j] == base + po@[j] && offs@[c + (j + 1)] == base + po@[j + 1]);
                assert(po@[j] <= po@[j + 1] && po@[j + 1] <= pb@.len());
            }
        }
        assert forall|k: int| 0 <= k < t2.len() implies #[trigger] bytes@.subrange(offs@[k] as int, offs@[k + 1] as int) == t2[k] by {
            if k < ts.len() {
                assert(offs@[k] == o0[k] && offs@[k + 1] == o0[k + 1]);
                assert(bytes@.subrange(o0[k] as int, o0[k + 1] as int) =~= b0.subrange(o0[k] as int, o0[k + 1] as int));
                assert(b0.subrange(o0[k] as int, o0[k + 1] as int) == ts[k]);
            } else {
                let j = k - ts.len();
                assert(offs@[c + j] == base + po@[j] && offs@[c + (j + 1)] == base + po@[j + 1]);
                assert(po@[j] <= po@[j + 1] && po@[j + 1] <= pb@.len());
                assert(bytes@.subrange(base + po@[j], base + po@[j + 1]) =~= pb@.subrange(po@[j] as int, po@[j + 1] as int));
                assert(pb@.subrange(po@[j] as int, po@[j + 1] as int) == pt[j]);
            }
        }
    }
}

/// One task: the piece of rows `s[lo..hi]`.
pub struct GatherTask {
    pub b0: Arc<Vec<u8>>,
    pub o0: Arc<Vec<usize>>,
    pub b1: Arc<Vec<u8>>,
    pub o1: Arc<Vec<usize>>,
    pub n: usize,
    pub s: Arc<Vec<usize>>,
    pub lo: usize,
    pub hi: usize,
}

impl WorkerTask for GatherTask {
    type Output = Piece;

    open spec fn pre(&self) -> bool {
        &&& offs_ok((*self.b0)@, (*self.o0)@, self.n as int) && offs_ok((*self.b1)@, (*self.o1)@, self.n as int)
        &&& self.lo <= self.hi <= (*self.s)@.len()
        &&& forall|k: int| self.lo <= k < self.hi ==> #[trigger] (*self.s)@[k] < self.n
    }

    open spec fn post(&self, r: Piece) -> bool {
        piece_ok(r, (*self.b0)@, (*self.o0)@, (*self.b1)@, (*self.o1)@, (*self.s)@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (r: Piece) {
        let GatherTask { b0, o0, b1, o1, n, s, lo, hi } = self;
        gather(&*b0, &*o0, &*b1, &*o1, n, &*s, lo, hi)
    }
}

/// The columns of rows `s[0..m]`, by `nt` parallel tasks (`None`: a size would not fit, or a dispatch failed).
pub fn gather_par(b0: &Arc<Vec<u8>>, o0: &Arc<Vec<usize>>, b1: &Arc<Vec<u8>>, o1: &Arc<Vec<usize>>, n: usize, s: &Arc<Vec<usize>>,
    nt: usize, dispatch: &mut Dispatch) -> (r: Option<(Vec<usize>, Vec<u8>, Vec<usize>, Vec<u8>)>)
    requires
        offs_ok((**b0)@, (**o0)@, n as int), offs_ok((**b1)@, (**o1)@, n as int), 1 <= nt <= MAX_WORKERS,
        forall|k: int| 0 <= k < (**s)@.len() ==> #[trigger] (**s)@[k] < n,
    ensures
        r matches Some(c) ==> col_holds(c.0@, c.1@, picked((**b0)@, (**o0)@, (**s)@, 0, (**s)@.len() as int))
            && col_holds(c.2@, c.3@, picked((**b1)@, (**o1)@, (**s)@, 0, (**s)@.len() as int)),
{
    let ghost (bv0, ov0, bv1, ov1, sv) = ((**b0)@, (**o0)@, (**b1)@, (**o1)@, (**s)@);
    let m = s.len();
    let mut tasks: Vec<GatherTask> = Vec::new();
    let mut t: usize = 0;
    while t < nt
        invariant
            offs_ok(bv0, ov0, n as int), offs_ok(bv1, ov1, n as int), 1 <= nt <= MAX_WORKERS, t <= nt, tasks@.len() == t,
            (**b0)@ == bv0, (**o0)@ == ov0, (**b1)@ == bv1, (**o1)@ == ov1, (**s)@ == sv, m == sv.len(),
            forall|k: int| 0 <= k < sv.len() ==> #[trigger] sv[k] < n,
            forall|i: int| 0 <= i < t ==> (#[trigger] tasks@[i]).pre() && (*tasks@[i].b0)@ == bv0 && (*tasks@[i].o0)@ == ov0
                && (*tasks@[i].b1)@ == bv1 && (*tasks@[i].o1)@ == ov1 && (*tasks@[i].s)@ == sv
                && tasks@[i].lo as int == split(m as int, nt as int, i) && tasks@[i].hi as int == split(m as int, nt as int, i + 1),
        decreases nt - t,
    {
        let lo = split_exec(m, nt, t);
        let hi = split_exec(m, nt, t + 1);
        proof { lemma_split(m as int, nt as int, t as int, t as int + 1); }
        tasks.push(GatherTask { b0: b0.clone(), o0: o0.clone(), b1: b1.clone(), o1: o1.clone(), n, s: s.clone(), lo, hi });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(x) => x,
        Err(_) => { return None; },
    };
    // the sizes of the joined columns, so that they never grow
    let mut tb0: usize = 0;
    let mut tb1: usize = 0;
    let mut k: usize = 0;
    while k < outs.len()
        invariant k <= outs@.len(),
        decreases outs@.len() - k,
    {
        tb0 = sat_add(tb0, outs[k].1.len());
        tb1 = sat_add(tb1, outs[k].3.len());
        k = k + 1;
    }
    let (mut no, mut nb) = text_column_cap(m, tb0);
    let (mut ao, mut ab) = text_column_cap(m, tb1);
    let ghost mut names: Seq<Seq<u8>> = Seq::empty();
    let ghost mut addrs: Seq<Seq<u8>> = Seq::empty();
    proof {
        lemma_col_empty(no@, nb@);
        lemma_col_empty(ao@, ab@);
        lemma_split(m as int, nt as int, 0, 0);
        assert(names =~= picked(bv0, ov0, sv, 0, 0));
        assert(addrs =~= picked(bv1, ov1, sv, 0, 0));
    }
    let mut i: usize = 0;
    while i < nt
        invariant
            outs@.len() == nt, tv.len() == nt, i <= nt, m == sv.len(),
            forall|j: int| 0 <= j < nt ==> (#[trigger] tv[j]).post(outs@[j]) && (*tv[j].b0)@ == bv0 && (*tv[j].o0)@ == ov0
                && (*tv[j].b1)@ == bv1 && (*tv[j].o1)@ == ov1 && (*tv[j].s)@ == sv
                && tv[j].lo as int == split(m as int, nt as int, j) && tv[j].hi as int == split(m as int, nt as int, j + 1),
            col_holds(no@, nb@, names), col_holds(ao@, ab@, addrs),
            names == picked(bv0, ov0, sv, 0, split(m as int, nt as int, i as int)),
            addrs == picked(bv1, ov1, sv, 0, split(m as int, nt as int, i as int)),
        decreases nt - i,
    {
        let p = &outs[i];
        proof { assert(tv[i as int].post(outs@[i as int])); }
        if !p.4 || nb.len() > usize::MAX - p.1.len() || ab.len() > usize::MAX - p.3.len() {
            return None;
        }
        let ghost (a, c) = (split(m as int, nt as int, i as int), split(m as int, nt as int, i + 1));
        proof { lemma_split(m as int, nt as int, i as int, i + 1); }
        col_append(&mut no, &mut nb, &p.0, &p.1, Ghost(names), Ghost(picked(bv0, ov0, sv, a, c)));
        col_append(&mut ao, &mut ab, &p.2, &p.3, Ghost(addrs), Ghost(picked(bv1, ov1, sv, a, c)));
        proof {
            assert(names + picked(bv0, ov0, sv, a, c) =~= picked(bv0, ov0, sv, 0, c));
            assert(addrs + picked(bv1, ov1, sv, a, c) =~= picked(bv1, ov1, sv, 0, c));
            names = picked(bv0, ov0, sv, 0, c);
            addrs = picked(bv1, ov1, sv, 0, c);
        }
        i = i + 1;
    }
    proof { lemma_split(m as int, nt as int, nt as int, nt as int); }
    Some((no, nb, ao, ab))
}

} // verus!
