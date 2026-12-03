//! Grouping the pairs of each list by map group before a build (a counting sort per list, one task per list): the
//! pairs of group `g` then lie at positions `[offs[g], offs[g + 1])` of their list (`bucketed`), so each group task
//! of `codemap_build` reads only its own slice of every list instead of every pair. The total work is a constant
//! number of passes over the pairs, whatever the group count.
use vstd::prelude::*;
use std::sync::Arc;
use crate::gendb_entry::parallel::{Dispatch, fork_join, MAX_WORKERS, WorkerTask};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::agent::common::codemap::*;
use crate::agent::common::codemap_build::*;
use crate::agent::common::zeroed::*;

verus! {

/// Every pair `i` of `keys[0..n)` lies in the slice of its group.
pub open spec fn bucketed(s: MapShape, keys: Seq<i64>, n: int, offs: Seq<usize>) -> bool {
    &&& offs.len() == s.ngroups + 1
    &&& forall|i: int| 0 <= i < n ==> gof(s, #[trigger] keys[i]) < s.ngroups
        && offs[gof(s, keys[i])] <= i < offs[gof(s, keys[i]) + 1]
}

/// Key `k` is among `ok[0..n)`.
pub open spec fn in_prefix(ok: Seq<i64>, n: int, k: i64) -> bool {
    exists|p: int| 0 <= p < n && ok[p] == k
}

/// `(k, c)` is a pair of `ink[0..n)`, `inc[0..n)`.
pub open spec fn from_pair(ink: Seq<i64>, inc: Seq<u32>, n: int, k: i64, c: u32) -> bool {
    exists|i: int| 0 <= i < n && ink[i] == k && inc[i] == c
}

/// Consecutive bounds that never decrease.
pub open spec fn mono(offs: Seq<usize>, ng: int) -> bool {
    &&& offs.len() == ng + 1
    &&& forall|g: int| 0 <= g < ng ==> #[trigger] offs[g] <= offs[g + 1]
}

proof fn lemma_mono(offs: Seq<usize>, ng: int, a: int, b: int)
    requires mono(offs, ng), 0 <= a <= b <= ng,
    ensures offs[a] <= offs[b],
    decreases b - a,
{
    if a < b {
        lemma_mono(offs, ng, a + 1, b);
        assert(offs[a] <= offs[a + 1]);
    }
}

/// A position below `offs[h]` (with `offs[0] == 0`) lies in some slice below `h`.
proof fn lemma_find(offs: Seq<usize>, ng: int, p: int, h: int) -> (g: int)
    requires mono(offs, ng), offs[0] == 0, 0 <= p < offs[h], 0 <= h <= ng,
    ensures 0 <= g < h, offs[g] <= p < offs[g + 1],
    decreases h,
{
    assert(h >= 1);
    if p >= offs[h - 1] {
        h - 1
    } else {
        lemma_find(offs, ng, p, h - 1)
    }
}

/// Pass 2 after `i` pairs: each slice `g` is filled up to `pos[g]`; pair `i2` sits at `wit[i2]` in its slice; every
/// filled position `p` holds pair `src[p]`.
#[verifier::opaque]
pub open spec fn wit_ok(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, wit: Seq<int>, i: int) -> bool {
    &&& wit.len() == i
    &&& forall|i2: int| 0 <= i2 < i ==> {
        let g2 = gof(s, #[trigger] ink[i2]);
        &&& 0 <= g2 < s.ngroups
        &&& of[g2] <= wit[i2] < pos[g2]
        &&& ok[wit[i2]] == ink[i2] && oc[wit[i2]] == inc[i2]
    }
}

#[verifier::opaque]
pub open spec fn src_ok(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, src: Seq<int>, i: int) -> bool {
    &&& forall|p: int| 0 <= p < src.len() && #[trigger] src[p] >= 0 ==> {
        let g2 = gof(s, ok[p]);
        &&& src[p] < i && ok[p] == ink[src[p]] && oc[p] == inc[src[p]]
        &&& 0 <= g2 < s.ngroups && of[g2] <= p < pos[g2]
    }
    &&& forall|g2: int, p: int| #![trigger of[g2], src[p]] 0 <= g2 < s.ngroups && of[g2] <= p < pos[g2] ==> src[p] >= 0
}

/// Writing pair `i` (group `gg`) at `p = pos[gg]`, inside its slice, keeps `wit_ok` and `src_ok`.
proof fn lemma_scatter_step(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, k0: Seq<i64>, c0: Seq<u32>,
    pos0: Seq<usize>, src0: Seq<int>, wit0: Seq<int>, i: int, gg: int, p: int)
    requires
        mono(of, s.ngroups as int), pos0.len() == s.ngroups, 0 <= i < ink.len(), i < inc.len(),
        0 <= gg < s.ngroups, gg == gof(s, ink[i]), p == pos0[gg], p < of[gg + 1], p < k0.len(), p < c0.len(),
        src0.len() == k0.len(),
        forall|g2: int| 0 <= g2 < s.ngroups ==> of[g2] <= #[trigger] pos0[g2] <= of[g2 + 1],
        wit_ok(s, of, ink, inc, k0, c0, pos0, wit0, i),
        src_ok(s, of, ink, inc, k0, c0, pos0, src0, i),
    ensures ({
        let ok = k0.update(p, ink[i]);
        let oc = c0.update(p, inc[i]);
        let pos = pos0.update(gg, (p + 1) as usize);
        &&& wit_ok(s, of, ink, inc, ok, oc, pos, wit0.push(p), i + 1)
        &&& src_ok(s, of, ink, inc, ok, oc, pos, src0.update(p, i), i + 1)
        &&& forall|g2: int| 0 <= g2 < s.ngroups ==> of[g2] <= #[trigger] pos[g2] <= of[g2 + 1]
    }),
{
    reveal(wit_ok);
    reveal(src_ok);
    let ng = s.ngroups as int;
    let ok = k0.update(p, ink[i]);
    let oc = c0.update(p, inc[i]);
    let pos = pos0.update(gg, (p + 1) as usize);
    let wit = wit0.push(p);
    let src = src0.update(p, i);
    assert forall|i2: int| 0 <= i2 < i + 1 implies {
        let g2 = gof(s, #[trigger] ink[i2]);
        &&& 0 <= g2 < ng
        &&& of[g2] <= wit[i2] < pos[g2]
        &&& ok[wit[i2]] == ink[i2] && oc[wit[i2]] == inc[i2]
    } by {
        if i2 < i {
            let g2 = gof(s, ink[i2]);
            assert(of[g2] <= wit0[i2] < pos0[g2]);
            if g2 < gg {
                lemma_mono(of, ng, g2 + 1, gg);
            } else if g2 > gg {
                lemma_mono(of, ng, gg + 1, g2);
            }
            assert(wit0[i2] != p);
        }
    }
    assert forall|q: int| 0 <= q < src.len() && #[trigger] src[q] >= 0 implies {
        let g2 = gof(s, ok[q]);
        &&& src[q] < i + 1 && ok[q] == ink[src[q]] && oc[q] == inc[src[q]]
        &&& 0 <= g2 < ng && of[g2] <= q < pos[g2]
    } by {
        if q != p {
            assert(src0[q] >= 0);
        }
    }
    assert forall|g2: int, q: int| #![trigger of[g2], src[q]] 0 <= g2 < ng && of[g2] <= q < pos[g2] implies src[q] >= 0 by {
        if q != p {
            if g2 == gg { assert(q < pos0[g2]); }
            assert(src0[q] >= 0);
        }
    }
}

/// With every slice full, every position below `n` is filled.
proof fn lemma_all_filled(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, src: Seq<int>, n: int)
    requires
        mono(of, s.ngroups as int), of[0] == 0, of[s.ngroups as int] == n, pos.len() == s.ngroups,
        forall|g: int| 0 <= g < s.ngroups ==> #[trigger] pos[g] == of[g + 1],
        src_ok(s, of, ink, inc, ok, oc, pos, src, n),
    ensures forall|p: int| 0 <= p < n ==> #[trigger] src[p] >= 0,
{
    reveal(src_ok);
    assert forall|p: int| 0 <= p < n implies #[trigger] src[p] >= 0 by {
        let g2 = lemma_find(of, s.ngroups as int, p, s.ngroups as int);
        assert(pos[g2] == of[g2 + 1]);
    }
}

/// The filled positions hold input pairs.
proof fn lemma_filled_pairs(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, src: Seq<int>, n: int)
    requires
        n <= src.len(), forall|p: int| 0 <= p < n ==> #[trigger] src[p] >= 0,
        src_ok(s, of, ink, inc, ok, oc, pos, src, n),
    ensures forall|p: int| 0 <= p < n ==> from_pair(ink, inc, n, #[trigger] ok[p], oc[p]),
{
    reveal(src_ok);
    assert forall|p: int| 0 <= p < n implies from_pair(ink, inc, n, #[trigger] ok[p], oc[p]) by {
        assert(src[p] >= 0);
        assert(ink[src[p]] == ok[p] && inc[src[p]] == oc[p]);
    }
}

/// The filled positions lie in their group's slice.
proof fn lemma_filled_slices(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, src: Seq<int>, n: int)
    requires
        of.len() == s.ngroups + 1, pos.len() == s.ngroups, n <= src.len(),
        forall|g: int| 0 <= g < s.ngroups ==> #[trigger] pos[g] == of[g + 1],
        forall|p: int| 0 <= p < n ==> #[trigger] src[p] >= 0,
        src_ok(s, of, ink, inc, ok, oc, pos, src, n),
    ensures bucketed(s, ok, n, of),
{
    reveal(src_ok);
    assert forall|p: int| 0 <= p < n implies gof(s, #[trigger] ok[p]) < s.ngroups
        && of[gof(s, ok[p])] <= p < of[gof(s, ok[p]) + 1] by {
        assert(src[p] >= 0);
        let g2 = gof(s, ok[p]);
        assert(pos[g2] == of[g2 + 1]);
    }
}

/// The filled positions keep the key bounds of the input.
proof fn lemma_filled_bounds(ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>, n: int, kmin: i64, kmax: i64)
    requires
        forall|i: int| 0 <= i < n ==> kmin <= #[trigger] ink[i] <= kmax,
        forall|p: int| 0 <= p < n ==> from_pair(ink, inc, n, #[trigger] ok[p], oc[p]),
    ensures forall|p: int| 0 <= p < n ==> kmin <= #[trigger] ok[p] <= kmax,
{
    assert forall|p: int| 0 <= p < n implies kmin <= #[trigger] ok[p] <= kmax by {
        assert(from_pair(ink, inc, n, ok[p], oc[p]));
        let i = choose|i: int| 0 <= i < n && ink[i] == ok[p] && inc[i] == oc[p];
        assert(kmin <= ink[i] <= kmax);
    }
}

/// Every input pair is at its witness position, below `n`.
proof fn lemma_filled_complete(s: MapShape, of: Seq<usize>, ink: Seq<i64>, inc: Seq<u32>, ok: Seq<i64>, oc: Seq<u32>,
    pos: Seq<usize>, wit: Seq<int>, n: int)
    requires
        mono(of, s.ngroups as int), of[s.ngroups as int] == n, pos.len() == s.ngroups,
        forall|g: int| 0 <= g < s.ngroups ==> #[trigger] pos[g] == of[g + 1],
        wit_ok(s, of, ink, inc, ok, oc, pos, wit, n),
    ensures forall|i: int| 0 <= i < n ==> in_prefix(ok, n, #[trigger] ink[i]),
{
    reveal(wit_ok);
    assert forall|i: int| 0 <= i < n implies in_prefix(ok, n, #[trigger] ink[i]) by {
        let g2 = gof(s, ink[i]);
        lemma_mono(of, s.ngroups as int, g2 + 1, s.ngroups as int);
        assert(pos[g2] == of[g2 + 1]);
        assert(wit[i] < n);
        assert(ok[wit[i]] == ink[i]);
    }
}

/// The group of a listed key.
#[inline(always)]
fn group_of(s: &MapShape, k: i64) -> (g: u64)
    requires shape_ok(*s), index_spec(*s, k).0,
    ensures g as int == gof(*s, k), g < s.ngroups,
    no_unwind
{
    let (_ok, idx) = index_of(s, k);
    let (g, _l) = split_index(s, idx);
    g
}

/// The slice starts of the groups of `l`'s pairs in `offs` (`false` when a check fails).
fn slice_starts(shape: &MapShape, l: &PairList, offs: &mut Vec<usize>) -> (ok: bool)
    requires
        shape_ok(*shape), l.n <= l.keys@.len(), old(offs)@.len() == shape.ngroups + 1,
        forall|g: int| 0 <= g < old(offs)@.len() ==> #[trigger] old(offs)@[g] == 0,
        forall|i: int| 0 <= i < l.n ==> index_spec(*shape, #[trigger] l.keys@[i]).0,
    ensures final(offs)@.len() == shape.ngroups + 1,
        ok ==> mono(final(offs)@, shape.ngroups as int) && final(offs)@[0] == 0 && final(offs)@[shape.ngroups as int] == l.n,
    no_unwind
{
    let n = l.n;
    let ng = shape.ngroups;
    let mut i: usize = 0;
    while i < n
        invariant
            shape_ok(*shape), n == l.n, n <= l.keys@.len(), ng == shape.ngroups,
            forall|i2: int| 0 <= i2 < l.n ==> index_spec(*shape, #[trigger] l.keys@[i2]).0,
            offs@.len() == ng + 1, offs@[0] == 0, i <= n,
        decreases n - i,
    {
        proof { assert(index_spec(*shape, l.keys@[i as int]).0); }
        let g = group_of(shape, l.keys[i]) as usize;
        let c = offs[g + 1];
        if c < usize::MAX {
            put(offs, g + 1, c + 1);
        }
        i = i + 1;
    }
    let mut g: usize = 0;
    while g < ng
        invariant
            ng == shape.ngroups, offs@.len() == ng + 1, offs@[0] == 0, g <= ng,
            forall|g2: int| 0 <= g2 < g ==> #[trigger] offs@[g2] <= offs@[g2 + 1],
        decreases ng - g,
    {
        let a = offs[g];
        let b = offs[g + 1];
        if b > usize::MAX - a {
            return false;
        }
        put(offs, g + 1, a + b);
        g = g + 1;
    }
    offs[ng] == n
}

/// Pass 2 of the grouping: every pair of `l` at the next free position of its slice (`false` when a check fails);
/// returns the witness positions and the sources of the positions.
fn scatter_pairs(shape: &MapShape, l: &PairList, offs: &Vec<usize>, pos: &mut Vec<usize>, okeys: &mut Vec<i64>,
    ocodes: &mut Vec<u32>) -> (r: (bool, Ghost<Seq<int>>, Ghost<Seq<int>>))
    requires
        shape_ok(*shape), l.n <= l.keys@.len(), l.n <= l.codes@.len(),
        forall|i: int| 0 <= i < l.n ==> index_spec(*shape, #[trigger] l.keys@[i]).0,
        mono(offs@, shape.ngroups as int), offs@[0] == 0, offs@[shape.ngroups as int] == l.n,
        old(pos)@.len() == shape.ngroups, old(okeys)@.len() >= l.n, old(ocodes)@.len() >= l.n,
        forall|g: int| 0 <= g < shape.ngroups ==> #[trigger] old(pos)@[g] == offs@[g],
    ensures
        final(okeys)@.len() == old(okeys)@.len(), final(ocodes)@.len() == old(ocodes)@.len(), final(pos)@.len() == shape.ngroups,
        r.0 ==> wit_ok(*shape, offs@, l.keys@, l.codes@, final(okeys)@, final(ocodes)@, final(pos)@, r.1@, l.n as int),
        r.0 ==> src_ok(*shape, offs@, l.keys@, l.codes@, final(okeys)@, final(ocodes)@, final(pos)@, r.2@, l.n as int),
        r.0 ==> r.2@.len() == final(okeys)@.len(),
    no_unwind
{
    let n = l.n;
    let ng = shape.ngroups;
    let ghost of = offs@;
    let ghost ink = l.keys@;
    let ghost inc = l.codes@;
    let ghost (okl, ocl) = (okeys@.len(), ocodes@.len());
    let ghost mut wit: Seq<int> = Seq::empty();
    let ghost mut src: Seq<int> = Seq::new(okeys@.len(), |p: int| -1int);
    proof {
        reveal(wit_ok);
        reveal(src_ok);
        assert forall|g2: int, q: int| #![trigger of[g2], src[q]] 0 <= g2 < ng && of[g2] <= q < pos@[g2] implies src[q] >= 0 by {
            assert(pos@[g2] == of[g2]);
        }
    }
    let mut i: usize = 0;
    while i < n
        invariant
            shape_ok(*shape), n == l.n, n <= l.keys@.len(), n <= l.codes@.len(), ink == l.keys@, inc == l.codes@,
            ng == shape.ngroups, forall|i2: int| 0 <= i2 < n ==> index_spec(*shape, #[trigger] ink[i2]).0,
            offs@ == of, mono(of, ng as int), of[0] == 0, of[ng as int] == n, i <= n,
            pos@.len() == ng, okeys@.len() == okl, ocodes@.len() == ocl, okl >= n, ocl >= n, src.len() == okeys@.len(),
            okl == old(okeys)@.len(), ocl == old(ocodes)@.len(),
            forall|g2: int| 0 <= g2 < ng ==> of[g2] <= #[trigger] pos@[g2] <= of[g2 + 1],
            wit_ok(*shape, of, ink, inc, okeys@, ocodes@, pos@, wit, i as int),
            src_ok(*shape, of, ink, inc, okeys@, ocodes@, pos@, src, i as int),
        decreases n - i,
    {
        proof { assert(index_spec(*shape, ink[i as int]).0); }
        let k = l.keys[i];
        let c = l.codes[i];
        let gg = group_of(shape, k) as usize;
        let p = pos[gg];
        if p >= offs[gg + 1] {
            return (false, Ghost(wit), Ghost(src));
        }
        proof { lemma_mono(of, ng as int, gg as int + 1, ng as int); }
        let ghost (k0, c0, pos0, src0, wit0) = (okeys@, ocodes@, pos@, src, wit);
        put(okeys, p, k);
        put(ocodes, p, c);
        put(pos, gg, p + 1);
        proof {
            lemma_scatter_step(*shape, of, ink, inc, k0, c0, pos0, src0, wit0, i as int, gg as int, p as int);
            src = src0.update(p as int, i as int);
            wit = wit0.push(p as int);
        }
        i = i + 1;
    }
    (true, Ghost(wit), Ghost(src))
}

/// `pos[g] = offs[g]` for every group.
fn init_pos(offs: &Vec<usize>, pos: &mut Vec<usize>, ng: usize)
    requires offs@.len() == ng + 1, old(pos)@.len() == ng,
    ensures final(pos)@.len() == ng, forall|g: int| 0 <= g < ng ==> #[trigger] final(pos)@[g] == offs@[g],
    no_unwind
{
    let mut g: usize = 0;
    while g < ng
        invariant offs@.len() == ng + 1, pos@.len() == ng, g <= ng, forall|g2: int| 0 <= g2 < g ==> #[trigger] pos@[g2] == offs@[g2],
        decreases ng - g,
    {
        put(pos, g, offs[g]);
        g = g + 1;
    }
}

/// Whether every slice is full (`pos[g] == offs[g + 1]`).
fn slices_full(offs: &Vec<usize>, pos: &Vec<usize>, ng: usize) -> (r: bool)
    requires offs@.len() == ng + 1, pos@.len() == ng,
    ensures r ==> forall|g: int| 0 <= g < ng ==> #[trigger] pos@[g] == offs@[g + 1],
    no_unwind
{
    let mut g: usize = 0;
    while g < ng
        invariant offs@.len() == ng + 1, pos@.len() == ng, g <= ng, forall|g2: int| 0 <= g2 < g ==> #[trigger] pos@[g2] == offs@[g2 + 1],
        decreases ng - g,
    {
        if pos[g] != offs[g + 1] {
            return false;
        }
        g = g + 1;
    }
    true
}

/// One list, grouped by map group into `keys`/`codes` (each of the list's length; the task allocates them, its
/// slice bounds `offs` and its positions `pos`).
pub struct ScatterTask {
    pub shape: MapShape,
    pub lists: Arc<Vec<PairList>>,
    pub t: usize,
    pub cmax: u32,
    pub f: Ghost<spec_fn(i64) -> u32>,
}

pub struct ScatterOut {
    pub list: PairList,
    pub offs: Vec<usize>,
    pub ok: bool,
}

/// `out` holds the pairs of `l`, grouped: every pair of `out` is a pair of `l`, every key of `l` is in `out`.
pub open spec fn scatter_ok(s: MapShape, l: PairList, out: PairList, offs: Seq<usize>) -> bool {
    &&& list_wf(out)
    &&& out.n == l.n
    &&& bucketed(s, out.keys@, out.n as int, offs)
    &&& forall|p: int| 0 <= p < out.n ==> from_pair(l.keys@, l.codes@, l.n as int, #[trigger] out.keys@[p], out.codes@[p])
    &&& forall|i: int| 0 <= i < l.n ==> in_prefix(out.keys@, out.n as int, #[trigger] l.keys@[i])
}

impl WorkerTask for ScatterTask {
    type Output = ScatterOut;

    open spec fn pre(&self) -> bool {
        &&& shape_ok(self.shape)
        &&& lists_ok((*self.lists)@, self.f@, self.cmax)
        &&& forall|k: i64| #[trigger] listed(self.f@, k) ==> index_spec(self.shape, k).0
        &&& self.t < (*self.lists)@.len()
        &&& self.shape.ngroups <= MAX_WORKERS
    }

    open spec fn post(&self, out: ScatterOut) -> bool {
        out.ok ==> scatter_ok(self.shape, (*self.lists)@[self.t as int], out.list, out.offs@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t as u64, self.t as u64)
    }

    fn run(self) -> (out: ScatterOut) {
        hide(lists_ok);
        let ScatterTask { shape, lists, t, cmax, f } = self;
        let ls: &Vec<PairList> = &*lists;
        let ghost lv = ls@;
        let ghost fv = f@;
        let l = &ls[t];
        let n = l.n;
        let ng = shape.ngroups;
        let mut okeys = zeroed_i64(n);
        let mut ocodes = zeroed_u32(n);
        let mut offs: Vec<usize> = vec![0usize; ng + 1];
        let mut pos: Vec<usize> = vec![0usize; ng];
        let ghost ink = l.keys@;
        let ghost inc = l.codes@;
        proof {
            reveal(lists_ok);
            assert(list_wf(lv[t as int]));
            assert forall|i2: int| 0 <= i2 < n implies index_spec(shape, #[trigger] ink[i2]).0 by {
                assert(is_pair(lv, t as int, i2));
                assert(listed(fv, ink[i2]));
            }
        }
        if !slice_starts(&shape, l, &mut offs) {
            return ScatterOut { list: PairList { keys: okeys, codes: ocodes, n: 0, kmin: 0, kmax: 0 }, offs, ok: false };
        }
        init_pos(&offs, &mut pos, ng);
        let (ok, Ghost(wit), Ghost(src)) = scatter_pairs(&shape, l, &offs, &mut pos, &mut okeys, &mut ocodes);
        if !ok || !slices_full(&offs, &pos, ng) {
            return ScatterOut { list: PairList { keys: okeys, codes: ocodes, n: 0, kmin: 0, kmax: 0 }, offs, ok: false };
        }
        proof {
            lemma_all_filled(shape, offs@, ink, inc, okeys@, ocodes@, pos@, src, n as int);
            lemma_filled_pairs(shape, offs@, ink, inc, okeys@, ocodes@, pos@, src, n as int);
            lemma_filled_slices(shape, offs@, ink, inc, okeys@, ocodes@, pos@, src, n as int);
            lemma_filled_bounds(ink, inc, okeys@, ocodes@, n as int, l.kmin, l.kmax);
            lemma_filled_complete(shape, offs@, ink, inc, okeys@, ocodes@, pos@, wit, n as int);
        }
        let out = PairList { keys: okeys, codes: ocodes, n, kmin: l.kmin, kmax: l.kmax };
        proof {
            assert(list_wf(out));
            assert(bucketed(shape, out.keys@, out.n as int, offs@));
            assert(*l == lv[t as int]);
            assert(scatter_ok(shape, lv[t as int], out, offs@));
        }
        ScatterOut { list: out, offs, ok: true }
    }
}

/// The lists grouped by the groups of `shape` (`None` when a list's grouping failed a check).
pub fn bucket_lists(lists: &Arc<Vec<PairList>>, shape: MapShape, cmax: u32, Ghost(f): Ghost<spec_fn(i64) -> u32>,
    dispatch: &mut Dispatch) -> (r: Result<Option<(Vec<PairList>, Vec<Vec<usize>>)>, WorkerFailure>)
    requires
        shape_ok(shape), lists_ok((**lists)@, f, cmax), forall|k: i64| #[trigger] listed(f, k) ==> index_spec(shape, k).0,
        (**lists)@.len() <= MAX_WORKERS, 1 <= (**lists)@.len(), shape.ngroups <= MAX_WORKERS,
    ensures
        r matches Ok(Some((bl, bo))) ==> lists_ok(bl@, f, cmax) && bo@.len() == bl@.len()
            && forall|t: int| 0 <= t < bl@.len() ==> bucketed(shape, (#[trigger] bl@[t]).keys@, bl@[t].n as int, bo@[t]@),
{
    let nl = lists.len();
    let ng = shape.ngroups;
    let ghost lv = (**lists)@;
    let mut tasks: Vec<ScatterTask> = Vec::new();
    let mut t: usize = 0;
    while t < nl
        invariant
            nl == lv.len(), lv == (**lists)@, t <= nl, ng == shape.ngroups, ng <= MAX_WORKERS, shape_ok(shape), lists_ok(lv, f, cmax),
            forall|k: i64| #[trigger] listed(f, k) ==> index_spec(shape, k).0,
            tasks@.len() == t,
            forall|u: int| 0 <= u < t ==> (#[trigger] tasks@[u]).pre() && tasks@[u].t == u && tasks@[u].shape == shape
                && (*tasks@[u].lists)@ == lv && tasks@[u].f@ == f && tasks@[u].cmax == cmax,
        decreases nl - t,
    {
        let task = ScatterTask { shape, lists: lists.clone(), t, cmax, f: Ghost(f) };
        proof {
            assert(task.pre());
            assert((*task.lists)@ == lv);
        }
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => return Err(e),
    };
    let ghost ov = outs@;
    let mut outs = outs;
    let mut bl: Vec<PairList> = Vec::new();
    let mut bo: Vec<Vec<usize>> = Vec::new();
    let mut u: usize = 0;
    while u < nl
        invariant
            u <= nl, nl == lv.len(), ov.len() == nl, tv.len() == nl, outs@ == ov.subrange(u as int, nl as int),
            forall|w: int| 0 <= w < nl ==> #[trigger] tv[w].post(ov[w]),
            forall|w: int| 0 <= w < nl ==> (#[trigger] tv[w]).t == w && tv[w].shape == shape && (*tv[w].lists)@ == lv,
            bl@.len() == u, bo@.len() == u,
            forall|w: int| 0 <= w < u ==> scatter_ok(shape, lv[w], #[trigger] bl@[w], bo@[w]@),
        decreases nl - u,
    {
        let o = outs.remove(0);
        proof {
            assert(o == ov[u as int]);
            assert(outs@ =~= ov.subrange(u as int + 1, nl as int));
            assert(tv[u as int].post(ov[u as int]));
        }
        if !o.ok {
            return Ok(None);
        }
        proof {
            let tk = tv[u as int];
            assert(tk.t == u && (*tk.lists)@ == lv && tk.shape == shape);
            assert(scatter_ok(tk.shape, (*tk.lists)@[tk.t as int], o.list, o.offs@));
            assert(scatter_ok(shape, lv[u as int], o.list, o.offs@));
        }
        let ScatterOut { list, offs, ok: _ } = o;
        let ghost (bl0, bo0) = (bl@, bo@);
        bl.push(list);
        bo.push(offs);
        proof {
            assert forall|w: int| 0 <= w < u + 1 implies scatter_ok(shape, lv[w], #[trigger] bl@[w], bo@[w]@) by {
                if w < u { assert(bl@[w] == bl0[w] && bo@[w] == bo0[w]); }
            }
        }
        u = u + 1;
    }
    proof {
        let blv = bl@;
        assert forall|t2: int| 0 <= t2 < blv.len() implies list_wf(#[trigger] blv[t2]) by {
            assert(scatter_ok(shape, lv[t2], blv[t2], bo@[t2]@));
        }
        assert forall|t2: int, i: int| 0 <= t2 < blv.len() && 0 <= i < blv[t2].n implies
            listed(f, #[trigger] blv[t2].keys@[i]) && f(blv[t2].keys@[i]) == blv[t2].codes@[i] by {
            assert(scatter_ok(shape, lv[t2], blv[t2], bo@[t2]@));
            assert(from_pair(lv[t2].keys@, lv[t2].codes@, lv[t2].n as int, blv[t2].keys@[i], blv[t2].codes@[i]));
            let j = choose|j: int| 0 <= j < lv[t2].n && lv[t2].keys@[j] == blv[t2].keys@[i]
                && lv[t2].codes@[j] == blv[t2].codes@[i];
            assert(is_pair(lv, t2, j));
        }
        assert forall|k: i64| #[trigger] listed(f, k) implies f(k) <= cmax
            && exists|t2: int, i: int| 0 <= t2 < blv.len() && 0 <= i < blv[t2].n && #[trigger] blv[t2].keys@[i] == k by {
            let (t2, j) = choose|t2: int, j: int| 0 <= t2 < lv.len() && 0 <= j < lv[t2].n && #[trigger] lv[t2].keys@[j] == k;
            assert(scatter_ok(shape, lv[t2], blv[t2], bo@[t2]@));
            assert(in_prefix(blv[t2].keys@, blv[t2].n as int, lv[t2].keys@[j]));
            let p = choose|p: int| 0 <= p < blv[t2].n && blv[t2].keys@[p] == lv[t2].keys@[j];
            assert(blv[t2].keys@[p] == k);
        }
        assert forall|t2: int| 0 <= t2 < blv.len() implies bucketed(shape, (#[trigger] blv[t2]).keys@, blv[t2].n as int, bo@[t2]@) by {
            assert(scatter_ok(shape, lv[t2], blv[t2], bo@[t2]@));
        }
    }
    Ok(Some((bl, bo)))
}

} // verus!
