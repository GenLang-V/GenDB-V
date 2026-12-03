//! The parallel build of the key map (`build_keymap`): one `BuildTask` per partition (`keymap::hpart`). A task reads
//! its partition's bucket of every part task (shared read-only), keeps those keys with their codes, sets their bits in
//! its filter segment and puts them in its table, sized from its own key count (at least twice the keys, a power of
//! two, home slot from the hash bits below the partition bits). The calling thread joins the segments
//! (`keymap::assemble`).
use vstd::prelude::*;
use vstd::arithmetic::power2::pow2;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::parts::{PartOut, prange_ok};
use crate::agent::common::bits::*;
use crate::agent::keymap::*;
use crate::agent::common::key_tags::*;

verus! {

/// Some entry of `keys` is `x`.
pub open spec fn has(keys: Seq<i64>, x: i64) -> bool {
    exists|j: int| 0 <= j < keys.len() && #[trigger] keys[j] == x
}

/// The keys of partition `p` from the buckets, each with its code: every key of bucket `p` of the tasks before `t`
/// (and, in task `t`, before entry `i`) is kept.
pub open spec fn kept_ok(keys: Seq<i64>, codes: Seq<u8>, outs: Seq<PartOut>, lp: u64, p: int, t: int, i: int,
    sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& keys.len() == codes.len()
    &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] codes[j] == code(sv, ps, keys[j]) && codes[j] != 0u8
        && hpart(lp, keys[j]) == p
    &&& forall|u: int, v: int| 0 <= u < outs.len() && 0 <= v < outs[u].bk@[p]@.len() && (u < t || (u == t && v < i))
        ==> has(keys, #[trigger] outs[u].bk@[p]@[v])
}

/// The keys of partition `p` listed by the part tasks, with their codes.
fn collect(outs: &Vec<PartOut>, p: usize, Ghost(lp): Ghost<u64>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Vec<i64>, Vec<u8>))
    requires lists_ok(outs@, lp, sv, ps), p < nparts(lp),
    ensures kept_ok(r.0@, r.1@, outs@, lp, p as int, outs@.len() as int, 0, sv, ps),
{
    let mut keys: Vec<i64> = Vec::new();
    let mut codes: Vec<u8> = Vec::new();
    let nt = outs.len();
    let mut t: usize = 0;
    while t < nt
        invariant
            lists_ok(outs@, lp, sv, ps), p < nparts(lp), nt == outs@.len(), t <= nt,
            kept_ok(keys@, codes@, outs@, lp, p as int, t as int, 0, sv, ps),
        decreases nt - t,
    {
        let o = &outs[t];
        proof {
            assert(o.bk@.len() == nparts(lp) && o.bc@.len() == nparts(lp));
            assert(o.bk@[p as int]@.len() == o.bc@[p as int]@.len());
        }
        let b = &o.bk[p];
        let bcodes = &o.bc[p];
        let n = b.len();
        let mut i: usize = 0;
        while i < n
            invariant
                lists_ok(outs@, lp, sv, ps), p < nparts(lp), nt == outs@.len(), t < nt, *o == outs@[t as int],
                *b == o.bk@[p as int], *bcodes == o.bc@[p as int], n == b@.len(), bcodes@.len() == n, i <= n,
                kept_ok(keys@, codes@, outs@, lp, p as int, t as int, i as int, sv, ps),
            decreases n - i,
        {
            let x = b[i];
            let ghost k0 = keys@;
            let ghost c0 = codes@;
            keys.push(x);
            codes.push(bcodes[i]);
            proof {
                assert(outs@[t as int].bk@[p as int]@[i as int] == x);
                assert forall|j: int| 0 <= j < keys@.len() implies #[trigger] codes@[j] == code(sv, ps, keys@[j])
                    && codes@[j] != 0u8 && hpart(lp, keys@[j]) == p by {
                    if j < k0.len() { assert(codes@[j] == c0[j] && keys@[j] == k0[j]); }
                }
                assert forall|u: int, v: int| 0 <= u < outs@.len() && 0 <= v < outs@[u].bk@[p as int]@.len()
                    && (u < t || (u == t && v < i + 1)) implies has(keys@, #[trigger] outs@[u].bk@[p as int]@[v]) by {
                    if u < t || v < i {
                        let j = choose|j: int| 0 <= j < k0.len() && #[trigger] k0[j] == outs@[u].bk@[p as int]@[v];
                        assert(keys@[j] == k0[j]);
                    } else {
                        assert(keys@[k0.len() as int] == x);
                    }
                }
            }
            i = i + 1;
        }
        t = t + 1;
    }
    (keys, codes)
}

/// The table of the kept keys: `m` home slots (a power of two at least twice the keys, from 16 to `2^30`; home from
/// the hash bits just below the `lp` partition bits) and as many more slots as keys.
fn build_table(keys: &Vec<i64>, codes: &Vec<u8>, lp: u64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (s: Sub)
    requires
        lp <= 6, keys@.len() == codes@.len(), keys@.len() < 0x8000_0000,
        forall|j: int| 0 <= j < keys@.len() ==> #[trigger] codes@[j] == code(sv, ps, keys@[j]) && codes@[j] != 0u8,
    ensures
        s.small, s.mm as int == s.m - 1 && 1 <= s.m <= 0x4000_0000 && s.sh < 64,
        s.n == s.slots@.len(),
        tags_wf(s.slots@, s.m as int, s.cap as int, thome(s.sh, s.mm)),
        forall|i: int| 0 <= i < s.slots@.len() && occ(s.slots@, i) ==> #[trigger] s.slots@[i].1 == code(sv, ps, s.slots@[i].0),
        forall|j: int| 0 <= j < keys@.len() ==> tags_key(s.slots@, #[trigger] keys@[j]),
{
    let n = keys.len();
    let mut m: usize = 16;
    let mut lm: u64 = 4;
    while m / 2 < n && m < 0x2000_0000 && lm < 29
        invariant 16 <= m <= 0x4000_0000, 4 <= lm <= 29,
        decreases 0x4000_0000 - m,
    {
        m = m * 2;
        lm = lm + 1;
    }
    let sh = 64 - lp - lm;
    let mm = (m - 1) as u64;
    let ghost home = thome(sh, mm);
    proof {
        lemma_thome(sh, mm);
        assert forall|x: i64| 0 <= #[trigger] home(x) < m by {}
    }
    let mut slots = tags_new(m, n, Ghost(home));
    proof {
        lemma_count_none(slots@, 0, slots@.len() as int);
    }
    let mut j: usize = 0;
    while j < n
        invariant
            n == keys@.len(), keys@.len() == codes@.len(), j <= n,
            forall|j: int| 0 <= j < keys@.len() ==> #[trigger] codes@[j] == code(sv, ps, keys@[j]) && codes@[j] != 0u8,
            1 <= m <= 0x4000_0000, mm as int == m - 1, home == thome(sh, mm), sh < 64,
            tags_wf(slots@, m as int, n as int, home),
            occ_count(slots@, 0, slots@.len() as int) == j,
            forall|i: int| 0 <= i < slots@.len() && occ(slots@, i) ==> #[trigger] slots@[i].1 == code(sv, ps, slots@[i].0),
            forall|i: int| 0 <= i < j ==> tags_key(slots@, #[trigger] keys@[i]),
        decreases n - j,
    {
        let ghost s0 = slots@;
        let key = keys[j];
        let tag = codes[j];
        table_add(&mut slots, key, tag, sh, mm, Ghost(m as int), Ghost(n as int), Ghost(sv), Ghost(ps));
        proof {
            assert forall|i: int| 0 <= i < j + 1 implies tags_key(slots@, #[trigger] keys@[i]) by {
                if i < j {
                    assert(tags_key(s0, keys@[i]));
                }
            }
        }
        j = j + 1;
    }
    let ns = slots.len();
    Sub { small: true, slots, n: ns, m, mm, sh, cap: n, keys: Vec::new(), codes: Vec::new() }
}

/// One build task: partition `p` of `2^lp`, from the part tasks' lists.
pub struct BuildTask {
    pub outs: Arc<Vec<PartOut>>,
    pub p: usize,
    pub lp: u64,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for BuildTask {
    type Output = BuildOut;

    open spec fn pre(&self) -> bool {
        &&& lists_ok(self.outs@, self.lp, self.sv@, self.ps@)
        &&& self.lp <= 6
        &&& self.p < nparts(self.lp)
    }

    open spec fn post(&self, out: BuildOut) -> bool {
        &&& seg_ok(out.seg@, self.lp, self.p as int, self.sv@, self.ps@)
        &&& sub_ok(out.sub, self.lp, self.p as int, self.sv@, self.ps@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: BuildOut) {
        let BuildTask { outs, p, lp, sv, ps } = self;
        let ghost sv = sv@;
        let ghost ps = ps@;
        let c = 16 - lp;
        let (keys, codes) = collect(&*outs, p, Ghost(lp), Ghost(sv), Ghost(ps));
        proof { lemma_seg(lp); }
        proof {
            vstd::bits::lemma_u64_pow2_no_overflow(c as nat);
            assert(1 * pow2(c as nat) == pow2(c as nat));
            vstd::bits::lemma_u64_shl_is_mul(1u64, c);
        }
        let sl: usize = (1u64 << c) as usize;
        proof { assert(sl as int == seg_len(lp)); }
        let mut seg: Vec<u64> = vec![0u64; sl];
        let n = keys.len();
        let mut j: usize = 0;
        while j < n
            invariant
                lp <= 6, c == 16 - lp, n == keys@.len(), j <= n, seg@.len() == seg_len(lp),
                forall|i: int| 0 <= i < j ==> seghit(seg@, lp, #[trigger] keys@[i]),
            decreases n - j,
        {
            let ghost s0 = seg@;
            seg_add(&mut seg, keys[j], c, Ghost(lp));
            proof {
                assert forall|i: int| 0 <= i < j + 1 implies seghit(seg@, lp, #[trigger] keys@[i]) by {
                    if i < j { assert(seghit(s0, lp, keys@[i])); }
                }
            }
            j = j + 1;
        }
        proof {
            let o = outs@;
            assert forall|x: i64| #[trigger] qkey(sv, ps, x) && hpart(lp, x) == p implies
                seghit(seg@, lp, x) && has(keys@, x) by {
                let (t, i) = choose|t: int, i: int| 0 <= t < o.len() && 0 <= i < o[t].bk@[hpart(lp, x)]@.len()
                    && #[trigger] o[t].bk@[hpart(lp, x)]@[i] == x;
                assert(has(keys@, o[t].bk@[p as int]@[i]));
                let jj = choose|jj: int| 0 <= jj < keys@.len() && #[trigger] keys@[jj] == x;
                assert(seghit(seg@, lp, keys@[jj]));
            }
        }
        if n < 0x8000_0000 {
            let sub = build_table(&keys, &codes, lp, Ghost(sv), Ghost(ps));
            proof {
                assert forall|x: i64| #[trigger] qkey(sv, ps, x) && hpart(lp, x) == p implies tags_key(sub.slots@, x) by {
                    let jj = choose|jj: int| 0 <= jj < keys@.len() && #[trigger] keys@[jj] == x;
                    assert(tags_key(sub.slots@, keys@[jj]));
                }
            }
            BuildOut { seg, sub }
        } else {
            let sub = Sub { small: false, slots: Vec::new(), n: 0, m: 1, mm: 0, sh: 0, cap: 0, keys, codes };
            BuildOut { seg, sub }
        }
    }
}

/// The key map of the part pass's lists, built by `2^lp` tasks.
pub fn build_keymap(outs: Vec<PartOut>, lp: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(KeyMap, Arc<Vec<PartOut>>), WorkerFailure>)
    requires lists_ok(outs@, lp, sv, ps), lp <= 6,
    ensures r matches Ok((km, _)) ==> keymap_ok(km, sv, ps),
{
    proof { lemma_seg(lp); }
    proof {
        vstd::bits::lemma_u64_pow2_no_overflow(lp as nat);
        assert(1 * pow2(lp as nat) == pow2(lp as nat));
        vstd::bits::lemma_u64_shl_is_mul(1u64, lp);
    }
    let np: usize = (1u64 << lp) as usize;
    proof { assert(np as int == nparts(lp)); }
    let shared = Arc::new(outs);
    let mut tasks: Vec<BuildTask> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            lists_ok(shared@, lp, sv, ps), lp <= 6, np as int == nparts(lp), p <= np, tasks@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] tasks@[q]).pre() && tasks@[q].p == q && tasks@[q].lp == lp
                && tasks@[q].sv@ == sv && tasks@[q].ps@ == ps,
        decreases np - p,
    {
        tasks.push(BuildTask { outs: shared.clone(), p, lp, sv: Ghost(sv), ps: Ghost(ps) });
        p = p + 1;
    }
    let ghost tasks0 = tasks@;
    let parts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|q: int| 0 <= q < parts@.len() implies seg_ok((#[trigger] parts@[q]).seg@, lp, q, sv, ps)
            && sub_ok(parts@[q].sub, lp, q, sv, ps) by {
            assert(tasks0[q].post(parts@[q]));
        }
    }
    Ok((assemble(parts, lp, Ghost(sv), Ghost(ps)), shared))
}

// ------------------------------------------------------------------------------------------------ the dense map

/// Every listed key lies in `lo ..= hi`.
pub open spec fn keys_in(outs: Seq<PartOut>, lo: i64, hi: i64) -> bool {
    forall|t: int, p: int, i: int| 0 <= t < outs.len() && 0 <= p < outs[t].bk@.len() && 0 <= i < outs[t].bk@[p]@.len()
        ==> lo <= #[trigger] outs[t].bk@[p]@[i] <= hi
}

/// The least and the greatest of the tasks' key bounds: every listed key lies between them.
pub fn key_bounds(outs: &Vec<PartOut>, Ghost(lp): Ghost<u64>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: (i64, i64))
    requires lists_ok(outs@, lp, sv, ps),
    ensures keys_in(outs@, r.0, r.1),
{
    let mut lo = i64::MAX;
    let mut hi = i64::MIN;
    let n = outs.len();
    let mut t: usize = 0;
    while t < n
        invariant
            lists_ok(outs@, lp, sv, ps), n == outs@.len(), t <= n,
            keys_in(outs@.take(t as int), lo, hi),
        decreases n - t,
    {
        let ghost (l0, h0) = (lo, hi);
        let o = &outs[t];
        if o.kl < lo {
            lo = o.kl;
        }
        if o.kh > hi {
            hi = o.kh;
        }
        proof {
            assert(prange_ok(outs@[t as int].bk@, o.kl, o.kh));
            let s1 = outs@.take(t + 1);
            assert forall|u: int, p: int, i: int| 0 <= u < s1.len() && 0 <= p < s1[u].bk@.len() && 0 <= i < s1[u].bk@[p]@.len()
                implies lo <= #[trigger] s1[u].bk@[p]@[i] <= hi by {
                if u < t {
                    assert(s1[u] == outs@.take(t as int)[u]);
                } else {
                    assert(s1[u] == outs@[t as int]);
                }
            }
        }
        t = t + 1;
    }
    proof { assert(outs@.take(n as int) =~= outs@); }
    (lo, hi)
}

/// Entry `(u, q, v)` (task, partition, index) comes before `(t, p, i)` in the fill order.
pub open spec fn before(u: int, q: int, v: int, t: int, p: int, i: int) -> bool {
    u < t || (u == t && (q < p || (q == p && v < i)))
}

/// The fill of chunk `j` so far: every entry is 0 or the code of its key (with its bit), and every listed key of the
/// chunk before `(t, p, i)` has its code.
pub open spec fn fill_ok(dc: Seq<u8>, bm: Seq<u64>, outs: Seq<PartOut>, dmin: i64, dmax: i64, dsh: u64, j: int,
    t: int, p: int, i: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& dc.len() == dl(dsh) && bm.len() * 64 == dl(dsh)
    &&& forall|e: int| 0 <= e < dc.len() ==> #[trigger] dc[e] == 0u8
        || (dkey(dmin, dsh, j, e) <= dmax && dc[e] == code(sv, ps, dkey(dmin, dsh, j, e) as i64) && word_bit(bm, e))
    &&& forall|u: int, q: int, v: int| 0 <= u < outs.len() && 0 <= q < outs[u].bk@.len() && 0 <= v < outs[u].bk@[q]@.len()
        && before(u, q, v, t, p, i) && (outs[u].bk@[q]@[v] - dmin) / dl(dsh) == j ==>
        dc[(#[trigger] outs[u].bk@[q]@[v] - dmin) % dl(dsh)] == code(sv, ps, outs[u].bk@[q]@[v])
}

/// One fill task: chunk `j` (keys `dmin + j 2^dsh ..`) of the dense map, from every bucket of every part task.
pub struct DenseTask {
    pub outs: Arc<Vec<PartOut>>,
    pub j: usize,
    pub dmin: i64,
    pub dmax: i64,
    pub dsh: u64,
    pub lp: u64,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// Puts key `x` (code `cd`) into entry `e` of a chunk.
fn fill_put(dc: &mut Vec<u8>, bm: &mut Vec<u64>, e: usize, cd: u8)
    requires e < old(dc)@.len(), old(bm)@.len() * 64 == old(dc)@.len(),
    ensures
        final(dc)@ == old(dc)@.update(e as int, cd), final(bm)@.len() == old(bm)@.len(),
        word_bit(final(bm)@, e as int),
        forall|f: int| #[trigger] word_bit(old(bm)@, f) ==> word_bit(final(bm)@, f),
{
    dc.set(e, cd);
    let w = e >> 6usize;
    let b = (e & 63usize) as u64;
    proof {
        assert(e >> 6usize == e / 64) by (bit_vector);
        assert(e & 63usize == e % 64) by (bit_vector);
        assert(w < bm@.len()) by (nonlinear_arith) requires w == e / 64, e < bm@.len() * 64;
    }
    let ghost b0 = bm@;
    let v = bm[w] | (1u64 << b);
    bm.set(w, v);
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(v, u) == (u == b || bit(b0[w as int], u)) by {
            lemma_bit_or_set(b0[w as int], b, u);
        }
        assert forall|f: int| #[trigger] word_bit(b0, f) implies word_bit(bm@, f) by {
            if f / 64 == w as int {
                assert(bit(v, (f % 64) as u64));
            }
        }
    }
}

impl WorkerTask for DenseTask {
    type Output = DenseOut;

    open spec fn pre(&self) -> bool {
        &&& lists_ok(self.outs@, self.lp, self.sv@, self.ps@)
        &&& keys_in(self.outs@, self.dmin, self.dmax)
        &&& self.dmin <= self.dmax && self.dmax - self.dmin < 0x800_0000
        &&& 6 <= self.dsh <= 27
    }

    open spec fn post(&self, out: DenseOut) -> bool {
        &&& chunk_ok(out, self.dmin, self.dmax, self.dsh, self.j as int, self.sv@, self.ps@)
        &&& chunk_full(out, self.dmin, self.dsh, self.j as int, self.sv@, self.ps@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.j as u64, self.j as u64)
    }

    fn run(self) -> (out: DenseOut) {
        let DenseTask { outs, j, dmin, dmax, dsh, lp, sv, ps } = self;
        let ghost sv = sv@;
        let ghost ps = ps@;
        let ghost d = dl(dsh) as int;
        proof {
            vstd::bits::lemma_u64_pow2_no_overflow(dsh as nat);
            vstd::bits::lemma_u64_shl_is_mul(1u64, dsh);
            vstd::arithmetic::power2::lemma_pow2_pos(dsh as nat);
            vstd::arithmetic::power2::lemma_pow2_adds(6, (dsh - 6) as nat);
            vstd::arithmetic::power2::lemma2_to64();
            assert(pow2(6) == 64);
            assert(d == 64 * pow2((dsh - 6) as nat));
            assert(1 * pow2(dsh as nat) == pow2(dsh as nat));
            assert((1u64 << dsh) as int == d);
        }
        let len: usize = (1u64 << dsh) as usize;
        let dmask: u64 = (1u64 << dsh) - 1;
        let mut dc: Vec<u8> = vec![0u8; len];
        let mut bm: Vec<u64> = vec![0u64; len / 64];
        proof {
            assert(len as int == d);
            assert(bm@.len() * 64 == d) by (nonlinear_arith) requires bm@.len() == len / 64, len as int == d,
                d == 64 * pow2((dsh - 6) as nat);
        }
        let o = &*outs;
        let nt = o.len();
        let mut t: usize = 0;
        while t < nt
            invariant
                lists_ok(o@, lp, sv, ps), keys_in(o@, dmin, dmax), dmin <= dmax, dmax - dmin < 0x800_0000,
                6 <= dsh <= 27, d == dl(dsh), d > 0, dmask as int == d - 1, nt == o@.len(), t <= nt,
                fill_ok(dc@, bm@, o@, dmin, dmax, dsh, j as int, t as int, 0, 0, sv, ps),
            decreases nt - t,
        {
            let ot = &o[t];
            let np = ot.bk.len();
            proof { assert(ot.bc@.len() == np); }
            let mut p: usize = 0;
            while p < np
                invariant
                    lists_ok(o@, lp, sv, ps), keys_in(o@, dmin, dmax), dmin <= dmax,
                    dmax - dmin < 0x800_0000,
                    6 <= dsh <= 27, d == dl(dsh), d > 0, dmask as int == d - 1, nt == o@.len(), t < nt,
                    *ot == o@[t as int], np == ot.bk@.len(), np == ot.bc@.len(), p <= np,
                    fill_ok(dc@, bm@, o@, dmin, dmax, dsh, j as int, t as int, p as int, 0, sv, ps),
                decreases np - p,
            {
                let b = &ot.bk[p];
                let bcs = &ot.bc[p];
                let n = b.len();
                proof { assert(bcs@.len() == n); }
                let mut i: usize = 0;
                while i < n
                    invariant
                        lists_ok(o@, lp, sv, ps), keys_in(o@, dmin, dmax), dmin <= dmax,
                        dmax - dmin < 0x800_0000,
                        6 <= dsh <= 27, d == dl(dsh), d > 0, dmask as int == d - 1, nt == o@.len(), t < nt,
                        *ot == o@[t as int], np == ot.bk@.len(), p < np, *b == ot.bk@[p as int], *bcs == ot.bc@[p as int],
                        n == b@.len(), bcs@.len() == n, i <= n,
                        fill_ok(dc@, bm@, o@, dmin, dmax, dsh, j as int, t as int, p as int, i as int, sv, ps),
                    decreases n - i,
                {
                    let x = b[i];
                    proof {
                        assert(o@[t as int].bk@[p as int]@[i as int] == x);
                        assert(dmin <= x <= dmax);
                    }
                    let off = (x - dmin) as u64;
                    let cj = off >> dsh;
                    proof {
                        lemma_dsplit(off, dsh, dmask);
                        vstd::arithmetic::div_mod::lemma_mod_pos_bound(off as int, d);
                        lemma_shr_and_le(off, dsh, dmask);
                    }
                    let e = (off & dmask) as usize;
                    let ghost dc0 = dc@;
                    let ghost bm0 = bm@;
                    if cj == j as u64 {
                        let cd = bcs[i];
                        proof {
                            assert(cd == code(sv, ps, x) && cd != 0u8);
                            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(off as int, d);
                            assert(dkey(dmin, dsh, j as int, e as int) == x) by (nonlinear_arith)
                                requires off as int == x - dmin, j as int == off as int / d, e as int == off as int % d,
                                    off as int == d * (off as int / d) + off as int % d,
                                    dkey(dmin, dsh, j as int, e as int) == dmin + j * d + e;
                        }
                        fill_put(&mut dc, &mut bm, e, cd);
                        proof {
                            assert forall|f: int| 0 <= f < dc@.len() implies #[trigger] dc@[f] == 0u8
                                || (dkey(dmin, dsh, j as int, f) <= dmax && dc@[f] == code(sv, ps, dkey(dmin, dsh, j as int, f) as i64)
                                    && word_bit(bm@, f)) by {
                                if f != e as int {
                                    assert(dc@[f] == dc0[f]);
                                    if dc0[f] != 0u8 { assert(word_bit(bm0, f)); }
                                }
                            }
                        }
                    }
                    proof {
                        let oo = o@;
                        assert forall|u: int, q: int, v: int| 0 <= u < oo.len() && 0 <= q < oo[u].bk@.len()
                            && 0 <= v < oo[u].bk@[q]@.len() && before(u, q, v, t as int, p as int, i + 1)
                            && (oo[u].bk@[q]@[v] - dmin) / d == j as int implies
                            dc@[(#[trigger] oo[u].bk@[q]@[v] - dmin) % d] == code(sv, ps, oo[u].bk@[q]@[v]) by {
                            let y = oo[u].bk@[q]@[v];
                            if before(u, q, v, t as int, p as int, i as int) {
                                assert(dc0[(y - dmin) % d] == code(sv, ps, y));
                                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y - dmin, d);
                                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x - dmin, d);
                                if cj == j as u64 && (y - dmin) % d == e as int {
                                    assert(y == x) by (nonlinear_arith)
                                        requires (y - dmin) % d == (x - dmin) % d, (y - dmin) / d == (x - dmin) / d,
                                            d > 0, y - dmin == d * ((y - dmin) / d) + (y - dmin) % d,
                                            x - dmin == d * ((x - dmin) / d) + (x - dmin) % d;
                                }
                                if !(cj == j as u64 && (y - dmin) % d == e as int) {
                                    if cj == j as u64 { assert(dc@[(y - dmin) % d] == dc0[(y - dmin) % d]); }
                                }
                            } else {
                                assert(u == t && q == p && v == i);
                                assert(y == x);
                            }
                        }
                    }
                    i = i + 1;
                }
                proof {
                    let oo = o@;
                    assert forall|u: int, q: int, v: int| 0 <= u < oo.len() && 0 <= q < oo[u].bk@.len()
                        && 0 <= v < oo[u].bk@[q]@.len() && before(u, q, v, t as int, p + 1, 0)
                        && (oo[u].bk@[q]@[v] - dmin) / d == j as int implies
                        dc@[(#[trigger] oo[u].bk@[q]@[v] - dmin) % d] == code(sv, ps, oo[u].bk@[q]@[v]) by {
                        if !before(u, q, v, t as int, p as int, n as int) {
                            assert(u == t && q == p);
                            assert(v < oo[t as int].bk@[p as int]@.len());
                        }
                    }
                }
                p = p + 1;
            }
            proof {
                let oo = o@;
                assert forall|u: int, q: int, v: int| 0 <= u < oo.len() && 0 <= q < oo[u].bk@.len()
                    && 0 <= v < oo[u].bk@[q]@.len() && before(u, q, v, t + 1, 0, 0)
                    && (oo[u].bk@[q]@[v] - dmin) / d == j as int implies
                    dc@[(#[trigger] oo[u].bk@[q]@[v] - dmin) % d] == code(sv, ps, oo[u].bk@[q]@[v]) by {
                    if !before(u, q, v, t as int, np as int, 0) {
                        assert(u == t);
                        assert(q < np);
                    }
                }
            }
            t = t + 1;
        }
        let out = DenseOut { bm, dc };
        proof {
            let oo = o@;
            assert forall|x: i64| #[trigger] qkey(sv, ps, x) && dmin <= x && (x - dmin) / d == j as int implies
                out.dc@[(x - dmin) % d] == code(sv, ps, x) && word_bit(out.bm@, (x - dmin) % d) by {
                let (u, v) = choose|u: int, v: int| 0 <= u < oo.len() && 0 <= v < oo[u].bk@[hpart(lp, x)]@.len()
                    && #[trigger] oo[u].bk@[hpart(lp, x)]@[v] == x;
                lemma_split_word(lp, x);
                assert(oo[u].bk@.len() == nparts(lp));
                assert(before(u, hpart(lp, x), v, nt as int, 0, 0));
                assert(out.dc@[(x - dmin) % d] == code(sv, ps, x));
                lemma_code3(kbit(sv, ps, 0, x as int), kbit(sv, ps, 1, x as int), kbit(sv, ps, 2, x as int));
                vstd::arithmetic::div_mod::lemma_mod_pos_bound(x - dmin, d);
            }
            assert forall|e: int| 0 <= e < out.dc@.len() implies #[trigger] out.dc@[e] == 0u8
                || (dkey(dmin, dsh, j as int, e) <= dmax && out.dc@[e] == code(sv, ps, dkey(dmin, dsh, j as int, e) as i64)) by {}
        }
        out
    }
}

/// Keys per dense chunk at least (`2^16`).
pub const DENSE_MIN_BITS: u64 = 16;

/// The dense key map of the keys `dmin ..= dmax` (every listed key among them): at most about one chunk per worker
/// (chunks of at least `2^DENSE_MIN_BITS` keys), filled in parallel, each fill task reading every bucket.
pub fn build_dense(outs: Vec<PartOut>, lp: u64, dmin: i64, dmax: i64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(KeyMap, Arc<Vec<PartOut>>), WorkerFailure>)
    requires
        lists_ok(outs@, lp, sv, ps), keys_in(outs@, dmin, dmax), lp <= 6,
        dmin <= dmax, dmax - dmin < 0x800_0000, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok((km, _)) ==> keymap_ok(km, sv, ps),
{
    let span = (dmax - dmin) as u64;
    let mut dsh: u64 = DENSE_MIN_BITS;
    while dsh < 27 && (span >> dsh) >= workers as u64
        invariant 16 <= dsh <= 27,
        decreases 27 - dsh,
    {
        dsh = dsh + 1;
    }
    proof {
        vstd::bits::lemma_u64_pow2_no_overflow(dsh as nat);
        vstd::bits::lemma_u64_shl_is_mul(1u64, dsh);
        vstd::arithmetic::power2::lemma_pow2_pos(dsh as nat);
        vstd::bits::lemma_u64_shr_is_div(span, dsh);
        lemma_shr_and_le(span, dsh, 0);
        assert(1 * pow2(dsh as nat) == pow2(dsh as nat));
    }
    let dmask: u64 = (1u64 << dsh) - 1;
    let nch = (span >> dsh) as usize + 1;
    let shared = Arc::new(outs);
    let mut tasks: Vec<DenseTask> = Vec::new();
    let mut j: usize = 0;
    while j < nch
        invariant
            lists_ok(shared@, lp, sv, ps), keys_in(shared@, dmin, dmax), dmin <= dmax,
            dmax - dmin < 0x800_0000, 16 <= dsh <= 27, j <= nch, tasks@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] tasks@[q]).pre() && tasks@[q].j == q && tasks@[q].dsh == dsh
                && tasks@[q].dmin == dmin && tasks@[q].dmax == dmax && tasks@[q].sv@ == sv && tasks@[q].ps@ == ps,
        decreases nch - j,
    {
        tasks.push(DenseTask { outs: shared.clone(), j, dmin, dmax, dsh, lp, sv: Ghost(sv), ps: Ghost(ps) });
        j = j + 1;
    }
    let ghost tasks0 = tasks@;
    let dch = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let km = KeyMap { cb: Vec::new(), lp, c: 16 - lp, parts: Vec::new(), code_first: true, dense: true, dmin, dmax,
        dsh, dmask, dch };
    proof {
        assert forall|q: int| 0 <= q < km.dch@.len() implies chunk_ok(#[trigger] km.dch@[q], dmin, dmax, dsh, q, sv, ps)
            && chunk_full(km.dch@[q], dmin, dsh, q, sv, ps) by {
            assert(tasks0[q].post(dch@[q]));
        }
        assert forall|x: i64| #[trigger] qkey(sv, ps, x) implies dmin <= x <= dmax by {
            let (u, v) = choose|u: int, v: int| 0 <= u < shared@.len() && 0 <= v < shared@[u].bk@[hpart(lp, x)]@.len()
                && #[trigger] shared@[u].bk@[hpart(lp, x)]@[v] == x;
            lemma_split_word(lp, x);
        }
        assert(dmask as int == dl(dsh) - 1);
        assert((dmax - dmin) / dl(dsh) < km.dch@.len());
        assert forall|q: int| 0 <= q < km.dch@.len() implies (#[trigger] km.dch@[q]).dc@.len() == dl(dsh)
            && km.dch@[q].bm@.len() * 64 == dl(dsh) by {
            assert(tasks0[q].post(dch@[q]));
        }
        assert(dense_shape(km));
    }
    Ok((km, shared))
}

} // verus!
