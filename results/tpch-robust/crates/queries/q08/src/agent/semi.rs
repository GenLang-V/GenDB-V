//! The semi-join filter of the order side: the coarse bits (`khash`) of the order keys of every lineitem row whose
//! part has type `$3` (`kf_build`: one pass over `l_partkey`, parallel over row ranges, the task filters OR-merged).
//! An orders row whose key misses the filter joins no qualifying lineitem row, so the orders selection, its index
//! and its customer tests can leave it out (`dsel`). Worth it when few lineitem rows match the part type against
//! the orders: then most orders miss the filter and skip their customer probe and their place in the index.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::acc::*;
use crate::agent::partpass::*;
use crate::agent::stages::lemma_bit01;
use crate::agent::common::bits::*;
use crate::agent::common::keyindex::*;

verus! {

/// The part side the filter pass reads: the type bits, their coarse filter, and a key index over the matching rows.
pub open spec fn pside_ok(pbits: Seq<u64>, coarse: Seq<u64>, pix: KeyIndex, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& pbits_ok(pbits, sv, typ_of(ps))
    &&& coarse_ok(coarse, pbits, p_key(sv), n_p(sv) as int)
    &&& index_ok(pix) && pix.keys@ == p_key(sv) && pix.n == n_p(sv)
    &&& forall|r: int| 0 <= r < n_p(sv) && #[trigger] p_type(sv, r) == typ_of(ps) ==> word_bit(pix.sel@, r)
}

/// A clear coarse bit of the row's part key: its part does not match.
proof fn lemma_cmiss(sv: StoresView, ps: Seq<Literal>, pbits: Seq<u64>, coarse: Seq<u64>, l: int)
    requires
        pbits_ok(pbits, sv, typ_of(ps)), coarse_ok(coarse, pbits, p_key(sv), n_p(sv) as int),
        0 <= l < n_l(sv), l_pkey(sv).len() == n_l(sv),
        !word_bit(coarse, khash(l_pkey(sv)[l])),
    ensures !part_q(sv, ps, l),
{
    if part_q(sv, ps, l) {
        let p = choose|p: int| 0 <= p < n_p(sv) && #[trigger] part_hit(sv, ps, p, l);
        assert(p_type(sv, p) == typ_of(ps));
        assert(word_bit(pbits, p));
    }
}

/// The exact part test of lineitem row `i`.
#[inline]
fn ptest(c: &Cols, pbits: &Vec<u64>, pix: &KeyIndex, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(coarse): Ghost<Seq<u64>>) -> (f: bool)
    requires cols_ok(*c, sv), keys_ok(sv), pside_ok(pbits@, coarse, *pix, sv, ps), i < c.nl,
    ensures f == part_q(sv, ps, i as int),
    no_unwind
{
    let k = c.l_pk[i];
    match lookup(pix, k) {
        Some(p) => {
            proof { assert((p as int) / 64 < pbits@.len()); }
            let w = pbits[p / 64];
            let u = (p % 64) as u64;
            proof { lemma_bit01(w, u); }
            let f = (w >> u) & 1 == 1;
            proof {
                assert(f == word_bit(pbits@, p as int));
                if f {
                    assert(part_hit(sv, ps, p as int, i as int));
                } else {
                    assert forall|q: int| 0 <= q < n_p(sv) implies !#[trigger] part_hit(sv, ps, q, i as int) by {
                        if part_hit(sv, ps, q, i as int) {
                            assert(p_key(sv)[q] == p_key(sv)[p as int]);
                        }
                    }
                }
            }
            f
        },
        None => {
            proof {
                assert forall|q: int| 0 <= q < n_p(sv) implies !#[trigger] part_hit(sv, ps, q, i as int) by {
                    if part_hit(sv, ps, q, i as int) {
                        assert(p_type(sv, q) == typ_of(ps));
                        assert(word_bit(pix.sel@, q));
                    }
                }
            }
            false
        },
    }
}

/// Set filter bit `g`; the bits already set stay set.
#[inline]
fn kf_set(f: &mut [u64; CW], g: u64)
    requires g < 0x20_0000, old(f)@.len() == CW,
    ensures
        final(f)@.len() == CW,
        word_bit(final(f)@, g as int),
        forall|hh: int| #[trigger] word_bit(old(f)@, hh) ==> word_bit(final(f)@, hh),
    no_unwind
{
    let gi = (g >> 6) as usize;
    let gb = g & 63;
    proof { assert(g < 0x20_0000 ==> (g >> 6u64) == g / 64 && (g >> 6u64) < 32768 && (g & 63u64) == g % 64) by (bit_vector); }
    let ghost c0 = f@;
    f[gi] = f[gi] | (1u64 << gb);
    proof {
        assert forall|hh: int| #[trigger] word_bit(c0, hh) implies word_bit(f@, hh) by {
            if hh / 64 == gi as int {
                lemma_or_bit1(c0[hh / 64], gb, (hh % 64) as u64);
            }
        }
        lemma_or_bit1(c0[gi as int], gb, gb);
    }
}

/// Setting bit `t` keeps the others and sets `t`.
proof fn lemma_or_bit1(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(m | (1u64 << t), u) == (u == t || bit(m, u)),
{
    assert(t < 64 && u < 64 ==> ((((m | (1u64 << t)) >> u) & 1u64 == 1u64) == (u == t || (m >> u) & 1u64 == 1u64))) by (bit_vector);
}

/// A bit of an OR of two words.
proof fn lemma_or_words(a: u64, b: u64, u: u64)
    ensures bit(a | b, u) == (bit(a, u) || bit(b, u)),
{
    assert((((a | b) >> u) & 1u64 == 1u64) == (((a >> u) & 1u64 == 1u64) || ((b >> u) & 1u64 == 1u64))) by (bit_vector);
}

/// The rows of `lo..hi` whose part has type `$3` are exactly the first `m` entries of `s`, in increasing order.
pub open spec fn clist_ok(s: Seq<usize>, m: int, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& 0 <= m <= s.len()
    &&& forall|x: int, y: int| 0 <= x < y < m ==> s[x] < s[y]
    &&& forall|x: int| 0 <= x < m ==> lo <= #[trigger] s[x] < hi && part_q(sv, ps, s[x] as int)
    &&& forall|r: int| lo <= r < hi && #[trigger] part_q(sv, ps, r) ==> exists|x: int| 0 <= x < m && s[x] == r
}

/// The candidate lists of `cl.len()` equal row ranges of the `n` lineitem rows.
pub open spec fn cands_ok(cl: Seq<Vec<usize>>, sv: StoresView, ps: Seq<Literal>, n: int) -> bool {
    &&& 1 <= cl.len() <= MAX_WORKERS
    &&& forall|t: int| 0 <= t < cl.len() ==> clist_ok((#[trigger] cl[t])@, cl[t]@.len() as int, sv, ps,
            split_at(n, cl.len() as int, t), split_at(n, cl.len() as int, t + 1))
}

/// The filter of the lineitem rows `lo..hi`, and the list of those rows whose part matches (while it fits `cap`
/// entries).
pub struct KfTask {
    pub c: Cols,
    pub pbits: Arc<Vec<u64>>,
    pub coarse: Arc<Box<[u64; CW]>>,
    pub pix: Arc<KeyIndex>,
    pub lo: usize,
    pub hi: usize,
    pub cap: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for KfTask {
    type Output = (Box<[u64; CW]>, Vec<usize>, usize, bool);

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && keys_ok(self.sv@)
        &&& pside_ok((*self.pbits)@, (**self.coarse)@, *self.pix, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.c.nl
    }

    open spec fn post(&self, out: (Box<[u64; CW]>, Vec<usize>, usize, bool)) -> bool {
        &&& (*out.0)@.len() == CW
        &&& kf_cov((*out.0)@, self.sv@, self.ps@, self.lo as int, self.hi as int)
        &&& out.3 ==> clist_ok(out.1@, out.2 as int, self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Box<[u64; CW]>, Vec<usize>, usize, bool)) {
        let c = &self.c;
        let pbits: &Vec<u64> = &*self.pbits;
        let coarse: &[u64; CW] = &**self.coarse;
        let pix: &KeyIndex = &*self.pix;
        let ghost (sv, ps) = (self.sv@, self.ps@);
        let ghost cv = (**self.coarse)@;
        let mut out = Box::new([0u64; CW]);
        let cap = self.cap;
        let mut cand: Vec<usize> = Vec::with_capacity(cap);
        let mut m: usize = 0;
        let mut ok = true;
        let lo = self.lo;
        let mut l = self.lo;
        while l < self.hi
            invariant
                cols_ok(*c, sv), keys_ok(sv), pside_ok(pbits@, cv, *pix, sv, ps), coarse@ == cv,
                self.lo <= l <= self.hi, self.hi <= c.nl, (*out)@.len() == CW, lo == self.lo,
                kf_cov((*out)@, sv, ps, self.lo as int, l as int),
                cand@.len() == m, m <= cap,
                ok ==> clist_ok(cand@, m as int, sv, ps, lo as int, l as int),
            decreases self.hi - l,
        {
            let k = c.l_pk[l];
            let x = (k as u64).wrapping_mul(HMUL);
            proof { lemma_key_group(k, x); }
            let g = x >> CSHIFT;
            let w = coarse[(g >> 6) as usize];
            proof { lemma_bit01(w, g & 63); }
            let ghost o0 = (*out)@;
            let ghost c0 = cand@;
            let ghost m0 = m;
            let ghost ok0 = ok;
            let mut hit = false;
            if (w >> (g & 63)) & 1 == 1 {
                if ptest(c, pbits, pix, l, Ghost(sv), Ghost(ps), Ghost(cv)) {
                    hit = true;
                    let ko = c.l_ok[l];
                    let y = (ko as u64).wrapping_mul(HMUL);
                    proof { lemma_key_group(ko, y); lemma_khash_range(ko); }
                    kf_set(&mut *out, y >> CSHIFT);
                    if ok {
                        if m < cap {
                            cand.push(l);
                            m = m + 1;
                        } else {
                            ok = false;
                        }
                    }
                }
            } else {
                proof {
                    assert(!word_bit(cv, khash(l_pkey(sv)[l as int])));
                    lemma_cmiss(sv, ps, pbits@, cv, l as int);
                }
            }
            proof {
                assert(hit == part_q(sv, ps, l as int));
                assert forall|r: int| self.lo <= r < l + 1 && #[trigger] part_q(sv, ps, r)
                    implies word_bit((*out)@, khash(l_okey(sv)[r])) by {
                    if r < l {
                        assert(word_bit(o0, khash(l_okey(sv)[r])));
                    }
                }
                if ok {
                    assert(ok0);
                    assert forall|x: int| 0 <= x < m0 implies cand@[x] == c0[x] by {}
                    assert forall|x: int, y: int| 0 <= x < y < m implies cand@[x] < cand@[y] by {
                        if y == m0 && hit { assert(c0[x] < l); }
                    }
                    assert forall|x: int| 0 <= x < m implies lo <= #[trigger] cand@[x] < l + 1 && part_q(sv, ps, cand@[x] as int) by {
                        if !(x == m0 && hit) { assert(cand@[x] == c0[x]); }
                    }
                    assert forall|r: int| lo <= r < l + 1 && #[trigger] part_q(sv, ps, r) implies exists|x: int| 0 <= x < m && cand@[x] == r by {
                        if r < l {
                            let x = choose|x: int| 0 <= x < m0 && c0[x] == r;
                            assert(cand@[x] == c0[x]);
                        } else {
                            assert(cand@[m0 as int] == r);
                        }
                    }
                }
            }
            l = l + 1;
        }
        (out, cand, m, ok)
    }
}

/// `a | b` word by word, into `a`.
fn or_into(a: &mut [u64; CW], b: &[u64; CW])
    requires old(a)@.len() == CW, b@.len() == CW,
    ensures
        final(a)@.len() == CW,
        forall|h: int| #[trigger] word_bit(final(a)@, h) == (word_bit(old(a)@, h) || word_bit(b@, h)),
{
    let ghost a0 = a@;
    let mut i: usize = 0;
    while i < CW
        invariant
            i <= CW, a@.len() == CW, b@.len() == CW, a0.len() == CW,
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == a0[j] | b@[j],
            forall|j: int| i <= j < CW ==> #[trigger] a@[j] == a0[j],
        decreases CW - i,
    {
        a[i] = a[i] | b[i];
        i = i + 1;
    }
    proof {
        assert forall|h: int| #[trigger] word_bit(a@, h) == (word_bit(a0, h) || word_bit(b@, h)) by {
            if 0 <= h && h / 64 < CW {
                lemma_or_words(a0[h / 64], b@[h / 64], (h % 64) as u64);
            }
        }
    }
}

/// The semi-join filter of every lineitem row, in `workers` tasks over equal row ranges.
/// With the filter, the candidate list of each task's rows when every list fits `cap` entries.
pub fn kf_build(c: &Cols, pbits: Arc<Vec<u64>>, coarse: Arc<Box<[u64; CW]>>, pix: Arc<KeyIndex>, workers: usize, cap: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<(Box<[u64; CW]>, Option<Vec<Vec<usize>>>), WorkerFailure>)
    requires cols_ok(*c, sv), keys_ok(sv), pside_ok((*pbits)@, (**coarse)@, *pix, sv, ps), 1 <= workers <= MAX_WORKERS,
    ensures
        r matches Ok((kf, _)) ==> (*kf)@.len() == CW && kf_cov((*kf)@, sv, ps, 0, n_l(sv) as int),
        r matches Ok((_, Some(cl))) ==> cl@.len() == workers && cands_ok(cl@, sv, ps, n_l(sv) as int),
{
    let n = c.nl;
    let mut tasks: Vec<KfTask> = Vec::new();
    let mut lo: usize = 0;
    let mut k: usize = 0;
    while k < workers
        invariant
            cols_ok(*c, sv), keys_ok(sv), pside_ok((*pbits)@, (**coarse)@, *pix, sv, ps), 1 <= workers <= MAX_WORKERS, n == c.nl,
            k <= workers, tasks@.len() == k, lo == split_at(n as int, workers as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps
                && tasks@[t].lo == split_at(n as int, workers as int, t)
                && tasks@[t].hi == split_at(n as int, workers as int, t + 1),
        decreases workers - k,
    {
        proof { lemma_split(n as int, workers as int, k as int); }
        let hi = lo + n / workers + if k < n % workers { 1 } else { 0 };
        tasks.push(KfTask { c: *c, pbits: pbits.clone(), coarse: coarse.clone(), pix: pix.clone(), lo, hi, cap,
            sv: Ghost(sv), ps: Ghost(ps) });
        lo = hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match run_tasks(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    let mut outs = outs;
    let mut cl: Vec<Vec<usize>> = Vec::new();
    let mut allok = true;
    let mut kf = Box::new([0u64; CW]);
    proof {
        lemma_split(n as int, workers as int, 0);
        assert forall|h: int| !#[trigger] word_bit((*kf)@, h) by {
            if 0 <= h && h / 64 < CW { lemma_bit_zero((h % 64) as u64); }
        }
    }
    let mut t: usize = 0;
    while t < workers
        invariant
            1 <= workers <= MAX_WORKERS, t <= workers, outs0.len() == workers, tasks0.len() == workers, n == c.nl,
            n == n_l(sv), (*kf)@.len() == CW, outs@ == outs0.subrange(t as int, workers as int), cl@.len() == t,
            forall|u: int| 0 <= u < workers ==> (#[trigger] tasks0[u]).post(outs0[u]) && tasks0[u].sv@ == sv
                && tasks0[u].ps@ == ps && tasks0[u].lo == split_at(n as int, workers as int, u)
                && tasks0[u].hi == split_at(n as int, workers as int, u + 1),
            kf_cov((*kf)@, sv, ps, 0, split_at(n as int, workers as int, t as int)),
            allok ==> forall|u: int| 0 <= u < t ==> clist_ok((#[trigger] cl@[u])@, cl@[u]@.len() as int, sv, ps,
                split_at(n as int, workers as int, u), split_at(n as int, workers as int, u + 1)),
        decreases workers - t,
    {
        proof {
            lemma_split(n as int, workers as int, t as int);
            assert(tasks0[t as int].post(outs0[t as int]));
        }
        let ghost k0 = (*kf)@;
        let (f, v, m, ok) = outs.remove(0);
        proof {
            assert((f, v, m, ok) == outs0[t as int]);
            assert(outs@ == outs0.subrange(t + 1, workers as int));
        }
        or_into(&mut *kf, &*f);
        proof {
            assert forall|l: int| 0 <= l < split_at(n as int, workers as int, t + 1) && #[trigger] part_q(sv, ps, l)
                implies word_bit((*kf)@, khash(l_okey(sv)[l])) by {
                if l < split_at(n as int, workers as int, t as int) {
                    assert(word_bit(k0, khash(l_okey(sv)[l])));
                } else {
                    assert(word_bit((*f)@, khash(l_okey(sv)[l])));
                }
            }
        }
        let mut v = v;
        let ghost v0 = v@;
        if ok && m <= v.len() {
            v.truncate(m);
            proof {
                assert(v@ =~= v0.subrange(0, m as int));
                let (lo1, hi1) = (split_at(n as int, workers as int, t as int), split_at(n as int, workers as int, t + 1));
                assert(clist_ok(v0, m as int, sv, ps, lo1, hi1));
                assert forall|x: int| 0 <= x < m implies #[trigger] v@[x] == v0[x] by {}
                assert forall|r: int| lo1 <= r < hi1 && #[trigger] part_q(sv, ps, r) implies exists|x: int| 0 <= x < v@.len() && v@[x] == r by {
                    let x = choose|x: int| 0 <= x < m && v0[x] == r;
                    assert(v@[x] == v0[x]);
                }
                assert(clist_ok(v@, v@.len() as int, sv, ps, lo1, hi1));
            }
        } else {
            allok = false;
        }
        let ghost cl0 = cl@;
        cl.push(v);
        proof {
            if allok {
                assert forall|u: int| 0 <= u < t + 1 implies clist_ok((#[trigger] cl@[u])@, cl@[u]@.len() as int, sv, ps,
                    split_at(n as int, workers as int, u), split_at(n as int, workers as int, u + 1)) by {
                    if u < t { assert(cl@[u] == cl0[u]); }
                }
            }
        }
        t = t + 1;
    }
    proof { lemma_split(n as int, workers as int, (workers - 1) as int); }
    if allok {
        proof { assert(cands_ok(cl@, sv, ps, n as int)); }
        Ok((kf, Some(cl)))
    } else {
        Ok((kf, None))
    }
}

} // verus!
