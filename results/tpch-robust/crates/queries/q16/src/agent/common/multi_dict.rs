//! A dictionary in pieces, built by parallel tasks: a dictionary `base` and one dictionary per hash bucket of
//! values that `base` lacks (`segs`). Ids: those of `base`, then the keys of `segs[0]`, `segs[1]`, .. in order
//! (`keys`). Invariant (`wf`): a key of `segs[q]` is not a key of `base` and its hash falls in bucket `q`
//! (`new_key`), so all keys are distinct and a lookup probes `base` and the one segment of the value's bucket.
//!
//! `KeyList`: the keys of a dictionary as one byte array with offsets, for sorting and output (`key_list`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::agent::common::text_dict::*;

verus! {

/// The bucket among `nq` of a hash (its high bits: the dictionaries' home slots use the low ones).
pub open spec fn bucket_spec(h: u64, nq: usize) -> usize {
    ((h >> 40u64) as usize) % nq
}

pub fn bucket_of(h: u64, nq: usize) -> (q: usize)
    requires nq >= 1,
    ensures q == bucket_spec(h, nq), q < nq,
    no_unwind
{
    ((h >> 40u64) as usize) % nq
}

/// The keys of the first `k` segments, in order.
pub open spec fn seg_keys(segs: Seq<TextDict>, k: int) -> Seq<Seq<u8>>
    decreases k,
{
    if k <= 0 { Seq::empty() } else { seg_keys(segs, k - 1) + segs[k - 1].keys() }
}

/// A value of segment `q` of `nq`: its hash falls in bucket `q`, and `base` does not hold it.
pub open spec fn new_key(base: TextDict, s: Seq<u8>, q: int, nq: int) -> bool {
    &&& bucket_spec(hash_spec(s), nq as usize) == q
    &&& forall|j: int| 0 <= j < base.n() ==> #[trigger] base.key(j) != s
}

/// The keys of the first `q` segments are a prefix of those of the first `k`.
pub proof fn lemma_seg_prefix(segs: Seq<TextDict>, q: int, k: int)
    requires 0 <= q <= k,
    ensures
        seg_keys(segs, q).len() <= seg_keys(segs, k).len(),
        seg_keys(segs, k).take(seg_keys(segs, q).len() as int) == seg_keys(segs, q),
    decreases k - q,
{
    if q < k {
        lemma_seg_prefix(segs, q, k - 1);
        let a = seg_keys(segs, k - 1);
        let l = seg_keys(segs, q).len() as int;
        assert(seg_keys(segs, k) == a + segs[k - 1].keys());
        assert((a + segs[k - 1].keys()).take(l) =~= a.take(l));
    } else {
        assert(seg_keys(segs, k).take(seg_keys(segs, k).len() as int) =~= seg_keys(segs, k));
    }
}

/// The length of the keys of `q + 1` segments.
pub proof fn lemma_seg_step(segs: Seq<TextDict>, q: int)
    requires 0 <= q,
    ensures
        seg_keys(segs, q + 1) == seg_keys(segs, q) + segs[q].keys(),
        seg_keys(segs, q + 1).len() == seg_keys(segs, q).len() + segs[q].keys().len(),
{
}

/// Key `i` of segment `q` is at `seg_keys(segs, q).len() + i` among the keys of `k > q` segments.
pub proof fn lemma_seg_index(segs: Seq<TextDict>, q: int, k: int, i: int)
    requires 0 <= q < k, 0 <= i < segs[q].n(),
    ensures
        seg_keys(segs, q).len() + i < seg_keys(segs, k).len(),
        seg_keys(segs, k)[seg_keys(segs, q).len() + i] == segs[q].key(i),
{
    lemma_seg_prefix(segs, q + 1, k);
    let a = seg_keys(segs, q + 1);
    let l = seg_keys(segs, q).len() as int;
    assert(a == seg_keys(segs, q) + segs[q].keys());
    assert(a[l + i] == segs[q].keys()[i]);
    assert(seg_keys(segs, k).take(a.len() as int)[l + i] == seg_keys(segs, k)[l + i]);
}

/// Every key of the first `k` segments is key `r.1` of a segment `r.0 < k`.
pub proof fn lemma_seg_cover(segs: Seq<TextDict>, k: int, j: int) -> (r: (int, int))
    requires 0 <= j < seg_keys(segs, k).len(),
    ensures
        0 <= r.0 < k, 0 <= r.1 < segs[r.0].n(), j == seg_keys(segs, r.0).len() + r.1,
        seg_keys(segs, k)[j] == segs[r.0].key(r.1),
    decreases k,
{
    if k <= 0 {
        assert(false);
        (0, 0)
    } else {
        let a = seg_keys(segs, k - 1);
        assert(seg_keys(segs, k) == a + segs[k - 1].keys());
        if j < a.len() {
            let r = lemma_seg_cover(segs, k - 1, j);
            lemma_seg_index(segs, r.0, k, r.1);
            r
        } else {
            let i = j - a.len();
            assert(seg_keys(segs, k)[j] == segs[k - 1].keys()[i]);
            (k - 1, i)
        }
    }
}

/// The dictionary (see the module comment).
pub struct MultiDict {
    pub base: Arc<TextDict>,
    pub segs: Arc<Vec<TextDict>>,
    pub start: Vec<usize>,
    pub total: usize,
}

impl MultiDict {
    /// The sampled dictionary.
    pub open spec fn base_view(&self) -> TextDict {
        *self.base
    }

    /// The keys in id order.
    pub open spec fn keys(&self) -> Seq<Seq<u8>> {
        self.base.keys() + seg_keys(self.segs@, self.segs@.len() as int)
    }

    pub open spec fn n(&self) -> nat {
        self.keys().len()
    }

    /// The representation invariant (module comment).
    pub open spec fn wf(&self) -> bool {
        &&& self.base.wf()
        &&& self.start@.len() == self.segs@.len()
        &&& forall|q: int| 0 <= q < self.segs@.len() ==> (#[trigger] self.segs@[q]).wf()
        &&& forall|q: int| 0 <= q < self.segs@.len() ==> #[trigger] self.start@[q] == self.base.n() + seg_keys(self.segs@, q).len()
        &&& self.total == self.n() && self.n() < 0xFFFF_FFF0
        &&& forall|q: int, i: int| 0 <= q < self.segs@.len() && 0 <= i < self.segs@[q].n()
            ==> new_key(*self.base, #[trigger] self.segs@[q].key(i), q, self.segs@.len() as int)
    }

    /// `base` alone.
    pub fn from_base(base: Arc<TextDict>) -> (m: MultiDict)
        requires base.wf(),
        ensures m.wf(), m.keys() == base.keys(), m.base == base, m.segs@.len() == 0,
    {
        let total = base.count();
        let segs: Vec<TextDict> = Vec::new();
        let m = MultiDict { base, segs: Arc::new(segs), start: Vec::new(), total };
        proof {
            assert(m.segs@.len() == 0);
            assert(m.keys() =~= base.keys());
        }
        m
    }

    /// `base` and the segments `segs` (each key of `segs[q]` a `new_key` of bucket `q`); `None` when there are too
    /// many keys for 32-bit ids.
    pub fn with_segs(base: Arc<TextDict>, segs: Vec<TextDict>) -> (r: Option<MultiDict>)
        requires
            base.wf(),
            forall|q: int| 0 <= q < segs@.len() ==> (#[trigger] segs@[q]).wf(),
            forall|q: int, i: int| 0 <= q < segs@.len() && 0 <= i < segs@[q].n()
                ==> new_key(*base, #[trigger] segs@[q].key(i), q, segs@.len() as int),
        ensures r matches Some(m) ==> m.wf() && m.base == base && m.segs@ == segs@,
    {
        let nq = segs.len();
        let mut start: Vec<usize> = Vec::new();
        let mut tot: usize = base.count();
        let mut q: usize = 0;
        while q < nq
            invariant
                nq == segs@.len(), q <= nq, start@.len() == q, base.wf(),
                forall|x: int| 0 <= x < nq ==> (#[trigger] segs@[x]).wf(),
                tot == base.n() + seg_keys(segs@, q as int).len(), tot < 0xFFFF_FFF0,
                forall|x: int| 0 <= x < q ==> #[trigger] start@[x] == base.n() + seg_keys(segs@, x).len(),
            decreases nq - q,
        {
            start.push(tot);
            let c = segs[q].count();
            proof { lemma_seg_step(segs@, q as int); }
            if c >= 0xFFFF_FFF0 - tot {
                return None;
            }
            tot = tot + c;
            q = q + 1;
        }
        let m = MultiDict { base, segs: Arc::new(segs), start, total: tot };
        proof {
            assert(m.segs@ == segs@);
        }
        Some(m)
    }

    /// Number of keys.
    pub fn count(&self) -> (n: usize)
        requires self.wf(),
        ensures n == self.n(),
    {
        self.total
    }

    /// The id of `b[lo..hi]`, or `ABSENT` when it is not a key.
    pub fn find(&self, b: &[u8], lo: usize, hi: usize) -> (r: u32)
        requires self.wf(), lo <= hi <= b@.len(),
        ensures
            r == ABSENT ==> forall|i: int| 0 <= i < self.n() ==> #[trigger] self.keys()[i] != b@.subrange(lo as int, hi as int),
            r != ABSENT ==> r < self.n() && self.keys()[r as int] == b@.subrange(lo as int, hi as int),
        no_unwind
    {
        let h = hash_exec(b, lo, hi);
        self.find_h(b, lo, hi, h)
    }

    /// `find` with the hash `h` of `b[lo..hi]` already computed.
    pub fn find_h(&self, b: &[u8], lo: usize, hi: usize, h: u64) -> (r: u32)
        requires self.wf(), lo <= hi <= b@.len(), h == hash_spec(b@.subrange(lo as int, hi as int)),
        ensures
            r == ABSENT ==> forall|i: int| 0 <= i < self.n() ==> #[trigger] self.keys()[i] != b@.subrange(lo as int, hi as int),
            r != ABSENT ==> r < self.n() && self.keys()[r as int] == b@.subrange(lo as int, hi as int),
        no_unwind
    {
        let ghost s = b@.subrange(lo as int, hi as int);
        let ghost sk = seg_keys(self.segs@, self.segs@.len() as int);
        let base: &TextDict = &*self.base;
        let m = base.mask;
        let hb = (h as usize) & m;
        let r = base.find_at(b, lo, hi, hb);
        if r != ABSENT {
            proof { assert(self.keys()[r as int] == base.keys()[r as int]); }
            return r;
        }
        let nq = self.segs.len();
        if nq == 0 {
            proof {
                assert(sk.len() == 0);
                assert forall|i: int| 0 <= i < self.n() implies #[trigger] self.keys()[i] != s by {
                    assert(self.keys()[i] == base.keys()[i]);
                }
            }
            return ABSENT;
        }
        let q = bucket_of(h, nq);
        let seg: &TextDict = &self.segs[q];
        let sm = seg.mask;
        let r2 = seg.find_at(b, lo, hi, (h as usize) & sm);
        if r2 == ABSENT {
            proof {
                assert forall|i: int| 0 <= i < self.n() implies #[trigger] self.keys()[i] != s by {
                    let nb = base.n() as int;
                    if i < nb {
                        assert(self.keys()[i] == base.keys()[i]);
                    } else {
                        assert(self.keys()[i] == sk[i - nb]);
                        let (q2, i2) = lemma_seg_cover(self.segs@, nq as int, i - nb);
                        assert(new_key(*self.base, self.segs@[q2].key(i2), q2, nq as int));
                        if q2 != q as int {
                            assert(self.segs@[q2].key(i2) != s);
                        }
                    }
                }
            }
            return ABSENT;
        }
        proof {
            lemma_seg_index(self.segs@, q as int, nq as int, r2 as int);
            assert(self.keys()[self.start@[q as int] + r2] == sk[seg_keys(self.segs@, q as int).len() + r2]);
        }
        (self.start[q] + r2 as usize) as u32
    }

    /// The keys are distinct.
    pub proof fn lemma_keys_distinct(&self)
        requires self.wf(),
        ensures forall|i: int, j: int| 0 <= i < j < self.n() ==> self.keys()[i] != self.keys()[j],
    {
        let sk = seg_keys(self.segs@, self.segs@.len() as int);
        let nq = self.segs@.len() as int;
        let nb = self.base.n() as int;
        assert forall|i: int, j: int| 0 <= i < j < self.n() implies self.keys()[i] != self.keys()[j] by {
            if j < nb {
                assert(self.keys()[i] == self.base.key(i) && self.keys()[j] == self.base.key(j));
            } else {
                assert(self.keys()[j] == sk[j - nb]);
                let (qj, ij) = lemma_seg_cover(self.segs@, nq, j - nb);
                assert(new_key(*self.base, self.segs@[qj].key(ij), qj, nq));
                if i < nb {
                    assert(self.keys()[i] == self.base.key(i));
                } else {
                    assert(self.keys()[i] == sk[i - nb]);
                    let (qi, ii) = lemma_seg_cover(self.segs@, nq, i - nb);
                    assert(new_key(*self.base, self.segs@[qi].key(ii), qi, nq));
                    if qi == qj {
                        assert(ii != ij);
                        if ii < ij { assert(self.segs@[qi].key(ii) != self.segs@[qi].key(ij)); }
                        else { assert(self.segs@[qi].key(ij) != self.segs@[qi].key(ii)); }
                    }
                }
            }
        }
    }
}

/// Offsets `koff` into bytes `kbytes`: key `i` is `kbytes[koff[i] .. koff[i + 1]]`.
pub open spec fn offs_n(koff: Seq<usize>) -> nat {
    (koff.len() - 1) as nat
}

pub open spec fn offs_key(koff: Seq<usize>, kbytes: Seq<u8>, i: int) -> Seq<u8> {
    kbytes.subrange(koff[i] as int, koff[i + 1] as int)
}

pub open spec fn offs_keys(koff: Seq<usize>, kbytes: Seq<u8>) -> Seq<Seq<u8>> {
    Seq::new(offs_n(koff), |i: int| offs_key(koff, kbytes, i))
}

pub open spec fn offs_wf(koff: Seq<usize>, kbytes: Seq<u8>) -> bool {
    &&& koff.len() >= 1 && koff[0] == 0
    &&& forall|i: int, j: int| 0 <= i <= j <= offs_n(koff) ==> koff[i] <= koff[j]
    &&& koff[offs_n(koff) as int] == kbytes.len()
}

/// The keys of a dictionary as one byte array, shared by the sort and output tasks.
pub struct KeyList {
    pub koff: Arc<Vec<usize>>,
    pub kbytes: Arc<Vec<u8>>,
}

impl KeyList {
    pub open spec fn n(&self) -> nat {
        offs_n(self.koff@)
    }

    pub open spec fn key(&self, i: int) -> Seq<u8> {
        offs_key(self.koff@, self.kbytes@, i)
    }

    pub open spec fn keys(&self) -> Seq<Seq<u8>> {
        offs_keys(self.koff@, self.kbytes@)
    }

    pub open spec fn wf(&self) -> bool {
        offs_wf(self.koff@, self.kbytes@)
    }

    /// Number of keys.
    pub fn count(&self) -> (n: usize)
        requires self.wf(),
        ensures n == self.n(),
        no_unwind
    {
        self.koff.len() - 1
    }

    /// The byte range of key `i` in `kbytes`.
    pub fn key_range(&self, i: usize) -> (r: (usize, usize))
        requires self.wf(), i < self.n(),
        ensures r.0 <= r.1 <= self.kbytes@.len(), self.kbytes@.subrange(r.0 as int, r.1 as int) == self.key(i as int),
        no_unwind
    {
        let _n = self.koff.len();
        (self.koff[i], self.koff[i + 1])
    }
}

/// A key list under construction.
pub struct KeyBuf {
    pub koff: Vec<usize>,
    pub kbytes: Vec<u8>,
}

impl KeyBuf {
    pub open spec fn n(&self) -> nat {
        offs_n(self.koff@)
    }

    pub open spec fn key(&self, i: int) -> Seq<u8> {
        offs_key(self.koff@, self.kbytes@, i)
    }

    pub open spec fn keys(&self) -> Seq<Seq<u8>> {
        offs_keys(self.koff@, self.kbytes@)
    }

    pub open spec fn wf(&self) -> bool {
        offs_wf(self.koff@, self.kbytes@)
    }
}

/// The keys of `d` appended to `kl`.
pub fn append_keys(kl: &mut KeyBuf, d: &TextDict)
    requires old(kl).wf(), d.wf(), old(kl).kbytes@.len() + d.kbytes@.len() <= usize::MAX,
    ensures final(kl).wf(), final(kl).keys() == old(kl).keys() + d.keys(),
{
    let ghost k0 = kl.keys();
    let ghost ob = kl.kbytes@;
    let ghost ok = kl.koff@;
    let o = kl.koff.len() - 1;
    let base = kl.kbytes.len();
    kl.kbytes.extend_from_slice(d.kbytes.as_slice());
    proof {
        assert forall|x: int| 0 <= x < kl.kbytes@.len() implies #[trigger] kl.kbytes@[x] == (ob + d.kbytes@)[x] by {
            if x >= ob.len() {
                assert(vstd::pervasive::cloned(d.kbytes@[x - ob.len()], kl.kbytes@[x]));
            }
        }
        assert(kl.kbytes@ =~= ob + d.kbytes@);
    }
    let n = d.count();
    let mut i: usize = 1;
    proof {
        assert(d.koff@[0] == 0);
    }
    while i <= n
        invariant
            d.wf(), n == d.n(), 1 <= i <= n + 1, o + 1 == ok.len(), base == ob.len(),
            kl.kbytes@ == ob + d.kbytes@, ob.len() + d.kbytes@.len() <= usize::MAX,
            kl.koff@.len() == o + i,
            forall|x: int| 0 <= x <= o ==> #[trigger] kl.koff@[x] == ok[x],
            forall|x: int| 0 <= x < i ==> #[trigger] kl.koff@[o + x] == base + d.koff@[x],
            ok[o as int] == base,
        decreases n + 1 - i,
    {
        proof { assert(d.koff@[i as int] <= d.koff@[n as int]); }
        kl.koff.push(base + d.koff[i]);
        i = i + 1;
    }
    proof {
        let nk = kl.n() as int;
        assert(nk == o + n);
        assert forall|x: int, y: int| 0 <= x <= y <= nk implies kl.koff@[x] <= kl.koff@[y] by {
            if y <= o {
                assert(ok[x] <= ok[y]);
            } else if x <= o {
                assert(ok[x] <= ok[o as int]);
                assert(kl.koff@[o + (y - o)] == base + d.koff@[y - o]);
            } else {
                assert(d.koff@[x - o] <= d.koff@[y - o]);
                assert(kl.koff@[o + (y - o)] == base + d.koff@[y - o]);
                assert(kl.koff@[o + (x - o)] == base + d.koff@[x - o]);
            }
        }
        assert(kl.koff@[nk] == base + d.koff@[n as int]);
        assert forall|x: int| 0 <= x < nk implies #[trigger] kl.key(x) == (k0 + d.keys())[x] by {
            if x < o {
                assert(ok[x] <= ok[x + 1] && ok[x + 1] <= ok[o as int]);
                assert(kl.key(x) =~= ob.subrange(ok[x] as int, ok[x + 1] as int));
            } else {
                let y = x - o;
                assert(d.koff@[y] <= d.koff@[y + 1] && d.koff@[y + 1] <= d.koff@[n as int]);
                assert(kl.koff@[o + y] == base + d.koff@[y]);
                assert(kl.koff@[o + (y + 1)] == base + d.koff@[y + 1]);
                assert(x + 1 == o + (y + 1));
                assert(kl.key(x) =~= d.kbytes@.subrange(d.koff@[y] as int, d.koff@[y + 1] as int));
                assert((k0 + d.keys())[x] == d.keys()[y]);
            }
        }
        assert forall|x: int| 0 <= x < nk implies #[trigger] kl.keys()[x] == (k0 + d.keys())[x] by {
            assert(kl.keys()[x] == kl.key(x));
            assert(kl.key(x) == (k0 + d.keys())[x]);
        }
        assert(kl.keys() =~= k0 + d.keys());
    }
}

/// The keys of `m` as one list; `None` when their bytes do not fit the address space.
pub fn key_list(m: &MultiDict) -> (r: Option<KeyList>)
    requires m.wf(),
    ensures r matches Some(kl) ==> kl.wf() && kl.keys() == m.keys(),
{
    // The total sizes first, so that the lists are allocated once.
    let nq0 = m.segs.len();
    let mut nk: usize = m.base.koff.len();
    let mut nb: usize = m.base.kbytes.len();
    let mut q0: usize = 0;
    while q0 < nq0
        invariant nq0 == m.segs@.len(), q0 <= nq0,
        decreases nq0 - q0,
    {
        let seg: &TextDict = &m.segs[q0];
        nk = if nk <= usize::MAX - seg.koff.len() { nk + seg.koff.len() } else { nk };
        nb = if nb <= usize::MAX - seg.kbytes.len() { nb + seg.kbytes.len() } else { nb };
        q0 = q0 + 1;
    }
    let mut kl = KeyBuf { koff: Vec::with_capacity(nk), kbytes: Vec::with_capacity(nb) };
    kl.koff.push(0);
    proof { assert(kl.keys() =~= Seq::<Seq<u8>>::empty()); }
    let base: &TextDict = &*m.base;
    append_keys(&mut kl, base);
    proof { assert(kl.keys() =~= m.base.keys() + seg_keys(m.segs@, 0)); }
    let nq = m.segs.len();
    let mut q: usize = 0;
    while q < nq
        invariant
            m.wf(), nq == m.segs@.len(), q <= nq, kl.wf(), kl.keys() == m.base.keys() + seg_keys(m.segs@, q as int),
        decreases nq - q,
    {
        let seg: &TextDict = &m.segs[q];
        if kl.kbytes.len() > usize::MAX - seg.kbytes.len() {
            return None;
        }
        let ghost k1 = kl.keys();
        append_keys(&mut kl, seg);
        proof {
            lemma_seg_step(m.segs@, q as int);
            assert(kl.keys() =~= m.base.keys() + seg_keys(m.segs@, q + 1));
        }
        q = q + 1;
    }
    let KeyBuf { koff, kbytes } = kl;
    Some(KeyList { koff: Arc::new(koff), kbytes: Arc::new(kbytes) })
}

/// `f` holds `p` of each key.
pub open spec fn flags_by(keys: Seq<Seq<u8>>, f: Seq<bool>, p: spec_fn(Seq<u8>) -> bool) -> bool {
    &&& f.len() == keys.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] f[i] == p(keys[i])
}

/// The flags of `m`'s keys from those of `base` and of each segment.
pub fn cat_flags(base_f: &Vec<bool>, segf: Vec<Vec<bool>>, m: &MultiDict, Ghost(p): Ghost<spec_fn(Seq<u8>) -> bool>)
    -> (f: Vec<bool>)
    requires
        m.wf(), flags_by(m.base.keys(), base_f@, p), segf@.len() == m.segs@.len(),
        forall|q: int| 0 <= q < segf@.len() ==> flags_by(m.segs@[q].keys(), #[trigger] segf@[q]@, p),
    ensures flags_by(m.keys(), f@, p),
{
    let mut f: Vec<bool> = Vec::new();
    f.extend_from_slice(base_f.as_slice());
    proof {
        assert forall|x: int| 0 <= x < f@.len() implies #[trigger] f@[x] == base_f@[x] by {
            assert(vstd::pervasive::cloned(base_f@[x], f@[x]));
        }
        assert(m.base.keys() + seg_keys(m.segs@, 0) =~= m.base.keys());
    }
    let ghost sv = segf@;
    let mut segf = segf;
    let nq = segf.len();
    let mut q: usize = 0;
    while q < nq
        invariant
            m.wf(), nq == sv.len(), nq == m.segs@.len(), q <= nq, segf@ == sv.skip(q as int),
            forall|x: int| 0 <= x < sv.len() ==> flags_by(m.segs@[x].keys(), #[trigger] sv[x]@, p),
            flags_by(m.base.keys() + seg_keys(m.segs@, q as int), f@, p),
        decreases nq - q,
    {
        let ghost f0 = f@;
        let mut x = segf.remove(0);
        proof {
            assert(x == sv[q as int]);
            assert(sv.skip(q as int).remove(0) =~= sv.skip(q + 1));
            assert(flags_by(m.segs@[q as int].keys(), sv[q as int]@, p));
        }
        f.append(&mut x);
        proof {
            lemma_seg_step(m.segs@, q as int);
            let k0 = m.base.keys() + seg_keys(m.segs@, q as int);
            let k1 = m.base.keys() + seg_keys(m.segs@, q + 1);
            assert(k1 =~= k0 + m.segs@[q as int].keys());
            assert forall|i: int| 0 <= i < k1.len() implies #[trigger] f@[i] == p(k1[i]) by {
                if i < k0.len() {
                    assert(f@[i] == f0[i]);
                } else {
                    assert(f@[i] == sv[q as int]@[i - k0.len()]);
                    assert(k1[i] == m.segs@[q as int].keys()[i - k0.len()]);
                }
            }
        }
        q = q + 1;
    }
    f
}

} // verus!
