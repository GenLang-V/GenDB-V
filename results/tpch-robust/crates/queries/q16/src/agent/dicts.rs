//! The dictionaries of brands and types of the general path: from a sample of the part rows read by parallel tasks
//! (the first rows and rows spread evenly over the table: `sample_dicts`, `insert_sample`), completed with the values
//! of the rows they miss (`dict_id`, growing a full dictionary with the same ids: `grow_dict`). Every change keeps
//! the old keys as a prefix (`prefix_of`), so ids handed out earlier stay valid. Per entry, the flags "brand is
//! `$1`" and "type matches `$2`" (`extend_brand_flags`, `extend_type_flags`, any pattern); and the shared inputs of
//! the part tasks (`make_ctx`, `make_ctx2` for the completed dictionaries).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::exec::value::*;
use crate::exec::fns::like::*;
use crate::exec::chars::chars_exec;
use crate::spec::chars::chars;
use crate::spec::fns::like::*;
use crate::agent::common::like_two::{lemma_escape_backslash, backslash_char};
use crate::gendb_entry::stores::StoresView;
use crate::agent::model::*;
use crate::agent::cols::*;
use crate::agent::sem_ast::backslash;
use crate::agent::sem_sub::like_res;
use crate::agent::sem_row::*;
use crate::agent::parts::*;
use crate::agent::supp::copy_bytes;
use crate::agent::common::text_dict::*;
use crate::agent::common::word_cache::WordCache;
use crate::agent::common::multi_dict::MultiDict;
use crate::agent::common::key_index::*;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask, MAX_WORKERS};

verus! {

/// `a` is a prefix of `b`.
pub open spec fn prefix_of(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

/// The word cache of a dictionary's keys.
pub fn build_cache(d: &TextDict) -> (c: WordCache)
    requires d.wf(),
    ensures c.wf(d.keys()),
{
    // About four slots per key, at least 1024 and at most 2^16.
    let n0 = d.count();
    let mut sz: usize = 1024;
    while sz / 4 < n0 && sz < 0x8000
        invariant 1024 <= sz <= 0x1_0000, n0 == d.n(), n0 < 0xFFFF_FFF0,
        decreases 0x1_0000 - sz,
    {
        sz = sz * 2;
    }
    let mut c = WordCache::new(sz - 1, Ghost(d.keys()));
    let n = d.count();
    let kb = d.kbytes.as_slice();
    let mut i: usize = 0;
    while i < n
        invariant d.wf(), n == d.n(), i <= n, c.wf(d.keys()), kb@ == d.kbytes@,
        decreases n - i,
    {
        let (x, y) = d.key_range(i);
        proof { assert(d.keys()[i as int] == kb@.subrange(x as int, y as int)); }
        c.insert(kb, x, y, i as u32, Ghost(d.keys()));
        i = i + 1;
    }
    c
}
/// The size mask and slots of the distinct sizes `szl` (sizes outside `0..64` are not in the mask).
pub fn size_mask(szl: &Vec<i64>) -> (r: (u64, Vec<u8>))
    requires szl@.len() <= 8, forall|i: int, j: int| 0 <= i < j < szl@.len() ==> szl@[i] != szl@[j],
    ensures mask_ok(r.0, r.1@, szl@),
{
    let mut m: u64 = 0;
    let mut sl: Vec<u8> = vec![0u8; 64];
    proof {
        assert forall|s: int| 0 <= s < 64 implies !mask_bit(0u64, s) by {
            let su = s as u64;
            assert((0u64 >> su) & 1u64 == 0u64) by (bit_vector);
        }
    }
    let mut j: usize = 0;
    while j < szl.len()
        invariant
            szl@.len() <= 8, j <= szl@.len(), sl@.len() == 64,
            forall|i: int, k: int| 0 <= i < k < szl@.len() ==> szl@[i] != szl@[k],
            forall|s: int| 0 <= s < 64 ==> (#[trigger] mask_bit(m, s) <==> exists|x: int| 0 <= x < j && szl@[x] == s),
            forall|s: int| 0 <= s < 64 && #[trigger] mask_bit(m, s) ==> sl@[s] < j && szl@[sl@[s] as int] == s,
        decreases szl@.len() - j,
    {
        let v = szl[j];
        if 0 <= v && v < 64 {
            let ghost m0 = m;
            let ghost sl0 = sl@;
            m = m | (1u64 << (v as u64));
            sl.set(v as usize, j as u8);
            proof {
                assert forall|s: int| 0 <= s < 64 implies (#[trigger] mask_bit(m, s) <==> (mask_bit(m0, s) || s == v as int)) by {
                    let (su, vu) = (s as u64, v as u64);
                    assert(((m0 | (1u64 << vu)) >> su) & 1u64 == 1u64 <==> ((m0 >> su) & 1u64 == 1u64 || su == vu)) by (bit_vector)
                        requires su < 64, vu < 64;
                }
                assert(!mask_bit(m0, v as int)) by {
                    if mask_bit(m0, v as int) {
                        let x = choose|x: int| 0 <= x < j && szl@[x] == v as int;
                        assert(szl@[x] != szl@[j as int]);
                    }
                }
                assert forall|s: int| 0 <= s < 64 implies (#[trigger] mask_bit(m, s) <==> exists|x: int| 0 <= x < j + 1 && szl@[x] == s) by {
                    if mask_bit(m, s) && s != v as int {
                        let x = choose|x: int| 0 <= x < j && szl@[x] == s;
                    }
                    if exists|x: int| 0 <= x < j + 1 && szl@[x] == s {
                        let x = choose|x: int| 0 <= x < j + 1 && szl@[x] == s;
                        if x < j { assert(mask_bit(m0, s)); }
                    }
                }
                assert forall|s: int| 0 <= s < 64 && #[trigger] mask_bit(m, s) implies sl@[s] < j + 1 && szl@[sl@[s] as int] == s by {
                    if s != v as int {
                        assert(mask_bit(m0, s));
                        assert(sl@[s] == sl0[s]);
                    }
                }
            }
        } else {
            proof {
                assert forall|s: int| 0 <= s < 64 implies (#[trigger] mask_bit(m, s) <==> exists|x: int| 0 <= x < j + 1 && szl@[x] == s) by {
                    if exists|x: int| 0 <= x < j + 1 && szl@[x] == s {
                        let x = choose|x: int| 0 <= x < j + 1 && szl@[x] == s;
                        if x == j { assert(false); }
                    }
                }
            }
        }
        j = j + 1;
    }
    proof {
        assert forall|s: int| 0 <= s < 64 implies #[trigger] mask_at(m, sl@, szl@, s) by {
            assert(mask_bit(m, s) <==> exists|x: int| 0 <= x < szl@.len() && szl@[x] == s);
        }
    }
    (m, sl)
}



/// A copy of `v`.
pub fn copy_u8(v: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == v@,
{
    let mut r: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.take(v@.len() as int) =~= v@); }
    r
}

pub fn copy_u32(v: &Vec<u32>) -> (r: Vec<u32>)
    ensures r@ == v@,
{
    let mut r: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.take(v@.len() as int) =~= v@); }
    r
}

pub fn copy_usize(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.take(v@.len() as int) =~= v@); }
    r
}

pub fn copy_bool(v: &Vec<bool>) -> (r: Vec<bool>)
    ensures r@ == v@,
{
    let mut r: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.take(v@.len() as int) =~= v@); }
    r
}

pub fn copy_i64(v: &Vec<i64>) -> (r: Vec<i64>)
    ensures r@ == v@,
{
    let mut r: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.take(i + 1) =~= v@.take(i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.take(v@.len() as int) =~= v@); }
    r
}

/// A copy of a dictionary.
pub fn copy_dict(d: &TextDict) -> (r: TextDict)
    requires d.wf(),
    ensures r.wf(), r.keys() == d.keys(), r.kbytes@ == d.kbytes@,
{
    let r = TextDict { slots: copy_u32(&d.slots), mask: d.mask, koff: copy_usize(&d.koff), kbytes: copy_u8(&d.kbytes) };
    proof {
        assert(r.slots@ == d.slots@ && r.koff@ == d.koff@ && r.kbytes@ == d.kbytes@);
        assert forall|i: int| #[trigger] r.key(i) == d.key(i) by {}
        assert forall|p: int| #[trigger] r.id_at(p) == d.id_at(p) by {}
        assert forall|x: Seq<u8>| #[trigger] r.home(x) == d.home(x) by {}
        assert forall|i: int| #[trigger] r.has_slot(i) == d.has_slot(i) by {}
        assert(r.keys() =~= d.keys());
        assert(r.n() == d.n());
        assert forall|p: int| 0 <= p < r.slots@.len() && r.slots@[p] != 0
            implies r.home(r.key(r.id_at(p))) <= p && forall|q: int| r.home(r.key(r.id_at(p))) <= q < p ==> #[trigger] r.slots@[q] != 0 by {
            assert(d.slots@[p] != 0);
        }
    }
    r
}

/// The rows of the sample: the first `m` rows and every `n / m`-th row; the dictionary grows as needed (a value
/// that does not fit is left out).
pub fn insert_sample(d: &mut TextDict, t: &TextCol, n: usize, m: usize)
    requires old(d).wf(), tcol_wf(*t, n as int), m >= 1,
    ensures final(d).wf(),
{
    let pre = if n < m { n } else { m };
    let mut a: usize = 0;
    while a < pre
        invariant d.wf(), tcol_wf(*t, n as int), pre <= n, a <= pre,
        decreases pre - a,
    {
        let (x, y) = trange(t, a, Ghost(n as int));
        let _ = dict_id(d, t.bytes, x, y);
        a = a + 1;
    }
    if n > m {
        let q = n / m;
        let step = if q / 4 >= 1 { q / 4 } else { 1 };
        proof {
            assert(q <= n) by (nonlinear_arith) requires n > m, m >= 1, q == n / m;
        }
        let mut a: usize = 0;
        while a < n
            invariant d.wf(), tcol_wf(*t, n as int), 1 <= step <= n,
            decreases n - a,
        {
            let (x, y) = trange(t, a, Ghost(n as int));
            let _ = dict_id(d, t.bytes, x, y);
            a = if a <= n - step { a + step } else { n };
        }
    }
}

/// One piece of the sample: the brands and types of rows `lo, lo + step, ..` below `hi`, in dictionaries of its own.
pub struct SampleTask {
    pub brand: TextCol,
    pub ptype: TextCol,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub step: usize,
}

impl WorkerTask for SampleTask {
    type Output = (TextDict, TextDict);

    open spec fn pre(&self) -> bool {
        tcol_wf(self.brand, self.n as int) && tcol_wf(self.ptype, self.n as int) && self.lo <= self.hi <= self.n
            && self.step >= 1
    }

    open spec fn post(&self, out: (TextDict, TextDict)) -> bool {
        out.0.wf() && out.1.wf()
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (TextDict, TextDict)) {
        let SampleTask { brand, ptype, n, lo, hi, step } = self;
        let mut bd = TextDict::new(255);
        let mut td = TextDict::new(4095);
        let mut a = lo;
        while a < hi
            invariant bd.wf(), td.wf(), tcol_wf(brand, n as int), tcol_wf(ptype, n as int), a <= hi, hi <= n, step >= 1,
            decreases hi - a,
        {
            let (x, y) = trange(&brand, a, Ghost(n as int));
            let _ = dict_id(&mut bd, brand.bytes, x, y);
            let (x, y) = trange(&ptype, a, Ghost(n as int));
            let _ = dict_id(&mut td, ptype.bytes, x, y);
            a = if step <= hi - a { a + step } else { hi };
        }
        (bd, td)
    }
}

/// Every key of `src` into `d` (a key that does not fit is left out).
fn merge_dict(d: &mut TextDict, src: &TextDict)
    requires old(d).wf(), src.wf(),
    ensures final(d).wf(),
{
    let n = src.count();
    let kb = src.kbytes.as_slice();
    let mut i: usize = 0;
    while i < n
        invariant d.wf(), src.wf(), n == src.n(), i <= n, kb@ == src.kbytes@,
        decreases n - i,
    {
        let (x, y) = src.key_range(i);
        let _ = dict_id(d, kb, x, y);
        i = i + 1;
    }
}

/// The dictionaries of brands and types from a sample of the `n` part rows, read in parallel: the first `m` rows,
/// and every `n / (4m)`-th row (about `4m` rows), in `workers` pieces.
pub fn sample_dicts(brand: TextCol, ptype: TextCol, n: usize, m: usize, workers: usize, dispatch: &mut Dispatch)
    -> (r: (TextDict, TextDict))
    requires tcol_wf(brand, n as int), tcol_wf(ptype, n as int), 1 <= m, 1 <= workers <= MAX_WORKERS,
    ensures r.0.wf(), r.1.wf(),
{
    let pre = if n < m { n } else { m };
    let mut tasks: Vec<SampleTask> = Vec::new();
    tasks.push(SampleTask { brand, ptype, n, lo: 0, hi: pre, step: 1 });
    if n > m {
        let q = n / m;
        let step = if q / 4 >= 1 { q / 4 } else { 1 };
        let k = workers;
        let w0 = n / k;
        let w = if w0 >= 1 { w0 } else { 1 };
        let mut lo: usize = 0;
        while lo < n
            invariant
                tcol_wf(brand, n as int), tcol_wf(ptype, n as int), step >= 1, w >= 1, lo <= n,
                forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
            decreases n - lo,
        {
            let hi = if w <= n - lo { lo + w } else { n };
            tasks.push(SampleTask { brand, ptype, n, lo, hi, step });
            lo = hi;
        }
    }
    let ghost tv = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return (TextDict::new(255), TextDict::new(4095)); },
    };
    proof {
        assert forall|j: int| 0 <= j < outs@.len() implies (#[trigger] outs@[j]).0.wf() && outs@[j].1.wf() by {
            assert(tv[j].post(outs@[j]));
        }
    }
    let mut bd = TextDict::new(255);
    let mut td = TextDict::new(4095);
    let mut i: usize = 0;
    while i < outs.len()
        invariant bd.wf(), td.wf(), i <= outs@.len(), forall|j: int| 0 <= j < outs@.len() ==> (#[trigger] outs@[j]).0.wf() && outs@[j].1.wf(),
        decreases outs@.len() - i,
    {
        merge_dict(&mut bd, &outs[i].0);
        merge_dict(&mut td, &outs[i].1);
        i = i + 1;
    }
    (bd, td)
}

/// A dictionary with the same keys (same ids) and four times the home slots, or `None`.
pub fn grow_dict(d: &TextDict) -> (r: Option<TextDict>)
    requires d.wf(),
    ensures r matches Some(g) ==> g.wf() && g.keys() == d.keys(),
{
    if d.mask >= 0x400_0000 {
        return None;
    }
    let mut g = TextDict::new(d.mask * 4 + 3);
    let n = d.count();
    let kb = d.kbytes.as_slice();
    let mut i: usize = 0;
    proof { assert(g.keys() =~= d.keys().take(0)); }
    while i < n
        invariant g.wf(), d.wf(), n == d.n(), i <= n, g.keys() == d.keys().take(i as int), kb@ == d.kbytes@,
        decreases n - i,
    {
        let (x, y) = d.key_range(i);
        let ghost before = g.keys();
        let r = g.insert(kb, x, y);
        if r != i as u32 {
            return None;
        }
        proof {
            assert(d.keys()[i as int] == kb@.subrange(x as int, y as int));
            if g.keys() == before {
                assert(r < before.len());
            }
            assert(g.keys() == before.push(d.keys()[i as int]));
            assert(d.keys().take(i + 1) =~= d.keys().take(i as int).push(d.keys()[i as int]));
        }
        i = i + 1;
    }
    proof { assert(d.keys().take(n as int) =~= d.keys()); }
    Some(g)
}

/// Make `b[lo..hi]` a key of `d` (growing `d` when it is full): `false` when the dictionary cannot hold it. The old
/// keys stay a prefix.
pub fn dict_id(d: &mut TextDict, b: &[u8], lo: usize, hi: usize) -> (ok: bool)
    requires old(d).wf(), lo <= hi <= b@.len(),
    ensures final(d).wf(), prefix_of(old(d).keys(), final(d).keys()),
        final(d).keys() == old(d).keys() || final(d).keys() == old(d).keys().push(b@.subrange(lo as int, hi as int)),
{
    let ghost k0 = d.keys();
    proof { assert(k0.take(k0.len() as int) =~= k0); }
    // Keep at most one key per two home slots, so that probe paths stay short.
    if d.count() >= d.mask / 2 {
        match grow_dict(d) {
            Some(g) => { *d = g; },
            None => {},
        }
    }
    let mut tries: usize = 0;
    while tries < 8
        invariant d.wf(), lo <= hi <= b@.len(), prefix_of(k0, d.keys()), k0 == old(d).keys(), d.keys() == k0,
        decreases 8 - tries,
    {
        let ghost k1 = d.keys();
        let r = d.insert(b, lo, hi);
        if r != ABSENT {
            proof {
                if d.keys() != k1 {
                    assert(d.keys() == k1.push(b@.subrange(lo as int, hi as int)));
                    assert(d.keys().take(k0.len() as int) =~= k1.take(k0.len() as int));
                }
            }
            return true;
        }
        match grow_dict(d) {
            Some(g) => { *d = g; },
            None => { return false; },
        }
        tries = tries + 1;
    }
    false
}

/// The brand flags of the entries from `f.len()` on.
pub fn extend_brand_flags(bd: &TextDict, p0: &[u8], f: &mut Vec<bool>)
    requires bd.wf(), old(f)@.len() <= bd.n(),
        forall|i: int| 0 <= i < old(f)@.len() ==> #[trigger] old(f)@[i] == (bd.keys()[i] == p0@),
    ensures final(f)@.len() == bd.n(), forall|i: int| 0 <= i < bd.n() ==> #[trigger] final(f)@[i] == (bd.keys()[i] == p0@),
{
    let n = bd.count();
    let plen = p0.len();
    let mut i: usize = f.len();
    while i < n
        invariant bd.wf(), n == bd.n(), plen == p0@.len(), i <= n, f@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] f@[j] == (bd.keys()[j] == p0@),
        decreases n - i,
    {
        let (x, y) = bd.key_range(i);
        let e = vec_bytes_eq_range(&bd.kbytes, x, y, p0, 0, plen);
        proof { assert(p0@.subrange(0, plen as int) =~= p0@); }
        f.push(e);
        i = i + 1;
    }
}

/// The type flags of the entries from `f.len()` on (`LIKE $2` with the backslash escape, any pattern): the pattern
/// is split into tokens once, then each entry is matched against the tokens.
pub fn extend_type_flags(td: &TextDict, p1: &[u8], f: &mut Vec<bool>)
    requires td.wf(), old(f)@.len() <= td.n(),
        forall|i: int| 0 <= i < old(f)@.len() ==> #[trigger] old(f)@[i] == (like_res(td.keys()[i], p1@) == Ok::<Val, SqlError>(Val::Bool(true))),
    ensures final(f)@.len() == td.n(),
        forall|i: int| 0 <= i < td.n() ==> #[trigger] final(f)@[i] == (like_res(td.keys()[i], p1@) == Ok::<Val, SqlError>(Val::Bool(true))),
{
    let pv = copy_bytes(p1, 0, p1.len());
    let pc = chars_exec(&pv);
    let escv: Vec<u8> = vec![92u8];
    let ghost ev = escv@;
    let esc: Option<Vec<u8>> = Some(escv);
    let toks = like_tokens_exec(&pc, &esc);
    let ghost tk = like_tokens(chars(p1@), Some(backslash_char()), 0);
    proof {
        lemma_escape_backslash();
        assert(p1@.subrange(0, p1@.len() as int) =~= p1@);
        assert(ev =~= backslash_char());
        assert(view_toks(toks@) == tk);
        assert(backslash() =~= seq![92u8]);
    }
    let n = td.count();
    let mut i: usize = f.len();
    while i < n
        invariant td.wf(), n == td.n(), i <= n, f@.len() == i, view_toks(toks@) == tk,
            tk == like_tokens(chars(p1@), Some(backslash_char()), 0),
            chars(seq![92u8]) == seq![backslash_char()], escape_of(chars(seq![92u8])) == Some(backslash_char()),
            backslash() == seq![92u8],
            forall|j: int| 0 <= j < i ==> #[trigger] f@[j] == (like_res(td.keys()[j], p1@) == Ok::<Val, SqlError>(Val::Bool(true))),
        decreases n - i,
    {
        let (x, y) = td.key_range(i);
        let v = copy_bytes(td.kbytes.as_slice(), x, y);
        let tc = chars_exec(&v);
        let r = like_mt_exec(&tc, &toks, 0, 0);
        let hit = match r { Ok(LikeRes::Match) => true, _ => false };
        proof {
            let key = td.keys()[i as int];
            assert(v@ == key);
            assert(like_res(key, p1@) == like_value(Val::Text(key), Val::Text(p1@), Val::Text(backslash())));
            assert(hit == (like_res(key, p1@) == Ok::<Val, SqlError>(Val::Bool(true))));
        }
        f.push(hit);
        i = i + 1;
    }
}

/// The shared inputs of the part tasks: the dictionaries (moved in, as `MultiDict`s without segments) and their
/// caches.
pub fn make_ctx(c: &Cols, szl: &Vec<i64>, smask: u64, sslot: &Vec<u8>, bd: TextDict, td: TextDict, bskip: &Vec<bool>,
    tskip: &Vec<bool>, plan: Plan, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (x: PartCtx)
    requires
        bd.wf(), td.wf(), td.n() < TID_LIMIT,
        cols_ok(*c, sv), stores_wf(sv), c.np < 0x1_0000_0000,
        sizes_ok(szl@, ps), mask_ok(smask, sslot@, szl@),
        flags_ok(bd.keys(), td.keys(), bskip@, tskip@, ps),
        plan_wf(plan), forall|a: int| 0 <= a < c.np ==> 0 <= #[trigger] plan_part(plan, p_keys(sv)[a]),
    ensures
        ctx_ok(x), x.c == *c, x.szl@ == szl@, x.bdict.keys() == bd.keys(), x.tdict.keys() == td.keys(), x.plan == plan,
        x.sv@ == sv, x.ps@ == ps, x.bdict.segs@.len() == 0, x.tdict.segs@.len() == 0,
        x.bdict.base.keys() == bd.keys(), x.tdict.base.keys() == td.keys(), x.bskip@ == bskip@, x.tskip@ == tskip@,
{
    let bcache = build_cache(&bd);
    let tcache = build_cache(&td);
    let ghost (kb, kt) = (bd.keys(), td.keys());
    let b2 = MultiDict::from_base(Arc::new(bd));
    let t2 = MultiDict::from_base(Arc::new(td));
    let x = PartCtx {
        c: *c, szl: copy_i64(szl), smask, sslot: copy_u8(sslot), bdict: Arc::new(b2), tdict: Arc::new(t2),
        bcache: Arc::new(bcache), tcache: Arc::new(tcache), bskip: Arc::new(copy_bool(bskip)), tskip: Arc::new(copy_bool(tskip)),
        plan, sv: Ghost(sv), ps: Ghost(ps),
    };
    proof {
        assert(x.tdict.n() == kt.len());
    }
    x
}

/// A word cache of keys `k0` serves any keys that extend `k0`.
pub proof fn lemma_cache_grow(c: &WordCache, k0: Seq<Seq<u8>>, k: Seq<Seq<u8>>)
    requires c.wf(k0), prefix_of(k0, k),
    ensures c.wf(k),
{
    assert forall|p: int| 0 <= p <= c.mask implies #[trigger] c.slot_ok(k, p) by {
        assert(c.slot_ok(k0, p));
        if c.cell(p, 0) != 0 {
            let i = c.cell(p, 5) as int;
            assert(k.take(k0.len() as int)[i] == k[i]);
        }
    }
}

/// The context of `ctx` with completed dictionaries (whose keys extend those of `ctx`) and their flags; the word
/// caches of `ctx` are shared.
pub fn make_ctx2(ctx: &PartCtx, bd: MultiDict, td: MultiDict, bskip: Vec<bool>, tskip: Vec<bool>) -> (x: PartCtx)
    requires
        ctx_ok(*ctx), bd.wf(), td.wf(), td.n() < TID_LIMIT,
        prefix_of(ctx.bdict.keys(), bd.keys()), prefix_of(ctx.tdict.keys(), td.keys()),
        flags_ok(bd.keys(), td.keys(), bskip@, tskip@, ctx.ps@),
    ensures
        ctx_ok(x), x.c == ctx.c, x.szl@ == ctx.szl@, x.bdict.keys() == bd.keys(), x.tdict.keys() == td.keys(),
        x.plan == ctx.plan, x.sv@ == ctx.sv@, x.ps@ == ctx.ps@,
{
    let x = PartCtx {
        c: ctx.c, szl: copy_i64(&ctx.szl), smask: ctx.smask, sslot: copy_u8(&ctx.sslot), bdict: Arc::new(bd),
        tdict: Arc::new(td), bcache: ctx.bcache.clone(), tcache: ctx.tcache.clone(), bskip: Arc::new(bskip),
        tskip: Arc::new(tskip), plan: ctx.plan, sv: ctx.sv, ps: ctx.ps,
    };
    proof {
        lemma_cache_grow(&ctx.bcache, ctx.bdict.keys(), bd.keys());
        lemma_cache_grow(&ctx.tcache, ctx.tdict.keys(), td.keys());
    }
    x
}

/// A key of `a` that is a prefix of the distinct keys `b` keeps its position.
pub proof fn lemma_prefix_index(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>, x: Seq<u8>)
    requires prefix_of(a, b), distinct_keys(b), a.contains(x),
    ensures key_index(b, x) == key_index(a, x), b.contains(x),
{
    let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
    assert(b[i] == a[i]);
    lemma_find_index(b, x, i);
    assert(distinct_keys(a)) by {
        assert forall|p: int, q: int| 0 <= p < q < a.len() implies a[p] != a[q] by { assert(a[p] == b[p] && a[q] == b[q]); }
    }
    lemma_find_index(a, x, i);
}

} // verus!
