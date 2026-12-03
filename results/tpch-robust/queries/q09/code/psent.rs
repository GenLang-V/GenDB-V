//! The partsupp records of the matching parts and their hash index, read by the lineitem scan.
//!
//! - Nation groups (`NGroups`): the group slots `0..ng` of the nation groups (rows with equal names, named by their
//!   first row, `answer::nrep`), each nation row's slot, and a hash index of the nation keys.
//! - Part matching (`PMatch`): when `p_partkey` is `pbase + row` (checked on the data) the part bitmap answers by
//!   subtraction; otherwise a hash index of the matching parts' keys (records `[pk, pk, row, 0]`) behind a bit filter.
//! - Supplier rows (`SLook`): by subtraction when `s_suppkey` is `sbase + row` (checked), else a hash index.
//! - Records (`PsTask`): one per partsupp row whose part matches and whose supplier and supplier nation exist
//!   (`ps_chain`): `[ps_partkey, ps_suppkey, ps_supplycost, group slot]` (`rec_is`), in chunks of consecutive
//!   partsupp row ranges (each task allocates its chunk); their hash index on `(ps_partkey, ps_suppkey)` finds a
//!   lineitem's record (`recs_ok`). No order or count of partsupp rows per part is assumed.
//! - Key filters (`KFilter`): a bit per hashed first key of a record chunk set; a clear bit proves the key absent.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::agent::tables::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::partmatch::*;
use crate::agent::common::bits::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::hindex::*;

verus! {

/// A positional key column holds `k` exactly in `base .. base + len`, at row `k - base`.
pub proof fn lemma_positional(keys: Seq<i64>, base: int, k: i64)
    requires positional(keys, base), keys_unique(keys),
    ensures
        has_key(keys, k) == (base <= k < base + keys.len()),
        has_key(keys, k) ==> key_row(keys, k) == k - base,
{
    if base <= k < base + keys.len() {
        let r = k - base;
        assert(keys[r] as int == base + r);
        assert(has_key(keys, k));
    }
    lemma_key_row(keys, k);
    if has_key(keys, k) {
        let j = key_row(keys, k);
        assert(keys[j] as int == base + j);
    }
}

// ------------------------------------------------------------------------------------------------ chunks

/// Field `f` of record `i` of a chunk of 4-value records.
pub open spec fn r4(v: Seq<i64>, i: int, f: int) -> i64 { v[4 * i + f] }

/// The chunk of a task output: its first `4 n` values (all of them when `4 n` exceeds the length).
pub open spec fn chunk_of(o: (Vec<i64>, usize)) -> Seq<i64> {
    if 4 * o.1 <= o.0@.len() { o.0@.subrange(0, 4 * o.1 as int) } else { o.0@ }
}

/// The task outputs as chunks of records, in task order.
pub fn chunks_of(outs: Vec<(Vec<i64>, usize)>) -> (ch: Vec<Vec<i64>>)
    ensures ch@.len() == outs@.len(), forall|t: int| 0 <= t < outs@.len() ==> (#[trigger] ch@[t])@ == chunk_of(outs@[t]),
{
    let ghost ov = outs@;
    let n = outs.len();
    let mut outs = outs;
    let mut ch: Vec<Vec<i64>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n == ov.len(), outs@ == ov.subrange(i as int, n as int), ch@.len() == i,
            forall|t: int| 0 <= t < i ==> (#[trigger] ch@[t])@ == chunk_of(ov[t]),
        decreases n - i,
    {
        let (v, m) = outs.remove(0);
        proof { assert((v, m) == ov[i as int]); assert(outs@ =~= ov.subrange(i + 1, n as int)); }
        let mut v = v;
        if m <= v.len() / 4 {
            v.truncate(4 * m);
        }
        proof { assert(v@ =~= chunk_of(ov[i as int])); }
        ch.push(v);
        i = i + 1;
    }
    ch
}

/// The chunk source's record `id` is record `id % 2^32` of task output `id / 2^32`.
pub proof fn lemma_chunk_rec(outs: Seq<(Vec<i64>, usize)>, ks: KeySrc, id: int)
    requires
        ks matches KeySrc::Chunks { ch, nch } && ch@.len() == outs.len() && nch == outs.len()
            && forall|t: int| 0 <= t < outs.len() ==> (#[trigger] ch@[t])@ == chunk_of(outs[t]),
        forall|t: int| 0 <= t < outs.len() ==> 4 * (#[trigger] outs[t]).1 <= outs[t].0@.len(),
        ks_valid(ks, id),
    ensures ({
        let t = id / (HI as int);
        let i = id % (HI as int);
        &&& 0 <= t < outs.len() && 0 <= i < outs[t].1
        &&& ks_k1(ks, id) == outs[t].0@[4 * i] && ks_k2(ks, id) == outs[t].0@[4 * i + 1]
    }),
{
    let t = id / (HI as int);
    let i = id % (HI as int);
    match ks {
        KeySrc::Chunks { ch, nch } => {
            assert(ch@[t]@ == outs[t].0@.subrange(0, 4 * outs[t].1 as int));
            assert(4 * i + 4 <= 4 * outs[t].1);
        },
        _ => {},
    }
}

// ------------------------------------------------------------------------------------------------ key filter

/// A bit per hashed first key of the records (`on`): a clear bit proves that no record has that key. It lets a
/// probe skip the record table without reading it (`kf_test`).
pub struct KFilter {
    pub on: bool,
    pub bits: Vec<u64>,
}

/// The filter bit of key `k` among `nbits` bits.
pub open spec fn fidx(k: i64, nbits: int) -> int {
    (((k as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64) as int * nbits / 0x1_0000_0000_0000_0000
}

pub open spec fn kf_ok(f: KFilter, ks: KeySrc) -> bool {
    f.on ==> {
        &&& 1 <= f.bits@.len() <= 0x100_0000
        &&& forall|id: int| #[trigger] ks_valid(ks, id) ==> word_bit(f.bits@, fidx(ks_k1(ks, id), 64 * f.bits@.len() as int))
    }
}

fn fidx_exec(k: i64, nbits: u64) -> (i: usize)
    requires 64 <= nbits <= 0x4000_0000,
    ensures i as int == fidx(k, nbits as int), i < nbits,
    no_unwind
{
    let h = ((k as u64) as u128 * 0x9E37_79B9_7F4A_7C15u128) as u64;
    proof {
        assert(h as int * nbits as int <= 0x1_0000_0000_0000_0000 * 0x4000_0000) by (nonlinear_arith) requires h < 0x1_0000_0000_0000_0000, nbits <= 0x4000_0000;
        assert((h as int * nbits as int) / 0x1_0000_0000_0000_0000 < nbits as int) by (nonlinear_arith) requires h < 0x1_0000_0000_0000_0000, nbits >= 1;
    }
    ((h as u128 * nbits as u128) / 0x1_0000_0000_0000_0000u128) as usize
}

/// `false` only when no record has first key `k`.
pub fn kf_test(f: &KFilter, ks: &KeySrc, k: i64) -> (r: bool)
    requires kf_ok(*f, *ks),
    ensures !r ==> forall|id: int| #[trigger] ks_valid(*ks, id) ==> ks_k1(*ks, id) != k,
    no_unwind
{
    if !f.on {
        return true;
    }
    let nbits = 64 * f.bits.len() as u64;
    let i = fidx_exec(k, nbits);
    let w = f.bits[i / 64];
    let r = (w >> ((i % 64) as u64)) & 1 == 1;
    proof {
        if !r {
            assert forall|id: int| #[trigger] ks_valid(*ks, id) implies ks_k1(*ks, id) != k by {
                assert(word_bit(f.bits@, fidx(ks_k1(*ks, id), 64 * f.bits@.len() as int)));
            }
        }
    }
    r
}

proof fn lemma_or_bit(m: u64, t: u64, u: u64)
    requires t < 64, u < 64,
    ensures bit(m | (1u64 << t), u) == (bit(m, u) || u == t),
{
    assert(((m | (1u64 << t)) >> u) & 1u64 == 1u64 <==> (((m >> u) & 1u64 == 1u64) || u == t)) by (bit_vector) requires t < 64, u < 64;
}

/// The filter of the records' first keys: on when there are at most `2^21` records; about 8 bits per record (at most
/// 2 MB, inside a core's L2 share), so that few rows of other parts reach the record probe.
pub fn key_filter(ks: &KeySrc) -> (f: KFilter)
    requires ks_wf(*ks),
    ensures kf_ok(f, *ks),
{
    key_filter_sized(ks, 8, 0x20_0000)
}

/// The filter of the records' first keys with about `per` bits per record (at least 4096 bits), on when there are
/// at most `maxrec` records.
pub fn key_filter_sized(ks: &KeySrc, per: usize, maxrec: usize) -> (f: KFilter)
    requires ks_wf(*ks), 1 <= per <= 64, maxrec <= 0x100_0000,
    ensures kf_ok(f, *ks),
{
    let ch: &Vec<Vec<i64>> = match ks {
        KeySrc::Chunks { ch, nch } => &**ch,
        _ => { return KFilter { on: false, bits: Vec::new() }; },
    };
    let nch = ch.len();
    let mut nrec: usize = 0;
    let mut c: usize = 0;
    while c < nch
        invariant c <= nch, nch == ch@.len(), nrec <= maxrec,
        decreases nch - c,
    {
        let l = ch[c].len() / 4;
        if l > maxrec - nrec { return KFilter { on: false, bits: Vec::new() }; }
        nrec = nrec + l;
        c = c + 1;
    }
    let mut nw: usize = 64;
    proof { assert(per * nrec <= 0x4000_0000) by (nonlinear_arith) requires per <= 64, nrec <= 0x100_0000; }
    while nw * 64 < per * nrec && nw <= 0x80_0000
        invariant 64 <= nw <= 0x100_0000, nrec <= maxrec, maxrec <= 0x100_0000, per <= 64, per * nrec <= 0x4000_0000,
        decreases 0x100_0000 - nw,
    {
        nw = nw * 2;
    }
    let mut bits = zeros_u64(nw);
    let nbits = 64 * nw as u64;
    let mut c: usize = 0;
    while c < nch
        invariant
            c <= nch, nch == ch@.len(), bits@.len() == nw, 64 <= nw <= 0x100_0000, nbits == 64 * nw, ks_wf(*ks),
            ks matches KeySrc::Chunks { ch: chs, nch: nc } && chs@ == ch@ && nc == nch,
            forall|id: int| #[trigger] ks_valid(*ks, id) && id / (HI as int) < c ==> word_bit(bits@, fidx(ks_k1(*ks, id), nbits as int)),
        decreases nch - c,
    {
        let v: &Vec<i64> = &ch[c];
        let vl = v.len();
        let n4 = vl / 4;
        let mut i: usize = 0;
        while i < n4
            invariant
                c < nch, nch == ch@.len(), bits@.len() == nw, 64 <= nw <= 0x100_0000, nbits == 64 * nw, n4 == v@.len() / 4,
                vl == v@.len(),
                v@ == ch@[c as int]@, ks_wf(*ks),
                ks matches KeySrc::Chunks { ch: chs, nch: nc } && chs@ == ch@ && nc == nch,
                forall|id: int| #[trigger] ks_valid(*ks, id) && (id / (HI as int) < c || id / (HI as int) == c && id % (HI as int) < i)
                    ==> word_bit(bits@, fidx(ks_k1(*ks, id), nbits as int)),
            decreases n4 - i,
        {
            proof { assert(4 * i + 3 < vl) by (nonlinear_arith) requires i < n4, n4 == vl / 4; }
            let j = fidx_exec(v[4 * i], nbits);
            let w = bits[j / 64];
            let ghost b0 = bits@;
            bits.set(j / 64, w | (1u64 << ((j % 64) as u64)));
            proof {
                assert forall|id: int| #[trigger] ks_valid(*ks, id) && (id / (HI as int) < c || id / (HI as int) == c && id % (HI as int) < i + 1)
                    implies word_bit(bits@, fidx(ks_k1(*ks, id), nbits as int)) by {
                    let u = fidx(ks_k1(*ks, id), nbits as int);
                    if id / (HI as int) == c && id % (HI as int) == i {
                        assert(ks_k1(*ks, id) == v@[4 * i]);
                        assert(u == j);
                        lemma_or_bit(w, (j % 64) as u64, (j % 64) as u64);
                    } else {
                        assert(word_bit(b0, u));
                        if u / 64 == j / 64 {
                            lemma_or_bit(w, (j % 64) as u64, (u % 64) as u64);
                        }
                    }
                }
            }
            i = i + 1;
        }
        proof {
            assert forall|id: int| #[trigger] ks_valid(*ks, id) && id / (HI as int) < c + 1 implies word_bit(bits@, fidx(ks_k1(*ks, id), nbits as int)) by {
                if id / (HI as int) == c { assert(4 * (id % (HI as int)) + 4 <= v@.len()); }
            }
        }
        c = c + 1;
    }
    proof {
        assert forall|id: int| #[trigger] ks_valid(*ks, id) implies word_bit(bits@, fidx(ks_k1(*ks, id), 64 * bits@.len() as int)) by {}
    }
    KFilter { on: true, bits }
}

// ------------------------------------------------------------------------------------------------ nation groups

pub struct NGroups {
    pub greps: Vec<usize>,
    pub gslot: Vec<u32>,
    pub hn: HIndex,
}

pub open spec fn nkeys(c: Cols) -> KeySrc { KeySrc::Cols { k1: c.nkey, k2: c.nkey, n: c.nn } }

pub open spec fn ngroups_ok(g: NGroups, c: Cols, sv: StoresView) -> bool {
    &&& 1 <= g.greps@.len() <= 0x1000_0000 && g.gslot@.len() == c.nn
    &&& forall|i: int| 0 <= i < g.greps@.len() ==> #[trigger] g.greps@[i] < c.nn && nrep(sv, g.greps@[i] as int) == g.greps@[i]
    &&& forall|i: int, j: int| 0 <= i < j < g.greps@.len() ==> g.greps@[i] < g.greps@[j]
    &&& forall|a: int| 0 <= a < c.nn ==> (#[trigger] g.gslot@[a]) < g.greps@.len() && g.greps@[g.gslot@[a] as int] as int == nrep(sv, a)
    &&& hidx_ok(g.hn, nkeys(c)) && c.nn < ID_LIMIT
}

/// The nation groups (`reps[a] == nrep(a)`, at least one nation row).
pub fn nation_groups(c: &Cols, reps: &Vec<usize>, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<NGroups>, WorkerFailure>)
    requires
        cols_ok(*c, sv), c.nn >= 1, reps@.len() == c.nn, 1 <= workers <= MAX_WORKERS,
        forall|a: int| 0 <= a < c.nn ==> #[trigger] reps@[a] as int == nrep(sv, a),
    ensures r matches Ok(Some(g)) ==> ngroups_ok(g, *c, sv),
{
    let nn = c.nn;
    if nn >= 0x1000_0000 {
        return Ok(None);
    }
    let mut greps: Vec<usize> = Vec::new();
    let mut slot_of: Vec<u32> = zeros_u32(nn);
    let mut gslot: Vec<u32> = Vec::new();
    let mut a: usize = 0;
    while a < nn
        invariant
            a <= nn, nn == c.nn, nn < 0x1000_0000, reps@.len() == nn, slot_of@.len() == nn, gslot@.len() == a, greps@.len() <= a,
            forall|a2: int| 0 <= a2 < nn ==> #[trigger] reps@[a2] as int == nrep(sv, a2),
            forall|i: int| 0 <= i < greps@.len() ==> #[trigger] greps@[i] < a && nrep(sv, greps@[i] as int) == greps@[i]
                && slot_of@[greps@[i] as int] == i,
            forall|i: int, j: int| 0 <= i < j < greps@.len() ==> greps@[i] < greps@[j],
            forall|x: int| 0 <= x < a && nrep(sv, x) == x ==> #[trigger] slot_of@[x] < greps@.len() && greps@[slot_of@[x] as int] == x,
            forall|x: int| 0 <= x < a ==> (#[trigger] gslot@[x]) < greps@.len() && greps@[gslot@[x] as int] as int == nrep(sv, x),
        decreases nn - a,
    {
        let rp = reps[a];
        proof { lemma_nrep(sv, a as int); lemma_nrep_eq(sv, a as int, a as int); }
        if rp == a {
            let ghost g0 = greps@;
            let ghost s0 = slot_of@;
            slot_of.set(a, greps.len() as u32);
            greps.push(a);
            proof {
                assert forall|i: int| 0 <= i < greps@.len() implies #[trigger] greps@[i] < a + 1 && nrep(sv, greps@[i] as int) == greps@[i]
                    && slot_of@[greps@[i] as int] == i by {
                    if i < g0.len() { assert(greps@[i] == g0[i]); assert(g0[i] < a); }
                }
            }
        }
        proof {
            assert(rp as int <= a);
            assert(nrep(sv, rp as int) == rp);
        }
        let sl = slot_of[rp];
        gslot.push(sl);
        proof {
            assert forall|x: int| 0 <= x < a + 1 && nrep(sv, x) == x implies #[trigger] slot_of@[x] < greps@.len() && greps@[slot_of@[x] as int] == x by {
                if x == a {}
            }
            assert forall|x: int| 0 <= x < a + 1 implies (#[trigger] gslot@[x]) < greps@.len() && greps@[gslot@[x] as int] as int == nrep(sv, x) by {
                if x == a { assert(gslot@[x] == sl); }
            }
        }
        a = a + 1;
    }
    proof {
        assert(c.nkey@.len() == nn);
    }
    // a large nation table: its key index built in parallel
    let bw = if nn > 0x1_0000 { workers } else { 1 };
    let hn = match build(KeySrc::Cols { k1: c.nkey, k2: c.nkey, n: nn }, bw, dispatch) {
        Ok(Some(h)) => h,
        Ok(None) => { return Ok(None); },
        Err(e) => { return Err(e); },
    };
    if greps.len() == 0 { return Ok(None); }
    Ok(Some(NGroups { greps, gslot, hn }))
}

/// The group slot of supplier row `s`'s nation, if that nation exists.
pub fn supp_slot(c: &Cols, g: &NGroups, s: usize, Ghost(sv): Ghost<StoresView>) -> (r: Option<u32>)
    requires cols_ok(*c, sv), ngroups_ok(*g, *c, sv), s < c.ns,
    ensures
        r matches Some(x) ==> has_key(nk(sv), sn(sv)[s as int]) && x < g.greps@.len()
            && g.greps@[x as int] as int == nrep(sv, key_row(nk(sv), sn(sv)[s as int])),
        r is None ==> !has_key(nk(sv), sn(sv)[s as int]),
    no_unwind
{
    let k = c.snat[s];
    let ks = KeySrc::Cols { k1: c.nkey, k2: c.nkey, n: c.nn };
    match find(&g.hn, &ks, k, k) {
        Some(id) => {
            proof { lemma_key_row(nk(sv), k); }
            Some(g.gslot[id as usize])
        },
        None => {
            proof {
                if has_key(nk(sv), k) {
                    let j = choose|j: int| 0 <= j < nk(sv).len() && #[trigger] nk(sv)[j] == k;
                    assert(ks_valid(ks, j));
                }
            }
            None
        },
    }
}

// ------------------------------------------------------------------------------------------------ suppliers

pub enum SLook {
    Pos { sbase: i64 },
    Hash(HIndex),
}

pub open spec fn skeys(c: Cols) -> KeySrc { KeySrc::Cols { k1: c.skey, k2: c.skey, n: c.ns } }

pub open spec fn slook_ok(sl: SLook, c: Cols, sv: StoresView) -> bool {
    match sl {
        SLook::Pos { sbase } => positional(sk(sv), sbase as int) && 0 <= sbase && sbase + c.ns < i64::MAX,
        SLook::Hash(h) => hidx_ok(h, skeys(c)) && c.ns < ID_LIMIT,
    }
}

/// The supplier row holding `key`.
pub fn slook_find(sl: &SLook, c: &Cols, key: i64, Ghost(sv): Ghost<StoresView>) -> (r: Option<usize>)
    requires cols_ok(*c, sv), slook_ok(*sl, *c, sv),
    ensures
        r matches Some(s) ==> s < c.ns && sk(sv)[s as int] == key,
        r is None ==> !has_key(sk(sv), key),
    no_unwind
{
    match sl {
        SLook::Pos { sbase } => {
            proof { lemma_positional(sk(sv), *sbase as int, key); }
            if key < *sbase || key - *sbase >= c.ns as i64 {
                None
            } else {
                let s = (key - *sbase) as usize;
                proof { assert(sk(sv)[s as int] as int == *sbase + s); }
                Some(s)
            }
        },
        SLook::Hash(h) => {
            let ks = KeySrc::Cols { k1: c.skey, k2: c.skey, n: c.ns };
            match find(h, &ks, key, key) {
                Some(id) => Some(id as usize),
                None => {
                    proof {
                        if has_key(sk(sv), key) {
                            let j = choose|j: int| 0 <= j < sk(sv).len() && #[trigger] sk(sv)[j] == key;
                            assert(ks_valid(ks, j));
                        }
                    }
                    None
                },
            }
        },
    }
}

/// The supplier lookup: by subtraction when the keys are positional, else a hash index.
pub fn supplier_lookup(c: &Cols, workers: usize, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>)
    -> (r: Result<Option<SLook>, WorkerFailure>)
    requires cols_ok(*c, sv), 1 <= workers <= MAX_WORKERS, c.ns >= 1,
    ensures r matches Ok(Some(sl)) ==> slook_ok(sl, *c, sv),
{
    let ns = c.ns;
    let sbase = c.skey[0];
    if 0 <= sbase && (sbase as i128) + (ns as i128) < i64::MAX as i128 {
        if positional_check(c.skey, ns, sbase) {
            return Ok(Some(SLook::Pos { sbase }));
        }
    }
    if ns as u64 >= 0xFF_0000_0000u64 {
        return Ok(None);
    }
    match build(KeySrc::Cols { k1: c.skey, k2: c.skey, n: ns }, workers, dispatch) {
        Ok(Some(h)) => Ok(Some(SLook::Hash(h))),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ------------------------------------------------------------------------------------------------ part matching

pub enum PMatch {
    Pos { pbase: i64 },
    Hash { h: HIndex, ks: KeySrc, kf: KFilter },
}

/// Record `id` of the matching-part chunks: a matching part row `r` and its key.
pub open spec fn pm_rec_ok(ks: KeySrc, id: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    match ks {
        KeySrc::Chunks { ch, nch } => {
            let r = ch@[id / (HI as int)]@[4 * (id % (HI as int)) + 2] as int;
            0 <= r < n_p(sv) && match_bit(sv, ps, r) && ks_k1(ks, id) == pk(sv)[r] && ks_k2(ks, id) == pk(sv)[r]
        },
        _ => false,
    }
}

pub open spec fn pmatch_ok(pm: PMatch, bits: Seq<u64>, c: Cols, sv: StoresView, ps: Seq<Literal>) -> bool {
    match pm {
        PMatch::Pos { pbase } => positional(pk(sv), pbase as int) && 0 <= pbase && pbase + c.np < i64::MAX && bits_ok(bits, sv, ps),
        PMatch::Hash { h, ks, kf } => {
            &&& ks is Chunks && ks_wf(ks) && hidx_ok(h, ks) && kf_ok(kf, ks)
            &&& forall|id: int| #[trigger] ks_valid(ks, id) ==> pm_rec_ok(ks, id, sv, ps)
            &&& forall|r: int| 0 <= r < n_p(sv) && #[trigger] match_bit(sv, ps, r) ==> ks_has(ks, pk(sv)[r], pk(sv)[r])
        },
    }
}

/// Part key `key` is a part's whose name matches.
pub open spec fn key_matches(sv: StoresView, ps: Seq<Literal>, key: i64) -> bool {
    has_key(pk(sv), key) && match_bit(sv, ps, key_row(pk(sv), key))
}

pub fn pmatch_test(pm: &PMatch, bits: &Vec<u64>, c: &Cols, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: bool)
    requires cols_ok(*c, sv), pmatch_ok(*pm, bits@, *c, sv, ps),
    ensures r == key_matches(sv, ps, key),
    no_unwind
{
    match pm {
        PMatch::Pos { pbase } => {
            proof { lemma_positional(pk(sv), *pbase as int, key); }
            if key < *pbase || key - *pbase >= c.np as i64 {
                false
            } else {
                let r = (key - *pbase) as usize;
                proof { assert(word_bit(bits@, r as int) == match_bit(sv, ps, r as int)); }
                (bits[r / 64] >> ((r % 64) as u64)) & 1 == 1
            }
        },
        PMatch::Hash { h, ks, kf } => {
            if !kf_test(kf, ks, key) {
                proof {
                    if key_matches(sv, ps, key) {
                        lemma_key_row(pk(sv), key);
                        let r = key_row(pk(sv), key);
                        assert(ks_has(*ks, pk(sv)[r], pk(sv)[r]));
                        let id = choose|id: int| #[trigger] ks_valid(*ks, id) && ks_k1(*ks, id) == pk(sv)[r] && ks_k2(*ks, id) == pk(sv)[r];
                        assert(ks_k1(*ks, id) != key);
                    }
                }
                return false;
            }
            match find(h, ks, key, key) {
                Some(id) => {
                    proof {
                        assert(pm_rec_ok(*ks, id as int, sv, ps));
                        lemma_key_row(pk(sv), key);
                    }
                    true
                },
                None => {
                    proof {
                        if key_matches(sv, ps, key) {
                            lemma_key_row(pk(sv), key);
                            let r = key_row(pk(sv), key);
                            assert(ks_has(*ks, pk(sv)[r], pk(sv)[r]));
                        }
                    }
                    false
                },
            }
        },
    }
}

/// The matching-part records of bitmap words `w0..w1`: `[pk, pk, row, 0]` per set bit, in row order, appended to a
/// chunk that the task allocates in `run`.
pub struct PmTask {
    pub c: Cols,
    pub bits: Arc<Vec<u64>>,
    pub w0: usize,
    pub w1: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// Record `i` of `out`: a matching part row and its key twice.
pub open spec fn pm_out_ok(out: Seq<i64>, i: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    let r = out[4 * i + 2] as int;
    0 <= r < n_p(sv) && match_bit(sv, ps, r) && out[4 * i] == pk(sv)[r] && out[4 * i + 1] == pk(sv)[r]
}

impl WorkerTask for PmTask {
    type Output = (Vec<i64>, usize);

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && bits_ok(self.bits@, self.sv@, self.ps@)
        &&& self.w0 <= self.w1 <= self.bits@.len()
        &&& self.w1 < 0x100_0000
    }

    open spec fn post(&self, out: (Vec<i64>, usize)) -> bool {
        &&& 4 * out.1 <= out.0@.len() && out.1 < 0x1_0000_0000
        &&& forall|i: int| 0 <= i < out.1 ==> #[trigger] pm_out_ok(out.0@, i, self.sv@, self.ps@)
        &&& forall|r: int| 64 * self.w0 <= r < 64 * self.w1 && r < n_p(self.sv@) && #[trigger] match_bit(self.sv@, self.ps@, r) ==>
            exists|i: int| 0 <= i < out.1 && #[trigger] r4(out.0@, i, 2) == r
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w0 as u64, self.w1 as u64)
    }

    fn run(self) -> (out: (Vec<i64>, usize)) {
        let PmTask { c, bits, w0, w1, sv, ps } = self;
        let ghost sv = sv@;
        let ghost ps = ps@;
        let bits: &Vec<u64> = &*bits;
        let mut out: Vec<i64> = Vec::with_capacity(256 * (w1 - w0));
        let mut n: usize = 0;
        let mut w = w0;
        while w < w1
            invariant
                w0 <= w <= w1 <= bits@.len(), w1 < 0x100_0000, out@.len() == 4 * n, n <= 64 * (w - w0),
                cols_ok(c, sv), bits_ok(bits@, sv, ps),
                forall|i: int| 0 <= i < n ==> #[trigger] pm_out_ok(out@, i, sv, ps),
                forall|r: int| 64 * w0 <= r < 64 * w && r < n_p(sv) && #[trigger] match_bit(sv, ps, r) ==>
                    exists|i: int| 0 <= i < n && #[trigger] r4(out@, i, 2) == r,
            decreases w1 - w,
        {
            let word = bits[w];
            let mut b: u64 = 0;
            while b < 64
                invariant
                    b <= 64, w < w1, w0 <= w, w1 <= bits@.len(), w1 < 0x100_0000, n <= 64 * (w - w0) + b, out@.len() == 4 * n,
                    word == bits@[w as int], cols_ok(c, sv), bits_ok(bits@, sv, ps),
                    forall|i: int| 0 <= i < n ==> #[trigger] pm_out_ok(out@, i, sv, ps),
                    forall|r: int| 64 * w0 <= r < 64 * w + b && r < n_p(sv) && #[trigger] match_bit(sv, ps, r) ==>
                        exists|i: int| 0 <= i < n && #[trigger] r4(out@, i, 2) == r,
                decreases 64 - b,
            {
                let r = w * 64 + b as usize;
                proof {
                    assert(r / 64 == w && r % 64 == b) by (nonlinear_arith) requires r == w * 64 + b, b < 64;
                    assert(word_bit(bits@, r as int) == (r < n_p(sv) && match_bit(sv, ps, r as int)));
                }
                if (word >> b) & 1 == 1 && r < c.np {
                    let k = c.pkey[r];
                    let ghost o0 = out@;
                    out.push(k);
                    out.push(k);
                    out.push(r as i64);
                    out.push(0);
                    proof {
                        assert forall|i: int| 0 <= i < n + 1 implies #[trigger] pm_out_ok(out@, i, sv, ps) by {
                            if i < n {
                                assert(pm_out_ok(o0, i, sv, ps));
                                assert(out@[4 * i] == o0[4 * i] && out@[4 * i + 1] == o0[4 * i + 1] && out@[4 * i + 2] == o0[4 * i + 2]);
                            }
                        }
                        assert forall|r2: int| 64 * w0 <= r2 < 64 * w + b + 1 && r2 < n_p(sv) && #[trigger] match_bit(sv, ps, r2) implies
                            exists|i: int| 0 <= i < n + 1 && #[trigger] r4(out@, i, 2) == r2 by {
                            if r2 == r { assert(r4(out@, n as int, 2) == r2); } else {
                                let i = choose|i: int| 0 <= i < n && #[trigger] r4(o0, i, 2) == r2;
                                assert(r4(out@, i, 2) == r4(o0, i, 2));
                            }
                        }
                    }
                    n = n + 1;
                } else {
                    proof {
                        assert forall|r2: int| 64 * w0 <= r2 < 64 * w + b + 1 && r2 < n_p(sv) && #[trigger] match_bit(sv, ps, r2) implies
                            exists|i: int| 0 <= i < n && #[trigger] r4(out@, i, 2) == r2 by {
                            if r2 == r { assert(bit(word, b)); }
                        }
                    }
                }
                b = b + 1;
            }
            w = w + 1;
        }
        proof { assert(n < 0x1_0000_0000) by (nonlinear_arith) requires n <= 64 * (w1 - w0), w1 < 0x100_0000; }
        assert(4 * n <= out@.len());
        assert(forall|i: int| 0 <= i < n ==> #[trigger] pm_out_ok(out@, i, sv, ps));
        assert(forall|r: int| 64 * w0 <= r < 64 * w1 && r < n_p(sv) && #[trigger] match_bit(sv, ps, r) ==>
            exists|i: int| 0 <= i < n && #[trigger] r4(out@, i, 2) == r);
        (out, n)
    }
}

/// The part matching: by subtraction when `p_partkey` is positional, else a hash index of the matching parts.
pub fn part_matching(c: &Cols, bits: Arc<Vec<u64>>, ppos: bool, pbase: i64, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<Option<PMatch>, WorkerFailure>)
    requires
        cols_ok(*c, sv), bits_ok(bits@, sv, ps), 1 <= workers <= MAX_WORKERS,
        ppos ==> positional(pk(sv), pbase as int) && 0 <= pbase && pbase + c.np < i64::MAX,
    ensures r matches Ok(Some(pm)) ==> pmatch_ok(pm, bits@, *c, sv, ps),
{
    if ppos {
        return Ok(Some(PMatch::Pos { pbase }));
    }
    let nw = bits.len();
    if nw >= 0x100_0000 {
        return Ok(None);
    }
    let k = { let w = nw / 0x400 + 1; if w < workers { w } else { workers } };
    let mut tasks: Vec<PmTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, tasks@.len() == t, nw == bits@.len(), nw < 0x100_0000,
            cols_ok(*c, sv), bits_ok(bits@, sv, ps),
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].w0 == split(nw as int, k as int, j) && tasks@[j].w1 == split(nw as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(nw as int, k as int, t as int, t + 1); lemma_split(nw as int, k as int, t + 1, k as int); }
        let w0 = split_exec(nw, k, t);
        let w1 = split_exec(nw, k, t + 1);
        tasks.push(PmTask { c: *c, bits: bits.clone(), w0, w1, sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost ov = outs@;
    let ch = chunks_of(outs);
    let nch = ch.len();
    let cha = Arc::new(ch);
    let ks = KeySrc::Chunks { ch: cha.clone(), nch };
    proof {
        assert forall|t: int| 0 <= t < k implies #[trigger] tv[t].post(ov[t]) by {}
        assert forall|t: int| 0 <= t < ov.len() implies 4 * (#[trigger] ov[t]).1 <= ov[t].0@.len() by { assert(tv[t].post(ov[t])); }
        assert(ks_wf(ks)) by {
            assert forall|t: int| 0 <= t < nch implies (#[trigger] cha@[t])@.len() % 4 == 0 && cha@[t]@.len() / 4 < HI as int by {
                assert(tv[t].post(ov[t]));
                assert(cha@[t]@ == chunk_of(ov[t]));
            }
        }
        assert forall|id: int| #[trigger] ks_valid(ks, id) implies pm_rec_ok(ks, id, sv, ps) by {
            lemma_chunk_rec(ov, ks, id);
            let t = id / (HI as int);
            let i = id % (HI as int);
            assert(tv[t].post(ov[t]));
            assert(pm_out_ok(ov[t].0@, i, sv, ps));
            assert(cha@[t]@ == chunk_of(ov[t]));
            assert(cha@[t]@[4 * i + 2] == ov[t].0@[4 * i + 2]);
        }
        lemma_split(nw as int, k as int, 0, k as int);
        assert forall|r: int| 0 <= r < n_p(sv) && #[trigger] match_bit(sv, ps, r) implies ks_has(ks, pk(sv)[r], pk(sv)[r]) by {
            assert(word_bit(bits@, r));
            assert(r / 64 < nw);
            let (t, _x) = lemma_split_find(nw as int, k as int, r / 64, 0, k as int);
            assert(64 * split(nw as int, k as int, t) <= r < 64 * split(nw as int, k as int, t + 1));
            assert(tv[t].post(ov[t]));
            let i = choose|i: int| 0 <= i < ov[t].1 && #[trigger] r4(ov[t].0@, i, 2) == r;
            assert(pm_out_ok(ov[t].0@, i, sv, ps));
            let id = t * (HI as int) + i;
            assert(id / (HI as int) == t && id % (HI as int) == i) by (nonlinear_arith) requires 0 <= i < HI as int, t >= 0, id == t * (HI as int) + i;
            assert(cha@[t]@ == chunk_of(ov[t]));
            assert(ks_valid(ks, id));
            assert(ks_k1(ks, id) == pk(sv)[r] && ks_k2(ks, id) == pk(sv)[r]);
        }
    }
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => {
            let ks2 = KeySrc::Chunks { ch: cha, nch };
            assert(ks2 == ks);
            let kf = key_filter_sized(&ks2, 16, 0x40_0000);
            Ok(Some(PMatch::Hash { h, ks: ks2, kf }))
        },
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

// ------------------------------------------------------------------------------------------------ partsupp records

/// Partsupp row `q`'s part matches and its supplier and supplier nation exist.
pub open spec fn ps_chain(sv: StoresView, ps: Seq<Literal>, q: int) -> bool {
    &&& key_matches(sv, ps, pspk(sv)[q])
    &&& has_key(sk(sv), pssk(sv)[q])
    &&& has_key(nk(sv), sn(sv)[key_row(sk(sv), pssk(sv)[q])])
}

/// The nation group of partsupp row `q`'s supplier.
pub open spec fn ps_grp(sv: StoresView, q: int) -> int {
    nrep(sv, key_row(nk(sv), sn(sv)[key_row(sk(sv), pssk(sv)[q])]))
}

/// Record `i` of `v` describes partsupp row `q`: its keys, supply cost and group slot.
pub open spec fn rec_is(v: Seq<i64>, i: int, q: int, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& 0 <= q < n_ps(sv) && ps_chain(sv, ps, q)
    &&& v[4 * i] == pspk(sv)[q] && v[4 * i + 1] == pssk(sv)[q] && v[4 * i + 2] as int == psc(sv)[q] as int
    &&& 0 <= v[4 * i + 3] < greps.len() && greps[v[4 * i + 3] as int] as int == ps_grp(sv, q)
}

/// Record `i` of `v` describes some partsupp row.
pub open spec fn rec_some(v: Seq<i64>, i: int, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    exists|q: int| #[trigger] rec_is(v, i, q, greps, sv, ps)
}

/// The record source `ks`: every record describes a partsupp row; every partsupp row with `ps_chain` has a record.
pub open spec fn recs_ok(ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& ks is Chunks && ks_wf(ks)
    &&& forall|id: int| #[trigger] ks_valid(ks, id) ==> exists|q: int| #[trigger] rec_is(ks->ch@[id / (HI as int)]@, id % (HI as int), q, greps, sv, ps)
    &&& forall|q: int| 0 <= q < n_ps(sv) && #[trigger] ps_chain(sv, ps, q) ==> ks_has(ks, pspk(sv)[q], pssk(sv)[q])
}

/// The records of partsupp rows `lo..hi`, appended to a chunk that the task allocates in `run`.
pub struct PsTask {
    pub c: Cols,
    pub bits: Arc<Vec<u64>>,
    pub pm: Arc<PMatch>,
    pub sl: Arc<SLook>,
    pub ng: Arc<NGroups>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

impl WorkerTask for PsTask {
    type Output = (Vec<i64>, usize);

    open spec fn pre(&self) -> bool {
        &&& cols_ok(self.c, self.sv@) && pmatch_ok(*self.pm, self.bits@, self.c, self.sv@, self.ps@)
        &&& slook_ok(*self.sl, self.c, self.sv@) && ngroups_ok(*self.ng, self.c, self.sv@)
        &&& self.lo <= self.hi <= self.c.nps && self.hi - self.lo < 0x1_0000_0000 && 4 * (self.hi - self.lo) <= usize::MAX
    }

    open spec fn post(&self, out: (Vec<i64>, usize)) -> bool {
        &&& 4 * out.1 <= out.0@.len() && out.1 < 0x1_0000_0000
        &&& forall|i: int| 0 <= i < out.1 ==> #[trigger] rec_some(out.0@, i, self.ng.greps@, self.sv@, self.ps@)
        &&& forall|q: int| self.lo <= q < self.hi && #[trigger] ps_chain(self.sv@, self.ps@, q) ==>
            exists|i: int| 0 <= i < out.1 && #[trigger] r4(out.0@, i, 0) == pspk(self.sv@)[q] && r4(out.0@, i, 1) == pssk(self.sv@)[q]
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: (Vec<i64>, usize)) {
        let PsTask { c, bits, pm, sl, ng, lo, hi, sv, ps } = self;
        let ghost svv = sv@;
        let ghost psv = ps@;
        let bits: &Vec<u64> = &*bits;
        let pm: &PMatch = &*pm;
        let sl: &SLook = &*sl;
        let ng: &NGroups = &*ng;
        let ghost greps = ng.greps@;
        let mut out: Vec<i64> = Vec::with_capacity(4 * (hi - lo));
        let mut n: usize = 0;
        let mut q = lo;
        while q < hi
            invariant
                lo <= q <= hi <= c.nps, n <= q - lo, out@.len() == 4 * n, hi - lo < 0x1_0000_0000, cols_ok(c, svv),
                pmatch_ok(*pm, bits@, c, svv, psv), slook_ok(*sl, c, svv), ngroups_ok(*ng, c, svv), greps == ng.greps@,
                forall|i: int| 0 <= i < n ==> #[trigger] rec_some(out@, i, greps, svv, psv),
                forall|x: int| lo <= x < q && #[trigger] ps_chain(svv, psv, x) ==>
                    exists|i: int| 0 <= i < n && #[trigger] r4(out@, i, 0) == pspk(svv)[x] && r4(out@, i, 1) == pssk(svv)[x],
            decreases hi - q,
        {
            let pkq = c.pspart[q];
            let ghost o0 = out@;
            let mut added = false;
            if pmatch_test(pm, bits, &c, pkq, Ghost(svv), Ghost(psv)) {
                let skq = c.pssupp[q];
                match slook_find(sl, &c, skq, Ghost(svv)) {
                    Some(s) => {
                        proof { lemma_key_row(sk(svv), skq); }
                        match supp_slot(&c, ng, s, Ghost(svv)) {
                            Some(slot) => {
                                let cost = c.pscost[q];
                                proof {
                                    assert(num15(psc(svv)[q as int]));
                                }
                                out.push(pkq);
                                out.push(skq);
                                out.push(cost as i64);
                                out.push(slot as i64);
                                proof {
                                    assert(rec_is(out@, n as int, q as int, greps, svv, psv));
                                    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] rec_some(out@, i, greps, svv, psv) by {
                                        if i < n {
                                            assert(rec_some(o0, i, greps, svv, psv));
                                            let x = choose|x: int| #[trigger] rec_is(o0, i, x, greps, svv, psv);
                                            assert(out@[4 * i] == o0[4 * i] && out@[4 * i + 1] == o0[4 * i + 1]
                                                && out@[4 * i + 2] == o0[4 * i + 2] && out@[4 * i + 3] == o0[4 * i + 3]);
                                            assert(rec_is(out@, i, x, greps, svv, psv));
                                        } else {
                                            assert(rec_is(out@, i, q as int, greps, svv, psv));
                                        }
                                    }
                                    assert forall|x: int| lo <= x < q + 1 && #[trigger] ps_chain(svv, psv, x) implies
                                        exists|i: int| 0 <= i < n + 1 && #[trigger] r4(out@, i, 0) == pspk(svv)[x] && r4(out@, i, 1) == pssk(svv)[x] by {
                                        if x == q { assert(r4(out@, n as int, 0) == pspk(svv)[x] && r4(out@, n as int, 1) == pssk(svv)[x]); } else {
                                            let i = choose|i: int| 0 <= i < n && #[trigger] r4(o0, i, 0) == pspk(svv)[x] && r4(o0, i, 1) == pssk(svv)[x];
                                            assert(r4(out@, i, 0) == r4(o0, i, 0) && r4(out@, i, 1) == r4(o0, i, 1));
                                        }
                                    }
                                }
                                n = n + 1;
                                added = true;
                            },
                            None => {},
                        }
                    },
                    None => {},
                }
            }
            proof {
                if !added {
                    assert(!ps_chain(svv, psv, q as int));
                    assert(out@ == o0);
                }
            }
            q = q + 1;
        }
        (out, n)
    }
}

/// The records of the matching partsupp rows and their hash index.
pub fn ps_index(c: &Cols, bits: Arc<Vec<u64>>, pm: Arc<PMatch>, sl: Arc<SLook>, ng: Arc<NGroups>, workers: usize,
    dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(HIndex, Arc<Vec<Vec<i64>>>, usize)>, WorkerFailure>)
    requires
        cols_ok(*c, sv), pmatch_ok(*pm, bits@, *c, sv, ps), slook_ok(*sl, *c, sv), ngroups_ok(*ng, *c, sv),
        1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((h, ch, nch))) ==> recs_ok(KeySrc::Chunks { ch, nch }, ng.greps@, sv, ps)
        && hidx_ok(h, KeySrc::Chunks { ch, nch }),
{
    let nps = c.nps;
    // one task per worker (at least 2^16 rows each), and at most 2^27 rows a task (a chunk holds fewer than 2^28)
    let k = {
        let w = nps / 0x1_0000 + 1;
        let k0 = if w < workers { w } else { workers };
        let kr = nps / 0x800_0000 + 1;
        if kr <= k0 { k0 } else if kr < MAX_WORKERS { kr } else { MAX_WORKERS }
    };
    if nps / k >= 0x1000_0000 {
        return Ok(None);
    }
    let ghost greps = ng.greps@;
    let mut tasks: Vec<PsTask> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= MAX_WORKERS, workers <= MAX_WORKERS, tasks@.len() == t, nps == c.nps, nps / k < 0x1000_0000,
            cols_ok(*c, sv), pmatch_ok(*pm, bits@, *c, sv, ps), slook_ok(*sl, *c, sv), ngroups_ok(*ng, *c, sv), greps == ng.greps@,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].ng.greps@ == greps
                && tasks@[j].lo == split(nps as int, k as int, j) && tasks@[j].hi == split(nps as int, k as int, j + 1),
        decreases k - t,
    {
        proof {
            lemma_split(nps as int, k as int, t as int, t + 1); lemma_split(nps as int, k as int, t + 1, k as int);
            lemma_split_width(nps as int, k as int, t as int);
        }
        let lo = split_exec(nps, k, t);
        let hi = split_exec(nps, k, t + 1);
        tasks.push(PsTask { c: *c, bits: bits.clone(), pm: pm.clone(), sl: sl.clone(), ng: ng.clone(), lo, hi,
            sv: Ghost(sv), ps: Ghost(ps) });
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    let ghost ov = outs@;
    let ch = chunks_of(outs);
    let nch = ch.len();
    let cha = Arc::new(ch);
    let ks = KeySrc::Chunks { ch: cha.clone(), nch };
    proof {
        assert forall|t: int| 0 <= t < k implies #[trigger] tv[t].post(ov[t]) by {}
        assert forall|t: int| 0 <= t < ov.len() implies 4 * (#[trigger] ov[t]).1 <= ov[t].0@.len() by { assert(tv[t].post(ov[t])); }
        assert(ks_wf(ks)) by {
            assert forall|t: int| 0 <= t < nch implies (#[trigger] cha@[t])@.len() % 4 == 0 && cha@[t]@.len() / 4 < HI as int by {
                assert(tv[t].post(ov[t]));
                assert(cha@[t]@ == chunk_of(ov[t]));
            }
        }
        assert forall|id: int| #[trigger] ks_valid(ks, id) implies exists|q: int| #[trigger] rec_is(ks->ch@[id / (HI as int)]@, id % (HI as int), q, greps, sv, ps) by {
            lemma_chunk_rec(ov, ks, id);
            let t = id / (HI as int);
            let i = id % (HI as int);
            assert(tv[t].post(ov[t]));
            assert(rec_some(ov[t].0@, i, greps, sv, ps));
            let q = choose|q: int| #[trigger] rec_is(ov[t].0@, i, q, greps, sv, ps);
            assert(cha@[t]@ == chunk_of(ov[t]));
            assert(cha@[t]@[4 * i] == ov[t].0@[4 * i] && cha@[t]@[4 * i + 1] == ov[t].0@[4 * i + 1]
                && cha@[t]@[4 * i + 2] == ov[t].0@[4 * i + 2] && cha@[t]@[4 * i + 3] == ov[t].0@[4 * i + 3]);
            assert(rec_is(ks->ch@[t]@, i, q, greps, sv, ps));
        }
        lemma_split(nps as int, k as int, 0, k as int);
        assert forall|q: int| 0 <= q < n_ps(sv) && #[trigger] ps_chain(sv, ps, q) implies ks_has(ks, pspk(sv)[q], pssk(sv)[q]) by {
            let (t, _x) = lemma_split_find(nps as int, k as int, q, 0, k as int);
            assert(tv[t].post(ov[t]));
            let i = choose|i: int| 0 <= i < ov[t].1 && #[trigger] r4(ov[t].0@, i, 0) == pspk(sv)[q] && r4(ov[t].0@, i, 1) == pssk(sv)[q];
            let id = t * (HI as int) + i;
            assert(id / (HI as int) == t && id % (HI as int) == i) by (nonlinear_arith) requires 0 <= i < HI as int, t >= 0, id == t * (HI as int) + i;
            assert(cha@[t]@ == chunk_of(ov[t]));
            assert(ks_valid(ks, id));
            assert(ks_k1(ks, id) == pspk(sv)[q] && ks_k2(ks, id) == pssk(sv)[q]);
        }
    }
    match build(ks, workers, dispatch) {
        Ok(Some(h)) => Ok(Some((h, cha, nch))),
        Ok(None) => Ok(None),
        Err(e) => Err(e),
    }
}

/// A split range is at most `n / k + 1` long.
pub proof fn lemma_split_width(n: int, k: int, t: int)
    requires n >= 0, k >= 1, 0 <= t < k,
    ensures split(n, k, t + 1) - split(n, k, t) <= n / k + 1,
{
    assert(n * (t + 1) / k - n * t / k <= n / k + 1) by (nonlinear_arith) requires n >= 0, k >= 1, 0 <= t;
}

} // verus!
