//! Chunked tuple lists of a FROM block's join (`from_block.rs`): the joined tuples are kept as a list of blocks, each
//! holding one id column per joined input ("slots": input `k` is slot `sl[k]` of every block). A join step adding
//! input `y` through an index of `y` runs worker tasks over row ranges of the blocks; each task writes its output
//! tuples (the old slots and the new id) straight into a new block of its own, so no step gathers or merges a
//! list on the calling thread. A task whose buffer fills up stops early; the rest of its range is probed again in a
//! later round with a larger buffer. At the end (or before a step that needs the flat list) the blocks are copied
//! into one column per input by one task per column (`chunks_flat`).
//!
//! Proof: `chunks_exact` is `from_block::list_exact` over block positions `(b, r)`: every tuple good over the joined
//! inputs, no tuple twice, every good tuple present. During a step `part_ok` holds for the processed prefix of every
//! range (`at[i]`): the new blocks hold exactly the good extensions of the old tuples processed so far, each once.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::spec::scalar::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::joins::from_block::{
    good, KCol, kcol_at, kcol_len, xcol_ok, kcol_get, xrange, xfacts, hbucket, ihash, table_ok, HSEED, mix_exec,
    bucket_of, lemma_and_le, fin64, CHAIN_END, JKey, resid_ok, kcols_int, cand_ok, resid_true, subset_of, setup_ok,
    keys_conj, tkeys_ok, fam_val, hash_conj, tkey_ok, lemma_good_shaped, kc_int, lemma_tpos_val, keys_true, probe_vals,
    build_vals, lemma_build_id, all_hkind, hkind, no_null, lemma_keys_iff, lemma_cand_lt, shaped, lemma_shaped_ok,
    lemma_use_local, lemma_restrict_good, lemma_good_keys, lemma_good_conj, lemma_extend_good, lemma_eq_truth, cands_ok,
    bkey_rel, kc_val, kc_range, lemma_key_vals, unit_set, kcol_len_exec, mask_for, lemma_cands_lt, list_exact, ltup
};
use crate::agent::storage_access::key_indexes::*;
use crate::agent::filters::scan_kernels::{Kern, kv, kern_wf, has_like, kern_true, kern_col32, kern_col32_2};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::support::zeroed_buffers::FRESH_TUPLE_LIST_ENTRIES;
use crate::agent::relations::tuple_lists::{input_len_exec, lemma_input_len_bound, single_tuple};
use crate::agent::relations::conjunct_reads::{agree_on, conj_local};

verus! {

// ------------------------------------------------------------------------------------------- blocks

/// A block of tuples: `S`: the slot columns stored one after the other in `data`, `stride` entries apart; `C`: one
/// vector per slot. `cnt` tuples.
pub enum Blk {
    S { data: Vec<u32>, stride: usize, cnt: usize },
    C { cols: Vec<Vec<u32>>, cnt: usize },
}

pub open spec fn bcnt(b: Blk) -> int {
    match b {
        Blk::S { cnt, .. } => cnt as int,
        Blk::C { cnt, .. } => cnt as int,
    }
}

pub open spec fn bat(d: Seq<u32>, stride: int, j: int, r: int) -> u32 {
    d[j * stride + r]
}

pub open spec fn bval(b: Blk, j: int, r: int) -> u32 {
    match b {
        Blk::S { data, stride, .. } => bat(data@, stride as int, j, r),
        Blk::C { cols, .. } => cols@[j]@[r],
    }
}

pub open spec fn blk_wf(b: Blk, ns: int) -> bool {
    match b {
        Blk::S { data, stride, cnt } => cnt <= stride && ns * stride <= data@.len(),
        Blk::C { cols, cnt } => ns <= cols@.len() && forall|j: int| 0 <= j < ns ==> (#[trigger] cols@[j])@.len() >= cnt,
    }
}

/// Tuple `r` of a block over `jset` (`NULL_ID` for the inputs outside `jset`).
pub open spec fn btup(b: Blk, sl: Seq<usize>, jset: Seq<bool>, r: int) -> Seq<u32> {
    Seq::new(jset.len(), |k: int| if jset[k] { bval(b, sl[k] as int, r) } else { NULL_ID })
}

pub open spec fn sl_ok(sl: Seq<usize>, jset: Seq<bool>, ns: int) -> bool {
    &&& sl.len() == jset.len()
    &&& forall|k: int| 0 <= k < jset.len() && #[trigger] jset[k] ==> (sl[k] as int) < ns
}

pub open spec fn bsv(bs: Seq<Arc<Blk>>) -> Seq<Blk> {
    Seq::new(bs.len(), |i: int| *bs[i])
}

pub open spec fn bpos(bs: Seq<Blk>, b: int, r: int) -> bool {
    0 <= b < bs.len() && 0 <= r < bcnt(bs[b])
}

pub open spec fn chunks_exact<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    bs: Seq<Blk>, sl: Seq<usize>, ns: int) -> bool {
    &&& jset.len() == env.inputs@.len()
    &&& sl_ok(sl, jset, ns)
    &&& forall|b: int| 0 <= b < bs.len() ==> #[trigger] blk_wf(bs[b], ns)
    &&& forall|b: int, r: int| bpos(bs, b, r) ==> good(db, env, pv, ms, jset, #[trigger] btup(bs[b], sl, jset, r))
    &&& forall|b1: int, r1: int, b2: int, r2: int| bpos(bs, b1, r1) && bpos(bs, b2, r2) && (b1 != b2 || r1 != r2) ==>
            #[trigger] btup(bs[b1], sl, jset, r1) != #[trigger] btup(bs[b2], sl, jset, r2)
    &&& forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset, t) ==>
            exists|b: int, r: int| bpos(bs, b, r) && btup(bs[b], sl, jset, r) == t
}

pub proof fn lemma_slot_lt(j: int, ns: int, stride: int, r: int, len: int)
    requires 0 <= j < ns, 0 <= r < stride, ns * stride <= len,
    ensures 0 <= j * stride, j * stride + r < len, j * stride + stride <= ns * stride,
{
    assert(j * stride + stride == (j + 1) * stride) by (nonlinear_arith);
    assert((j + 1) * stride <= ns * stride) by (nonlinear_arith) requires j + 1 <= ns, stride >= 0;
    assert(0 <= j * stride) by (nonlinear_arith) requires j >= 0, stride >= 0;
}

pub proof fn lemma_slot_inj(j1: int, q1: int, j2: int, q2: int, cap: int)
    requires 0 <= q1 < cap, 0 <= q2 < cap, j1 >= 0, j2 >= 0, j1 * cap + q1 == j2 * cap + q2,
    ensures j1 == j2, q1 == q2,
{
    if j1 < j2 {
        assert(j1 * cap + cap <= j2 * cap) by (nonlinear_arith) requires j1 + 1 <= j2, cap >= 0;
    } else if j2 < j1 {
        assert(j2 * cap + cap <= j1 * cap) by (nonlinear_arith) requires j2 + 1 <= j1, cap >= 0;
    }
}

pub fn blk_cnt(b: &Blk) -> (c: usize)
    ensures c as int == bcnt(*b),
    no_unwind
{
    match b {
        Blk::S { cnt, .. } => *cnt,
        Blk::C { cnt, .. } => *cnt,
    }
}

#[inline(always)]
pub fn blk_get(b: &Blk, j: usize, r: usize, Ghost(ns): Ghost<int>) -> (v: u32)
    requires blk_wf(*b, ns), j < ns, r < bcnt(*b),
    ensures v == bval(*b, j as int, r as int),
    no_unwind
{
    match b {
        Blk::S { data, stride, cnt } => {
            let dl = data.len();
            proof { lemma_slot_lt(j as int, ns, *stride as int, r as int, dl as int); }
            data[j * *stride + r]
        },
        Blk::C { cols, .. } => {
            proof { assert(cols@[j as int]@.len() >= bcnt(*b)); }
            cols[j][r]
        },
    }
}

/// Writes tuple `r` of `b` extended by `id` (slot `ns`) at entry `u` of the strided buffer `out` (`no_unwind`).
pub fn emit(out: &mut Vec<u32>, cap: usize, b: &Blk, ns: usize, r: usize, u: usize, id: u32)
    requires
        old(out)@.len() == (ns + 1) * cap,
        u < cap,
        blk_wf(*b, ns as int),
        r < bcnt(*b),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|j: int| 0 <= j < ns ==> #[trigger] bat(final(out)@, cap as int, j, u as int) == bval(*b, j, r as int),
        bat(final(out)@, cap as int, ns as int, u as int) == id,
        forall|j: int, q: int| 0 <= j <= ns && 0 <= q < cap && q != u ==>
            #[trigger] bat(final(out)@, cap as int, j, q) == bat(old(out)@, cap as int, j, q),
    no_unwind
{
    let ghost o0 = out@;
    let ol = out.len();
    let mut j: usize = 0;
    let mut oi: usize = u;
    while j < ns
        invariant
            ol == out@.len(),
            j <= ns,
            u < cap,
            blk_wf(*b, ns as int),
            r < bcnt(*b),
            out@.len() == (ns + 1) * cap,
            o0.len() == (ns + 1) * cap,
            oi == j * cap + u,
            forall|j2: int| 0 <= j2 < j ==> #[trigger] bat(out@, cap as int, j2, u as int) == bval(*b, j2, r as int),
            forall|j2: int, q: int| 0 <= j2 <= ns && 0 <= q < cap && (q != u || j2 >= j) ==>
                #[trigger] bat(out@, cap as int, j2, q) == bat(o0, cap as int, j2, q),
        decreases ns - j,
    {
        proof { lemma_slot_lt(j as int, ns as int + 1, cap as int, u as int, out@.len() as int); }
        let v = blk_get(b, j, r, Ghost(ns as int));
        let ghost op = out@;
        out[oi] = v;
        proof {
            assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] bat(out@, cap as int, j2, u as int) == bval(*b, j2, r as int) by {
                if j2 < j {
                    lemma_slot_lt(j2, ns as int + 1, cap as int, u as int, out@.len() as int);
                    if j2 * cap + u == oi { lemma_slot_inj(j2, u as int, j as int, u as int, cap as int); }
                    assert(bat(out@, cap as int, j2, u as int) == bat(op, cap as int, j2, u as int));
                }
            }
            assert forall|j2: int, q: int| 0 <= j2 <= ns && 0 <= q < cap && (q != u || j2 >= j + 1) implies
                #[trigger] bat(out@, cap as int, j2, q) == bat(o0, cap as int, j2, q) by {
                lemma_slot_lt(j2, ns as int + 1, cap as int, q, out@.len() as int);
                if j2 * cap + q == oi { lemma_slot_inj(j2, q, j as int, u as int, cap as int); }
                assert(bat(out@, cap as int, j2, q) == bat(op, cap as int, j2, q));
            }
        }
        proof {
            assert(oi + cap == (j + 1) * cap + u) by (nonlinear_arith) requires oi == j * cap + u;
            lemma_slot_lt(j + 1, ns as int + 1, cap as int, u as int, ol as int);
        }
        j = j + 1;
        oi = oi + cap;
    }
    proof { lemma_slot_lt(ns as int, ns as int + 1, cap as int, u as int, out@.len() as int); }
    let ghost op = out@;
    out[oi] = id;
    proof {
        assert forall|j2: int| 0 <= j2 < ns implies #[trigger] bat(out@, cap as int, j2, u as int) == bval(*b, j2, r as int) by {
            lemma_slot_lt(j2, ns as int + 1, cap as int, u as int, out@.len() as int);
            if j2 * cap + u == oi { lemma_slot_inj(j2, u as int, ns as int, u as int, cap as int); }
            assert(bat(out@, cap as int, j2, u as int) == bat(op, cap as int, j2, u as int));
        }
        assert forall|j2: int, q: int| 0 <= j2 <= ns && 0 <= q < cap && q != u implies
            #[trigger] bat(out@, cap as int, j2, q) == bat(o0, cap as int, j2, q) by {
            lemma_slot_lt(j2, ns as int + 1, cap as int, q, out@.len() as int);
            if j2 * cap + q == oi { lemma_slot_inj(j2, q, ns as int, u as int, cap as int); }
            assert(bat(out@, cap as int, j2, q) == bat(op, cap as int, j2, q));
        }
    }
}

// ------------------------------------------------------------------------------------------- index probes of blocks

/// Tuples per probe group (their bucket bounds or chain heads are fetched first).
pub const CG: usize = 16;

/// Scratch slots of a probe task: the bucket bounds of a group, then one slot for the loads issued ahead.
pub const SC_LEN: usize = 2 * CG + 1;

pub open spec fn sc2(sc: Seq<usize>, j: int) -> (int, int) {
    (sc[2 * j] as int, sc[2 * j + 1] as int)
}

/// The read-only state of an index step over blocks (shared by the tasks): the index `ix` of key `xk` over the
/// `len` rows of the new input, per key the probe column and the slot whose ids index it, the build column, and
/// the candidate test of the new input's rows (`all`, the `flags` or the kernel `kern`). Blocks have `ns` slots.
/// A key `k` with `skip[k]` is not compared: its build column is that of key `part[k]` (compared, or the index key)
/// and every probed tuple has equal probe values at `k` and `part[k]` (an applied column equality, `skip_ok`).
/// With `rx`, the step's residual conjuncts (`rl`, each reading only the joined input `rin` and the new input) are
/// answered by the table `rtab` of their truth on every pair of rows (`rcell`; `rin`'s ids are in slot `rslot`).
pub struct CXP {
    pub nk: usize,
    pub xk: usize,
    pub len: usize,
    pub ix: KIx,
    pub pcols: Vec<KCol>,
    pub plens: Vec<usize>,
    pub ksl: Vec<usize>,
    pub bcols: Vec<KCol>,
    pub all: bool,
    pub flags: Vec<bool>,
    pub kern: Option<Kern>,
    pub ns: usize,
    pub skip: Vec<bool>,
    pub part: Vec<usize>,
    pub rx: bool,
    pub rin: usize,
    pub rslot: usize,
    pub rxlen: usize,
    pub rtab: Vec<bool>,
    pub rl: Ghost<Seq<usize>>,
    /// The width of a uniform index (`kix_unif`; `0`: not uniform): bucket bounds are computed, not loaded.
    pub uw: usize,
    /// The first compared key other than the index key (`nk`: none): its build value at the first row of each
    /// bucket of a probe group is loaded ahead (the loads overlap).
    pub tk: usize,
    /// `tk` is the only compared key other than the index key (every other key is skipped).
    pub tko: bool,
}

pub open spec fn rcell(p: CXP, i: int, j: int) -> bool {
    p.rtab@[i * p.len + j]
}

pub open spec fn cxres(p: CXP, b: Blk, r: int, row: int) -> bool {
    !p.rx || rcell(p, bval(b, p.rslot as int, r) as int, row)
}

pub open spec fn cxkeq(p: CXP, b: Blk, r: int, row: int) -> bool {
    cxpk(p, b, r) == cxbk(p, row)
}

pub open spec fn cxpk(p: CXP, b: Blk, r: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.pcols@[k], bval(b, p.ksl@[k] as int, r) as int))
}

pub open spec fn cxbk(p: CXP, row: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.bcols@[k], row))
}

pub open spec fn cxmatch(p: CXP, b: Blk, r: int, row: int) -> bool {
    cxkeq(p, b, r, row) && cxres(p, b, r, row)
}

pub open spec fn cxmem(p: CXP, row: int) -> bool {
    p.all || match p.kern {
        Some(k) => kv(k, row) == Truth::True,
        None => p.flags@[row],
    }
}

pub open spec fn cxp_wf(p: CXP) -> bool {
    &&& p.pcols@.len() == p.nk
    &&& p.plens@.len() == p.nk
    &&& p.ksl@.len() == p.nk
    &&& p.bcols@.len() == p.nk
    &&& p.xk < p.nk
    &&& p.len < u32::MAX
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.plens@[k] as int == kcol_len(p.pcols@[k])
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] kcol_len(p.bcols@[k]) == p.len
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.ksl@[k] < p.ns
    &&& xcol_ok(p.ix, p.bcols@[p.xk as int], p.len as int)
    &&& (!p.all && p.kern is None ==> p.flags@.len() == p.len)
    &&& (p.kern matches Some(k) ==> kern_wf(k, p.len as nat) && !has_like(k))
    &&& p.skip@.len() == p.nk
    &&& p.part@.len() == p.nk
    &&& forall|k: int| 0 <= k < p.nk && p.skip@[k] ==> (#[trigger] p.part@[k]) < p.nk && !p.skip@[p.part@[k] as int]
            && p.bcols@[k] == p.bcols@[p.part@[k] as int]
    &&& p.rx ==> p.rtab@.len() == p.rxlen * p.len && p.rslot < p.ns
    &&& p.uw > 0 ==> kix_unif(p.ix, p.uw as int)
    &&& p.tk <= p.nk
    &&& forall|k: int| 0 <= k < p.tk && k != p.xk ==> #[trigger] p.skip@[k]
    &&& p.tk < p.nk ==> p.tk != p.xk
    &&& p.tko ==> p.tk < p.nk && forall|k: int| p.tk < k < p.nk && k != p.xk ==> #[trigger] p.skip@[k]
}

pub open spec fn cblk_ok(p: CXP, b: Blk) -> bool {
    &&& blk_wf(b, p.ns as int)
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) ==> (#[trigger] bval(b, p.ksl@[k] as int, r)) < p.plens@[k]
    &&& cblk_aux(p, b)
}

/// The block facts only the key and residual tests use (hidden elsewhere): equal probe values at skipped keys and
/// their partners, and residual-table rows of the ids in the residual slot.
#[verifier::opaque]
pub open spec fn cblk_aux(p: CXP, b: Blk) -> bool {
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) && p.skip@[k] ==>
            cxpk(p, b, r)[k] == #[trigger] cxpk(p, b, r)[#[trigger] p.part@[k] as int]
    &&& p.rx ==> forall|r: int| 0 <= r < bcnt(b) ==> (#[trigger] bval(b, p.rslot as int, r)) < p.rxlen
}

/// `s, w` are exactly the pairs (tuple `s[q]`, flagged row `w[q]`) with equal keys of the tuples `lo .. hi` of `b`,
/// ordered by tuple and then by row.
pub open spec fn cout(p: CXP, b: Blk, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& s.len() == w.len()
    &&& forall|q: int| 0 <= q < s.len() ==> lo <= #[trigger] s[q] < hi && (w[q] as int) < p.len && cxmem(p, w[q] as int)
            && cxmatch(p, b, s[q] as int, w[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() ==> #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2])
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < p.len && cxmem(p, i) && #[trigger] cxmatch(p, b, r, i) ==>
            exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == i
}

pub open spec fn emitted(o: Seq<u32>, cap: int, b: Blk, ns: int, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& forall|q: int, j: int| 0 <= q < s.len() && 0 <= j < ns ==> #[trigger] bat(o, cap, j, q) == bval(b, j, s[q] as int)
    &&& forall|q: int| 0 <= q < s.len() ==> #[trigger] bat(o, cap, ns, q) == w[q]
}

/// The keys of tuple `r` and row `row` other than the index key are equal (the index key is given equal; skipped
/// keys follow from their partners).
fn cxkeys_eq(p: &CXP, b: &Blk, r: usize, row: usize) -> (res: bool)
    requires
        cxp_wf(*p),
        cblk_ok(*p, *b),
        r < bcnt(*b),
        row < p.len,
        kcol_at(p.bcols@[p.xk as int], row as int) == cxpk(*p, *b, r as int)[p.xk as int],
    ensures
        res == cxkeq(*p, *b, r as int, row as int),
    no_unwind
{
    let nk = p.nk;
    let xk = p.xk;
    let ghost a = cxpk(*p, *b, r as int);
    let ghost bb = cxbk(*p, row as int);
    proof { reveal(cblk_aux); }
    let mut k: usize = 0;
    while k < nk
        invariant
            cxp_wf(*p),
            cblk_ok(*p, *b),
            r < bcnt(*b),
            row < p.len,
            nk == p.nk,
            xk == p.xk,
            k <= nk,
            a == cxpk(*p, *b, r as int),
            bb == cxbk(*p, row as int),
            kcol_at(p.bcols@[p.xk as int], row as int) == a[p.xk as int],
            forall|k2: int| 0 <= k2 < k && !p.skip@[k2] ==> #[trigger] a[k2] == bb[k2],
        decreases nk - k,
    {
        if k != xk && !p.skip[k] {
            let x = blk_get(b, p.ksl[k], r, Ghost(p.ns as int));
            proof { assert(x < p.plens@[k as int]); }
            let v = kcol_get(&p.pcols[k], x as usize);
            proof { assert(kcol_len(p.bcols@[k as int]) == p.len); }
            let bv = kcol_get(&p.bcols[k], row);
            if v != bv {
                proof { assert(a[k as int] != bb[k as int]); }
                return false;
            }
        }
        proof {
            if k == xk { assert(a[k as int] == bb[k as int]); }
        }
        k = k + 1;
    }
    proof {
        assert forall|k2: int| 0 <= k2 < nk implies a[k2] == bb[k2] by {
            if p.skip@[k2] {
                let q = p.part@[k2] as int;
                assert(q < nk && !p.skip@[q]);
                assert(a[k2] == a[q]);
                assert(a[q] == bb[q]);
                assert(p.bcols@[k2] == p.bcols@[q]);
            }
        }
        assert(a =~= bb);
    }
    true
}

pub proof fn lemma_keq_fast(p: CXP, b: Blk, r: int, row: int)
    requires
        cxp_wf(p),
        cblk_ok(p, b),
        0 <= r < bcnt(b),
        0 <= row < p.len,
        kcol_at(p.bcols@[p.xk as int], row) == cxpk(p, b, r)[p.xk as int],
        p.tk == p.nk || p.tko,
    ensures
        cxkeq(p, b, r, row) == (p.tk == p.nk || kcol_at(p.bcols@[p.tk as int], row) == cxpk(p, b, r)[p.tk as int]),
{
    reveal(cblk_aux);
    let a = cxpk(p, b, r);
    let bb = cxbk(p, row);
    let nk = p.nk as int;
    let xk = p.xk as int;
    let tk = p.tk as int;
    assert forall|k: int| 0 <= k < nk && !p.skip@[k] implies k == xk || k == tk by {
        if k < tk && k != xk { assert(p.skip@[k]); }
        if k > tk && k != xk { assert(p.skip@[k]); }
    }
    if p.tk == p.nk || kcol_at(p.bcols@[tk], row) == a[tk] {
        assert forall|k: int| 0 <= k < nk implies a[k] == bb[k] by {
            if p.skip@[k] {
                let q = p.part@[k] as int;
                assert(q < nk && !p.skip@[q]);
                assert(a[k] == a[q]);
                assert(p.bcols@[k] == p.bcols@[q]);
                assert(q == xk || q == tk);
            } else {
                assert(k == xk || k == tk);
            }
        }
        assert(a =~= bb);
    } else {
        assert(a[tk] != bb[tk]);
    }
}

pub proof fn lemma_cell_lt(i: int, j: int, a: int, m: int)
    requires 0 <= i < a, 0 <= j < m,
    ensures 0 <= i * m + j < a * m,
{
    assert(0 <= i * m) by (nonlinear_arith) requires 0 <= i, 0 <= m;
    assert(i * m + m <= a * m) by (nonlinear_arith) requires i + 1 <= a, 0 <= m;
}

fn cx_res(p: &CXP, b: &Blk, r: usize, row: usize) -> (res: bool)
    requires
        cxp_wf(*p),
        cblk_ok(*p, *b),
        r < bcnt(*b),
        row < p.len,
    ensures
        res == cxres(*p, *b, r as int, row as int),
    no_unwind
{
    if !p.rx {
        return true;
    }
    let i = blk_get(b, p.rslot, r, Ghost(p.ns as int));
    proof {
        reveal(cblk_aux);
        assert((i as int) < p.rxlen);
        lemma_cell_lt(i as int, row as int, p.rxlen as int, p.len as int);
        assert(p.rtab@.len() == p.rxlen * p.len);
    }
    let tl = p.rtab.len();
    proof { assert((i as int) * (p.len as int) + (row as int) < tl as int); }
    let c = i as usize * p.len + row;
    p.rtab[c]
}

pub proof fn lemma_cout_row(p: CXP, b: Blk, lo: int, r: int, s: Seq<usize>, w: Seq<u32>, used: int)
    requires
        lo <= r,
        0 <= used <= s.len(),
        s.len() == w.len(),
        cout(p, b, lo, r, s.subrange(0, used), w.subrange(0, used)),
        forall|q: int| used <= q < s.len() ==> #[trigger] s[q] == r && (w[q] as int) < p.len && cxmem(p, w[q] as int)
            && cxmatch(p, b, r, w[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < s.len() ==> #[trigger] w[q1] < #[trigger] w[q2],
        forall|i: int| 0 <= i < p.len && cxmem(p, i) && cxmatch(p, b, r, i) ==> exists|q: int| used <= q < s.len() && w[q] == i,
    ensures
        cout(p, b, lo, r + 1, s, w),
{
    let s0 = s.subrange(0, used);
    let w0 = w.subrange(0, used);
    assert forall|q: int| 0 <= q < s.len() implies lo <= #[trigger] s[q] < r + 1 && (w[q] as int) < p.len && cxmem(p, w[q] as int)
        && cxmatch(p, b, s[q] as int, w[q] as int) by {
        if q < used {
            assert(s0[q] == s[q] && w0[q] == w[q]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]) by {
        if q2 < used {
            assert(s0[q1] == s[q1] && s0[q2] == s[q2] && w0[q1] == w[q1] && w0[q2] == w[q2]);
        } else if q1 < used {
            assert(s0[q1] == s[q1]);
            assert(s[q1] < r);
        }
    }
    assert forall|r2: int, i: int| lo <= r2 < r + 1 && 0 <= i < p.len && cxmem(p, i) && #[trigger] cxmatch(p, b, r2, i) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r2 && w[q] == i by {
        if r2 < r {
            let q = choose|q: int| 0 <= q < s0.len() && s0[q] == r2 && w0[q] == i;
            assert(s[q] == r2 && w[q] == i);
        } else {
            let q = choose|q: int| used <= q < s.len() && w[q] == i;
            assert(s[q] == r2);
        }
    }
}

/// Probes tuples `lo, lo + 1, ...` of `b` through the index, writing each pair's tuple into the strided buffer `out`
/// (`no_unwind`): returns `(used, stop, s, w)` with the first `used` entries the pairs `s, w` of the tuples
/// `lo .. stop`; `stop < hi` when the buffer is full.
#[verifier::spinoff_prover]
pub fn cx_rows(p: &CXP, b: &Blk, lo: usize, hi: usize, cap: usize, out: &mut Vec<u32>, sc: &mut Vec<usize>)
    -> (res: (usize, usize, Ghost<Seq<usize>>, Ghost<Seq<u32>>))
    requires
        cxp_wf(*p),
        cblk_ok(*p, *b),
        lo <= hi <= bcnt(*b),
        old(out)@.len() == (p.ns + 1) * cap,
        old(sc)@.len() == SC_LEN,
    ensures
        final(out)@.len() == old(out)@.len(),
        res.0 <= cap,
        lo <= res.1 <= hi,
        res.2@.len() == res.0,
        cout(*p, *b, lo as int, res.1 as int, res.2@, res.3@),
        emitted(final(out)@, cap as int, *b, p.ns as int, res.2@, res.3@),
    no_unwind
{
    let ns = p.ns;
    let xk = p.xk;
    let ghost mut gs: Seq<usize> = Seq::empty();
    let ghost mut gw: Seq<u32> = Seq::empty();
    let mut used: usize = 0;
    let mut touch: i64 = 0;
    // The columns the hit test reads at a bucket's first row, loaded ahead for a whole group.
    let tch = p.tk < p.nk || !p.all;
    let fastk = p.tk == p.nk || p.tko;
    let kc32: Option<&'static [i32]> = if p.all { None } else {
        match &p.kern {
            Some(k) => kern_col32(k, Ghost(p.len as nat)),
            None => None,
        }
    };
    let mut r: usize = lo;
    while r < hi
        invariant
            cxp_wf(*p),
            kc32 matches Some(tc) ==> tc@.len() == p.len,
            fastk == (p.tk == p.nk || p.tko),
            cblk_ok(*p, *b),
            ns == p.ns,
            xk == p.xk,
            lo <= r <= hi,
            hi <= bcnt(*b),
            out@.len() == (ns + 1) * cap,
            old(out)@.len() == (ns + 1) * cap,
            sc@.len() == SC_LEN,
            used <= cap,
            gs.len() == used,
            cout(*p, *b, lo as int, r as int, gs, gw),
            emitted(out@, cap as int, *b, ns as int, gs, gw),
        decreases hi - r,
    {
        // The bucket bounds of a group of tuples first (independent loads, overlapped by the processor).
        let g = r;
        let gl: usize = if hi - g < CG { hi - g } else { CG };
        // The probe values of the group first (independent loads; their bucket bounds follow).
        let mut j: usize = 0;
        while j < gl
            invariant
                cxp_wf(*p),
                cblk_ok(*p, *b),
                ns == p.ns,
                xk == p.xk,
                g + gl <= hi,
                hi <= bcnt(*b),
                j <= gl,
            decreases gl - j,
        {
            let x = blk_get(b, p.ksl[xk], g + j, Ghost(ns as int));
            proof { assert(x < p.plens@[xk as int]); }
            touch = touch.wrapping_add(kcol_get(&p.pcols[xk], x as usize));
            j = j + 1;
        }
        let mut j: usize = 0;
        while j < gl
            invariant
                cxp_wf(*p),
                kc32 matches Some(tc) ==> tc@.len() == p.len,
                fastk == (p.tk == p.nk || p.tko),
                cblk_ok(*p, *b),
                ns == p.ns,
                xk == p.xk,
                g + gl <= hi,
                hi <= bcnt(*b),
                gl <= CG,
                sc@.len() == SC_LEN,
                j <= gl,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] sc2(sc@, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int),
            decreases gl - j,
        {
            let x = blk_get(b, p.ksl[xk], g + j, Ghost(ns as int));
            proof { assert(x < p.plens@[xk as int]); }
            let v = kcol_get(&p.pcols[xk], x as usize);
            proof { assert(v == cxpk(*p, *b, (g + j) as int)[xk as int]); }
            let (bb, e) = if p.uw > 0 { kix_range_unif(&p.ix, p.uw, v) } else { xrange(&p.ix, v) };
            let ghost s0 = sc@;
            sc[2 * j] = bb;
            sc[2 * j + 1] = e;
            proof {
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] sc2(sc@, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int) by {
                    if j2 < j { assert(sc2(s0, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int)); }
                }
            }
            j = j + 1;
        }
        if tch {
            let mut j: usize = 0;
            while j < gl
                invariant
                    cxp_wf(*p),
                    kc32 matches Some(tc) ==> tc@.len() == p.len,
                    fastk == (p.tk == p.nk || p.tko),
                    cblk_ok(*p, *b),
                    xk == p.xk,
                    g + gl <= hi,
                    hi <= bcnt(*b),
                    gl <= CG,
                    sc@.len() == SC_LEN,
                    j <= gl,
                    kc32 matches Some(tc) ==> tc@.len() == p.len,
                    fastk == (p.tk == p.nk || p.tko),
                    forall|j2: int| 0 <= j2 < gl ==> #[trigger] sc2(sc@, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int),
                decreases gl - j,
            {
                let bb = sc[2 * j];
                let e = sc[2 * j + 1];
                proof {
                    assert(sc2(sc@, j as int) == kbounds(p.ix, cxpk(*p, *b, g + j)[xk as int] as int));
                    assert(xfacts(p.ix, p.bcols@[xk as int], p.len as int, cxpk(*p, *b, g + j)[xk as int] as int));
                }
                if bb < e {
                    let row0 = kix_row_exec(&p.ix, bb);
                    proof { assert(0 <= kix_row(p.ix, bb as int) < p.len); }
                    if p.tk < p.nk {
                        proof { assert(kcol_len(p.bcols@[p.tk as int]) == p.len); }
                        touch = touch.wrapping_add(kcol_get(&p.bcols[p.tk], row0));
                    }
                    match kc32 {
                        Some(tc) => { touch = touch.wrapping_add(tc[row0] as i64); },
                        None => {
                            if !p.all && p.kern.is_none() && p.flags[row0] {
                                touch = touch.wrapping_add(1);
                            }
                        },
                    }
                }
                j = j + 1;
            }
        }
        while r < g + gl
            invariant
                cxp_wf(*p),
                kc32 matches Some(tc) ==> tc@.len() == p.len,
                fastk == (p.tk == p.nk || p.tko),
                cblk_ok(*p, *b),
                ns == p.ns,
                xk == p.xk,
                lo <= g <= r <= g + gl,
                g + gl <= hi,
                hi <= bcnt(*b),
                gl <= CG,
                out@.len() == (ns + 1) * cap,
                old(out)@.len() == (ns + 1) * cap,
                sc@.len() == SC_LEN,
                forall|j2: int| 0 <= j2 < gl ==> #[trigger] sc2(sc@, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int),
                used <= cap,
                gs.len() == used,
                cout(*p, *b, lo as int, r as int, gs, gw),
                emitted(out@, cap as int, *b, ns as int, gs, gw),
            decreases g + gl - r,
        {
        let jr = r - g;
        let bb = sc[2 * jr];
        let e = sc[2 * jr + 1];
        let ghost v: i64 = cxpk(*p, *b, r as int)[xk as int];
        let ghost bc = p.bcols@[xk as int];
        let ghost len = p.len as int;
        proof {
            assert(sc2(sc@, jr as int) == kbounds(p.ix, v as int));
            assert(xfacts(p.ix, bc, len, v as int));
        }
        let used0 = used;
        let ghost s0 = gs;
        let ghost w0 = gw;
        let pv1: i64 = if p.tk < p.nk {
            let x1 = blk_get(b, p.ksl[p.tk], r, Ghost(ns as int));
            proof { assert(x1 < p.plens@[p.tk as int]); }
            kcol_get(&p.pcols[p.tk], x1 as usize)
        } else {
            0
        };
        let mut pos: usize = bb;
        while pos < e
            invariant
                fastk == (p.tk == p.nk || p.tko),
                p.tk < p.nk ==> pv1 == cxpk(*p, *b, r as int)[p.tk as int],
                cxp_wf(*p),
                kc32 matches Some(tc) ==> tc@.len() == p.len,
                fastk == (p.tk == p.nk || p.tko),
                cblk_ok(*p, *b),
                ns == p.ns,
                xk == p.xk,
                bc == p.bcols@[xk as int],
                len == p.len as int,
                lo <= r < hi,
                hi <= bcnt(*b),
                out@.len() == (ns + 1) * cap,
                old(out)@.len() == (ns + 1) * cap,
                sc@.len() == SC_LEN,
                g <= r < g + gl,
                g + gl <= hi,
                gl <= CG,
                forall|j2: int| 0 <= j2 < gl ==> #[trigger] sc2(sc@, j2) == kbounds(p.ix, cxpk(*p, *b, g + j2)[xk as int] as int),
                used0 <= used <= cap,
                gs.len() == used,
                gw.len() == used,
                s0.len() == used0,
                s0 == gs.subrange(0, used0 as int),
                w0 == gw.subrange(0, used0 as int),
                bb <= pos <= e,
                (bb as int, e as int) == kbounds(p.ix, v as int),
                xfacts(p.ix, bc, len, v as int),
                v == cxpk(*p, *b, r as int)[xk as int],
                cout(*p, *b, lo as int, r as int, s0, w0),
                forall|q: int| used0 <= q < used ==> #[trigger] gs[q] == r && (gw[q] as int) < p.len && cxmem(*p, gw[q] as int)
                    && cxmatch(*p, *b, r as int, gw[q] as int) && (pos < e ==> (gw[q] as int) < kix_row(p.ix, pos as int)),
                forall|q1: int, q2: int| used0 <= q1 < q2 < used ==> #[trigger] gw[q1] < #[trigger] gw[q2],
                forall|p2: int| bb <= p2 < pos && cxmem(*p, kix_row(p.ix, p2)) && cxmatch(*p, *b, r as int, #[trigger] kix_row(p.ix, p2)) ==>
                    exists|q: int| used0 <= q < used && gw[q] as int == kix_row(p.ix, p2),
                emitted(out@, cap as int, *b, ns as int, gs, gw),
            decreases e - pos,
        {
            let row = kix_row_exec(&p.ix, pos);
            let ghost gs1 = gs;
            let ghost gw1 = gw;
            proof {
                assert(0 <= kix_row(p.ix, pos as int) < len && kcol_at(bc, kix_row(p.ix, pos as int)) as int == v as int);
            }
            let flagged = p.all || match &p.kern {
                Some(k) => {
                    // Rows scattered over the input (an index by permutation): every `TOUCH_RUN` positions, the
                    // deferred filter's column at the next rows of the bucket, loaded in a tight loop (the loads
                    // overlap; the values have no meaning).
                    if !p.ix.sorted && (pos - bb) % TOUCH_RUN == 0 {
                        match kern_col32(k, Ghost(p.len as nat)) {
                            Some(tc) => {
                                let tc2 = match kern_col32_2(k, Ghost(p.len as nat)) { Some(c2) => c2, None => tc };
                                let lim = if e - pos > TOUCH_RUN { pos + TOUCH_RUN } else { e };
                                let mut q = pos;
                                while q < lim
                                    invariant
                                        cxp_wf(*p),
                                        kc32 matches Some(tc) ==> tc@.len() == p.len,
                                        fastk == (p.tk == p.nk || p.tko),
                                        tc@.len() == p.len,
                                        tc2@.len() == p.len,
                                        bb <= pos <= q <= lim,
                                        lim <= e,
                                        (bb as int, e as int) == kbounds(p.ix, v as int),
                                        xfacts(p.ix, bc, len, v as int),
                                        bc == p.bcols@[xk as int],
                                        len == p.len as int,
                                    decreases lim - q,
                                {
                                    let t = kix_row_exec(&p.ix, q);
                                    proof { assert(0 <= kix_row(p.ix, q as int) < len); }
                                    touch = touch.wrapping_add(tc[t] as i64).wrapping_add(tc2[t] as i64);
                                    q = q + 1;
                                }
                            },
                            None => {},
                        }
                    }
                    kern_true(k, row, Ghost(p.len as nat))
                },
                None => p.flags[row],
            };
            proof {
                if fastk { lemma_keq_fast(*p, *b, r as int, row as int); }
            }
            let hit = flagged && (if fastk {
                p.tk == p.nk || {
                    proof { assert(kcol_len(p.bcols@[p.tk as int]) == p.len); }
                    kcol_get(&p.bcols[p.tk], row) == pv1
                }
            } else {
                cxkeys_eq(p, b, r, row)
            }) && cx_res(p, b, r, row);
            if hit {
                if used >= cap {
                    proof {
                        assert forall|q: int, j: int| 0 <= q < s0.len() && 0 <= j < ns implies
                            #[trigger] bat(out@, cap as int, j, q) == bval(*b, j, s0[q] as int) by {
                            assert(s0[q] == gs[q]);
                        }
                        assert forall|q: int| 0 <= q < s0.len() implies #[trigger] bat(out@, cap as int, ns as int, q) == w0[q] by {
                            assert(w0[q] == gw[q]);
                        }
                    }
                    sc[2 * CG] = if touch == 0 { 0 } else { 1 };
                    return (used0, r, Ghost(s0), Ghost(w0));
                }
                let ghost op = out@;
                emit(out, cap, b, ns, r, used, row as u32);
                proof {
                    gs = gs.push(r);
                    gw = gw.push(row as u32);
                    assert forall|q: int, j: int| 0 <= q < gs.len() && 0 <= j < ns implies
                        #[trigger] bat(out@, cap as int, j, q) == bval(*b, j, gs[q] as int) by {
                        if q < used {
                            assert(bat(out@, cap as int, j, q) == bat(op, cap as int, j, q));
                            assert(gs[q] == gs1[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < gs.len() implies #[trigger] bat(out@, cap as int, ns as int, q) == gw[q] by {
                        if q < used {
                            assert(bat(out@, cap as int, ns as int, q) == bat(op, cap as int, ns as int, q));
                            assert(gw[q] == gw1[q]);
                        }
                    }
                    assert(s0 == gs.subrange(0, used0 as int)) by {
                        assert(gs.subrange(0, used0 as int) =~= gs1.subrange(0, used0 as int));
                    }
                    assert(w0 == gw.subrange(0, used0 as int)) by {
                        assert(gw.subrange(0, used0 as int) =~= gw1.subrange(0, used0 as int));
                    }
                }
                used = used + 1;
            }
            proof {
                if pos + 1 < e {
                    assert(kix_row(p.ix, pos as int) < kix_row(p.ix, pos + 1));
                }
                assert forall|q: int| used0 <= q < used implies #[trigger] gs[q] == r by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies (#[trigger] gw[q] as int) < p.len by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gw[q] == gw1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies cxmem(*p, #[trigger] gw[q] as int) by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gw[q] == gw1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies cxmatch(*p, *b, r as int, #[trigger] gw[q] as int) by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gw[q] == gw1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies (pos + 1 < e ==> (#[trigger] gw[q] as int) < kix_row(p.ix, pos + 1)) by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gw[q] == gw1[q]); assert(gs1[q] == r); }
                }
                assert forall|q: int| used0 <= q < used implies #[trigger] gs[q] == r && (gw[q] as int) < p.len && cxmem(*p, gw[q] as int)
                    && cxmatch(*p, *b, r as int, gw[q] as int) && (pos + 1 < e ==> (gw[q] as int) < kix_row(p.ix, pos + 1)) by {
                    if q < gs1.len() {
                        assert(gs[q] == gs1[q] && gw[q] == gw1[q]);
                        assert((gw1[q] as int) < kix_row(p.ix, pos as int));
                    } else {
                        assert(hit);
                        assert(q == gs1.len());
                        assert(gs[q] == r);
                        assert(gw[q] as int == row as int);
                        assert(cxmem(*p, row as int));
                        assert(cxmatch(*p, *b, r as int, row as int));
                        assert((row as int) < p.len);
                    }
                }
                assert forall|q1: int, q2: int| used0 <= q1 < q2 < used implies #[trigger] gw[q1] < #[trigger] gw[q2] by {
                    if q2 < gs1.len() {
                        assert(gw[q1] == gw1[q1] && gw[q2] == gw1[q2]);
                    } else {
                        assert(gw[q1] == gw1[q1]);
                        assert(gs1[q1] == r);
                        assert((gw1[q1] as int) < kix_row(p.ix, pos as int));
                    }
                }
                assert forall|p2: int| bb <= p2 < pos + 1 && cxmem(*p, kix_row(p.ix, p2)) && cxmatch(*p, *b, r as int, #[trigger] kix_row(p.ix, p2)) implies
                    exists|q: int| used0 <= q < used && gw[q] as int == kix_row(p.ix, p2) by {
                    if p2 < pos {
                        let q = choose|q: int| used0 <= q < gs1.len() && gw1[q] as int == kix_row(p.ix, p2);
                        assert(gw[q] == gw1[q]);
                    } else {
                        assert(hit);
                        assert(gw[gs1.len() as int] as int == kix_row(p.ix, p2));
                    }
                }
            }
            pos = pos + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < p.len && cxmem(*p, i) && cxmatch(*p, *b, r as int, i) implies
                exists|q: int| used0 <= q < gs.len() && gw[q] == i by {
                assert(cxpk(*p, *b, r as int)[xk as int] == cxbk(*p, i)[xk as int]);
                assert(kcol_at(bc, i) as int == v as int);
                let p2 = choose|p2: int| bb <= p2 < e && #[trigger] kix_row(p.ix, p2) == i;
                assert(cxmatch(*p, *b, r as int, kix_row(p.ix, p2)));
                let q = choose|q: int| used0 <= q < used && gw[q] as int == kix_row(p.ix, p2);
                assert(gw[q] == i);
            }
            lemma_cout_row(*p, *b, lo as int, r as int, gs, gw, used0 as int);
        }
        r = r + 1;
        }
    }
    sc[2 * CG] = if touch == 0 { 0 } else { 1 };
    (used, hi, Ghost(gs), Ghost(gw))
}

/// The number of pairs of tuple `r` (calling thread; buffer sizing only).
pub fn cx_count(p: &CXP, b: &Blk, r: usize) -> (c: u64)
    requires cxp_wf(*p), cblk_ok(*p, *b), r < bcnt(*b),
{
    let xk = p.xk;
    let x = blk_get(b, p.ksl[xk], r, Ghost(p.ns as int));
    proof { assert(x < p.plens@[xk as int]); }
    let v = kcol_get(&p.pcols[xk], x as usize);
    let ghost bc = p.bcols@[xk as int];
    proof { assert(xfacts(p.ix, bc, p.len as int, v as int)); }
    let (bb, e) = xrange(&p.ix, v);
    let mut c: u64 = 0;
    let mut pos: usize = bb;
    while pos < e
        invariant
            cxp_wf(*p),
            cblk_ok(*p, *b),
            r < bcnt(*b),
            xk == p.xk,
            bc == p.bcols@[xk as int],
            (bb as int, e as int) == kbounds(p.ix, v as int),
            xfacts(p.ix, bc, p.len as int, v as int),
            v == cxpk(*p, *b, r as int)[xk as int],
            bb <= pos <= e,
            c <= pos - bb,
        decreases e - pos,
    {
        let row = kix_row_exec(&p.ix, pos);
        proof {
            assert(0 <= kix_row(p.ix, pos as int) < p.len && kcol_at(bc, kix_row(p.ix, pos as int)) as int == v as int);
        }
        let flagged = p.all || match &p.kern {
            Some(k) => kern_true(k, row, Ghost(p.len as nat)),
            None => p.flags[row],
        };
        if flagged && cxkeys_eq(p, b, r, row) {
            c = c + 1;
        }
        pos = pos + 1;
    }
    c
}

// ------------------------------------------------------------------------------------------- hash probes of blocks

/// The read-only state of an integer-key hash step over blocks (shared by the tasks): the chained table over the
/// build keys `bkeys[k][i]` of the `m` candidates `bid` of the new input, per key the probe column and the slot whose
/// ids index it. Blocks have `ns` slots.
pub struct CIP {
    pub nk: usize,
    pub m: usize,
    pub bmask: u64,
    pub head: Vec<u32>,
    pub next: Vec<u32>,
    pub bkeys: Vec<Vec<i64>>,
    pub pcols: Vec<KCol>,
    pub plens: Vec<usize>,
    pub ksl: Vec<usize>,
    pub bid: Vec<u32>,
    pub ns: usize,
    pub rx: bool,
    pub rin: usize,
    pub rslot: usize,
    pub rxlen: usize,
    pub rtab: Vec<bool>,
    pub rl: Ghost<Seq<usize>>,
}

pub open spec fn cicell(p: CIP, i: int, e: int) -> bool {
    p.rtab@[i * p.m + e]
}

pub open spec fn cires(p: CIP, b: Blk, r: int, e: int) -> bool {
    !p.rx || cicell(p, bval(b, p.rslot as int, r) as int, e)
}

pub open spec fn cikeq(p: CIP, b: Blk, r: int, i: int) -> bool {
    cipk(p, b, r) == cikv(p, i)
}

pub open spec fn cikv(p: CIP, i: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| p.bkeys@[k]@[i])
}

pub open spec fn cipk(p: CIP, b: Blk, r: int) -> Seq<i64> {
    Seq::new(p.nk as nat, |k: int| kcol_at(p.pcols@[k], bval(b, p.ksl@[k] as int, r) as int))
}

pub open spec fn cibk(p: CIP) -> Seq<u32> {
    Seq::new(p.m as nat, |i: int| hbucket(ihash(cikv(p, i)), p.bmask))
}

pub open spec fn cimatch(p: CIP, b: Blk, r: int, i: int) -> bool {
    cikeq(p, b, r, i) && cires(p, b, r, i)
}

pub open spec fn cip_wf(p: CIP) -> bool {
    &&& p.bkeys@.len() == p.nk
    &&& p.pcols@.len() == p.nk
    &&& p.plens@.len() == p.nk
    &&& p.ksl@.len() == p.nk
    &&& p.bid@.len() == p.m
    &&& forall|k: int| 0 <= k < p.nk ==> (#[trigger] p.bkeys@[k])@.len() == p.m
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.plens@[k] as int == kcol_len(p.pcols@[k])
    &&& forall|k: int| 0 <= k < p.nk ==> #[trigger] p.ksl@[k] < p.ns
    &&& table_ok(cibk(p), p.bmask, p.head@, p.next@)
    &&& p.rx ==> p.rtab@.len() == p.rxlen * p.m && p.rslot < p.ns
}

pub open spec fn ciblk_ok(p: CIP, b: Blk) -> bool {
    &&& blk_wf(b, p.ns as int)
    &&& forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) ==> (#[trigger] bval(b, p.ksl@[k] as int, r)) < p.plens@[k]
    &&& ciblk_aux(p, b)
}

/// The residual-table rows of the ids in the residual slot (hidden outside the residual test).
#[verifier::opaque]
pub open spec fn ciblk_aux(p: CIP, b: Blk) -> bool {
    p.rx ==> forall|r: int| 0 <= r < bcnt(b) ==> (#[trigger] bval(b, p.rslot as int, r)) < p.rxlen
}

/// `s, c` are exactly the pairs (tuple `s[q]`, build entry `c[q]`) with equal keys of the tuples `lo .. hi` of `b`,
/// ordered by tuple and then by decreasing entry.
pub open spec fn ciout(p: CIP, b: Blk, lo: int, hi: int, s: Seq<usize>, c: Seq<u32>) -> bool {
    &&& s.len() == c.len()
    &&& forall|q: int| 0 <= q < s.len() ==> lo <= #[trigger] s[q] < hi && (c[q] as int) < p.m && cimatch(p, b, s[q] as int, c[q] as int)
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() ==> #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2])
    &&& forall|r: int, i: int| lo <= r < hi && 0 <= i < p.m && #[trigger] cimatch(p, b, r, i) ==>
            exists|q: int| 0 <= q < s.len() && s[q] == r && c[q] == i
}

pub open spec fn cids(p: CIP, c: Seq<u32>) -> Seq<u32> {
    Seq::new(c.len(), |q: int| p.bid@[c[q] as int])
}

pub open spec fn cihead(p: CIP, b: Blk, r: int) -> u32 {
    p.head@[hbucket(ihash(cipk(p, b, r)), p.bmask) as int]
}

#[inline(always)]
fn cikey_hash(p: &CIP, b: &Blk, r: usize) -> (h: u64)
    requires cip_wf(*p), ciblk_ok(*p, *b), r < bcnt(*b),
    ensures h == ihash(cipk(*p, *b, r as int)),
    no_unwind
{
    let ghost s = cipk(*p, *b, r as int);
    let nk = p.nk;
    let mut h: u64 = HSEED;
    let mut k: usize = 0;
    proof { assert(s.subrange(0, 0) =~= Seq::<i64>::empty()); }
    while k < nk
        invariant
            cip_wf(*p),
            ciblk_ok(*p, *b),
            r < bcnt(*b),
            nk == p.nk,
            k <= nk,
            s == cipk(*p, *b, r as int),
            h == ihash(s.subrange(0, k as int)),
        decreases nk - k,
    {
        let x = blk_get(b, p.ksl[k], r, Ghost(p.ns as int));
        proof { assert(x < p.plens@[k as int]); }
        let v = kcol_get(&p.pcols[k], x as usize);
        proof {
            assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k as int));
            assert(s.subrange(0, k + 1).last() == v);
        }
        h = mix_exec(h, v as u64);
        k = k + 1;
    }
    proof { assert(s.subrange(0, nk as int) =~= s); }
    h
}

#[inline(always)]
fn ci_res(p: &CIP, b: &Blk, r: usize, e: usize) -> (res: bool)
    requires cip_wf(*p), ciblk_ok(*p, *b), r < bcnt(*b), e < p.m,
    ensures res == cires(*p, *b, r as int, e as int),
    no_unwind
{
    if !p.rx {
        return true;
    }
    let i = blk_get(b, p.rslot, r, Ghost(p.ns as int));
    proof {
        reveal(ciblk_aux);
        assert((i as int) < p.rxlen);
        lemma_cell_lt(i as int, e as int, p.rxlen as int, p.m as int);
        assert(p.rtab@.len() == p.rxlen * p.m);
    }
    let tl = p.rtab.len();
    proof { assert((i as int) * (p.m as int) + (e as int) < tl as int); }
    let c = i as usize * p.m + e;
    p.rtab[c]
}

#[inline(always)]
fn cikey_eq(p: &CIP, b: &Blk, r: usize, i: usize) -> (res: bool)
    requires cip_wf(*p), ciblk_ok(*p, *b), r < bcnt(*b), i < p.m,
    ensures res == cikeq(*p, *b, r as int, i as int),
    no_unwind
{
    let nk = p.nk;
    let mut k: usize = 0;
    while k < nk
        invariant
            cip_wf(*p),
            ciblk_ok(*p, *b),
            r < bcnt(*b),
            i < p.m,
            nk == p.nk,
            k <= nk,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] cipk(*p, *b, r as int)[k2] == cikv(*p, i as int)[k2],
        decreases nk - k,
    {
        let x = blk_get(b, p.ksl[k], r, Ghost(p.ns as int));
        proof { assert(x < p.plens@[k as int]); }
        let v = kcol_get(&p.pcols[k], x as usize);
        if v != p.bkeys[k][i] {
            proof { assert(cipk(*p, *b, r as int)[k as int] != cikv(*p, i as int)[k as int]); }
            return false;
        }
        k = k + 1;
    }
    proof { assert(cipk(*p, *b, r as int) =~= cikv(*p, i as int)); }
    true
}

pub proof fn lemma_ciout_row(p: CIP, b: Blk, lo: int, r: int, s: Seq<usize>, c: Seq<u32>, used: int)
    requires
        lo <= r,
        0 <= used <= s.len(),
        s.len() == c.len(),
        ciout(p, b, lo, r, s.subrange(0, used), c.subrange(0, used)),
        forall|q: int| used <= q < s.len() ==> #[trigger] s[q] == r && (c[q] as int) < p.m && cimatch(p, b, r, c[q] as int),
        forall|q1: int, q2: int| used <= q1 < q2 < s.len() ==> #[trigger] c[q1] > #[trigger] c[q2],
        forall|i: int| 0 <= i < p.m && cimatch(p, b, r, i) ==> exists|q: int| used <= q < s.len() && c[q] == i,
    ensures
        ciout(p, b, lo, r + 1, s, c),
{
    let s0 = s.subrange(0, used);
    let c0 = c.subrange(0, used);
    assert forall|q: int| 0 <= q < s.len() implies lo <= #[trigger] s[q] < r + 1 && (c[q] as int) < p.m
        && cimatch(p, b, s[q] as int, c[q] as int) by {
        if q < used {
            assert(s0[q] == s[q] && c0[q] == c[q]);
        }
    }
    assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] < #[trigger] s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]) by {
        if q2 < used {
            assert(s0[q1] == s[q1] && s0[q2] == s[q2] && c0[q1] == c[q1] && c0[q2] == c[q2]);
        } else if q1 < used {
            assert(s0[q1] == s[q1]);
            assert(s[q1] < r);
        }
    }
    assert forall|r2: int, i: int| lo <= r2 < r + 1 && 0 <= i < p.m && #[trigger] cimatch(p, b, r2, i) implies
        exists|q: int| 0 <= q < s.len() && s[q] == r2 && c[q] == i by {
        if r2 < r {
            let q = choose|q: int| 0 <= q < s0.len() && s0[q] == r2 && c0[q] == i;
            assert(s[q] == r2 && c[q] == i);
        } else {
            let q = choose|q: int| used <= q < s.len() && c[q] == i;
            assert(s[q] == r2);
        }
    }
}

/// Probes tuples `lo, lo + 1, ...` of `b` into the hash table, writing each pair's tuple (the new id the entry's
/// candidate) into the strided buffer `out` (`no_unwind`): returns `(used, stop, s, c)` with the first `used` entries
/// the pairs `s, c` of the tuples `lo .. stop`; `stop < hi` when the buffer is full.
#[verifier::spinoff_prover]
pub fn ci_rows(p: &CIP, b: &Blk, lo: usize, hi: usize, cap: usize, out: &mut Vec<u32>, sc: &mut Vec<usize>)
    -> (res: (usize, usize, Ghost<Seq<usize>>, Ghost<Seq<u32>>))
    requires
        cip_wf(*p),
        ciblk_ok(*p, *b),
        lo <= hi <= bcnt(*b),
        old(out)@.len() == (p.ns + 1) * cap,
        old(sc)@.len() == SC_LEN,
    ensures
        final(out)@.len() == old(out)@.len(),
        res.0 <= cap,
        lo <= res.1 <= hi,
        res.2@.len() == res.0,
        ciout(*p, *b, lo as int, res.1 as int, res.2@, res.3@),
        emitted(final(out)@, cap as int, *b, p.ns as int, res.2@, cids(*p, res.3@)),
    no_unwind
{
    let ns = p.ns;
    let ghost mut gs: Seq<usize> = Seq::empty();
    let ghost mut gc: Seq<u32> = Seq::empty();
    let mut used: usize = 0;
    let mut r: usize = lo;
    while r < hi
        invariant
            cip_wf(*p),
            ciblk_ok(*p, *b),
            ns == p.ns,
            lo <= r <= hi,
            hi <= bcnt(*b),
            out@.len() == (ns + 1) * cap,
            old(out)@.len() == (ns + 1) * cap,
            sc@.len() == SC_LEN,
            used <= cap,
            gs.len() == used,
            ciout(*p, *b, lo as int, r as int, gs, gc),
            emitted(out@, cap as int, *b, ns as int, gs, cids(*p, gc)),
        decreases hi - r,
    {
        // The chain heads of a group of tuples first (independent loads, overlapped by the processor).
        let g = r;
        let gl: usize = if hi - g < CG { hi - g } else { CG };
        let mut j: usize = 0;
        while j < gl
            invariant
                cip_wf(*p),
                ciblk_ok(*p, *b),
                ns == p.ns,
                g + gl <= hi,
                hi <= bcnt(*b),
                gl <= CG,
                sc@.len() == SC_LEN,
                j <= gl,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] sc@[j2] as int == cihead(*p, *b, g + j2) as int,
            decreases gl - j,
        {
            let hv = cikey_hash(p, b, g + j);
            let bu = bucket_of(hv, p.bmask) as usize;
            proof { assert(table_ok(cibk(*p), p.bmask, p.head@, p.next@)); }
            let h0 = p.head[bu];
            let ghost s0 = sc@;
            sc[j] = h0 as usize;
            proof {
                assert forall|j2: int| 0 <= j2 < j + 1 implies #[trigger] sc@[j2] as int == cihead(*p, *b, g + j2) as int by {
                    if j2 < j { assert(s0[j2] as int == cihead(*p, *b, g + j2) as int); }
                }
            }
            j = j + 1;
        }
        while r < g + gl
            invariant
                cip_wf(*p),
                ciblk_ok(*p, *b),
                ns == p.ns,
                lo <= g <= r <= g + gl,
                g + gl <= hi,
                hi <= bcnt(*b),
                gl <= CG,
                out@.len() == (ns + 1) * cap,
                old(out)@.len() == (ns + 1) * cap,
                sc@.len() == SC_LEN,
                forall|j2: int| 0 <= j2 < gl ==> #[trigger] sc@[j2] as int == cihead(*p, *b, g + j2) as int,
                used <= cap,
                gs.len() == used,
                ciout(*p, *b, lo as int, r as int, gs, gc),
                emitted(out@, cap as int, *b, ns as int, gs, cids(*p, gc)),
            decreases g + gl - r,
        {
        let ghost bi = hbucket(ihash(cipk(*p, *b, r as int)), p.bmask) as int;
        proof {
            lemma_and_le(fin64(ihash(cipk(*p, *b, r as int))), p.bmask);
            assert(table_ok(cibk(*p), p.bmask, p.head@, p.next@));
            assert(sc@[(r - g) as int] as int == cihead(*p, *b, g + (r - g)) as int);
        }
        let ghost bks = cibk(*p);
        let used0 = used;
        let ghost s0 = gs;
        let ghost c0 = gc;
        let mut cur: u32 = sc[r - g] as u32;
        while cur != CHAIN_END
            invariant
                cip_wf(*p),
                ciblk_ok(*p, *b),
                ns == p.ns,
                bks == cibk(*p),
                lo <= r < hi,
                hi <= bcnt(*b),
                out@.len() == (ns + 1) * cap,
                old(out)@.len() == (ns + 1) * cap,
                sc@.len() == SC_LEN,
                g <= r < g + gl,
                g + gl <= hi,
                gl <= CG,
                forall|j2: int| 0 <= j2 < gl ==> #[trigger] sc@[j2] as int == cihead(*p, *b, g + j2) as int,
                used0 <= used <= cap,
                gs.len() == used,
                gc.len() == used,
                s0.len() == used0,
                s0 == gs.subrange(0, used0 as int),
                c0 == gc.subrange(0, used0 as int),
                0 <= bi <= p.bmask,
                bi == hbucket(ihash(cipk(*p, *b, r as int)), p.bmask) as int,
                ciout(*p, *b, lo as int, r as int, s0, c0),
                cur != CHAIN_END ==> cur < p.m && bks[cur as int] as int == bi,
                forall|q: int| used0 <= q < used ==> #[trigger] gs[q] == r && (gc[q] as int) < p.m
                    && cimatch(*p, *b, r as int, gc[q] as int) && (cur != CHAIN_END ==> gc[q] > cur),
                forall|q1: int, q2: int| used0 <= q1 < q2 < used ==> #[trigger] gc[q1] > #[trigger] gc[q2],
                forall|i: int| 0 <= i < p.m && #[trigger] bks[i] as int == bi && (cur == CHAIN_END || i > cur)
                    && cimatch(*p, *b, r as int, i) ==> exists|q: int| used0 <= q < used && gc[q] == i,
                emitted(out@, cap as int, *b, ns as int, gs, cids(*p, gc)),
            decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
        {
            let i = cur;
            let ghost gs1 = gs;
            let ghost gc1 = gc;
            let hit = cikey_eq(p, b, r, i as usize) && ci_res(p, b, r, i as usize);
            if hit {
                if used >= cap {
                    proof {
                        let w0 = cids(*p, c0);
                        assert forall|q: int, j: int| 0 <= q < s0.len() && 0 <= j < ns implies
                            #[trigger] bat(out@, cap as int, j, q) == bval(*b, j, s0[q] as int) by {
                            assert(s0[q] == gs[q]);
                        }
                        assert forall|q: int| 0 <= q < s0.len() implies #[trigger] bat(out@, cap as int, ns as int, q) == w0[q] by {
                            assert(c0[q] == gc[q]);
                            assert(cids(*p, gc)[q] == w0[q]);
                        }
                    }
                    return (used0, r, Ghost(s0), Ghost(c0));
                }
                let ghost op = out@;
                let id = p.bid[i as usize];
                emit(out, cap, b, ns, r, used, id);
                proof {
                    gs = gs.push(r);
                    gc = gc.push(i);
                    let w1 = cids(*p, gc1);
                    let w = cids(*p, gc);
                    assert forall|q: int, j: int| 0 <= q < gs.len() && 0 <= j < ns implies
                        #[trigger] bat(out@, cap as int, j, q) == bval(*b, j, gs[q] as int) by {
                        if q < used {
                            assert(bat(out@, cap as int, j, q) == bat(op, cap as int, j, q));
                            assert(gs[q] == gs1[q]);
                        }
                    }
                    assert forall|q: int| 0 <= q < gs.len() implies #[trigger] bat(out@, cap as int, ns as int, q) == w[q] by {
                        if q < used {
                            assert(bat(out@, cap as int, ns as int, q) == bat(op, cap as int, ns as int, q));
                            assert(gc[q] == gc1[q]);
                            assert(w[q] == w1[q]);
                        }
                    }
                    assert(s0 == gs.subrange(0, used0 as int)) by {
                        assert(gs.subrange(0, used0 as int) =~= gs1.subrange(0, used0 as int));
                    }
                    assert(c0 == gc.subrange(0, used0 as int)) by {
                        assert(gc.subrange(0, used0 as int) =~= gc1.subrange(0, used0 as int));
                    }
                }
                used = used + 1;
            }
            let nx = p.next[i as usize];
            proof {
                if nx != CHAIN_END {
                    assert(nx < i);
                    assert(bks[nx as int] == bks[i as int]);
                }
                assert forall|q: int| used0 <= q < used implies #[trigger] gs[q] == r by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies (#[trigger] gc[q] as int) < p.m && cimatch(*p, *b, r as int, gc[q] as int) by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gc[q] == gc1[q]); }
                }
                assert forall|q: int| used0 <= q < used implies (nx != CHAIN_END ==> #[trigger] gc[q] > nx) by {
                    if q < gs1.len() { assert(gs[q] == gs1[q]); assert(gc[q] == gc1[q]); assert(gs1[q] == r); assert(gc1[q] > i); }
                }
                assert forall|q1: int, q2: int| used0 <= q1 < q2 < used implies #[trigger] gc[q1] > #[trigger] gc[q2] by {
                    if q2 < gs1.len() {
                        assert(gc[q1] == gc1[q1] && gc[q2] == gc1[q2]);
                    } else {
                        assert(gc[q1] == gc1[q1]);
                        assert(gs1[q1] == r);
                        assert(gc1[q1] > i);
                    }
                }
                assert forall|i2: int| 0 <= i2 < p.m && #[trigger] bks[i2] as int == bi && (nx == CHAIN_END || i2 > nx)
                    && cimatch(*p, *b, r as int, i2) implies exists|q: int| used0 <= q < used && gc[q] == i2 by {
                    if i2 > i {
                        let q = choose|q: int| used0 <= q < gs1.len() && gc1[q] == i2;
                        assert(gc[q] == gc1[q]);
                    } else if i2 == i {
                        assert(hit);
                        assert(gc[gs1.len() as int] == i2);
                    } else {
                        assert(bks[i2] != bks[i as int]);
                    }
                }
            }
            cur = nx;
        }
        proof {
            assert forall|i: int| 0 <= i < p.m && cimatch(*p, *b, r as int, i) implies exists|q: int| used0 <= q < gs.len() && gc[q] == i by {
                assert(cipk(*p, *b, r as int) == cikv(*p, i));
                assert(bks[i] as int == bi);
            }
            assert forall|q: int| used0 <= q < gs.len() implies #[trigger] gs[q] == r && (gc[q] as int) < p.m
                && cimatch(*p, *b, r as int, gc[q] as int) by {
                assert(used0 <= q < used);
                assert(gs[q] == r && (gc[q] as int) < p.m && cimatch(*p, *b, r as int, gc[q] as int));
            }
            assert(gs.subrange(0, used0 as int) == s0 && gc.subrange(0, used0 as int) == c0);
            lemma_ciout_row(*p, *b, lo as int, r as int, gs, gc, used0 as int);
        }
        r = r + 1;
        }
    }
    (used, hi, Ghost(gs), Ghost(gc))
}

/// The number of pairs of tuple `r` (calling thread; buffer sizing only).
pub fn ci_count(p: &CIP, b: &Blk, r: usize) -> (c: u64)
    requires cip_wf(*p), ciblk_ok(*p, *b), r < bcnt(*b),
{
    let hv = cikey_hash(p, b, r);
    let bu = bucket_of(hv, p.bmask) as usize;
    let ghost bks = cibk(*p);
    let mut c: u64 = 0;
    let mut cur: u32 = p.head[bu];
    while cur != CHAIN_END
        invariant
            cip_wf(*p),
            ciblk_ok(*p, *b),
            r < bcnt(*b),
            bks == cibk(*p),
            cur != CHAIN_END ==> cur < p.m,
            c <= 0x1_0000_0000 - (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
        decreases (if cur == CHAIN_END { 0 } else { cur as int + 1 }),
    {
        let i = cur;
        if cikey_eq(p, b, r, i as usize) {
            c = c + 1;
        }
        let nx = p.next[i as usize];
        proof {
            if nx != CHAIN_END {
                assert(nx < i);
            }
        }
        cur = nx;
    }
    c
}

// ------------------------------------------------------------------------------------------- probe tasks

/// The probe of a step over blocks: through an index of the new input or a hash table of its candidates.
pub enum CP {
    X(CXP),
    I(CIP),
}

pub open spec fn cp_ns(p: CP) -> usize {
    match p {
        CP::X(x) => x.ns,
        CP::I(i) => i.ns,
    }
}

pub open spec fn cp_wf(p: CP) -> bool {
    match p {
        CP::X(x) => cxp_wf(x),
        CP::I(i) => cip_wf(i),
    }
}

pub open spec fn cp_blk(p: CP, b: Blk) -> bool {
    match p {
        CP::X(x) => cblk_ok(x, b),
        CP::I(i) => ciblk_ok(i, b),
    }
}

/// The task's pairs: `s, w` (new ids) of the tuples `lo .. hi` (the hash probe also gives its build entries `c`).
pub open spec fn cp_out(p: CP, b: Blk, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>, c: Seq<u32>) -> bool {
    match p {
        CP::X(x) => cout(x, b, lo, hi, s, w),
        CP::I(i) => ciout(i, b, lo, hi, s, c) && w == cids(i, c),
    }
}

/// One range of one block probed into a buffer of its own.
pub struct CTask {
    pub p: Arc<CP>,
    pub b: Arc<Blk>,
    pub lo: usize,
    pub hi: usize,
    pub cap: usize,
    pub out: Vec<u32>,
    pub sc: Vec<usize>,
}

impl WorkerTask for CTask {
    type Output = (Vec<u32>, usize, usize, Ghost<Seq<usize>>, Ghost<Seq<u32>>, Ghost<Seq<u32>>);

    open spec fn pre(&self) -> bool {
        &&& cp_wf(*self.p)
        &&& cp_blk(*self.p, *self.b)
        &&& self.lo <= self.hi <= bcnt(*self.b)
        &&& self.out@.len() == (cp_ns(*self.p) + 1) * self.cap
        &&& self.sc@.len() == SC_LEN
    }

    open spec fn post(&self, o: Self::Output) -> bool {
        &&& o.0@.len() == (cp_ns(*self.p) + 1) * self.cap
        &&& o.1 <= self.cap
        &&& self.lo <= o.2 <= self.hi
        &&& o.3@.len() == o.1
        &&& cp_out(*self.p, *self.b, self.lo as int, o.2 as int, o.3@, o.4@, o.5@)
        &&& emitted(o.0@, self.cap as int, *self.b, cp_ns(*self.p) as int, o.3@, o.4@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (o: Self::Output) {
        let CTask { p, b, lo, hi, cap, out, sc } = self;
        let mut out = out;
        let mut sc = sc;
        let br: &Blk = &*b;
        match &*p {
            CP::X(x) => {
                let (used, stop, gs, gw) = cx_rows(x, br, lo, hi, cap, &mut out, &mut sc);
                let gc: Ghost<Seq<u32>> = Ghost(Seq::empty());
                (out, used, stop, gs, gw, gc)
            },
            CP::I(i) => {
                let (used, stop, gs, gc) = ci_rows(i, br, lo, hi, cap, &mut out, &mut sc);
                let gw: Ghost<Seq<u32>> = Ghost(cids(*i, gc@));
                (out, used, stop, gs, gw, gc)
            },
        }
    }
}

// ------------------------------------------------------------------------------------------- step semantics

/// The probe state belongs to the step adding `y` with integer keys `ks` (probe columns `pcs`, build columns
/// `bcs`) over blocks with slots `sl`, and it flags exactly the candidates of `y`.
pub open spec fn cx_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, p: CXP, sl: Seq<usize>) -> bool {
    &&& p.nk == ks.len()
    &&& forall|k: int| 0 <= k < ks.len() && p.skip@[k] ==> #[trigger] skip_ok(pv, ms, jset, ks, k, p.part@[k] as int)
    &&& resid_ok(ms, env.inputs@.len(), jset, y, ks, p.rl@)
    &&& (!p.rx ==> p.rl@.len() == 0)
    &&& (p.rx ==> rt_link(db, env, pv, ms, jset, y, p, sl))
    &&& p.pcols@ == pcs
    &&& p.bcols@ == bcs
    &&& kcols_int(pcs, bcs)
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.ksl@[k] == sl[ks[k].x as int]
    &&& p.len == input_len(db, &env.inputs@[y])
    &&& forall|i: int| 0 <= i < p.len ==> #[trigger] cxmem(p, i) == cand_ok(db, env, pv, ms, y, i as u32)
}

pub open spec fn pair_tup(n: nat, x: int, i: int, y: int, j: int) -> Seq<u32> {
    single_tuple(n, x, i as u32).update(y, j as u32)
}

pub open spec fn pair_local(m: Seq<bool>, x: int, y: int) -> bool {
    forall|k: int| 0 <= k < m.len() && #[trigger] m[k] ==> k == x || k == y
}

/// The residual table of the step adding `y`: `rin` is a joined input (slot `rslot`) other than `y`, every residual
/// reads only `rin` and `y`, and the table holds the residuals' truth on every pair of rows.
pub open spec fn rt_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    p: CXP, sl: Seq<usize>) -> bool {
    &&& 0 <= p.rin < jset.len()
    &&& jset[p.rin as int]
    &&& p.rin != y
    &&& p.rslot == sl[p.rin as int]
    &&& p.rxlen == input_len(db, &env.inputs@[p.rin as int])
    &&& forall|q: int| 0 <= q < p.rl@.len() ==> (#[trigger] p.rl@[q]) < ms.len() && pair_local(ms[p.rl@[q] as int], p.rin as int, y)
    &&& forall|i: int, j: int| 0 <= i < p.rxlen && 0 <= j < p.len ==>
            #[trigger] rcell(p, i, j) == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), p.rin as int, i, y, j))
}

/// Key `k` may be skipped for key `q`: both read the same build position, and an applied conjunct (reading joined
/// inputs only) is the column equality of their probe positions, so the joined tuples have equal values there.
pub open spec fn skip_ok(pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, ks: Seq<JKey>, k: int, q: int) -> bool {
    &&& 0 <= q < ks.len()
    &&& ks[k].bp == ks[q].bp
    &&& exists|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset) && #[trigger] col_eq(pv[j], ks[k].pp as int, ks[q].pp as int)
}

pub open spec fn col_eq(p: Pred, a: int, b: int) -> bool {
    p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(a as nat), b: Expr::Col(b as nat) }
        || p == Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(b as nat), b: Expr::Col(a as nat) }
}

/// The facts every step over blocks needs (the residual conjuncts are part of the probe's link).
pub open spec fn cstep_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>) -> bool {
    &&& setup_ok(db, env, pv, ms)
    &&& jset.len() == env.inputs@.len()
    &&& 0 <= y < env.inputs@.len()
    &&& !jset[y]
    &&& keys_conj(env, pv, ms, jset, y, ks)
    &&& tkeys_ok(env, ks, pcs, bcs, dates)
}

pub proof fn lemma_cx_pid<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, b: Blk, r: int, k: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        0 <= k < ks.len(),
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        btup(b, sl, jset, r)[ks[k].x as int] == bval(b, p.ksl@[k] as int, r),
        (bval(b, p.ksl@[k] as int, r) as int) < kcol_len(pcs[k]),
        env_row(db, env, btup(b, sl, jset, r))[ks[k].pp as int] == fam_val(dates[k], kcol_at(pcs[k], bval(b, p.ksl@[k] as int, r) as int)),
{
    let t = btup(b, sl, jset, r);
    let x = ks[k].x as int;
    assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
    assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert(jset[x]);
    assert(t[x] == bval(b, sl[x] as int, r));
    assert(p.ksl@[k] == sl[x]);
    lemma_input_len_bound(db, env, x);
    assert(t[x] < input_len(db, &env.inputs@[x]));
    assert(kc_int(pcs[k]) && kc_int(bcs[k]));
    lemma_tpos_val(db, env, t, ks[k].pp as int, pcs[k], dates[k]);
}

pub proof fn lemma_cx_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, b: Blk, r: int, id: u32)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
        cand_ok(db, env, pv, ms, y, id),
    ensures
        cxkeq(p, b, r, id as int) == keys_true(db, env, pv, ks, btup(b, sl, jset, r).update(y, id)),
{
    let t = btup(b, sl, jset, r);
    let pvs = probe_vals(db, env, t, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let a = cxpk(p, b, r);
    let bb = cxbk(p, id as int);
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], bb[k]) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
        assert(kc_int(pcs[k]) && kc_int(bcs[k]));
        lemma_cx_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
        lemma_build_id(db, env, pv, ms, jset, y, ks[k], bcs[k], dates[k], id);
        assert(p.pcols@[k] == pcs[k]);
        assert(p.bcols@[k] == bcs[k]);
    }
    assert(all_hkind(pvs)) by {
        assert forall|k: int| 0 <= k < pvs.len() implies hkind(#[trigger] pvs[k]) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    assert(all_hkind(bvs)) by {
        assert forall|k: int| 0 <= k < bvs.len() implies hkind(#[trigger] bvs[k]) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    assert(no_null(pvs)) by {
        assert forall|k: int| 0 <= k < pvs.len() implies !(#[trigger] pvs[k] is Null) by { assert(pvs[k] == fam_val(dates[k], a[k])); }
    }
    lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, id);
    if a == bb {
        assert forall|k: int| 0 <= k < ks.len() implies pvs[k] == bvs[k] by {
            assert(pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], bb[k]));
        }
        assert(pvs =~= bvs);
    }
    if pvs == bvs {
        assert forall|k: int| 0 <= k < ks.len() implies a[k] == bb[k] by {
            assert(pvs[k] == fam_val(dates[k], a[k]) && bvs[k] == fam_val(dates[k], bb[k]));
            assert(pvs[k] == bvs[k]);
        }
        assert(a =~= bb);
    }
}

pub proof fn lemma_pair_res<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, x: int, rl: Seq<usize>, t: Seq<u32>, id: u32)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        0 <= x < jset.len(),
        jset[x],
        x != y,
        forall|q: int| 0 <= q < rl.len() ==> (#[trigger] rl[q]) < ms.len() && pair_local(ms[rl[q] as int], x, y),
        good(db, env, pv, ms, jset, t),
        cand_ok(db, env, pv, ms, y, id),
    ensures
        (t[x] as int) < input_len(db, &env.inputs@[x]),
        resid_true(db, env, pv, rl, t.update(y, id))
            == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), x, t[x] as int, y, id as int)),
{
    let n = env.inputs@.len();
    let t2 = t.update(y, id);
    lemma_good_shaped(db, env, pv, ms, jset, t);
    lemma_cand_lt(db, env, pv, ms, y, id);
    let i = t[x] as int;
    let pt = pair_tup(n, x, i, y, id as int);
    assert(tuple_ok(db, env.inputs@, pt)) by {
        assert forall|k: int| 0 <= k < env.inputs@.len() implies (#[trigger] pt[k] == NULL_ID || pt[k] < input_len(db, &env.inputs@[k])) by {
            if k == y {} else if k == x { assert(pt[k] == t[x]); } else {}
        }
    }
    assert(shaped(db, env.inputs@, jset.update(y, true), t2));
    lemma_shaped_ok(db, env.inputs@, jset.update(y, true), t2);
    assert forall|q: int| 0 <= q < rl.len() implies
        #[trigger] conj_true(db, env, t2, pv[rl[q] as int]) == conj_true(db, env, pt, pv[rl[q] as int]) by {
        let j = rl[q] as int;
        assert(pair_local(ms[j], x, y));
        assert(conj_local(db, env, pv[j], ms[j]));
        assert(agree_on(t2, pt, ms[j])) by {
            assert forall|k: int| 0 <= k < ms[j].len() && #[trigger] ms[j][k] implies t2[k] == pt[k] by {
                assert(k == x || k == y);
            }
        }
        lemma_use_local(db, env, pv[j], ms[j], t2, pt);
    }
    if resid_true(db, env, pv, rl, t2) {
        assert forall|q: int| 0 <= q < rl.len() implies #[trigger] conj_true(db, env, pt, pv[rl[q] as int]) by {
            assert(conj_true(db, env, t2, pv[rl[q] as int]));
        }
    }
    if resid_true(db, env, pv, rl, pt) {
        assert forall|q: int| 0 <= q < rl.len() implies #[trigger] conj_true(db, env, t2, pv[rl[q] as int]) by {
            assert(conj_true(db, env, pt, pv[rl[q] as int]));
        }
    }
}

pub proof fn lemma_cx_res<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, b: Blk, r: int, id: u32)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
        cand_ok(db, env, pv, ms, y, id),
    ensures
        cxres(p, b, r, id as int) == resid_true(db, env, pv, p.rl@, btup(b, sl, jset, r).update(y, id)),
{
    let t = btup(b, sl, jset, r);
    if p.rx {
        let x = p.rin as int;
        lemma_pair_res(db, env, pv, ms, jset, y, x, p.rl@, t, id);
        lemma_cand_lt(db, env, pv, ms, y, id);
        assert(t[x] == bval(b, sl[x] as int, r));
        assert(rcell(p, t[x] as int, id as int) == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), x, t[x] as int, y, id as int)));
    }
}

pub proof fn lemma_ci_res<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CIP, sl: Seq<usize>, ns: int, b: Blk, r: int, e: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        ci_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        0 <= e < p.m,
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        cires(p, b, r, e) == resid_true(db, env, pv, p.rl@, btup(b, sl, jset, r).update(y, p.bid@[e])),
{
    let t = btup(b, sl, jset, r);
    let id = p.bid@[e];
    assert(cand_ok(db, env, pv, ms, y, id));
    if p.rx {
        let x = p.rin as int;
        lemma_pair_res(db, env, pv, ms, jset, y, x, p.rl@, t, id);
        assert(t[x] == bval(b, sl[x] as int, r));
        assert(cicell(p, t[x] as int, e) == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), x, t[x] as int, y, id as int)));
    }
}

pub proof fn lemma_cx_good<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, b: Blk, r: int, id: u32)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        good(db, env, pv, ms, jset.update(y, true), btup(b, sl, jset, r).update(y, id))
            == ((id as int) < p.len && cxmem(p, id as int) && cxmatch(p, b, r, id as int)),
{
    let t = btup(b, sl, jset, r);
    let t2 = t.update(y, id);
    let rl = p.rl@;
    if good(db, env, pv, ms, jset.update(y, true), t2) {
        lemma_restrict_good(db, env, pv, ms, jset, y, t2);
        assert(t2[y] == id);
        lemma_cand_lt(db, env, pv, ms, y, id);
        lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
        lemma_cx_keys(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, id);
        assert(cxmem(p, id as int) == cand_ok(db, env, pv, ms, y, (id as int) as u32));
        assert forall|q: int| 0 <= q < rl.len() implies #[trigger] conj_true(db, env, t2, pv[rl[q] as int]) by {
            lemma_good_conj(db, env, pv, ms, jset.update(y, true), t2, rl[q] as int);
        }
        lemma_cx_res(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, id);
    }
    if (id as int) < p.len && cxmem(p, id as int) && cxmatch(p, b, r, id as int) {
        assert(cxmem(p, id as int) == cand_ok(db, env, pv, ms, y, (id as int) as u32));
        assert(cand_ok(db, env, pv, ms, y, id));
        lemma_cx_keys(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, id);
        lemma_cx_res(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, id);
        assert(resid_true(db, env, pv, rl, t2));
        lemma_extend_good(db, env, pv, ms, jset, y, t, id, ks, rl);
    }
}

pub proof fn lemma_cx_blk<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, bs: Seq<Blk>, bi: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        cxp_wf(p),
        p.ns == ns,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        0 <= bi < bs.len(),
    ensures
        cblk_ok(p, bs[bi]),
{
    let b = bs[bi];
    assert(blk_wf(b, ns));
    assert forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) implies (#[trigger] bval(b, p.ksl@[k] as int, r)) < p.plens@[k] by {
        assert(bpos(bs, bi, r));
        assert(good(db, env, pv, ms, jset, btup(bs[bi], sl, jset, r)));
        lemma_cx_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
        assert(p.plens@[k] as int == kcol_len(p.pcols@[k]));
    }
    reveal(cblk_aux);
    assert forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) && p.skip@[k] implies
        cxpk(p, b, r)[k] == #[trigger] cxpk(p, b, r)[#[trigger] p.part@[k] as int] by {
        assert(bpos(bs, bi, r));
        assert(good(db, env, pv, ms, jset, btup(bs[bi], sl, jset, r)));
        lemma_cx_skip(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
    }
    if p.rx {
        assert forall|r: int| 0 <= r < bcnt(b) implies (#[trigger] bval(b, p.rslot as int, r)) < p.rxlen by {
            assert(bpos(bs, bi, r));
            let t = btup(bs[bi], sl, jset, r);
            assert(good(db, env, pv, ms, jset, t));
            lemma_good_shaped(db, env, pv, ms, jset, t);
            assert(t[p.rin as int] == bval(b, sl[p.rin as int] as int, r));
        }
    }
    assert(cblk_aux(p, b));
}

pub proof fn lemma_cx_skip<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CXP, sl: Seq<usize>, ns: int, b: Blk, r: int, k: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        0 <= k < ks.len(),
        p.skip@[k],
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        cxpk(p, b, r)[k] == cxpk(p, b, r)[p.part@[k] as int],
{
    let t = btup(b, sl, jset, r);
    let q = p.part@[k] as int;
    assert(skip_ok(pv, ms, jset, ks, k, q));
    let j = choose|j: int| 0 <= j < pv.len() && subset_of(ms[j], jset) && #[trigger] col_eq(pv[j], ks[k].pp as int, ks[q].pp as int);
    lemma_good_conj(db, env, pv, ms, jset, t, j);
    lemma_cx_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
    lemma_cx_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, q);
    // Both keys read the same build column: the same stored column, hence the same key family.
    assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
    assert(tkey_ok(env, ks[q], pcs[q], bcs[q], dates[q]));
    assert(dates[k] == dates[q]);
    let e = env_row(db, env, t);
    let va = e[ks[k].pp as int];
    let vb = e[ks[q].pp as int];
    let xa = cxpk(p, b, r)[k];
    let xb = cxpk(p, b, r)[q];
    assert(va == fam_val(dates[k], xa));
    assert(vb == fam_val(dates[q], xb));
    lemma_eq_truth(va, vb);
    assert(eval_expr(db, e, Expr::Col(ks[k].pp as nat)) == Ok::<Val, SqlError>(va));
    assert(eval_expr(db, e, Expr::Col(ks[q].pp as nat)) == Ok::<Val, SqlError>(vb));
    if pv[j] == (Pred::Cmp { op: CmpOp::Eq, a: Expr::Col(ks[k].pp as nat), b: Expr::Col(ks[q].pp as nat) }) {
        assert(eval_pred(db, e, pv[j]) == cmp_truth(CmpOp::Eq, va, vb));
    } else {
        assert(eval_pred(db, e, pv[j]) == cmp_truth(CmpOp::Eq, vb, va));
    }
    assert(va == vb);
}

/// The hash probe state belongs to the step adding `y` with integer keys `ks` over blocks with slots `sl`: its
/// entries are exactly the candidates of `y` with their build keys.
pub open spec fn ci_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CIP, sl: Seq<usize>) -> bool {
    &&& p.nk == ks.len()
    &&& resid_ok(ms, env.inputs@.len(), jset, y, ks, p.rl@)
    &&& (!p.rx ==> p.rl@.len() == 0)
    &&& (p.rx ==> cirt_link(db, env, pv, ms, jset, y, p, sl))
    &&& p.m == p.bid@.len()
    &&& p.pcols@ == pcs
    &&& forall|k: int| 0 <= k < ks.len() ==> #[trigger] p.ksl@[k] == sl[ks[k].x as int]
    &&& cands_ok(db, env, pv, ms, y, p.bid@)
    &&& forall|k: int, i: int| 0 <= k < ks.len() && 0 <= i < p.m ==>
            bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], p.bid@[i] as int)), #[trigger] p.bkeys@[k]@[i])
}

/// A residual pair table over the rows of the joined input `rin` and of `y` (row-major, `build_rt`).
pub open spec fn rt_facts<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    rin: usize, rxlen: usize, tab: Seq<bool>, rl: Seq<usize>) -> bool {
    let ylen = input_len(db, &env.inputs@[y]);
    &&& rin < jset.len()
    &&& jset[rin as int]
    &&& rin != y
    &&& rxlen == input_len(db, &env.inputs@[rin as int])
    &&& tab.len() == rxlen * ylen
    &&& forall|q: int| 0 <= q < rl.len() ==> (#[trigger] rl[q]) < ms.len() && pair_local(ms[rl[q] as int], rin as int, y)
    &&& forall|i: int, j: int| 0 <= i < rxlen && 0 <= j < ylen ==> #[trigger] tab[i * ylen + j]
            == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i, y, j))
}

pub open spec fn cirt_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    p: CIP, sl: Seq<usize>) -> bool {
    &&& 0 <= p.rin < jset.len()
    &&& jset[p.rin as int]
    &&& p.rin != y
    &&& p.rslot == sl[p.rin as int]
    &&& p.rxlen == input_len(db, &env.inputs@[p.rin as int])
    &&& forall|q: int| 0 <= q < p.rl@.len() ==> (#[trigger] p.rl@[q]) < ms.len() && pair_local(ms[p.rl@[q] as int], p.rin as int, y)
    &&& forall|i: int, e: int| 0 <= i < p.rxlen && 0 <= e < p.m ==>
            #[trigger] cicell(p, i, e) == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), p.rin as int, i, y, p.bid@[e] as int))
}

pub proof fn lemma_ci_pid<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CIP, sl: Seq<usize>, ns: int, b: Blk, r: int, k: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        ci_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        0 <= k < ks.len(),
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        (bval(b, p.ksl@[k] as int, r) as int) < kcol_len(pcs[k]),
        env_row(db, env, btup(b, sl, jset, r))[ks[k].pp as int] == kc_val(pcs[k], dates[k], kcol_at(pcs[k], bval(b, p.ksl@[k] as int, r) as int)),
        kc_range(pcs[k], kcol_at(pcs[k], bval(b, p.ksl@[k] as int, r) as int)),
{
    let t = btup(b, sl, jset, r);
    let x = ks[k].x as int;
    assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
    assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert(jset[x]);
    assert(t[x] == bval(b, sl[x] as int, r));
    assert(p.ksl@[k] == sl[x]);
    lemma_input_len_bound(db, env, x);
    assert(t[x] < input_len(db, &env.inputs@[x]));
    lemma_tpos_val(db, env, t, ks[k].pp as int, pcs[k], dates[k]);
}

pub proof fn lemma_ci_keys<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CIP, sl: Seq<usize>, ns: int, b: Blk, r: int, i: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        ci_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        sl_ok(sl, jset, ns),
        0 <= r < bcnt(b),
        0 <= i < p.m,
        good(db, env, pv, ms, jset, btup(b, sl, jset, r)),
    ensures
        cikeq(p, b, r, i) == keys_true(db, env, pv, ks, btup(b, sl, jset, r).update(y, p.bid@[i])),
{
    let t = btup(b, sl, jset, r);
    let id = p.bid@[i];
    assert(cand_ok(db, env, pv, ms, y, id));
    let pvs = probe_vals(db, env, t, ks);
    let bvs = build_vals(db, env, y, id, ks);
    let a = cipk(p, b, r);
    let bb = cikv(p, i);
    lemma_good_shaped(db, env, pv, ms, jset, t);
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] pvs[k] == kc_val(pcs[k], dates[k], a[k]) && kc_range(pcs[k], a[k])
        && bkey_rel(pcs[k], dates[k], bvs[k], bb[k]) && hkind(bvs[k]) by {
        assert(hash_conj(env, pv, ms, jset, y, ks[k].h as int, ks[k].pp as int, ks[k].bp as int, ks[k].x as int));
        assert(tkey_ok(env, ks[k], pcs[k], bcs[k], dates[k]));
        lemma_ci_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
        lemma_build_id(db, env, pv, ms, jset, y, ks[k], bcs[k], dates[k], id);
        assert(p.pcols@[k] == pcs[k]);
        assert(bkey_rel(pcs[k], dates[k], kc_val(bcs[k], dates[k], kcol_at(bcs[k], p.bid@[i] as int)), p.bkeys@[k]@[i]));
    }
    lemma_key_vals(pvs, bvs, a, bb, pcs, dates);
    lemma_keys_iff(db, env, pv, ms, jset, y, ks, t, id);
}

pub proof fn lemma_ci_blk<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CIP, sl: Seq<usize>, ns: int, bs: Seq<Blk>, bi: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        ci_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        cip_wf(p),
        p.ns == ns,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        0 <= bi < bs.len(),
    ensures
        ciblk_ok(p, bs[bi]),
{
    let b = bs[bi];
    assert(blk_wf(b, ns));
    assert forall|k: int, r: int| 0 <= k < p.nk && 0 <= r < bcnt(b) implies (#[trigger] bval(b, p.ksl@[k] as int, r)) < p.plens@[k] by {
        assert(bpos(bs, bi, r));
        assert(good(db, env, pv, ms, jset, btup(bs[bi], sl, jset, r)));
        lemma_ci_pid(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl, ns, b, r, k);
        assert(p.plens@[k] as int == kcol_len(p.pcols@[k]));
    }
    reveal(ciblk_aux);
    if p.rx {
        assert forall|r: int| 0 <= r < bcnt(b) implies (#[trigger] bval(b, p.rslot as int, r)) < p.rxlen by {
            assert(bpos(bs, bi, r));
            let t = btup(bs[bi], sl, jset, r);
            assert(good(db, env, pv, ms, jset, t));
            lemma_good_shaped(db, env, pv, ms, jset, t);
            assert(t[p.rin as int] == bval(b, sl[p.rin as int] as int, r));
        }
    }
    assert(ciblk_aux(p, b));
}

/// `s, w` are exactly the good extensions (tuple `s[q]` of `ob`, id `w[q]` for `y`) of the tuples `lo .. hi`, each
/// once.
pub open spec fn pairs_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    ob: Blk, sl: Seq<usize>, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>) -> bool {
    &&& s.len() == w.len()
    &&& forall|q: int| 0 <= q < s.len() ==> lo <= #[trigger] s[q] < hi
            && good(db, env, pv, ms, jset.update(y, true), btup(ob, sl, jset, s[q] as int).update(y, w[q]))
    &&& forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() ==> #[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2]
    &&& forall|r: int, id: u32| lo <= r < hi && #[trigger] good(db, env, pv, ms, jset.update(y, true), btup(ob, sl, jset, r).update(y, id)) ==>
            exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == id
}

pub open spec fn cp_link<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CP, sl: Seq<usize>) -> bool {
    match p {
        CP::X(x) => cx_link(db, env, pv, ms, jset, y, ks, pcs, bcs, x, sl),
        CP::I(i) => ci_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl),
    }
}

pub proof fn lemma_cp_blk<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CP, sl: Seq<usize>, ns: int, bs: Seq<Blk>, bi: int)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cp_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        cp_wf(p),
        cp_ns(p) == ns,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        0 <= bi < bs.len(),
    ensures
        cp_blk(p, bs[bi]),
{
    match p {
        CP::X(x) => { lemma_cx_blk(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, x, sl, ns, bs, bi); },
        CP::I(i) => { lemma_ci_blk(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl, ns, bs, bi); },
    }
}

pub proof fn lemma_cp_pairs<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>,
    y: int, ks: Seq<JKey>, pcs: Seq<KCol>, bcs: Seq<KCol>, dates: Seq<bool>, p: CP, sl: Seq<usize>, ns: int, bs: Seq<Blk>,
    b0: int, lo: int, hi: int, s: Seq<usize>, w: Seq<u32>, c: Seq<u32>)
    requires
        cstep_ok(db, env, pv, ms, jset, y, ks, pcs, bcs, dates),
        cp_link(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, p, sl),
        cp_wf(p),
        cp_ns(p) == ns,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        0 <= b0 < bs.len(),
        0 <= lo <= hi <= bcnt(bs[b0]),
        cp_out(p, bs[b0], lo, hi, s, w, c),
    ensures
        pairs_ok(db, env, pv, ms, jset, y, bs[b0], sl, lo, hi, s, w),
{
    let ob = bs[b0];
    let j2 = jset.update(y, true);
    match p {
        CP::X(x) => {
            assert forall|q: int| 0 <= q < s.len() implies lo <= #[trigger] s[q] < hi
                && good(db, env, pv, ms, j2, btup(ob, sl, jset, s[q] as int).update(y, w[q])) by {
                assert(bpos(bs, b0, s[q] as int));
                lemma_cx_good(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, x, sl, ns, ob, s[q] as int, w[q]);
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2] by {
                assert(s[q1] < s[q2] || (s[q1] == s[q2] && w[q1] < w[q2]));
            }
            assert forall|r: int, id: u32| lo <= r < hi && #[trigger] good(db, env, pv, ms, j2, btup(ob, sl, jset, r).update(y, id)) implies
                exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == id by {
                assert(bpos(bs, b0, r));
                lemma_cx_good(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, x, sl, ns, ob, r, id);
                assert(cxmatch(x, ob, r, id as int));
            }
        },
        CP::I(i) => {
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < i.m implies #[trigger] i.bid@[q1] < #[trigger] i.bid@[q2] by {}
            assert forall|q: int| 0 <= q < s.len() implies lo <= #[trigger] s[q] < hi
                && good(db, env, pv, ms, j2, btup(ob, sl, jset, s[q] as int).update(y, w[q])) by {
                assert(bpos(bs, b0, s[q] as int));
                let t = btup(ob, sl, jset, s[q] as int);
                assert(good(db, env, pv, ms, jset, t));
                let e = c[q] as int;
                assert(w[q] == i.bid@[e]);
                assert(cand_ok(db, env, pv, ms, y, i.bid@[e]));
                lemma_ci_keys(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl, ns, ob, s[q] as int, e);
                lemma_ci_res(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl, ns, ob, s[q] as int, e);
                lemma_extend_good(db, env, pv, ms, jset, y, t, w[q], ks, i.rl@);
            }
            assert forall|q1: int, q2: int| 0 <= q1 < q2 < s.len() implies #[trigger] s[q1] != #[trigger] s[q2] || w[q1] != w[q2] by {
                assert(s[q1] < s[q2] || (s[q1] == s[q2] && c[q1] > c[q2]));
                if s[q1] == s[q2] {
                    assert(w[q1] == i.bid@[c[q1] as int] && w[q2] == i.bid@[c[q2] as int]);
                    assert(i.bid@[c[q2] as int] < i.bid@[c[q1] as int]);
                }
            }
            assert forall|r: int, id: u32| lo <= r < hi && #[trigger] good(db, env, pv, ms, j2, btup(ob, sl, jset, r).update(y, id)) implies
                exists|q: int| 0 <= q < s.len() && s[q] == r && w[q] == id by {
                assert(bpos(bs, b0, r));
                let t = btup(ob, sl, jset, r);
                let t2 = t.update(y, id);
                assert(good(db, env, pv, ms, jset, t));
                lemma_restrict_good(db, env, pv, ms, jset, y, t2);
                assert(t2[y] == id);
                assert(cand_ok(db, env, pv, ms, y, id));
                let e = choose|e: int| 0 <= e < i.bid@.len() && i.bid@[e] == id;
                lemma_good_keys(db, env, pv, ms, jset, y, ks, t2);
                lemma_ci_keys(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl, ns, ob, r, e);
                assert forall|q: int| 0 <= q < i.rl@.len() implies #[trigger] conj_true(db, env, t2, pv[i.rl@[q] as int]) by {
                    lemma_good_conj(db, env, pv, ms, j2, t2, i.rl@[q] as int);
                }
                assert(t.update(y, i.bid@[e]) == t2);
                lemma_ci_res(db, env, pv, ms, jset, y, ks, pcs, bcs, dates, i, sl, ns, ob, r, e);
                assert(cimatch(i, ob, r, e));
                let q = choose|q: int| 0 <= q < s.len() && s[q] == r && c[q] == e;
                assert(w[q] == i.bid@[c[q] as int]);
            }
        },
    }
}

// ------------------------------------------------------------------------------------------- ranges and rounds

pub open spec fn ranges_ok(bs: Seq<Blk>, rb: Seq<usize>, rlo: Seq<usize>, rhi: Seq<usize>) -> bool {
    &&& rb.len() == rlo.len()
    &&& rb.len() == rhi.len()
    &&& forall|i: int| 0 <= i < rb.len() ==> (#[trigger] rb[i] as int) < bs.len() && rlo[i] <= rhi[i] && rhi[i] as int <= bcnt(bs[rb[i] as int])
    &&& forall|i1: int, i2: int| 0 <= i1 < i2 < rb.len() ==> #[trigger] rb[i1] < #[trigger] rb[i2] || (rb[i1] == rb[i2] && rhi[i1] <= rlo[i2])
}

pub open spec fn ranges_cover(bs: Seq<Blk>, rb: Seq<usize>, rlo: Seq<usize>, rhi: Seq<usize>) -> bool {
    forall|b: int, r: int| #[trigger] bpos(bs, b, r) ==> exists|i: int| 0 <= i < rb.len() && rb[i] == b && rlo[i] <= r < rhi[i]
}

/// The positions of every block cut into equal ranges, about `workers` ranges in all for `total` tuples (each
/// block gets its share of `workers`, at least one range).
pub fn plan_ranges(bs: &Vec<Arc<Blk>>, workers: usize, total: u64) -> (res: (Vec<usize>, Vec<usize>, Vec<usize>))
    ensures
        ranges_ok(bsv(bs@), res.0@, res.1@, res.2@),
        ranges_cover(bsv(bs@), res.0@, res.1@, res.2@),
{
    let ghost bv = bsv(bs@);
    let nb = bs.len();
    let mut rb: Vec<usize> = Vec::new();
    let mut rlo: Vec<usize> = Vec::new();
    let mut rhi: Vec<usize> = Vec::new();
    let mut b: usize = 0;
    while b < nb
        invariant
            nb == bs@.len(),
            bv == bsv(bs@),
            b <= nb,
            ranges_ok(bv, rb@, rlo@, rhi@),
            forall|i: int| 0 <= i < rb@.len() ==> (#[trigger] rb@[i]) < b,
            forall|b2: int, r: int| #[trigger] bpos(bv, b2, r) && b2 < b ==>
                exists|i: int| 0 <= i < rb@.len() && rb@[i] == b2 && rlo@[i] <= r < rhi@[i],
        decreases nb - b,
    {
        let cnt = blk_cnt(&*bs[b]);
        proof { assert(bv[b as int] == *bs@[b as int]); }
        let share: u64 = if total == 0 { 1 } else { (cnt as u64).saturating_mul(workers as u64) / total };
        let share: u64 = if share == 0 { 1 } else if share > 64 { 64 } else { share };
        let t0: usize = ((cnt as u64) / share) as usize;
        let target: usize = if t0 < usize::MAX { t0 + 1 } else { t0 };
        let mut lo: usize = 0;
        while lo < cnt
            invariant
                nb == bs@.len(),
                bv == bsv(bs@),
                target >= 1,
                b < nb,
                cnt as int == bcnt(bv[b as int]),
                lo <= cnt,
                ranges_ok(bv, rb@, rlo@, rhi@),
                forall|i: int| 0 <= i < rb@.len() ==> (#[trigger] rb@[i]) < b || (rb@[i] == b && rhi@[i] <= lo),
                forall|b2: int, r: int| #[trigger] bpos(bv, b2, r) && (b2 < b || (b2 == b && r < lo)) ==>
                    exists|i: int| 0 <= i < rb@.len() && rb@[i] == b2 && rlo@[i] <= r < rhi@[i],
            decreases cnt - lo,
        {
            let hi = if cnt - lo > target { lo + target } else { cnt };
            let ghost rb0 = rb@;
            let ghost rlo0 = rlo@;
            let ghost rhi0 = rhi@;
            rb.push(b);
            rlo.push(lo);
            rhi.push(hi);
            proof {
                let m = rb0.len() as int;
                assert forall|i: int| 0 <= i < rb@.len() implies (#[trigger] rb@[i] as int) < bv.len() && rlo@[i] <= rhi@[i]
                    && rhi@[i] as int <= bcnt(bv[rb@[i] as int]) by {
                    if i < m { assert(rb@[i] == rb0[i] && rlo@[i] == rlo0[i] && rhi@[i] == rhi0[i]); }
                }
                assert forall|i1: int, i2: int| 0 <= i1 < i2 < rb@.len() implies #[trigger] rb@[i1] < #[trigger] rb@[i2]
                    || (rb@[i1] == rb@[i2] && rhi@[i1] <= rlo@[i2]) by {
                    assert(rb@[i1] == rb0[i1] && rlo@[i1] == rlo0[i1] && rhi@[i1] == rhi0[i1]);
                    if i2 < m { assert(rb@[i2] == rb0[i2] && rlo@[i2] == rlo0[i2] && rhi@[i2] == rhi0[i2]); }
                }
                assert forall|i: int| 0 <= i < rb@.len() implies (#[trigger] rb@[i]) < b || (rb@[i] == b && rhi@[i] <= hi) by {
                    if i < m { assert(rb@[i] == rb0[i] && rhi@[i] == rhi0[i]); }
                }
                assert forall|b2: int, r: int| #[trigger] bpos(bv, b2, r) && (b2 < b || (b2 == b && r < hi)) implies
                    exists|i: int| 0 <= i < rb@.len() && rb@[i] == b2 && rlo@[i] <= r < rhi@[i] by {
                    if b2 < b || r < lo {
                        let i = choose|i: int| 0 <= i < rb0.len() && rb0[i] == b2 && rlo0[i] <= r < rhi0[i];
                        assert(rb@[i] == rb0[i] && rlo@[i] == rlo0[i] && rhi@[i] == rhi0[i]);
                    } else {
                        assert(rb@[m] == b2 && rlo@[m] <= r < rhi@[m]);
                    }
                }
            }
            lo = hi;
        }
        b = b + 1;
    }
    (rb, rlo, rhi)
}

pub open spec fn pnew<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    bs: Seq<Blk>, sl: Seq<usize>, ns: int, nbs: Seq<Blk>, ori: Seq<int>, os: Seq<Seq<usize>>, rb: Seq<usize>,
    rlo: Seq<usize>, at: Seq<usize>, B: int, R: int) -> bool {
    &&& rlo[ori[B]] <= os[B][R] < at[ori[B]]
    &&& btup(nbs[B], sl.update(y, ns as usize), jset.update(y, true), R)
            == btup(bs[rb[ori[B]] as int], sl, jset, os[B][R] as int).update(y, bval(nbs[B], ns, R))
    &&& good(db, env, pv, ms, jset.update(y, true), btup(nbs[B], sl.update(y, ns as usize), jset.update(y, true), R))
}

/// The new blocks of a step adding `y`, part way: `nbs[B]` came from range `ori[B]`, its tuple `R` from old tuple
/// `os[B][R]`; they hold exactly the good extensions of the old tuples `rlo[i] .. at[i]` of every range, each once.
pub open spec fn part_ok<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    bs: Seq<Blk>, sl: Seq<usize>, ns: int, nbs: Seq<Blk>, ori: Seq<int>, os: Seq<Seq<usize>>, rb: Seq<usize>,
    rlo: Seq<usize>, at: Seq<usize>) -> bool {
    let j2 = jset.update(y, true);
    let nsl = sl.update(y, ns as usize);
    &&& nbs.len() == ori.len()
    &&& nbs.len() == os.len()
    &&& at.len() == rb.len()
    &&& forall|B: int| 0 <= B < nbs.len() ==> #[trigger] blk_wf(nbs[B], ns + 1) && os[B].len() == bcnt(nbs[B]) && 0 <= ori[B] < rb.len()
    &&& forall|B: int, R: int| bpos(nbs, B, R) ==> #[trigger] pnew(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at, B, R)
    &&& forall|B1: int, R1: int, B2: int, R2: int| bpos(nbs, B1, R1) && bpos(nbs, B2, R2) && (B1 != B2 || R1 != R2) ==>
            #[trigger] btup(nbs[B1], nsl, j2, R1) != #[trigger] btup(nbs[B2], nsl, j2, R2)
    &&& forall|i: int, r: int, id: u32| 0 <= i < rb.len() && rlo[i] <= r < at[i]
            && #[trigger] good(db, env, pv, ms, j2, btup(bs[rb[i] as int], sl, jset, r).update(y, id)) ==>
            exists|B: int, R: int| bpos(nbs, B, R) && btup(nbs[B], nsl, j2, R) == btup(bs[rb[i] as int], sl, jset, r).update(y, id)
}

pub proof fn lemma_ext_restrict(t: Seq<u32>, jset: Seq<bool>, y: int, id: u32)
    requires t.len() == jset.len(), 0 <= y < t.len(), t[y] == NULL_ID,
    ensures t.update(y, id).update(y, NULL_ID) == t,
{
    assert(t.update(y, id).update(y, NULL_ID) =~= t);
}

pub proof fn lemma_btup_y(b: Blk, sl: Seq<usize>, jset: Seq<bool>, y: int, r: int)
    requires 0 <= y < jset.len(), !jset[y],
    ensures btup(b, sl, jset, r)[y] == NULL_ID, btup(b, sl, jset, r).len() == jset.len(),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_part_fold<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    bs: Seq<Blk>, sl: Seq<usize>, ns: int, nbs: Seq<Blk>, ori: Seq<int>, os: Seq<Seq<usize>>, rb: Seq<usize>,
    rlo: Seq<usize>, rhi: Seq<usize>, at: Seq<usize>, i0: int, stop: usize, nb: Blk, gs: Seq<usize>, gw: Seq<u32>)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        0 <= ns < usize::MAX,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        ranges_ok(bs, rb, rlo, rhi),
        at.len() == rb.len(),
        forall|i: int| 0 <= i < rb.len() ==> rlo[i] <= #[trigger] at[i] <= rhi[i],
        part_ok(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at),
        0 <= i0 < rb.len(),
        at[i0] <= stop <= rhi[i0],
        nb matches Blk::S { data, stride, cnt } && cnt as int == gs.len() && cnt <= stride && data@.len() == (ns + 1) * stride
            && emitted(data@, stride as int, bs[rb[i0] as int], ns, gs, gw),
        pairs_ok(db, env, pv, ms, jset, y, bs[rb[i0] as int], sl, at[i0] as int, stop as int, gs, gw),
    ensures
        part_ok(db, env, pv, ms, jset, y, bs, sl, ns, nbs.push(nb), ori.push(i0), os.push(gs), rb, rlo, at.update(i0, stop)),
{
    let j2 = jset.update(y, true);
    let nsl = sl.update(y, ns as usize);
    let nbs2 = nbs.push(nb);
    let ori2 = ori.push(i0);
    let os2 = os.push(gs);
    let at2 = at.update(i0, stop);
    let b0 = rb[i0] as int;
    let ob = bs[b0];
    let m = nbs.len() as int;
    let data = nb->data;
    let stride = nb->stride;
    assert(b0 < bs.len());
    assert(bpos(bs, b0, 0) || bcnt(ob) >= 0);
    assert(blk_wf(nb, ns + 1)) by {
        assert((ns + 1) * stride <= data@.len());
    }
    // The new block's tuples.
    assert forall|R: int| 0 <= R < gs.len() implies
        #[trigger] btup(nb, nsl, j2, R) == btup(ob, sl, jset, gs[R] as int).update(y, bval(nb, ns, R))
        && bpos(bs, b0, gs[R] as int) && good(db, env, pv, ms, j2, btup(nb, nsl, j2, R)) by {
        let t = btup(ob, sl, jset, gs[R] as int);
        assert(at[i0] <= gs[R] < stop);
        assert(bpos(bs, b0, gs[R] as int));
        assert forall|k: int| 0 <= k < j2.len() implies #[trigger] btup(nb, nsl, j2, R)[k] == t.update(y, bval(nb, ns, R))[k] by {
            if k == y {
            } else if jset[k] {
                assert((sl[k] as int) < ns);
                assert(nsl[k] == sl[k]);
                assert(bat(data@, stride as int, sl[k] as int, R) == bval(ob, sl[k] as int, gs[R] as int));
            }
        }
        assert(btup(nb, nsl, j2, R) =~= t.update(y, bval(nb, ns, R)));
        assert(bval(nb, ns, R) == gw[R]) by {
            assert(bat(data@, stride as int, ns, R) == gw[R]);
        }
        assert(good(db, env, pv, ms, j2, t.update(y, gw[R])));
    }
    // Shape and origins.
    assert forall|B: int| 0 <= B < nbs2.len() implies #[trigger] blk_wf(nbs2[B], ns + 1) && os2[B].len() == bcnt(nbs2[B])
        && 0 <= ori2[B] < rb.len() by {
        if B < m {
            assert(nbs2[B] == nbs[B] && os2[B] == os[B] && ori2[B] == ori[B]);
            // the trigger of part_ok's shape conjunct first, then its other parts
            assert(blk_wf(nbs[B], ns + 1));
            assert(os[B].len() == bcnt(nbs[B]) && 0 <= ori[B] < rb.len());
        } else {
            assert(B == m);
            assert(nbs2[B] == nb && os2[B] == gs && ori2[B] == i0);
            assert(bcnt(nb) == gs.len());
            assert(blk_wf(nb, ns + 1));
        }
    }
    assert forall|B: int, R: int| bpos(nbs2, B, R) implies #[trigger] pnew(db, env, pv, ms, jset, y, bs, sl, ns, nbs2, ori2, os2, rb, rlo, at2, B, R) by {
        if B < m {
            assert(nbs2[B] == nbs[B] && os2[B] == os[B] && ori2[B] == ori[B]);
            assert(bpos(nbs, B, R));
            assert(pnew(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at, B, R));
            assert(blk_wf(nbs[B], ns + 1));
            assert(at[ori[B]] <= at2[ori[B]]);
        } else {
            assert(nbs2[B] == nb && os2[B] == gs && ori2[B] == i0);
            assert(btup(nb, nsl, j2, R) == btup(ob, sl, jset, gs[R] as int).update(y, bval(nb, ns, R)));
        }
    }
    // No tuple twice.
    assert forall|B1: int, R1: int, B2: int, R2: int| bpos(nbs2, B1, R1) && bpos(nbs2, B2, R2) && (B1 != B2 || R1 != R2) implies
        #[trigger] btup(nbs2[B1], nsl, j2, R1) != #[trigger] btup(nbs2[B2], nsl, j2, R2) by {
        if B1 < m && B2 < m {
            assert(nbs2[B1] == nbs[B1] && nbs2[B2] == nbs[B2]);
            assert(bpos(nbs, B1, R1) && bpos(nbs, B2, R2));
        } else if B1 >= m && B2 >= m {
            assert(nbs2[B1] == nb && nbs2[B2] == nb);
            let t1 = btup(ob, sl, jset, gs[R1] as int);
            let t2 = btup(ob, sl, jset, gs[R2] as int);
            assert(btup(nb, nsl, j2, R1) == t1.update(y, gw[R1])) by { assert(bat(data@, stride as int, ns, R1) == gw[R1]); }
            assert(btup(nb, nsl, j2, R2) == t2.update(y, gw[R2])) by { assert(bat(data@, stride as int, ns, R2) == gw[R2]); }
            lemma_btup_y(ob, sl, jset, y, gs[R1] as int);
            lemma_btup_y(ob, sl, jset, y, gs[R2] as int);
            if btup(nb, nsl, j2, R1) == btup(nb, nsl, j2, R2) {
                lemma_ext_restrict(t1, jset, y, gw[R1]);
                lemma_ext_restrict(t2, jset, y, gw[R2]);
                assert(t1 == t2);
                assert(bpos(bs, b0, gs[R1] as int) && bpos(bs, b0, gs[R2] as int));
                assert(gs[R1] == gs[R2]);
                assert(t1.update(y, gw[R1])[y] == gw[R1]);
                assert(gw[R1] == gw[R2]);
                if R1 < R2 {
                    assert(gs[R1] != gs[R2] || gw[R1] != gw[R2]);
                } else {
                    assert(gs[R2] != gs[R1] || gw[R2] != gw[R1]);
                }
            }
        } else {
            // One new, one old tuple: their old tuples are at different positions.
            let (Bn, Rn, Bo, Ro) = if B1 >= m { (B1, R1, B2, R2) } else { (B2, R2, B1, R1) };
            assert(nbs2[Bn] == nb && nbs2[Bo] == nbs[Bo]);
            assert(bpos(nbs, Bo, Ro));
            assert(pnew(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at, Bo, Ro));
            let io = ori[Bo];
            assert(blk_wf(nbs[Bo], ns + 1));
            assert(0 <= io < rb.len());
            assert(at[io] <= rhi[io]);
            assert((rb[io] as int) < bs.len() && rhi[io] as int <= bcnt(bs[rb[io] as int]));
            let tn = btup(ob, sl, jset, gs[Rn] as int);
            let to = btup(bs[rb[io] as int], sl, jset, os[Bo][Ro] as int);
            assert(btup(nb, nsl, j2, Rn) == tn.update(y, bval(nb, ns, Rn)));
            assert(btup(nbs[Bo], nsl, j2, Ro) == to.update(y, bval(nbs[Bo], ns, Ro)));
            lemma_btup_y(ob, sl, jset, y, gs[Rn] as int);
            lemma_btup_y(bs[rb[io] as int], sl, jset, y, os[Bo][Ro] as int);
            if btup(nbs2[B1], nsl, j2, R1) == btup(nbs2[B2], nsl, j2, R2) {
                lemma_ext_restrict(tn, jset, y, bval(nb, ns, Rn));
                lemma_ext_restrict(to, jset, y, bval(nbs[Bo], ns, Ro));
                assert(tn == to);
                assert(rlo[io] <= os[Bo][Ro] < at[io]);
                assert(bpos(bs, rb[io] as int, os[Bo][Ro] as int));
                assert(bpos(bs, b0, gs[Rn] as int));
                assert(b0 == rb[io] as int && gs[Rn] == os[Bo][Ro]);
                assert(at[i0] <= gs[Rn] < stop);
                if io < i0 {
                    assert(rb[io] < rb[i0] || (rb[io] == rb[i0] && rhi[io] <= rlo[i0]));
                } else if i0 < io {
                    assert(rb[i0] < rb[io] || (rb[i0] == rb[io] && rhi[i0] <= rlo[io]));
                }
            }
        }
    }
    // Every good extension of a processed tuple is present.
    assert forall|i: int, r: int, id: u32| 0 <= i < rb.len() && rlo[i] <= r < at2[i]
        && #[trigger] good(db, env, pv, ms, j2, btup(bs[rb[i] as int], sl, jset, r).update(y, id)) implies
        exists|B: int, R: int| bpos(nbs2, B, R) && btup(nbs2[B], nsl, j2, R) == btup(bs[rb[i] as int], sl, jset, r).update(y, id) by {
        if i != i0 || r < at[i0] {
            assert(at2[i] == at[i] || i == i0);
            let (B, R) = choose|B: int, R: int| bpos(nbs, B, R) && btup(nbs[B], nsl, j2, R) == btup(bs[rb[i] as int], sl, jset, r).update(y, id);
            assert(nbs2[B] == nbs[B]);
            assert(bpos(nbs2, B, R));
        } else {
            assert(at[i0] <= r < stop);
            assert(bpos(bs, b0, r));
            let q = choose|q: int| 0 <= q < gs.len() && gs[q] == r && gw[q] == id;
            assert(nbs2[m] == nb);
            assert(bpos(nbs2, m, q));
            assert(btup(nb, nsl, j2, q) == btup(ob, sl, jset, gs[q] as int).update(y, bval(nb, ns, q)));
            assert(bval(nb, ns, q) == gw[q]) by { assert(bat(data@, stride as int, ns, q) == gw[q]); }
        }
    }
    assert(nbs2.len() == ori2.len() && nbs2.len() == os2.len() && at2.len() == rb.len());
}

pub proof fn lemma_part_done<'a, 'b>(db: Database, env: &Env<'a, 'b>, pv: Seq<Pred>, ms: Seq<Seq<bool>>, jset: Seq<bool>, y: int,
    bs: Seq<Blk>, sl: Seq<usize>, ns: int, nbs: Seq<Blk>, ori: Seq<int>, os: Seq<Seq<usize>>, rb: Seq<usize>,
    rlo: Seq<usize>, rhi: Seq<usize>, at: Seq<usize>)
    requires
        setup_ok(db, env, pv, ms),
        jset.len() == env.inputs@.len(),
        0 <= y < env.inputs@.len(),
        !jset[y],
        0 <= ns < usize::MAX,
        chunks_exact(db, env, pv, ms, jset, bs, sl, ns),
        ranges_ok(bs, rb, rlo, rhi),
        ranges_cover(bs, rb, rlo, rhi),
        at == rhi,
        part_ok(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at),
    ensures
        chunks_exact(db, env, pv, ms, jset.update(y, true), nbs, sl.update(y, ns as usize), ns + 1),
{
    let j2 = jset.update(y, true);
    let nsl = sl.update(y, ns as usize);
    assert forall|k: int| 0 <= k < j2.len() && #[trigger] j2[k] implies (nsl[k] as int) < ns + 1 by {
        if k != y { assert(jset[k]); }
    }
    assert forall|B: int, R: int| bpos(nbs, B, R) implies good(db, env, pv, ms, j2, #[trigger] btup(nbs[B], nsl, j2, R)) by {
        assert(pnew(db, env, pv, ms, jset, y, bs, sl, ns, nbs, ori, os, rb, rlo, at, B, R));
    }
    assert forall|t2: Seq<u32>| #[trigger] good(db, env, pv, ms, j2, t2) implies
        exists|B: int, R: int| bpos(nbs, B, R) && btup(nbs[B], nsl, j2, R) == t2 by {
        lemma_restrict_good(db, env, pv, ms, jset, y, t2);
        let t = t2.update(y, NULL_ID);
        let (b, r) = choose|b: int, r: int| bpos(bs, b, r) && btup(bs[b], sl, jset, r) == t;
        assert(bpos(bs, b, r));
        let i = choose|i: int| 0 <= i < rb.len() && rb[i] == b && rlo[i] <= r < rhi[i];
        assert(btup(bs[rb[i] as int], sl, jset, r).update(y, t2[y]) == t2);
        assert(good(db, env, pv, ms, j2, btup(bs[rb[i] as int], sl, jset, r).update(y, t2[y])));
    }
}


// ------------------------------------------------------------------------------------------- the step

/// Bucket positions whose deferred-filter column a probe loads ahead at a time.
pub const TOUCH_RUN: usize = 32;

/// Largest buffer of one task (entries per slot).
pub const CCAP_MAX: usize = 0x0100_0000;

/// A buffer capacity for `rows` tuples at `rate / 16` pairs each (with a quarter of slack).
pub fn ccap(rows: usize, rate: u64) -> (c: usize)
    ensures 1 <= c <= CCAP_MAX,
{
    let per: u64 = rate.saturating_add(rate / 4).saturating_add(2);
    let est: u64 = (rows as u64).saturating_mul(per) / 16;
    let est: u64 = est.saturating_add(256);
    if est > CCAP_MAX as u64 { CCAP_MAX } else { est as usize }
}

/// Pairs per tuple (x16) of the tuples `lo .. hi` of `b`, from at most 16 strided samples (buffer sizing only).
pub fn sample_rate(p: &CP, b: &Blk, lo: usize, hi: usize) -> (r: u64)
    requires cp_wf(*p), cp_blk(*p, *b), lo <= hi <= bcnt(*b),
{
    if hi <= lo {
        return 16;
    }
    let rows = hi - lo;
    let ns: usize = if rows < 16 { rows } else { 16 };
    let step: usize = rows / ns;
    let mut sum: u64 = 0;
    let mut j: usize = 0;
    let mut r: usize = lo;
    while j < ns && r < hi
        invariant cp_wf(*p), cp_blk(*p, *b), hi <= bcnt(*b), j <= ns, ns <= 16, sum <= j as u64 * 0x1_0000_0000,
        decreases ns - j,
    {
        let c = match p {
            CP::X(x) => cx_count(x, b, r),
            CP::I(i) => ci_count(i, b, r),
        };
        let c = if c > 0xffff_ffff { 0xffff_ffffu64 } else { c };
        sum = sum + c;
        j = j + 1;
        if hi - r <= step {
            break;
        }
        r = r + step;
    }
    if j == 0 { 16 } else { sum.saturating_mul(16) / (j as u64) }
}

/// Runs the tasks one after the other on the calling thread.
fn run_c_seq(tasks: Vec<CTask>) -> (outs: Vec<<CTask as WorkerTask>::Output>)
    requires forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].pre(),
    ensures
        outs@.len() == tasks@.len(),
        forall|i: int| 0 <= i < tasks@.len() ==> #[trigger] tasks@[i].post(outs@[i]),
{
    let ghost orig = tasks@;
    let n = tasks.len();
    let mut tasks = tasks;
    let mut outs: Vec<<CTask as WorkerTask>::Output> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == orig.len(),
            i <= n,
            tasks@ == orig.subrange(i as int, n as int),
            outs@.len() == i,
            forall|j: int| 0 <= j < n ==> #[trigger] orig[j].pre(),
            forall|j: int| 0 <= j < i ==> #[trigger] orig[j].post(outs@[j]),
        decreases n - i,
    {
        let t = tasks.remove(0);
        proof { assert(t == orig[i as int]); }
        let o = t.run();
        outs.push(o);
        proof { assert(tasks@ =~= orig.subrange(i + 1, n as int)); }
        i = i + 1;
    }
    outs
}

pub fn build_cxp<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>, Ghost(dates): Ghost<Seq<bool>>,
    sl: &Vec<usize>, ns: usize, xk: usize, ix: KIx, len: usize, all: bool, flags: Vec<bool>, kern: Option<Kern>,
    skip: Vec<bool>, part: Vec<usize>, rx: bool, rin: usize, rslot: usize, rxlen: usize, rtab: Vec<bool>, Ghost(rl): Ghost<Seq<usize>>,
    uw: usize)
    -> (p: CXP)
    requires
        uw > 0 ==> kix_unif(ix, uw as int),
        kcols_int(pcs@, bcs@),
        cstep_ok(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates),
        skip@.len() == ks@.len(),
        part@.len() == ks@.len(),
        forall|k: int| 0 <= k < ks@.len() && skip@[k] ==> (#[trigger] part@[k]) < ks@.len() && !skip@[part@[k] as int]
            && skip_ok(pv, ms, jset, ks@, k, part@[k] as int),
        resid_ok(ms, env.inputs@.len(), jset, y as int, ks@, rl),
        !rx ==> rl.len() == 0,
        rx ==> rt_facts(db, env, pv, ms, jset, y as int, rin, rxlen, rtab@, rl) && rslot == sl@[rin as int],
        sl_ok(sl@, jset, ns as int),
        xk < ks@.len(),
        len == input_len(db, &env.inputs@[y as int]),
        0 < len,
        xcol_ok(ix, bcs@[xk as int], len as int),
        !all && kern is None ==> flags@.len() == len,
        kern matches Some(k) ==> kern_wf(k, len as nat) && !has_like(k),
    ensures
        cxp_wf(p),
        p.ns == ns,
        p.len == len,
        p.all == all,
        p.flags@ == flags@,
        p.kern == kern,
        p.nk == ks@.len(),
        p.pcols@ == pcs@,
        p.bcols@ == bcs@,
        forall|k: int| 0 <= k < ks@.len() ==> #[trigger] p.ksl@[k] == sl@[ks@[k].x as int],
        p.skip@ == skip@,
        p.part@ == part@,
        p.rx == rx && p.rin == rin && p.rslot == rslot && p.rxlen == rxlen && p.rtab@ == rtab@ && p.rl@ == rl,
        forall|k: int| 0 <= k < ks@.len() && p.skip@[k] ==> #[trigger] skip_ok(pv, ms, jset, ks@, k, p.part@[k] as int),
        resid_ok(ms, env.inputs@.len(), jset, y as int, ks@, p.rl@),
        !p.rx ==> p.rl@.len() == 0,
        p.rx ==> rt_link(db, env, pv, ms, jset, y as int, p, sl@),
{
    let nk = ks.len();
    let n = env.inputs.len();
    proof { lemma_input_len_bound(db, env, y as int); }
    let ghost st = single_tuple(n as nat, y as int, 0);
    proof {
        assert(shaped(db, env.inputs@, unit_set(n as nat, y as int), st));
        lemma_shaped_ok(db, env.inputs@, unit_set(n as nat, y as int), st);
        assert(st[y as int] == 0);
    }
    let mut pcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut plens: Vec<usize> = Vec::with_capacity(nk);
    let mut ksl: Vec<usize> = Vec::with_capacity(nk);
    let mut bcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            pcs@.len() == nk,
            bcs@.len() == nk,
            cstep_ok(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates),
            sl_ok(sl@, jset, ns as int),
            k <= nk,
            pcols@ == pcs@.subrange(0, k as int),
            bcols@ == bcs@.subrange(0, k as int),
            plens@.len() == k,
            ksl@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] plens@[k2] as int == kcol_len(pcs@[k2]),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] ksl@[k2] == sl@[ks@[k2].x as int] && ksl@[k2] < ns,
        decreases nk - k,
    {
        let pc = pcs[k];
        pcols.push(pc);
        plens.push(kcol_len_exec(&pc));
        proof {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k as int].h as int, ks@[k as int].pp as int, ks@[k as int].bp as int,
                ks@[k as int].x as int));
            assert(jset[ks@[k as int].x as int]);
        }
        ksl.push(sl[ks[k].x]);
        bcols.push(bcs[k]);
        proof {
            assert(pcols@ =~= pcs@.subrange(0, k + 1));
            assert(bcols@ =~= bcs@.subrange(0, k + 1));
        }
        k = k + 1;
    }
    proof {
        assert(pcols@ =~= pcs@);
        assert(bcols@ =~= bcs@);
    }
    let ghost rtg = rtab@;
    let mut tk: usize = 0;
    while tk < nk && (tk == xk || skip[tk])
        invariant
            tk <= nk,
            nk == skip@.len(),
            forall|k: int| 0 <= k < tk && k != xk ==> #[trigger] skip@[k],
        decreases nk - tk,
    {
        tk = tk + 1;
    }
    let mut tko = false;
    if tk < nk {
        tko = true;
        let mut k2: usize = tk + 1;
        while k2 < nk
            invariant
                tk < k2 <= nk,
                nk == skip@.len(),
                tko ==> forall|k: int| tk < k < k2 && k != xk ==> #[trigger] skip@[k],
            decreases nk - k2,
        {
            if k2 != xk && !skip[k2] {
                tko = false;
            }
            k2 = k2 + 1;
        }
    }
    let p = CXP { nk, xk, len, ix, pcols, plens, ksl, bcols, all, flags, kern, ns, skip, part, rx, rin, rslot, rxlen, rtab,
        rl: Ghost(rl), uw, tk, tko };
    proof {
        if rx {
            assert(jset[rin as int]);
            assert(sl@[rin as int] < ns);
            assert forall|i: int, j: int| 0 <= i < p.rxlen && 0 <= j < p.len implies #[trigger] rcell(p, i, j)
                == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), p.rin as int, i, y as int, j)) by {
                assert(rcell(p, i, j) == rtg[i * (len as int) + j]);
            }
            assert(rt_link(db, env, pv, ms, jset, y as int, p, sl@));
        }
        assert forall|k: int| 0 <= k < nk && p.skip@[k] implies (#[trigger] p.part@[k]) < p.nk && !p.skip@[p.part@[k] as int]
            && p.bcols@[k] == p.bcols@[p.part@[k] as int] by {
            let q = p.part@[k] as int;
            assert(skip_ok(pv, ms, jset, ks@, k, q));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            assert(tkey_ok(env, ks@[q], pcs@[q], bcs@[q], dates[q]));
        }
        assert forall|k: int| 0 <= k < nk implies #[trigger] kcol_len(p.bcols@[k]) == p.len by {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k].h as int, ks@[k].pp as int, ks@[k].bp as int, ks@[k].x as int));
            assert(tkey_ok(env, ks@[k], pcs@[k], bcs@[k], dates[k]));
            lemma_tpos_val(db, env, st, ks@[k].bp as int, bcs@[k], dates[k]);
        }
        assert forall|k: int| 0 <= k < nk implies #[trigger] p.ksl@[k] < p.ns by {}
    }
    p
}

/// The hash probe state of a step over blocks adding `y` with integer keys `ks`: the table of the candidates `cy`
/// of `y` (`None`: too many candidates).
pub fn build_cip<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, y: usize, cy: Vec<u32>, ks: &Vec<JKey>, pcs: &Vec<KCol>, bcs: &Vec<KCol>,
    Ghost(dates): Ghost<Seq<bool>>, sl: &Vec<usize>, ns: usize, rx: bool, rin: usize, rxlen: usize, tab: &Vec<bool>,
    Ghost(rl): Ghost<Seq<usize>>, workers: usize, dispatch: &mut Dispatch) -> (r: Option<CIP>)
    requires
        1 <= workers <= MAX_WORKERS,
        cstep_ok(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates),
        sl_ok(sl@, jset, ns as int),
        cands_ok(db, env, pv, ms, y as int, cy@),
        resid_ok(ms, env.inputs@.len(), jset, y as int, ks@, rl),
        !rx ==> rl.len() == 0,
        rx ==> rt_facts(db, env, pv, ms, jset, y as int, rin, rxlen, tab@, rl),
    ensures
        r matches Some(p) ==> cip_wf(p) && p.ns == ns && ci_link(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates, p, sl@),
{
    let nk = ks.len();
    let m = cy.len();
    proof { lemma_input_len_bound(db, env, y as int); }
    if m >= 0xffff_fff0 {
        return None;
    }
    // The build keys and their buckets (`parallel_build_keys`: on worker tasks for many candidates).
    let bmask = mask_for(m);
    let (bkeys, bk) = crate::agent::joins::parallel_build_keys::cip_keys(env, Ghost(db), Ghost(pv), Ghost(ms), Ghost(jset), y, &cy, ks, pcs, bcs,
        Ghost(dates), bmask, workers, dispatch);
    let ghost bkv = bk@;
    let bka: Arc<Vec<u32>> = Arc::new(bk);
    let (head, next) = crate::agent::joins::parallel_hash_table::build_table_par(&bka, bmask, workers, dispatch);
    let mut pcols: Vec<KCol> = Vec::with_capacity(nk);
    let mut plens: Vec<usize> = Vec::with_capacity(nk);
    let mut ksl: Vec<usize> = Vec::with_capacity(nk);
    let mut k: usize = 0;
    while k < nk
        invariant
            nk == ks@.len(),
            pcs@.len() == nk,
            cstep_ok(db, env, pv, ms, jset, y as int, ks@, pcs@, bcs@, dates),
            sl_ok(sl@, jset, ns as int),
            k <= nk,
            pcols@ == pcs@.subrange(0, k as int),
            plens@.len() == k,
            ksl@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> #[trigger] plens@[k2] as int == kcol_len(pcs@[k2]),
            forall|k2: int| 0 <= k2 < k ==> #[trigger] ksl@[k2] == sl@[ks@[k2].x as int] && ksl@[k2] < ns,
        decreases nk - k,
    {
        let pc = pcs[k];
        pcols.push(pc);
        plens.push(kcol_len_exec(&pc));
        proof {
            assert(hash_conj(env, pv, ms, jset, y as int, ks@[k as int].h as int, ks@[k as int].pp as int, ks@[k as int].bp as int,
                ks@[k as int].x as int));
            assert(jset[ks@[k as int].x as int]);
        }
        ksl.push(sl[ks[k].x]);
        proof { assert(pcols@ =~= pcs@.subrange(0, k + 1)); }
        k = k + 1;
    }
    proof { assert(pcols@ =~= pcs@); }
    let ghost cyg = cy@;
    // The residual table over the build entries.
    let ylen = input_len_exec(env, y, Ghost(db));
    let mut rtab: Vec<bool> = Vec::new();
    let mut rslot: usize = 0;
    if rx {
        proof {
            lemma_cands_lt(db, env, pv, ms, y as int, cy@);
            assert(jset[rin as int]);
        }
        rslot = sl[rin];
        if rxlen > 0 && m > 0x1000_0000 / rxlen {
            return None;
        }
        proof {
            if rxlen > 0 {
                assert(rxlen * m <= 0x1000_0000) by (nonlinear_arith) requires m <= 0x1000_0000usize / rxlen, rxlen > 0;
            }
        }
        rtab = Vec::with_capacity(rxlen * m);
        let mut i: usize = 0;
        while i < rxlen
            invariant
                rx,
                rt_facts(db, env, pv, ms, jset, y as int, rin, rxlen, tab@, rl),
                ylen == input_len(db, &env.inputs@[y as int]),
                m == cy@.len(),
                rxlen * m <= 0x1000_0000,
                forall|e: int| 0 <= e < m ==> (#[trigger] cy@[e] as int) < ylen,
                i <= rxlen,
                rtab@.len() == i * m,
                forall|i2: int, e2: int| 0 <= i2 < i && 0 <= e2 < m ==> #[trigger] rtab@[i2 * m + e2]
                    == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i2, y as int, cy@[e2] as int)),
            decreases rxlen - i,
        {
            let mut e: usize = 0;
            while e < m
                invariant
                    rx,
                    rt_facts(db, env, pv, ms, jset, y as int, rin, rxlen, tab@, rl),
                    ylen == input_len(db, &env.inputs@[y as int]),
                    m == cy@.len(),
                    rxlen * m <= 0x1000_0000,
                    forall|e: int| 0 <= e < m ==> (#[trigger] cy@[e] as int) < ylen,
                    i < rxlen,
                    e <= m,
                    rtab@.len() == i * m + e,
                    forall|i2: int, e2: int| 0 <= i2 < i && 0 <= e2 < m ==> #[trigger] rtab@[i2 * m + e2]
                        == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i2, y as int, cy@[e2] as int)),
                    forall|e2: int| 0 <= e2 < e ==> #[trigger] rtab@[i * m + e2]
                        == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i as int, y as int, cy@[e2] as int)),
                decreases m - e,
            {
                let id = cy[e] as usize;
                proof {
                    lemma_cell_lt(i as int, id as int, rxlen as int, ylen as int);
                    lemma_cell_lt(i as int, e as int, rxlen as int, m as int);
                    assert(tab@.len() == rxlen * ylen);
                    assert(tab@[i * ylen + id] == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i as int, y as int, id as int)));
                }
                let tl = tab.len();
                proof { assert((i as int) * (ylen as int) + (id as int) < tl as int); }
                let c = i * ylen + id;
                let v = tab[c];
                let ghost r0 = rtab@;
                rtab.push(v);
                proof {
                    assert forall|i2: int, e2: int| 0 <= i2 < i && 0 <= e2 < m implies #[trigger] rtab@[i2 * m + e2]
                        == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i2, y as int, cy@[e2] as int)) by {
                        lemma_cell_lt(i2, e2, i as int, m as int);
                        assert(rtab@[i2 * m + e2] == r0[i2 * m + e2]);
                    }
                    assert forall|e2: int| 0 <= e2 < e + 1 implies #[trigger] rtab@[i * m + e2]
                        == resid_true(db, env, pv, rl, pair_tup(env.inputs@.len(), rin as int, i as int, y as int, cy@[e2] as int)) by {
                        if e2 < e {
                            assert(rtab@[i * m + e2] == r0[i * m + e2]);
                        }
                    }
                }
                e = e + 1;
            }
            proof {
                assert(i * m + m == (i + 1) * m) by (nonlinear_arith);
            }
            i = i + 1;
        }
    }
    let p = CIP { nk, m, bmask, head, next, bkeys, pcols, plens, ksl, bid: cy, ns, rx, rin, rslot, rxlen, rtab, rl: Ghost(rl) };
    proof {
        assert(cibk(p) =~= bkv) by {
            assert forall|i: int| 0 <= i < m implies cibk(p)[i] == bkv[i] by {
                assert(cikv(p, i) =~= Seq::new(p.bkeys@.len() as nat, |k: int| p.bkeys@[k]@[i]));
            }
        }
        assert(p.bid@ == cyg);
        if rx {
            assert forall|i: int, e: int| 0 <= i < p.rxlen && 0 <= e < p.m implies #[trigger] cicell(p, i, e)
                == resid_true(db, env, pv, p.rl@, pair_tup(env.inputs@.len(), p.rin as int, i, y as int, p.bid@[e] as int)) by {
                lemma_cell_lt(i, e, rxlen as int, m as int);
                assert(cicell(p, i, e) == p.rtab@[i * m + e]);
            }
            assert(cirt_link(db, env, pv, ms, jset, y as int, p, sl@));
        }
    }
    Some(p)
}

/// A step over blocks (index or hash probe `p`): the new blocks (`None`: a failed worker join or a range still unfinished after 64
/// rounds).
pub fn c_step<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    Ghost(jset): Ghost<Seq<bool>>, Ghost(ks): Ghost<Seq<JKey>>, Ghost(pcs): Ghost<Seq<KCol>>, Ghost(bcs): Ghost<Seq<KCol>>,
    Ghost(dates): Ghost<Seq<bool>>, y: usize, bs: &Vec<Arc<Blk>>, sl: &Vec<usize>, ns: usize, p: CP, workers: usize,
    dispatch: &mut Dispatch) -> (res: Option<Vec<Arc<Blk>>>)
    requires
        1 <= workers <= MAX_WORKERS,
        cstep_ok(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates),
        cp_link(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates, p, sl@),
        cp_wf(p),
        cp_ns(p) == ns,
        ns < 64,
        chunks_exact(db, env, pv, ms, jset, bsv(bs@), sl@, ns as int),
    ensures
        res matches Some(nbs) ==> chunks_exact(db, env, pv, ms, jset.update(y as int, true), bsv(nbs@), sl@.update(y as int, ns), ns + 1),
{
    let ghost bv = bsv(bs@);
    let ghost pg = p;
    proof {
        assert forall|bi: int| 0 <= bi < bv.len() implies #[trigger] cp_blk(pg, bv[bi]) by {
            lemma_cp_blk(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates, pg, sl@, ns as int, bv, bi);
        }
    }
    // Ranges of about `total / workers` tuples (at least 4096).
    let nb = bs.len();
    let mut total: u64 = 0;
    let mut b: usize = 0;
    while b < nb
        invariant nb == bs@.len(), b <= nb,
        decreases nb - b,
    {
        total = total.saturating_add(blk_cnt(&*bs[b]) as u64);
        b = b + 1;
    }
    let parts: usize = if total / 4096 < workers as u64 { (total / 4096) as usize + 1 } else { workers };
    let (rb, rlo, rhi) = plan_ranges(bs, parts, total);
    let nr = rb.len();
    let pa: Arc<CP> = Arc::new(p);
    let pr: &CP = &*pa;
    // Per range: the sampled pairs per tuple (x16) and the processed prefix.
    let mut rate: Vec<u64> = Vec::with_capacity(nr);
    let mut at: Vec<usize> = Vec::with_capacity(nr);
    let mut i: usize = 0;
    while i < nr
        invariant
            nr == rb@.len(),
            ranges_ok(bv, rb@, rlo@, rhi@),
            bv == bsv(bs@),
            *pr == pg,
            cp_wf(pg),
            forall|bi: int| 0 <= bi < bv.len() ==> #[trigger] cp_blk(pg, bv[bi]),
            i <= nr,
            rate@.len() == i,
            at@ == rlo@.subrange(0, i as int),
        decreases nr - i,
    {
        proof {
            assert((rb@[i as int] as int) < bv.len());
            assert(bv[rb@[i as int] as int] == *bs@[rb@[i as int] as int]);
        }
        rate.push(sample_rate(pr, &*bs[rb[i]], rlo[i], rhi[i]));
        at.push(rlo[i]);
        proof { assert(at@ =~= rlo@.subrange(0, i + 1)); }
        i = i + 1;
    }
    proof {
        assert(at@ =~= rlo@);
        assert forall|i2: int| 0 <= i2 < nr implies rlo@[i2] <= #[trigger] at@[i2] <= rhi@[i2] by {
            assert((rb@[i2] as int) < bv.len());
        }
    }
    let mut nbs: Vec<Arc<Blk>> = Vec::new();
    let ghost mut ori: Seq<int> = Seq::empty();
    let ghost mut os: Seq<Seq<usize>> = Seq::empty();
    proof {
        assert(bsv(nbs@) =~= Seq::<Blk>::empty());
    }
    let mut round: usize = 0;
    let mut done = false;
    while round < 64 && !done
        invariant
            1 <= workers <= MAX_WORKERS,
            cstep_ok(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates),
            cp_link(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates, pg, sl@),
            cp_wf(pg),
            cp_ns(pg) == ns,
            ns < 64,
            chunks_exact(db, env, pv, ms, jset, bv, sl@, ns as int),
            nr == rb@.len(),
            ranges_ok(bv, rb@, rlo@, rhi@),
            ranges_cover(bv, rb@, rlo@, rhi@),
            bv == bsv(bs@),
            *pa == pg,
            forall|bi: int| 0 <= bi < bv.len() ==> #[trigger] cp_blk(pg, bv[bi]),
            rate@.len() == nr,
            at@.len() == nr,
            forall|i2: int| 0 <= i2 < nr ==> rlo@[i2] <= #[trigger] at@[i2] <= rhi@[i2],
            done ==> at@ == rhi@,
            part_ok(db, env, pv, ms, jset, y as int, bv, sl@, ns as int, bsv(nbs@), ori, os, rb@, rlo@, at@),
        decreases 64 - round,
    {
        // One task per unfinished range, at most `workers`.
        let mut tasks: Vec<CTask> = Vec::new();
        let mut tix: Vec<usize> = Vec::new();
        let mut tcap: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        while i < nr
            invariant
                1 <= workers <= MAX_WORKERS,
                cp_wf(pg),
                cp_ns(pg) == ns,
                ns < 64,
                nr == rb@.len(),
                ranges_ok(bv, rb@, rlo@, rhi@),
                bv == bsv(bs@),
                *pa == pg,
                forall|bi: int| 0 <= bi < bv.len() ==> #[trigger] cp_blk(pg, bv[bi]),
                rate@.len() == nr,
                at@.len() == nr,
                forall|i2: int| 0 <= i2 < nr ==> rlo@[i2] <= #[trigger] at@[i2] <= rhi@[i2],
                i <= nr,
                tasks@.len() == tix@.len(),
                tasks@.len() == tcap@.len(),
                tasks@.len() <= workers,
                tasks@.len() == 0 ==> forall|i2: int| 0 <= i2 < i ==> #[trigger] at@[i2] >= rhi@[i2],
                forall|t1: int, t2: int| 0 <= t1 < t2 < tix@.len() ==> #[trigger] tix@[t1] < #[trigger] tix@[t2],
                forall|t: int| 0 <= t < tasks@.len() ==> {
                    &&& (#[trigger] tasks@[t]).pre()
                    &&& tix@[t] < i
                    &&& *tasks@[t].p == pg
                    &&& *tasks@[t].b == bv[rb@[tix@[t] as int] as int]
                    &&& tasks@[t].lo == at@[tix@[t] as int]
                    &&& tasks@[t].hi == rhi@[tix@[t] as int]
                    &&& tasks@[t].cap == tcap@[t]
                },
            decreases nr - i,
        {
            if at[i] < rhi[i] && tasks.len() < workers {
                let cap = ccap(rhi[i] - at[i], rate[i]);
                // Buffers of at least `FRESH_TUPLE_LIST_ENTRIES` entries come zeroed from the system (pages faulted in by the task),
                // not cleared on the calling thread.
                let minc = FRESH_TUPLE_LIST_ENTRIES / (ns + 1) + 1;
                let cap = if cap < minc { minc } else { cap };
                proof {
                    assert((ns + 1) * cap <= 64 * CCAP_MAX) by (nonlinear_arith) requires ns + 1 <= 64, cap <= CCAP_MAX;
                }
                let olen = (ns + 1) * cap;
                let out: Vec<u32> = vec![0u32; olen];
                proof {
                    assert((rb@[i as int] as int) < bv.len());
                    assert(bv[rb@[i as int] as int] == *bs@[rb@[i as int] as int]);
                    assert(rhi@[i as int] as int <= bcnt(bv[rb@[i as int] as int]));
                }
                let sc: Vec<usize> = vec![0usize; SC_LEN];
                let task = CTask { p: pa.clone(), b: bs[rb[i]].clone(), lo: at[i], hi: rhi[i], cap, out, sc };
                proof {
                    assert(cp_blk(pg, bv[rb@[i as int] as int]));
                    assert(task.pre());
                }
                let ghost t0 = tasks@;
                let ghost x0 = tix@;
                let ghost c0 = tcap@;
                tasks.push(task);
                tix.push(i);
                tcap.push(cap);
                proof {
                    assert forall|t: int| 0 <= t < tasks@.len() implies {
                        &&& (#[trigger] tasks@[t]).pre()
                        &&& tix@[t] < i + 1
                        &&& *tasks@[t].p == pg
                        &&& *tasks@[t].b == bv[rb@[tix@[t] as int] as int]
                        &&& tasks@[t].lo == at@[tix@[t] as int]
                        &&& tasks@[t].hi == rhi@[tix@[t] as int]
                        &&& tasks@[t].cap == tcap@[t]
                    } by {
                        if t < t0.len() { assert(tasks@[t] == t0[t] && tix@[t] == x0[t] && tcap@[t] == c0[t]); }
                    }
                    assert forall|t1: int, t2: int| 0 <= t1 < t2 < tix@.len() implies #[trigger] tix@[t1] < #[trigger] tix@[t2] by {
                        assert(tix@[t1] == x0[t1]);
                        if t2 < x0.len() {
                            assert(tix@[t2] == x0[t2]);
                        } else {
                            assert(t0[t1].pre());
                            assert(x0[t1] < i);
                        }
                    }
                }
            }
            i = i + 1;
        }
        if tasks.len() == 0 {
            proof {
                assert forall|i2: int| 0 <= i2 < nr implies at@[i2] == rhi@[i2] by {
                    assert(at@[i2] >= rhi@[i2]);
                }
                assert(at@ =~= rhi@);
            }
            done = true;
        } else {
            let nt = tasks.len();
            let ghost tg = tasks@;
            let outs = if nt == 1 || workers == 1 {
                run_c_seq(tasks)
            } else {
                match fork_join(dispatch, tasks) {
                    Ok(o) => o,
                    Err(_) => { return None; },
                }
            };
            let ghost ov = outs@;
            let mut outs = outs;
            let mut t: usize = 0;
            while t < nt
                invariant
                    cstep_ok(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates),
                    cp_link(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates, pg, sl@),
                    cp_wf(pg),
                    cp_ns(pg) == ns,
                    ns < 64,
                    chunks_exact(db, env, pv, ms, jset, bv, sl@, ns as int),
                    nr == rb@.len(),
                    ranges_ok(bv, rb@, rlo@, rhi@),
                    bv == bsv(bs@),
                    rate@.len() == nr,
                    at@.len() == nr,
                    forall|i2: int| 0 <= i2 < nr ==> rlo@[i2] <= #[trigger] at@[i2] <= rhi@[i2],
                    part_ok(db, env, pv, ms, jset, y as int, bv, sl@, ns as int, bsv(nbs@), ori, os, rb@, rlo@, at@),
                    nt == tg.len(),
                    nt == ov.len(),
                    nt == tix@.len(),
                    nt == tcap@.len(),
                    t <= nt,
                    outs@ == ov.subrange(t as int, nt as int),
                    forall|t1: int, t2: int| 0 <= t1 < t2 < tix@.len() ==> #[trigger] tix@[t1] < #[trigger] tix@[t2],
                    forall|t2: int| 0 <= t2 < nt ==> #[trigger] tg[t2].post(ov[t2]),
                    forall|t2: int| 0 <= t2 < nt ==> {
                        &&& (tix@[t2] as int) < nr
                        &&& *(#[trigger] tg[t2]).p == pg
                        &&& *tg[t2].b == bv[rb@[tix@[t2] as int] as int]
                        &&& tg[t2].hi == rhi@[tix@[t2] as int]
                        &&& tg[t2].cap == tcap@[t2]
                        &&& (t2 >= t ==> tg[t2].lo == at@[tix@[t2] as int])
                    },
                decreases nt - t,
            {
                let o = outs.remove(0);
                proof {
                    assert(o == ov[t as int]);
                    assert(outs@ =~= ov.subrange(t + 1, nt as int));
                }
                let (data, used, stop, gs, gw, gc) = o;
                let i0 = tix[t];
                let cap = tcap[t];
                proof {
                    assert(tg[t as int].post(ov[t as int]));
                    assert(*tg[t as int].p == pg);
                    assert(tg[t as int].lo == at@[i0 as int]);
                }
                let nbk = Blk::S { data, stride: cap, cnt: used };
                proof {
                    assert((rb@[i0 as int] as int) < bv.len());
                    lemma_cp_pairs(db, env, pv, ms, jset, y as int, ks, pcs, bcs, dates, pg, sl@, ns as int, bv,
                        rb@[i0 as int] as int, at@[i0 as int] as int, stop as int, gs@, gw@, gc@);
                    lemma_part_fold(db, env, pv, ms, jset, y as int, bv, sl@, ns as int, bsv(nbs@), ori, os,
                        rb@, rlo@, rhi@, at@, i0 as int, stop, nbk, gs@, gw@);
                }
                let ghost nb0 = bsv(nbs@);
                nbs.push(Arc::new(nbk));
                proof {
                    assert(bsv(nbs@) =~= nb0.push(nbk));
                    ori = ori.push(i0 as int);
                    os = os.push(gs@);
                }
                if stop < rhi[i0] {
                    let seen = stop - at[i0];
                    let r0 = rate[i0];
                    let obs: u64 = if seen > 0 { (used as u64).saturating_mul(16) / (seen as u64) } else { r0.saturating_mul(4) };
                    let a = obs.saturating_mul(2);
                    let c = r0.saturating_mul(2);
                    rate.set(i0, (if a > c { a } else { c }).saturating_add(16));
                }
                let ghost at0 = at@;
                at.set(i0, stop);
                proof {
                    assert forall|t2: int| 0 <= t2 < nt implies {
                        &&& (tix@[t2] as int) < nr
                        &&& *(#[trigger] tg[t2]).p == pg
                        &&& *tg[t2].b == bv[rb@[tix@[t2] as int] as int]
                        &&& tg[t2].hi == rhi@[tix@[t2] as int]
                        &&& tg[t2].cap == tcap@[t2]
                        &&& (t2 >= t + 1 ==> tg[t2].lo == at@[tix@[t2] as int])
                    } by {
                        if t2 >= t + 1 {
                            assert(tix@[t as int] < tix@[t2]);
                            assert(at@[tix@[t2] as int] == at0[tix@[t2] as int]);
                        }
                    }
                    assert forall|i2: int| 0 <= i2 < nr implies rlo@[i2] <= #[trigger] at@[i2] <= rhi@[i2] by {
                        if i2 != i0 as int { assert(at@[i2] == at0[i2]); }
                    }
                }
                t = t + 1;
            }
        }
        round = round + 1;
    }
    if !done {
        return None;
    }
    proof {
        lemma_part_done(db, env, pv, ms, jset, y as int, bv, sl@, ns as int, bsv(nbs@), ori, os, rb@, rlo@, rhi@, at@);
    }
    Some(nbs)
}


// ------------------------------------------------------------------------------------------- flat lists and blocks

/// A flat list as one block: its columns are moved (not copied) into a `C` block, input `k` of `jset` is slot
/// `sl[k]`.
pub fn chunks_from_list<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, ids: Vec<Vec<u32>>, cnt: usize) -> (res: (Vec<Arc<Blk>>, Vec<usize>, usize))
    requires
        list_exact(db, env, pv, ms, jset@, ids@, cnt as nat),
    ensures
        chunks_exact(db, env, pv, ms, jset@, bsv(res.0@), res.1@, res.2 as int),
        res.2 <= jset@.len(),
{
    let n = jset.len();
    let ghost ig = ids@;
    let mut ids = ids;
    let mut cols: Vec<Vec<u32>> = Vec::new();
    let mut sl: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            ig.len() == n,
            list_exact(db, env, pv, ms, jset@, ig, cnt as nat),
            ids@.len() == n,
            k <= n,
            forall|k2: int| k <= k2 < n ==> #[trigger] ids@[k2] == ig[k2],
            sl@.len() == k,
            cols@.len() <= k,
            forall|j: int| 0 <= j < cols@.len() ==> (#[trigger] cols@[j])@.len() == cnt,
            forall|k2: int| 0 <= k2 < k && #[trigger] jset@[k2] ==> (sl@[k2] as int) < cols@.len() && cols@[sl@[k2] as int]@ == ig[k2]@,
        decreases n - k,
    {
        if jset[k] {
            let mut c: Vec<u32> = Vec::new();
            let ghost i0 = ids@;
            ids.set_and_swap(k, &mut c);
            proof {
                assert(c@ == ig[k as int]@);
                assert forall|k2: int| k + 1 <= k2 < n implies #[trigger] ids@[k2] == ig[k2] by {
                    assert(ids@[k2] == i0[k2]);
                }
            }
            let ghost c0 = cols@;
            sl.push(cols.len());
            cols.push(c);
            proof {
                assert forall|j: int| 0 <= j < cols@.len() implies (#[trigger] cols@[j])@.len() == cnt by {
                    if j < c0.len() { assert(cols@[j] == c0[j]); }
                }
                assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] jset@[k2] implies (sl@[k2] as int) < cols@.len()
                    && cols@[sl@[k2] as int]@ == ig[k2]@ by {
                    if k2 < k { assert(cols@[sl@[k2] as int] == c0[sl@[k2] as int]); }
                }
            }
        } else {
            sl.push(0);
            proof {
                assert forall|k2: int| k + 1 <= k2 < n implies #[trigger] ids@[k2] == ig[k2] by {}
            }
        }
        k = k + 1;
    }
    let ns = cols.len();
    let b = Blk::C { cols, cnt };
    let mut bs: Vec<Arc<Blk>> = Vec::new();
    bs.push(Arc::new(b));
    proof {
        let bv = bsv(bs@);
        assert(bv.len() == 1 && bv[0] == b);
        assert(blk_wf(b, ns as int));
        assert forall|r: int| 0 <= r < cnt implies #[trigger] btup(b, sl@, jset@, r) == ltup(ig, jset@, r) by {
            assert(btup(b, sl@, jset@, r) =~= ltup(ig, jset@, r));
        }
        assert forall|b2: int| 0 <= b2 < bv.len() implies #[trigger] blk_wf(bv[b2], ns as int) by {}
        assert forall|b2: int, r: int| bpos(bv, b2, r) implies good(db, env, pv, ms, jset@, #[trigger] btup(bv[b2], sl@, jset@, r)) by {
            assert(btup(b, sl@, jset@, r) == ltup(ig, jset@, r));
        }
        assert forall|b1: int, r1: int, b2: int, r2: int| bpos(bv, b1, r1) && bpos(bv, b2, r2) && (b1 != b2 || r1 != r2) implies
            #[trigger] btup(bv[b1], sl@, jset@, r1) != #[trigger] btup(bv[b2], sl@, jset@, r2) by {
            assert(btup(b, sl@, jset@, r1) == ltup(ig, jset@, r1));
            assert(btup(b, sl@, jset@, r2) == ltup(ig, jset@, r2));
        }
        assert forall|t: Seq<u32>| #[trigger] good(db, env, pv, ms, jset@, t) implies
            exists|b2: int, r: int| bpos(bv, b2, r) && btup(bv[b2], sl@, jset@, r) == t by {
            let r = choose|r: int| 0 <= r < cnt && ltup(ig, jset@, r) == t;
            assert(btup(b, sl@, jset@, r) == ltup(ig, jset@, r));
            assert(bpos(bv, 0, r));
        }
    }
    (bs, sl, ns)
}

pub open spec fn offs_ok(bs: Seq<Blk>, offs: Seq<usize>) -> bool {
    &&& offs.len() == bs.len() + 1
    &&& offs[0] == 0
    &&& forall|B: int| 0 <= B < bs.len() ==> #[trigger] offs[B + 1] as int == offs[B] + bcnt(bs[B])
    &&& forall|B1: int, B2: int| 0 <= B1 <= B2 <= bs.len() ==> #[trigger] offs[B1] <= #[trigger] offs[B2]
}

pub open spec fn ocell(o: Seq<u32>, base: int, r: int) -> u32 {
    o[base + r]
}

pub proof fn lemma_offs_find(bs: Seq<Blk>, offs: Seq<usize>, g: int, B0: int) -> (B: int)
    requires
        offs_ok(bs, offs),
        0 <= B0 <= bs.len(),
        offs[B0] <= g < offs[bs.len() as int],
    ensures
        B0 <= B < bs.len(),
        offs[B] <= g < offs[B + 1],
        bpos(bs, B, g - offs[B]),
    decreases bs.len() - B0,
{
    if B0 == bs.len() {
        assert(false);
        B0
    } else if g < offs[B0 + 1] {
        assert(offs[B0 + 1] as int == offs[B0] + bcnt(bs[B0]));
        B0
    } else {
        lemma_offs_find(bs, offs, g, B0 + 1)
    }
}

fn fill_flat(bs: &Vec<Arc<Blk>>, offs: &Vec<usize>, slot: usize, ns: usize, out: &mut Vec<u32>)
    requires
        offs_ok(bsv(bs@), offs@),
        slot < ns,
        forall|B: int| 0 <= B < bs@.len() ==> #[trigger] blk_wf(bsv(bs@)[B], ns as int),
        old(out)@.len() == offs@[bs@.len() as int],
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|B: int, R: int| #[trigger] bpos(bsv(bs@), B, R) ==> ocell(final(out)@, offs@[B] as int, R) == bval(bsv(bs@)[B], slot as int, R),
    no_unwind
{
    let ghost bv = bsv(bs@);
    let nb = bs.len();
    let mut bi: usize = 0;
    while bi < nb
        invariant
            nb == bs@.len(),
            bv == bsv(bs@),
            offs_ok(bv, offs@),
            slot < ns,
            forall|B: int| 0 <= B < nb ==> #[trigger] blk_wf(bv[B], ns as int),
            out@.len() == offs@[nb as int],
            bi <= nb,
            forall|B: int, R: int| #[trigger] bpos(bv, B, R) && B < bi ==> ocell(out@, offs@[B] as int, R) == bval(bv[B], slot as int, R),
        decreases nb - bi,
    {
        let b: &Blk = &*bs[bi];
        proof { assert(bv[bi as int] == *b); }
        let base = offs[bi];
        let cnt = blk_cnt(b);
        proof {
            assert(offs@[bi + 1] as int == offs@[bi as int] + bcnt(bv[bi as int]));
            assert(offs@[bi + 1] <= offs@[nb as int]);
        }
        let ghost o0 = out@;
        copy_slot(b, slot, Ghost(ns as int), base, cnt, out);
        proof {
            assert forall|B: int, R: int| #[trigger] bpos(bv, B, R) && B < bi + 1 implies ocell(out@, offs@[B] as int, R) == bval(bv[B], slot as int, R) by {
                if B < bi {
                    assert(offs@[B + 1] as int == offs@[B] + bcnt(bv[B]));
                    assert(offs@[B + 1] <= offs@[bi as int]);
                    assert(out@[offs@[B] + R] == o0[offs@[B] + R]);
                }
            }
        }
        bi = bi + 1;
    }
}

/// Copies slot `slot` of the `cnt` tuples of `b` to `out[base ..]`, leaving the entries before `base` unchanged
/// (one tight loop per block layout; `no_unwind`).
fn copy_slot(b: &Blk, slot: usize, Ghost(ns): Ghost<int>, base: usize, cnt: usize, out: &mut Vec<u32>)
    requires
        blk_wf(*b, ns),
        slot < ns,
        cnt as int == bcnt(*b),
        base + cnt <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|g: int| 0 <= g < base ==> final(out)@[g] == old(out)@[g],
        forall|R: int| 0 <= R < cnt ==> #[trigger] ocell(final(out)@, base as int, R) == bval(*b, slot as int, R),
    no_unwind
{
    let ghost o0 = out@;
    let ol = out.len();
    match b {
        Blk::S { data, stride, cnt: c } => {
            let dl = data.len();
            let st = *stride;
            proof {
                if cnt > 0 { lemma_slot_lt(slot as int, ns, st as int, 0, dl as int); }
            }
            let off: usize = if cnt > 0 { slot * st } else { 0 };
            proof {
                if cnt > 0 {
                    lemma_slot_lt(slot as int, ns, st as int, cnt - 1, dl as int);
                    assert(off + cnt <= dl);
                }
            }
            let mut r: usize = 0;
            while r < cnt
                invariant
                    blk_wf(*b, ns),
                    *b == (Blk::S { data: *data, stride: st, cnt: *c }),
                    cnt as int == bcnt(*b),
                    dl == data@.len(),
                    cnt > 0 ==> off == slot * st && off + cnt <= dl,
                    base + cnt <= out@.len(),
                    ol == out@.len(),
                    out@.len() == o0.len(),
                    r <= cnt,
                    forall|g: int| 0 <= g < base ==> out@[g] == o0[g],
                    forall|R: int| 0 <= R < r ==> #[trigger] ocell(out@, base as int, R) == bval(*b, slot as int, R),
                decreases cnt - r,
            {
                let v = data[off + r];
                let ghost op = out@;
                out[base + r] = v;
                proof {
                    assert(bval(*b, slot as int, r as int) == data@[slot * st + r]);
                    assert forall|R: int| 0 <= R < r + 1 implies #[trigger] ocell(out@, base as int, R) == bval(*b, slot as int, R) by {
                        if R < r {
                            assert(ocell(op, base as int, R) == bval(*b, slot as int, R));
                            assert(out@[base + R] == op[base + R]);
                        }
                    }
                    assert forall|g: int| 0 <= g < base implies out@[g] == o0[g] by {
                        assert(out@[g] == op[g]);
                    }
                }
                r = r + 1;
            }
        },
        Blk::C { cols, cnt: c } => {
            let col: &Vec<u32> = &cols[slot];
            proof { assert(col@.len() >= bcnt(*b)); }
            let mut r: usize = 0;
            while r < cnt
                invariant
                    *b == (Blk::C { cols: *cols, cnt: *c }),
                    slot < cols@.len(),
                    *col == cols@[slot as int],
                    cnt as int == bcnt(*b),
                    cnt <= col@.len(),
                    base + cnt <= out@.len(),
                    ol == out@.len(),
                    out@.len() == o0.len(),
                    r <= cnt,
                    forall|g: int| 0 <= g < base ==> out@[g] == o0[g],
                    forall|R: int| 0 <= R < r ==> #[trigger] ocell(out@, base as int, R) == bval(*b, slot as int, R),
                decreases cnt - r,
            {
                let v = col[r];
                let ghost op = out@;
                out[base + r] = v;
                proof {
                    assert forall|R: int| 0 <= R < r + 1 implies #[trigger] ocell(out@, base as int, R) == bval(*b, slot as int, R) by {
                        if R < r {
                            assert(ocell(op, base as int, R) == bval(*b, slot as int, R));
                            assert(out@[base + R] == op[base + R]);
                        }
                    }
                    assert forall|g: int| 0 <= g < base implies out@[g] == o0[g] by {
                        assert(out@[g] == op[g]);
                    }
                }
                r = r + 1;
            }
        },
    }
}

pub proof fn lemma_flat_tup(ids: Seq<Vec<u32>>, jset: Seq<bool>, bv: Seq<Blk>, sl: Seq<usize>, og: Seq<usize>, total: int, g: int, B: int)
    requires
        offs_ok(bv, og),
        ids.len() == jset.len(),
        0 <= B < bv.len(),
        og[B] <= g < og[B + 1],
        forall|k2: int| 0 <= k2 < ids.len() && #[trigger] jset[k2] ==> {
            &&& ids[k2]@.len() == total
            &&& forall|B2: int, R: int| #[trigger] bpos(bv, B2, R) ==> ocell(ids[k2]@, og[B2] as int, R) == bval(bv[B2], sl[k2] as int, R)
        },
    ensures
        ltup(ids, jset, g) == btup(bv[B], sl, jset, g - og[B]),
        bpos(bv, B, g - og[B]),
{
    assert(og[B + 1] as int == og[B] + bcnt(bv[B]));
    assert(bpos(bv, B, g - og[B]));
    assert forall|k2: int| 0 <= k2 < jset.len() implies ltup(ids, jset, g)[k2] == btup(bv[B], sl, jset, g - og[B])[k2] by {
        if jset[k2] {
            assert(ocell(ids[k2]@, og[B] as int, g - og[B]) == bval(bv[B], sl[k2] as int, g - og[B]));
        }
    }
    assert(ltup(ids, jset, g) =~= btup(bv[B], sl, jset, g - og[B]));
}

/// One column of the flat list copied from the blocks.
pub struct FlatTask {
    pub bs: Arc<Vec<Arc<Blk>>>,
    pub offs: Arc<Vec<usize>>,
    pub slot: usize,
    pub ns: usize,
    pub out: Vec<u32>,
}

impl WorkerTask for FlatTask {
    type Output = Vec<u32>;

    open spec fn pre(&self) -> bool {
        &&& offs_ok(bsv((*self.bs)@), (*self.offs)@)
        &&& self.slot < self.ns
        &&& forall|B: int| 0 <= B < (*self.bs)@.len() ==> #[trigger] blk_wf(bsv((*self.bs)@)[B], self.ns as int)
        &&& self.out@.len() == (*self.offs)@[(*self.bs)@.len() as int]
    }

    open spec fn post(&self, o: Vec<u32>) -> bool {
        &&& o@.len() == (*self.offs)@[(*self.bs)@.len() as int]
        &&& forall|B: int, R: int| #[trigger] bpos(bsv((*self.bs)@), B, R) ==>
                ocell(o@, (*self.offs)@[B] as int, R) == bval(bsv((*self.bs)@)[B], self.slot as int, R)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, self.out.len() as u64)
    }

    fn run(self) -> (o: Vec<u32>) {
        let FlatTask { bs, offs, slot, ns, out } = self;
        let mut out = out;
        let br: &Vec<Arc<Blk>> = &*bs;
        let orf: &Vec<usize> = &*offs;
        fill_flat(br, orf, slot, ns, &mut out);
        out
    }
}

/// The blocks as a flat list (one column per input of `jset`, filled by one task each), with its length (`None`: a
/// failed worker join or too many tuples).
pub fn chunks_flat<'a, 'b>(env: &Env<'a, 'b>, Ghost(db): Ghost<Database>, Ghost(pv): Ghost<Seq<Pred>>, Ghost(ms): Ghost<Seq<Seq<bool>>>,
    jset: &Vec<bool>, bs: Vec<Arc<Blk>>, sl: &Vec<usize>, ns: usize, workers: usize, dispatch: &mut Dispatch)
    -> (res: Option<(Vec<Vec<u32>>, usize)>)
    requires
        1 <= workers <= MAX_WORKERS,
        chunks_exact(db, env, pv, ms, jset@, bsv(bs@), sl@, ns as int),
    ensures
        res matches Some(o) ==> list_exact(db, env, pv, ms, jset@, o.0@, o.1 as nat),
{
    let ghost bv = bsv(bs@);
    let n = jset.len();
    let nb = bs.len();
    let mut offs: Vec<usize> = Vec::new();
    offs.push(0);
    let mut bi: usize = 0;
    while bi < nb
        invariant
            nb == bs@.len(),
            bv == bsv(bs@),
            bi <= nb,
            offs@.len() == bi + 1,
            offs@[0] == 0,
            forall|B: int| 0 <= B < bi ==> #[trigger] offs@[B + 1] as int == offs@[B] + bcnt(bv[B]),
            forall|B1: int, B2: int| 0 <= B1 <= B2 <= bi ==> #[trigger] offs@[B1] <= #[trigger] offs@[B2],
        decreases nb - bi,
    {
        let c = blk_cnt(&*bs[bi]);
        proof { assert(bv[bi as int] == *bs@[bi as int]); }
        let last = offs[bi];
        if c > usize::MAX - last {
            return None;
        }
        let ghost o0 = offs@;
        offs.push(last + c);
        proof {
            assert forall|B: int| 0 <= B < bi + 1 implies #[trigger] offs@[B + 1] as int == offs@[B] + bcnt(bv[B]) by {
                if B < bi { assert(offs@[B + 1] == o0[B + 1] && offs@[B] == o0[B]); }
            }
            assert forall|B1: int, B2: int| 0 <= B1 <= B2 <= bi + 1 implies #[trigger] offs@[B1] <= #[trigger] offs@[B2] by {
                if B1 == B2 {
                } else if B2 <= bi {
                    assert(offs@[B1] == o0[B1] && offs@[B2] == o0[B2]);
                } else {
                    assert(B1 <= bi);
                    assert(offs@[B1] == o0[B1]);
                    assert(o0[B1] <= o0[bi as int]);
                    assert(offs@[bi as int] == o0[bi as int]);
                }
            }
        }
        bi = bi + 1;
    }
    let total = offs[nb];
    proof { assert(offs_ok(bv, offs@)); }
    let bsa: Arc<Vec<Arc<Blk>>> = Arc::new(bs);
    let offa: Arc<Vec<usize>> = Arc::new(offs);
    let ghost og = (*offa)@;
    let mut tasks: Vec<FlatTask> = Vec::new();
    let mut tks: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            chunks_exact(db, env, pv, ms, jset@, bv, sl@, ns as int),
            bsv((*bsa)@) == bv,
            (*offa)@ == og,
            offs_ok(bv, og),
            total == og[bv.len() as int],
            k <= n,
            tasks@.len() == tks@.len(),
            forall|t1: int, t2: int| 0 <= t1 < t2 < tks@.len() ==> #[trigger] tks@[t1] < #[trigger] tks@[t2],
            forall|t: int| 0 <= t < tasks@.len() ==> {
                &&& (#[trigger] tasks@[t]).pre()
                &&& bsv((*tasks@[t].bs)@) == bv
                &&& (*tasks@[t].offs)@ == og
                &&& tks@[t] < k
                &&& jset@[tks@[t] as int]
                &&& tasks@[t].slot == sl@[tks@[t] as int]
            },
            forall|k2: int| 0 <= k2 < k && #[trigger] jset@[k2] ==> exists|t: int| 0 <= t < tks@.len() && tks@[t] == k2,
        decreases n - k,
    {
        if jset[k] {
            let out: Vec<u32> = crate::agent::support::zeroed_buffers::zv_u32(total);
            let task = FlatTask { bs: bsa.clone(), offs: offa.clone(), slot: sl[k], ns, out };
            proof {
                assert((sl@[k as int] as int) < ns);
                assert(task.pre());
            }
            let ghost t0 = tasks@;
            let ghost k0 = tks@;
            tasks.push(task);
            tks.push(k);
            proof {
                assert forall|t: int| 0 <= t < tasks@.len() implies {
                    &&& (#[trigger] tasks@[t]).pre()
                    &&& bsv((*tasks@[t].bs)@) == bv
                    &&& (*tasks@[t].offs)@ == og
                    &&& tks@[t] < k + 1
                    &&& jset@[tks@[t] as int]
                    &&& tasks@[t].slot == sl@[tks@[t] as int]
                } by {
                    if t < t0.len() { assert(tasks@[t] == t0[t] && tks@[t] == k0[t]); }
                }
                assert forall|t1: int, t2: int| 0 <= t1 < t2 < tks@.len() implies #[trigger] tks@[t1] < #[trigger] tks@[t2] by {
                    assert(tks@[t1] == k0[t1]);
                    if t2 < k0.len() { assert(tks@[t2] == k0[t2]); } else { assert(t0[t1].pre()); }
                }
                assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] jset@[k2] implies exists|t: int| 0 <= t < tks@.len() && tks@[t] == k2 by {
                    if k2 < k {
                        let t = choose|t: int| 0 <= t < k0.len() && k0[t] == k2;
                        assert(tks@[t] == k2);
                    } else {
                        assert(tks@[k0.len() as int] == k2);
                    }
                }
            }
        }
        k = k + 1;
    }
    let nt = tasks.len();
    let ghost ts = tasks@;
    let outs0: Vec<Vec<u32>> = if workers > 1 && nt >= 2 && nt <= workers && total >= 32768 {
        match fork_join(dispatch, tasks) {
            Ok(o) => o,
            Err(_) => { return None; },
        }
    } else {
        crate::agent::joins::tuple_list_flattening::run_flat_ext(tasks)
    };
    let ghost ov = outs0@;
    let mut outs = outs0;
    let mut ids: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut t: usize = 0;
    let mut k: usize = 0;
    while k < n
        invariant
            n == jset@.len(),
            ts.len() == nt,
            ov.len() == nt,
            tks@.len() == nt,
            t <= nt,
            outs@ == ov.subrange(t as int, nt as int),
            forall|t1: int, t2: int| 0 <= t1 < t2 < tks@.len() ==> #[trigger] tks@[t1] < #[trigger] tks@[t2],
            forall|t2: int| 0 <= t2 < nt ==> {
                &&& (#[trigger] ts[t2]).post(ov[t2])
                &&& bsv((*ts[t2].bs)@) == bv
                &&& (*ts[t2].offs)@ == og
                &&& (tks@[t2] as int) < n
                &&& jset@[tks@[t2] as int]
                &&& ts[t2].slot == sl@[tks@[t2] as int]
            },
            forall|k2: int| 0 <= k2 < n && #[trigger] jset@[k2] ==> exists|t2: int| 0 <= t2 < tks@.len() && tks@[t2] == k2,
            t < nt ==> tks@[t as int] >= k,
            forall|t2: int| 0 <= t2 < t ==> #[trigger] tks@[t2] < k,
            total == og[bv.len() as int],
            k <= n,
            ids@.len() == k,
            forall|k2: int| 0 <= k2 < k && #[trigger] jset@[k2] ==> {
                &&& ids@[k2]@.len() == total
                &&& forall|B: int, R: int| #[trigger] bpos(bv, B, R) ==> ocell(ids@[k2]@, og[B] as int, R) == bval(bv[B], sl@[k2] as int, R)
            },
        decreases n - k,
    {
        if jset[k] {
            proof {
                let t2 = choose|t2: int| 0 <= t2 < tks@.len() && tks@[t2] == k;
                if t2 < t {
                    assert(tks@[t2] < k);
                }
                assert(t < nt);
                if (t as int) < t2 { assert(tks@[t as int] < tks@[t2]); }
                assert(tks@[t as int] == k);
            }
            let c = outs.remove(0);
            proof {
                assert(c == ov[t as int]);
                assert(ts[t as int].post(ov[t as int]));
                assert(outs@ =~= ov.subrange(t + 1, nt as int));
                if t + 1 < nt { assert(tks@[t as int] < tks@[t + 1]); }
                assert forall|t3: int| 0 <= t3 < t + 1 implies #[trigger] tks@[t3] < k + 1 by {
                    if t3 < t { assert(tks@[t3] < k); }
                }
            }
            let ghost i0 = ids@;
            ids.push(c);
            proof {
                assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] jset@[k2] implies {
                    &&& ids@[k2]@.len() == total
                    &&& forall|B: int, R: int| #[trigger] bpos(bv, B, R) ==> ocell(ids@[k2]@, og[B] as int, R) == bval(bv[B], sl@[k2] as int, R)
                } by {
                    if k2 < k { assert(ids@[k2] == i0[k2]); }
                }
            }
            t = t + 1;
        } else {
            let ghost i0 = ids@;
            ids.push(Vec::new());
            proof {
                if t < nt {
                    assert(ts[t as int].post(ov[t as int]));
                    assert(jset@[tks@[t as int] as int]);
                    assert(tks@[t as int] != k);
                }
                assert forall|t3: int| 0 <= t3 < t implies #[trigger] tks@[t3] < k + 1 by {
                    assert(tks@[t3] < k);
                }
                assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] jset@[k2] implies {
                    &&& ids@[k2]@.len() == total
                    &&& forall|B: int, R: int| #[trigger] bpos(bv, B, R) ==> ocell(ids@[k2]@, og[B] as int, R) == bval(bv[B], sl@[k2] as int, R)
                } by {
                    assert(k2 < k);
                    assert(ids@[k2] == i0[k2]);
                }
            }
        }
        k = k + 1;
    }
    proof {
        assert forall|k2: int| 0 <= k2 < ids@.len() && jset@[k2] implies (#[trigger] ids@[k2])@.len() == total by {}
        assert forall|r: int| 0 <= r < total implies good(db, env, pv, ms, jset@, #[trigger] ltup(ids@, jset@, r)) by {
            let B = lemma_offs_find(bv, og, r, 0);
            lemma_flat_tup(ids@, jset@, bv, sl@, og, total as int, r, B);
        }
        assert forall|r1: int, r2: int| 0 <= r1 < total && 0 <= r2 < total && r1 != r2 implies
            #[trigger] ltup(ids@, jset@, r1) != #[trigger] ltup(ids@, jset@, r2) by {
            let B1 = lemma_offs_find(bv, og, r1, 0);
            let B2 = lemma_offs_find(bv, og, r2, 0);
            lemma_flat_tup(ids@, jset@, bv, sl@, og, total as int, r1, B1);
            lemma_flat_tup(ids@, jset@, bv, sl@, og, total as int, r2, B2);
        }
        assert forall|tu: Seq<u32>| #[trigger] good(db, env, pv, ms, jset@, tu) implies exists|r: int| 0 <= r < total && ltup(ids@, jset@, r) == tu by {
            let (B, R) = choose|B: int, R: int| bpos(bv, B, R) && btup(bv[B], sl@, jset@, R) == tu;
            assert(og[B + 1] as int == og[B] + bcnt(bv[B]));
            assert(og[B + 1] <= og[bv.len() as int]);
            let g = og[B] + R;
            lemma_flat_tup(ids@, jset@, bv, sl@, og, total as int, g, B);
        }
    }
    Some((ids, total))
}

} // verus!
