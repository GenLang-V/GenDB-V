//! Pass 2 of `partitioned_hash_group_by` without a distinct argument (`!HPlan::hasx`): one worker per partition groups the partition's
//! entries of every chunk, in chunk order, through an open-addressing table of its groups (linear probing from the
//! hash's home slot, no wrap-around: a probe beyond the table fails the partition), with no per-entry buffer: the
//! entry's hash, tuple and evaluated arguments are read where pass 1 placed them. One group per full hash: an entry
//! whose hash is a group's joins it when its key row equals the group's representative's (compared through the
//! representative's key words, `kw_ok`), else the partition fails (a collision).
//!
//! Meaning: the members of group `g` in arrival order are the ghost sequence `mem[g]` (`g3_ok`); the scan order of
//! `part_ok` is their concatenation group after group (`range_partitioning::cat_src`), so `hash_group_by_driver` appends these groups exactly as those of
//! the sort-based pass 2. The table (`tab_ok`): group `g` sits at slot `pos[g]`, at or after its home slot, every
//! slot between them taken, so a probe that meets an empty slot has passed every group of its hash. A negative
//! partition `p` stands for none (the chunk tables of the few-groups path, `few_groups_aggregation`, hold groups of every partition).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::aggregation::dense::dense_group_by::{cellv, lemma_cellv_empty};
use crate::agent::aggregation::hash::stored_key_hashing::{
    hkeys_wf, hkey_wf, hkeys_in, hhash, hkrow, hval, xval, kenc_exec, lemma_hhash_eq
};
use crate::agent::storage_access::base_tables::TCol;
use crate::agent::aggregation::count_distinct::count_distinct_by_sorting::{vals_set, lemma_vals_set};
use crate::agent::aggregation::hash::partitioned_hash_group_by::{
    HPlan, hpart, tgood, hplan_wf, targ, HChunk, chunk_ok, lemma_off_le, pent
};
use crate::agent::aggregation::hash::sorted_partition_pass::{
    HBuf, aval, kw_ok, part_ok, grp_ok, gvals, dvals, kslot, lemma_kenc_same, text_eq_w, lemma_kslot_lt, cells_add,
    outs_ok, HPart
};
use crate::agent::aggregation::dense::range_partitioning::cat_src;
use crate::agent::support::zeroed_buffers::{zv_i128, zv_i64, zv_u32, zv_u64};
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};

verus! {

/// Slots past the table's size a probe may reach.
pub const HXTRA: usize = 0x400;

/// The buffers of a hash pass-2 worker (an `HBuf` with only these filled): the slot table (`ka`, `tsz + HXTRA` slots,
/// 0 empty, else group + 1), the groups' hashes (`eh`), representatives, counts, accumulators, distinct counts and
/// key words.
pub open spec fn hbuf3_ok(b: HBuf, cap: int, tsz: int, na: int, nk: int) -> bool {
    &&& b.ka@.len() == tsz + HXTRA
    &&& b.eh@.len() == cap
    &&& b.rq@.len() == cap && b.gc@.len() == cap && b.gd@.len() == cap && b.ga@.len() == na * cap
    &&& b.kw@.len() == (2 * nk) * cap
}

pub fn hbuf3_new(cap: usize, tsz: usize, na: usize, nk: usize) -> (b: HBuf)
    requires na * cap <= usize::MAX, nk < 0x100, (2 * nk) * cap <= usize::MAX, tsz + HXTRA <= usize::MAX,
    ensures hbuf3_ok(b, cap as int, tsz as int, na as int, nk as int),
{
    HBuf {
        eq: Vec::new(), eh: zv_u64(cap), ex: Vec::new(), ea: Vec::new(),
        ka: zv_u32(tsz + HXTRA), kb: Vec::new(), va: Vec::new(), vb: Vec::new(),
        cnt: Vec::new(), cur: Vec::new(),
        rq: zv_u32(cap), gc: zv_i64(cap), ga: zv_i128(na * cap), gd: zv_i64(cap),
        kw: zv_i64((2 * nk) * cap), km: Vec::new(),
    }
}

// =========================================================================================== the ghost groups

pub open spec fn home(h: u64, tsz: int) -> int {
    (h % (tsz as u64)) as int
}

pub open spec fn mvals(pl: HPlan, iv: Seq<Vec<u32>>, ms: Seq<int>, j: int) -> Seq<Val> {
    Seq::new(ms.len(), |r: int| aval(pl, j, ids_tuple(iv, ms[r])))
}

/// Group facts: members `ms` (the representative first), good tuples of partition `p` below `n`, all of hash `gh`
/// and of the representative's key row; the row count, distinct count 1 and the aggregates' cells of the members.
#[verifier::opaque]
pub open spec fn g3_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, ms: Seq<int>, rq: int, gc: int, gd: int,
    ga: Seq<i128>, gbase: int, gh: u64) -> bool {
    &&& ms.len() >= 1
    &&& ms[0] == rq
    &&& gc == ms.len()
    &&& gd == 1
    &&& (p < 0 || hpart(gh, sh) == p)
    &&& forall|r: int| 0 <= r < ms.len() ==> 0 <= #[trigger] ms[r] < n && tgood(pl, ids_tuple(iv, ms[r]))
            && hhash(pl.keys@, ids_tuple(iv, ms[r])) == gh
            && hkrow(pl.keys@, ids_tuple(iv, ms[r])) == hkrow(pl.keys@, ids_tuple(iv, rq))
    &&& forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], gc, gc, ga[gbase + j] as int, mvals(pl, iv, ms, j))
}

/// The slot table: every slot empty or a group, group `g` at slot `pos[g]` at or after its home slot, every slot
/// from its home slot to its own taken.
#[verifier::opaque]
pub open spec fn tab_ok(sl: Seq<u32>, ng: int, pos: Seq<int>, gh: Seq<u64>, tsz: int) -> bool {
    &&& pos.len() == ng
    &&& ng <= gh.len()
    &&& forall|s: int| 0 <= s < sl.len() ==> (#[trigger] sl[s] as int) <= ng
    &&& forall|g: int| 0 <= g < ng ==> home(gh[g], tsz) <= #[trigger] pos[g] < sl.len() && sl[pos[g]] as int == g + 1
    &&& forall|g: int, s: int| #![trigger pos[g], sl[s]] 0 <= g < ng && home(gh[g], tsz) <= s < pos[g] ==> sl[s] != 0
}

pub open spec fn gh_dis(gh: Seq<u64>, ng: int) -> bool {
    forall|g1: int, g2: int| 0 <= g1 < ng && 0 <= g2 < ng && g1 != g2 ==> #[trigger] gh[g1] != #[trigger] gh[g2]
}

#[verifier::opaque]
pub open spec fn mem_ok(mem: Seq<Seq<int>>, bnd: int) -> bool {
    &&& forall|g: int, r: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() ==> #[trigger] mem[g][r] < bnd
    &&& forall|g1: int, r1: int, g2: int, r2: int| 0 <= g1 < mem.len() && 0 <= r1 < mem[g1].len() && 0 <= g2 < mem.len()
            && 0 <= r2 < mem[g2].len() && #[trigger] mem[g1][r1] == #[trigger] mem[g2][r2] ==> g1 == g2 && r1 == r2
}

/// The run starts of the groups `0 .. ng` in `cat_src(mem, ng)`.
pub open spec fn gsts(mem: Seq<Seq<int>>, ng: int) -> Seq<int> {
    Seq::new((ng + 1) as nat, |g: int| cat_src(mem, g).len() as int)
}

/// The state of a hash pass-2 task after some entries: `ng` groups with members `mem`, the table, the cells.
#[verifier::opaque]
pub open spec fn st_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, cap: int, tsz: int, mem: Seq<Seq<int>>,
    pos: Seq<int>, bnd: int, ng: int, b: HBuf) -> bool {
    &&& hbuf3_ok(b, cap, tsz, pl.na as int, pl.keys@.len() as int)
    &&& 0 <= ng <= cap
    &&& mem.len() == ng
    &&& tab_ok(b.ka@, ng, pos, b.eh@, tsz)
    &&& gh_dis(b.eh@, ng)
    &&& mem_ok(mem, bnd)
    &&& forall|g: int| 0 <= g < ng ==> #[trigger] g3_ok(pl, iv, n, p, sh, mem[g], b.rq@[g] as int, b.gc@[g] as int,
            b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g])
    &&& forall|g: int, kp: int| 0 <= g < ng && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(pl, iv, b.rq@, b.kw@, g, kp)
}

// =========================================================================================== lemmas

proof fn lemma_fl_mono(mem: Seq<Seq<int>>, g: int, k: int)
    requires 0 <= g <= k <= mem.len(),
    ensures cat_src(mem, g).len() <= cat_src(mem, k).len(), cat_src(mem, k).subrange(0, cat_src(mem, g).len() as int) == cat_src(mem, g),
    decreases k - g,
{
    if g < k {
        lemma_fl_mono(mem, g, k - 1);
        let a = cat_src(mem, k - 1);
        assert(cat_src(mem, k) == a + mem[k - 1]);
        assert((a + mem[k - 1]).subrange(0, cat_src(mem, g).len() as int) =~= a.subrange(0, cat_src(mem, g).len() as int));
    } else {
        assert(cat_src(mem, k).subrange(0, cat_src(mem, g).len() as int) =~= cat_src(mem, g));
    }
}

proof fn lemma_fl_idx(mem: Seq<Seq<int>>, k: int, g: int, r: int)
    requires 0 <= g < k <= mem.len(), 0 <= r < mem[g].len(),
    ensures
        cat_src(mem, g).len() + r < cat_src(mem, k).len(),
        cat_src(mem, g + 1).len() == cat_src(mem, g).len() + mem[g].len(),
        cat_src(mem, g + 1).len() <= cat_src(mem, k).len(),
        cat_src(mem, k)[cat_src(mem, g).len() + r] == mem[g][r],
{
    lemma_fl_mono(mem, g + 1, k);
    let a = cat_src(mem, g);
    assert(cat_src(mem, g + 1) == a + mem[g]);
    let y = cat_src(mem, g).len() + r;
    assert(cat_src(mem, k).subrange(0, cat_src(mem, g + 1).len() as int)[y] == cat_src(mem, k)[y]);
}

proof fn lemma_fl_loc(mem: Seq<Seq<int>>, k: int, y: int) -> (gr: (int, int))
    requires 0 <= k <= mem.len(), 0 <= y < cat_src(mem, k).len(),
    ensures 0 <= gr.0 < k, 0 <= gr.1 < mem[gr.0].len(), y == cat_src(mem, gr.0).len() + gr.1,
    decreases k,
{
    let a = cat_src(mem, k - 1);
    assert(cat_src(mem, k) == a + mem[k - 1]);
    if y < a.len() {
        lemma_fl_loc(mem, k - 1, y)
    } else {
        (k - 1, y - a.len())
    }
}

proof fn lemma_fl_ge(mem: Seq<Seq<int>>, k: int)
    requires 0 <= k <= mem.len(), forall|g: int| 0 <= g < mem.len() ==> (#[trigger] mem[g]).len() >= 1,
    ensures cat_src(mem, k).len() >= k,
    decreases k,
{
    if k > 0 {
        lemma_fl_ge(mem, k - 1);
        assert(mem[k - 1].len() >= 1);
    }
}

proof fn lemma_fl_upd(mem: Seq<Seq<int>>, g: int, x: Seq<int>, k: int)
    requires 0 <= g < mem.len(), 0 <= k <= mem.len(), x.len() == mem[g].len() + 1,
    ensures cat_src(mem.update(g, x), k).len() == cat_src(mem, k).len() + (if g < k { 1int } else { 0int }),
    decreases k,
{
    if k > 0 {
        lemma_fl_upd(mem, g, x, k - 1);
        let m2 = mem.update(g, x);
        assert(cat_src(m2, k) == cat_src(m2, k - 1) + m2[k - 1]);
        assert(cat_src(mem, k) == cat_src(mem, k - 1) + mem[k - 1]);
    }
}

pub proof fn lemma_fl_push(mem: Seq<Seq<int>>, x: Seq<int>, k: int)
    requires 0 <= k <= mem.len(),
    ensures cat_src(mem.push(x), k) == cat_src(mem, k),
    decreases k,
{
    if k > 0 {
        lemma_fl_push(mem, x, k - 1);
        assert(mem.push(x)[k - 1] == mem[k - 1]);
    }
}

proof fn lemma_vals_one(vs: Seq<Val>, c: Val)
    requires vs.len() >= 1, forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] == c,
    ensures vals_set(vs).len() == 1,
{
    lemma_vals_set(vs);
    assert(vs[0] == c);
    assert forall|v: Val| #[trigger] vals_set(vs).contains(v) == Set::<Val>::empty().insert(c).contains(v) by {
        if vs.contains(v) {
            let i = choose|i: int| 0 <= i < vs.len() && vs[i] == v;
            assert(vs[i] == c);
        }
        if v == c {
            assert(vs.contains(vs[0]));
        }
    }
    assert(vals_set(vs) =~= Set::<Val>::empty().insert(c));
    assert(Set::<Val>::empty().insert(c).len() == 1) by {
        vstd::set::lemma_set_insert_len(Set::<Val>::empty(), c);
    }
}

/// The groups of the state as the sort-based pass 2 gives them: the scan order `cat_src(mem, ng)`, the runs `gsts`.
#[verifier::spinoff_prover]
pub proof fn lemma_st_part(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, cap: int, tsz: int,
    mem: Seq<Seq<int>>, pos: Seq<int>, bnd: int, ng: int, b: HBuf, m: int)
    requires
        hplan_wf(pl),
        !pl.hasx,
        p >= 0,
        st_ok(pl, iv, n, p, sh, cap, tsz, mem, pos, bnd, ng, b),
        cat_src(mem, ng).len() == m,
    ensures
        part_ok(pl, iv, n, p, sh, m, ng, cat_src(mem, ng), gsts(mem, ng), b.rq@, b.gc@, b.ga@, b.gd@),
        forall|g: int, kp: int| 0 <= g < ng && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(pl, iv, b.rq@, b.kw@, g, kp),
{
    reveal(st_ok);
    let src = cat_src(mem, ng);
    let gst = gsts(mem, ng);
    let na = pl.na as int;
    assert forall|g: int| 0 <= g < mem.len() implies (#[trigger] mem[g]).len() >= 1 by {
        assert(g3_ok(pl, iv, n, p, sh, mem[g], b.rq@[g] as int, b.gc@[g] as int, b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g]));
        reveal(g3_ok);
    }
    lemma_fl_ge(mem, ng);
    assert(ng * na <= cap * na) by (nonlinear_arith) requires 0 <= ng <= cap, 0 <= na;
    assert(b.ga@.len() == na * cap);
    assert(cap * na == na * cap) by (nonlinear_arith);
    assert forall|y: int| 0 <= y < m implies 0 <= #[trigger] src[y] < n && tgood(pl, ids_tuple(iv, src[y]))
        && hpart(hhash(pl.keys@, ids_tuple(iv, src[y])), sh) == p by {
        let (g, r) = lemma_fl_loc(mem, ng, y);
        lemma_fl_idx(mem, ng, g, r);
        assert(g3_ok(pl, iv, n, p, sh, mem[g], b.rq@[g] as int, b.gc@[g] as int, b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g]));
        reveal(g3_ok);
        assert(src[y] == mem[g][r]);
    }
    assert forall|y1: int, y2: int| 0 <= y1 < m && 0 <= y2 < m && y1 != y2 implies #[trigger] src[y1] != #[trigger] src[y2] by {
        let (g1, r1) = lemma_fl_loc(mem, ng, y1);
        let (g2, r2) = lemma_fl_loc(mem, ng, y2);
        lemma_fl_idx(mem, ng, g1, r1);
        lemma_fl_idx(mem, ng, g2, r2);
        reveal(mem_ok);
        if src[y1] == src[y2] {
            assert(mem[g1][r1] == mem[g2][r2]);
        }
    }
    assert(gst[0] == 0);
    assert(gst[ng] == m);
    assert forall|g: int| 0 <= g < ng implies #[trigger] gst[g] < gst[g + 1] by {
        lemma_fl_idx(mem, ng, g, 0);
    }
    assert forall|g: int| 0 <= g < ng implies #[trigger] grp_ok(pl, iv, src, gst[g], gst[g + 1], b.rq@[g] as int, b.gc@[g] as int,
        b.ga@, g * pl.na, b.gd@[g] as int) by {
        let ms = mem[g];
        assert(g3_ok(pl, iv, n, p, sh, ms, b.rq@[g] as int, b.gc@[g] as int, b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g]));
        reveal(g3_ok);
        let a = gst[g];
        let e = gst[g + 1];
        lemma_fl_idx(mem, ng, g, 0);
        assert(e == a + ms.len());
        assert forall|r: int| 0 <= r < ms.len() implies #[trigger] src[a + r] == ms[r] by {
            lemma_fl_idx(mem, ng, g, r);
        }
        reveal(grp_ok);
        assert(src[a] == ms[0]);
        assert forall|y: int| a <= y < e implies #[trigger] hkrow(pl.keys@, ids_tuple(iv, src[y]))
            == hkrow(pl.keys@, ids_tuple(iv, b.rq@[g] as int)) by {
            assert(src[a + (y - a)] == ms[y - a]);
        }
        assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
            cellv(pl.av@[j], pl.tys@[j], b.gc@[g] as int, b.gc@[g] as int, b.ga@[g * pl.na + j] as int, gvals(pl, iv, src, j, a, e)) by {
            assert(gvals(pl, iv, src, j, a, e) =~= mvals(pl, iv, ms, j)) by {
                assert forall|r: int| 0 <= r < ms.len() implies gvals(pl, iv, src, j, a, e)[r] == #[trigger] mvals(pl, iv, ms, j)[r] by {
                    assert(src[a + r] == ms[r]);
                }
            }
        }
        let d = dvals(pl, iv, src, a, e);
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] == xval(pl.xcol, 0) by {}
        lemma_vals_one(d, xval(pl.xcol, 0));
    }
    assert forall|g1: int, g2: int| 0 <= g1 < ng && 0 <= g2 < ng && g1 != g2 implies
        hkrow(pl.keys@, ids_tuple(iv, #[trigger] b.rq@[g1] as int)) != hkrow(pl.keys@, ids_tuple(iv, #[trigger] b.rq@[g2] as int)) by {
        assert(g3_ok(pl, iv, n, p, sh, mem[g1], b.rq@[g1] as int, b.gc@[g1] as int, b.gd@[g1] as int, b.ga@, g1 * pl.na, b.eh@[g1]));
        assert(g3_ok(pl, iv, n, p, sh, mem[g2], b.rq@[g2] as int, b.gc@[g2] as int, b.gd@[g2] as int, b.ga@, g2 * pl.na, b.eh@[g2]));
        reveal(g3_ok);
        assert(mem[g1][0] == b.rq@[g1] as int);
        assert(mem[g2][0] == b.rq@[g2] as int);
        let t1 = ids_tuple(iv, b.rq@[g1] as int);
        let t2 = ids_tuple(iv, b.rq@[g2] as int);
        if hkrow(pl.keys@, t1) == hkrow(pl.keys@, t2) {
            reveal(tgood);
            lemma_hhash_eq(pl.keys@, t1, t2);
            assert(b.eh@[g1] != b.eh@[g2]);
        }
    }
}

pub proof fn lemma_cells_disj(g1: int, g2: int, na: int, j: int)
    requires 0 <= g1, 0 <= g2, g1 != g2, 0 <= j < na,
    ensures g1 * na + j < g2 * na || g2 * na + na <= g1 * na + j,
{
    if g1 < g2 {
        assert(g1 * na + na <= g2 * na) by (nonlinear_arith) requires g1 < g2, 0 <= na;
    } else {
        assert(g2 * na + na <= g1 * na) by (nonlinear_arith) requires g2 < g1, 0 <= na;
    }
}

pub proof fn lemma_g3_frame(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, ms: Seq<int>, rq: int, gc: int, gd: int,
    ga: Seq<i128>, ga2: Seq<i128>, gbase: int, gh: u64)
    requires
        g3_ok(pl, iv, n, p, sh, ms, rq, gc, gd, ga, gbase, gh),
        forall|j: int| 0 <= j < pl.na ==> #[trigger] ga2[gbase + j] == ga[gbase + j],
    ensures g3_ok(pl, iv, n, p, sh, ms, rq, gc, gd, ga2, gbase, gh),
{
    reveal(g3_ok);
    assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
        cellv(pl.av@[j], pl.tys@[j], gc, gc, ga2[gbase + j] as int, mvals(pl, iv, ms, j)) by {
        assert(ga2[gbase + j] == ga[gbase + j]);
    }
}

// =========================================================================================== the task

/// The key row of tuple `q` equals group `g`'s representative's (through the group's key words).
#[verifier::spinoff_prover]
fn key_match(pl: &HPlan, ids: &Vec<Vec<u32>>, q: usize, kw: &Vec<i64>, g: usize, Ghost(n): Ghost<int>,
    Ghost(rq): Ghost<Seq<u32>>) -> (r: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        q < n,
        g < rq.len(),
        forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, ids@, rq, kw@, g as int, kp),
        tgood(*pl, ids_tuple(ids@, q as int)),
        tgood(*pl, ids_tuple(ids@, rq[g as int] as int)),
    ensures
        r ==> hkrow(pl.keys@, ids_tuple(ids@, q as int)) == hkrow(pl.keys@, ids_tuple(ids@, rq[g as int] as int)),
    no_unwind
{
    let ghost iv = ids@;
    let ghost t1 = ids_tuple(iv, q as int);
    let ghost t2 = ids_tuple(iv, rq[g as int] as int);
    let nk = pl.keys.len();
    if nk == 0 {
        proof {
            assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
        }
        return true;
    }
    let _kwl = kw.len();
    proof {
        reveal(tgood);
        reveal(hkeys_wf);
        assert(kw_ok(*pl, iv, rq, kw@, g as int, 0));
        assert(kslot(g as int, 0, nk as int) + 1 < kw@.len());
    }
    let mut s: usize = 2 * (g * nk);
    let mut kp: usize = 0;
    while kp < nk
        invariant
            hplan_wf(*pl),
            ids@ == iv,
            ids_len_ok(iv, n),
            q < n,
            nk == pl.keys@.len(),
            kp <= nk,
            kw@.len() <= usize::MAX,
            g < rq.len(),
            s == kslot(g as int, kp as int, nk as int),
            forall|k2: int| 0 <= k2 < nk ==> #[trigger] kw_ok(*pl, iv, rq, kw@, g as int, k2),
            hkeys_in(pl.keys@, t1),
            hkeys_in(pl.keys@, t2),
            t1 == ids_tuple(iv, q as int),
            t2 == ids_tuple(iv, rq[g as int] as int),
            forall|k2: int| 0 <= k2 < kp ==> hval(#[trigger] pl.keys@[k2], t1) == hval(pl.keys@[k2], t2),
        decreases nk - kp,
    {
        let hk = &pl.keys[kp];
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(pl.keys@[kp as int]));
            assert(kw_ok(*pl, iv, rq, kw@, g as int, kp as int));
            assert(pl.keys@[kp as int].k < t1.len());
            assert(t1[hk.k as int] == iv[hk.k as int]@[q as int]);
        }
        let ghost x1 = t1[hk.k as int] as int;
        let ghost x2 = t2[hk.k as int] as int;
        let id = ids[hk.k][q] as usize;
        let (w0, w1) = match kenc_exec(&hk.col, id, hk.len) {
            Some(w) => w,
            None => { return false; },
        };
        let a1 = kw[s];
        let e1 = kw[s + 1];
        if a1 == w0 && e1 == w1 {
            proof {
                lemma_kenc_same(hk.col, hk.len as int, x1, x2, w0, w1);
            }
        } else {
            match &hk.col {
                TCol::N128(v, _) => {
                    if v[w0 as usize] != v[a1 as usize] {
                        return false;
                    }
                },
                TCol::I32(_) => { return false; },
                TCol::I64(_) => { return false; },
                TCol::N32(_, _) => { return false; },
                TCol::N64(_, _) => { return false; },
                TCol::Date(_) => { return false; },
                TCol::Dk { .. } => { return false; },
                TCol::Nul(_, _) => {
                    if !crate::agent::aggregation::hash::stored_key_hashing::cell_eq(&hk.col, w0 as usize, a1 as usize, hk.len) {
                        return false;
                    }
                },
                _ => {
                    if !text_eq_w(&hk.col, w0, w1, a1, e1) {
                        return false;
                    }
                },
            }
        }
        proof {
            assert(hval(pl.keys@[kp as int], t1) == hval(pl.keys@[kp as int], t2));
        }
        s = s + 2;
        kp = kp + 1;
    }
    proof {
        assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
    }
    true
}

/// The slot of hash `h`: an empty slot after every group of its hash (none has it), or the slot of the group of
/// hash `h` (`v` = group + 1). `false`: the probe left the table.
pub fn probe(sl: &Vec<u32>, gh: &Vec<u64>, h: u64, tsz: usize, Ghost(ng): Ghost<int>, Ghost(pos): Ghost<Seq<int>>)
    -> (r: (usize, u32, bool))
    requires
        tsz >= 1,
        sl@.len() == tsz + HXTRA,
        tsz + HXTRA <= usize::MAX,
        tab_ok(sl@, ng, pos, gh@, tsz as int),
    ensures
        r.2 ==> r.0 < sl@.len() && r.1 == sl@[r.0 as int],
        r.2 && r.1 == 0 ==> home(h, tsz as int) <= r.0
            && (forall|s2: int| home(h, tsz as int) <= s2 < r.0 ==> #[trigger] sl@[s2] != 0)
            && (forall|g: int| 0 <= g < ng ==> #[trigger] gh@[g] != h),
        r.2 && r.1 != 0 ==> 1 <= r.1 <= ng && gh@[r.1 - 1] == h,
    no_unwind
{
    let slen = tsz + HXTRA;
    let s0 = (h % (tsz as u64)) as usize;
    let ghost hm = home(h, tsz as int);
    proof {
        reveal(tab_ok);
        assert(hm == s0);
    }
    let _ghl = gh.len();
    let mut s = s0;
    while s < slen
        invariant
            slen == sl@.len(),
            hm <= s <= slen,
            hm == s0,
            hm == home(h, tsz as int),
            tab_ok(sl@, ng, pos, gh@, tsz as int),
            ng <= gh@.len(),
            forall|s2: int| hm <= s2 < s ==> #[trigger] sl@[s2] != 0 && gh@[sl@[s2] - 1] != h,
        decreases slen - s,
    {
        let v = sl[s];
        if v == 0 {
            proof {
                reveal(tab_ok);
                assert forall|s2: int| home(h, tsz as int) <= s2 < s implies #[trigger] sl@[s2] != 0 by {
                    assert(hm <= s2 < s);
                }
                assert forall|g: int| 0 <= g < ng implies #[trigger] gh@[g] != h by {
                    if gh@[g] == h {
                        let pg = pos[g];
                        assert(home(gh@[g], tsz as int) <= pg < sl@.len() && sl@[pg] as int == g + 1);
                        assert(home(gh@[g], tsz as int) == hm);
                        if pg < s {
                            assert(hm <= pg < s);
                            assert(sl@[pg] != 0 && gh@[sl@[pg] - 1] != h);
                        } else if pg > s {
                            assert(sl@[s as int] != 0);
                        }
                    }
                }
            }
            return (s, 0, true);
        }
        proof {
            reveal(tab_ok);
            assert((sl@[s as int] as int) <= ng);
        }
        if gh[(v - 1) as usize] == h {
            return (s, v, true);
        }
        s = s + 1;
    }
    (s, 0, false)
}

/// Key words of group `g` with representative `q` (`false`: words beyond `i64`); the other words kept.
#[verifier::spinoff_prover]
fn group_words(pl: &HPlan, ids: &Vec<Vec<u32>>, Ghost(n): Ghost<int>, g: usize, cap: usize, q: usize, kw: &mut Vec<i64>,
    Ghost(rq): Ghost<Seq<u32>>) -> (r: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        g < cap,
        g < rq.len(),
        rq[g as int] as int == q,
        q < n,
        tgood(*pl, ids_tuple(ids@, q as int)),
        old(kw)@.len() == (2 * pl.keys@.len()) * cap,
    ensures
        final(kw)@.len() == old(kw)@.len(),
        forall|x: int| 0 <= x < kslot(g as int, 0, pl.keys@.len() as int) ==> #[trigger] final(kw)@[x] == old(kw)@[x],
        r ==> forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, ids@, rq, final(kw)@, g as int, kp),
    no_unwind
{
    let ghost iv = ids@;
    let nk = pl.keys.len();
    let ghost kl = old(kw)@.len();
    let ghost k00 = old(kw)@;
    let _kwl = kw.len();
    let ghost t = ids_tuple(iv, q as int);
    proof {
        reveal(hkeys_wf);
        reveal(tgood);
        assert(hkeys_in(pl.keys@, t));
        assert((2 * nk) * cap == 2 * (cap * nk)) by (nonlinear_arith);
        assert(2 * (g * nk) <= 2 * (cap * nk)) by (nonlinear_arith) requires g < cap, nk >= 0;
    }
    let mut s: usize = 2 * (g * nk);
    let mut kp: usize = 0;
    while kp < nk
        invariant
            hplan_wf(*pl),
            ids@ == iv,
            ids_len_ok(iv, n),
            nk == pl.keys@.len(),
            kl == (2 * nk) * cap,
            kl == 2 * (cap * nk),
            kl == old(kw)@.len(),
            k00 == old(kw)@,
            kw@.len() == kl,
            kl <= usize::MAX,
            g < cap,
            g < rq.len(),
            kp <= nk,
            (q as int) < n,
            q == rq[g as int],
            t == ids_tuple(iv, q as int),
            t.len() == pl.nin,
            hkeys_in(pl.keys@, t),
            s == kslot(g as int, kp as int, nk as int),
            forall|x: int| 0 <= x < kslot(g as int, 0, nk as int) ==> #[trigger] kw@[x] == k00[x],
            forall|kp2: int| 0 <= kp2 < kp ==> #[trigger] kw_ok(*pl, iv, rq, kw@, g as int, kp2),
        decreases nk - kp,
    {
        let hk = &pl.keys[kp];
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(pl.keys@[kp as int]));
            assert(pl.keys@[kp as int].k < pl.nin);
            assert(t[hk.k as int] == iv[hk.k as int]@[q as int]);
            crate::agent::aggregation::general_group_by::lemma_grid(g as int, kp as int, nk as int, cap as int);
        }
        let id = ids[hk.k][q] as usize;
        let (w0, w1) = match kenc_exec(&hk.col, id, hk.len) {
            Some(w) => w,
            None => { return false; },
        };
        let ghost k0 = kw@;
        kw[s] = w0;
        kw[s + 1] = w1;
        proof {
            assert forall|kp2: int| 0 <= kp2 < kp + 1 implies #[trigger] kw_ok(*pl, iv, rq, kw@, g as int, kp2) by {
                if kp2 < kp {
                    assert(kw_ok(*pl, iv, rq, k0, g as int, kp2));
                    lemma_kslot_lt(g as int, kp2, g as int, kp as int, nk as int);
                    let s2 = kslot(g as int, kp2, nk as int);
                    assert(kw@[s2] == k0[s2]);
                    assert(kw@[s2 + 1] == k0[s2 + 1]);
                }
            }
            assert forall|x: int| 0 <= x < kslot(g as int, 0, nk as int) implies #[trigger] kw@[x] == k00[x] by {
                assert(kslot(g as int, 0, nk as int) <= kslot(g as int, kp as int, nk as int));
                assert(kw@[x] == k0[x]);
            }
        }
        s = s + 2;
        kp = kp + 1;
    }
    true
}

/// Entry facts: tuple `q` of the chunk entry, good, of partition `p`, its hash and evaluated arguments.
pub open spec fn ent_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, q: int, h: u64, pa: Seq<i64>, len: int,
    e: int) -> bool {
    let t = ids_tuple(iv, q);
    &&& 0 <= q < n
    &&& tgood(pl, t)
    &&& h == hhash(pl.keys@, t)
    &&& (p < 0 || hpart(h, sh) == p)
    &&& 0 <= e < len
    &&& pl.ev@.len() * len <= pa.len()
    &&& forall|a: int| 0 <= a < pl.ev@.len() ==> #[trigger] pa[a * len + e] as int == targ(pl, a, t)
}

/// A new group `ng` of entry tuple `q` at the empty slot `s`.
#[verifier::spinoff_prover]
pub fn p3_new(pl: &HPlan, ids: &Vec<Vec<u32>>, pa: &Vec<i64>, len: usize, e: usize, q: u32, h: u64, s: usize, ng: usize,
    cap: usize, tsz: usize, buf: &mut HBuf, Ghost(n): Ghost<int>, Ghost(p): Ghost<int>, Ghost(sh): Ghost<u32>,
    Ghost(mem): Ghost<Seq<Seq<int>>>, Ghost(pos): Ghost<Seq<int>>, Ghost(bnd): Ghost<int>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        st_ok(*pl, ids@, n, p, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *old(buf)),
        ent_ok(*pl, ids@, n, p, sh, q as int, h, pa@, len as int, e as int),
        bnd <= q,
        ng < cap,
        cap < 0x1000_0000,
        s < old(buf).ka@.len(),
        old(buf).ka@[s as int] == 0,
        home(h, tsz as int) <= s,
        forall|s2: int| home(h, tsz as int) <= s2 < s ==> #[trigger] old(buf).ka@[s2] != 0,
        forall|g: int| 0 <= g < ng ==> #[trigger] old(buf).eh@[g] != h,
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        ok ==> st_ok(*pl, ids@, n, p, sh, cap as int, tsz as int, mem.push(seq![q as int]), pos.push(s as int), q + 1,
            ng + 1, *final(buf)),
    no_unwind
{
    let ghost iv = ids@;
    let ghost t = ids_tuple(iv, q as int);
    let ghost b0 = *buf;
    let na = pl.na;
    let nk = pl.keys.len();
    proof {
        reveal(st_ok);
        assert(na * cap == cap * na) by (nonlinear_arith);
        if na > 0 {
            crate::agent::aggregation::general_group_by::lemma_grid(ng as int, (na - 1) as int, na as int, cap as int);
        }
        assert(ng * na + na <= cap * na) by (nonlinear_arith) requires ng < cap, na >= 0;
    }
    let _l1 = buf.ka.len();
    let _l2 = buf.ga.len();
    buf.ka[s] = (ng + 1) as u32;
    buf.eh[ng] = h;
    buf.rq[ng] = q;
    buf.gd[ng] = 1;
    buf.gc[ng] = 0;
    let gbase = ng * na;
    let ghost a0 = buf.ga@;
    let mut j1: usize = 0;
    while j1 < na
        invariant
            j1 <= na, na == pl.na, buf.ga@.len() == a0.len(), a0.len() == na * cap, gbase == ng * na,
            gbase + na <= a0.len(), a0.len() <= usize::MAX,
            forall|j: int| 0 <= j < j1 ==> #[trigger] buf.ga@[gbase + j] == 0,
            forall|x: int| 0 <= x < a0.len() && !(gbase <= x < gbase + na) ==> #[trigger] buf.ga@[x] == a0[x],
        decreases na - j1,
    {
        buf.ga[gbase + j1] = 0;
        j1 = j1 + 1;
    }
    let ghost vs1 = |j: int| Seq::<Val>::empty();
    proof {
        assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
            cellv(pl.av@[j], pl.tys@[j], 0, 0, buf.ga@[gbase + j] as int, vs1(j)) by {
            lemma_cellv_empty(pl.av@[j], pl.tys@[j], pl.ops@[j]);
        }
    }
    let ghost a1 = buf.ga@;
    if !cells_add(pl, pa, len, e, &mut buf.ga, gbase, 0, Ghost(t), Ghost(vs1)) {
        return false;
    }
    buf.gc[ng] = 1;
    let ghost k0 = buf.kw@;
    if !group_words(pl, ids, Ghost(n), ng, cap, q as usize, &mut buf.kw, Ghost(buf.rq@)) {
        return false;
    }
    proof {
        let b = *buf;
        let mem2 = mem.push(seq![q as int]);
        let pos2 = pos.push(s as int);
        let ng2 = ng + 1;
        reveal(tab_ok);
        assert forall|s2: int| 0 <= s2 < b.ka@.len() implies (#[trigger] b.ka@[s2] as int) <= ng2 by {
            if s2 != s {
                assert(b.ka@[s2] == b0.ka@[s2]);
            }
        }
        assert forall|g: int| 0 <= g < ng2 implies home(b.eh@[g], tsz as int) <= #[trigger] pos2[g] < b.ka@.len()
            && b.ka@[pos2[g]] as int == g + 1 by {
            if g < ng {
                assert(pos2[g] == pos[g]);
                assert(b.eh@[g] == b0.eh@[g]);
                assert(b0.ka@[pos[g]] as int == g + 1);
                assert(pos[g] != s);
            }
        }
        assert forall|g: int, s2: int| #![trigger pos2[g], b.ka@[s2]] 0 <= g < ng2 && home(b.eh@[g], tsz as int) <= s2 < pos2[g]
            implies b.ka@[s2] != 0 by {
            if s2 != s {
                assert(b.ka@[s2] == b0.ka@[s2]);
                if g < ng {
                    assert(pos2[g] == pos[g]);
                    assert(b.eh@[g] == b0.eh@[g]);
                    assert(pos[g] == pos[g] && b0.ka@[s2] != 0);
                }
            }
        }
        assert(tab_ok(b.ka@, ng2 as int, pos2, b.eh@, tsz as int));
        assert forall|g1: int, g2: int| 0 <= g1 < ng2 && 0 <= g2 < ng2 && g1 != g2 implies #[trigger] b.eh@[g1] != #[trigger] b.eh@[g2] by {
            if g1 < ng { assert(b.eh@[g1] == b0.eh@[g1]); }
            if g2 < ng { assert(b.eh@[g2] == b0.eh@[g2]); }
        }
        reveal(mem_ok);
        assert forall|g: int, r: int| 0 <= g < mem2.len() && 0 <= r < mem2[g].len() implies #[trigger] mem2[g][r] < q + 1 by {
            if g < ng {
                assert(mem2[g] == mem[g]);
            }
        }
        assert forall|g1: int, r1: int, g2: int, r2: int| 0 <= g1 < mem2.len() && 0 <= r1 < mem2[g1].len() && 0 <= g2 < mem2.len()
            && 0 <= r2 < mem2[g2].len() && #[trigger] mem2[g1][r1] == #[trigger] mem2[g2][r2] implies g1 == g2 && r1 == r2 by {
            if g1 < ng { assert(mem2[g1] == mem[g1]); assert(mem[g1][r1] < bnd); }
            if g2 < ng { assert(mem2[g2] == mem[g2]); assert(mem[g2][r2] < bnd); }
            if g1 < ng && g2 < ng {
                assert(mem[g1][r1] == mem[g2][r2]);
            }
        }
        reveal(tgood);
        assert forall|g: int| 0 <= g < ng2 implies #[trigger] g3_ok(*pl, iv, n, p, sh, mem2[g], b.rq@[g] as int, b.gc@[g] as int,
            b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g]) by {
            if g < ng {
                assert(mem2[g] == mem[g]);
                assert(b.rq@[g] == b0.rq@[g]);
                assert(b.gc@[g] == b0.gc@[g]);
                assert(b.gd@[g] == b0.gd@[g]);
                assert(b.eh@[g] == b0.eh@[g]);
                assert(g3_ok(*pl, iv, n, p, sh, mem[g], b0.rq@[g] as int, b0.gc@[g] as int, b0.gd@[g] as int, b0.ga@, g * pl.na, b0.eh@[g]));
                assert forall|j: int| 0 <= j < pl.na implies #[trigger] b.ga@[g * pl.na + j] == b0.ga@[g * pl.na + j] by {
                    lemma_cells_disj(g, ng as int, na as int, j);
                    crate::agent::aggregation::general_group_by::lemma_grid(g, j, na as int, cap as int);
                    assert(b.ga@[g * pl.na + j] == a1[g * pl.na + j]);
                    assert(a1[g * pl.na + j] == a0[g * pl.na + j]);
                }
                lemma_g3_frame(*pl, iv, n, p, sh, mem[g], b0.rq@[g] as int, b0.gc@[g] as int, b0.gd@[g] as int, b0.ga@, b.ga@,
                    g * pl.na, b0.eh@[g]);
            } else {
                assert(g == ng);
                let ms = seq![q as int];
                reveal(g3_ok);
                assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
                    cellv(pl.av@[j], pl.tys@[j], 1, 1, b.ga@[g * pl.na + j] as int, mvals(*pl, iv, ms, j)) by {
                    assert(mvals(*pl, iv, ms, j) =~= vs1(j).push(aval(*pl, j, t)));
                }
                assert forall|r: int| 0 <= r < ms.len() implies 0 <= #[trigger] ms[r] < n && tgood(*pl, ids_tuple(iv, ms[r]))
                    && hhash(pl.keys@, ids_tuple(iv, ms[r])) == b.eh@[g]
                    && hkrow(pl.keys@, ids_tuple(iv, ms[r])) == hkrow(pl.keys@, ids_tuple(iv, b.rq@[g] as int)) by {
                    assert(ms[r] == q as int);
                }
            }
        }
        assert forall|g: int, kp: int| 0 <= g < ng2 && 0 <= kp < pl.keys@.len() implies #[trigger] kw_ok(*pl, iv, b.rq@, b.kw@, g, kp) by {
            if g < ng {
                assert(kw_ok(*pl, iv, b0.rq@, b0.kw@, g, kp));
                lemma_kslot_lt(g, kp, ng as int, 0, nk as int);
                let s2 = kslot(g, kp, nk as int);
                assert(b.kw@[s2] == k0[s2]);
                assert(b.kw@[s2 + 1] == k0[s2 + 1]);
                assert(b.rq@[g] == b0.rq@[g]);
            }
        }
        assert(hbuf3_ok(b, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int));
        assert(st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem2, pos2, q + 1, ng2 as int, b));
    }
    true
}

/// Entry tuple `q` joins group `g` (of its hash; `false`: another key row, a collision).
#[verifier::spinoff_prover]
pub fn p3_join(pl: &HPlan, ids: &Vec<Vec<u32>>, pa: &Vec<i64>, len: usize, e: usize, q: u32, h: u64, g: usize, ng: usize,
    cap: usize, tsz: usize, buf: &mut HBuf, Ghost(n): Ghost<int>, Ghost(p): Ghost<int>, Ghost(sh): Ghost<u32>,
    Ghost(mem): Ghost<Seq<Seq<int>>>, Ghost(pos): Ghost<Seq<int>>, Ghost(bnd): Ghost<int>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n),
        st_ok(*pl, ids@, n, p, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *old(buf)),
        ent_ok(*pl, ids@, n, p, sh, q as int, h, pa@, len as int, e as int),
        bnd <= q,
        g < ng,
        old(buf).eh@[g as int] == h,
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        ok ==> st_ok(*pl, ids@, n, p, sh, cap as int, tsz as int, mem.update(g as int, mem[g as int].push(q as int)), pos,
            q + 1, ng as int, *final(buf)),
    no_unwind
{
    let ghost iv = ids@;
    let ghost t = ids_tuple(iv, q as int);
    let ghost b0 = *buf;
    let na = pl.na;
    let ghost ms = mem[g as int];
    proof {
        reveal(st_ok);
        assert(g3_ok(*pl, iv, n, p, sh, ms, b0.rq@[g as int] as int, b0.gc@[g as int] as int, b0.gd@[g as int] as int, b0.ga@,
            g * pl.na, b0.eh@[g as int]));
        reveal(g3_ok);
        assert(ms[0] == b0.rq@[g as int] as int);
        assert(tgood(*pl, ids_tuple(iv, b0.rq@[g as int] as int)));
        assert(na * cap == cap * na) by (nonlinear_arith);
        assert(0 <= g * na) by (nonlinear_arith) requires g >= 0, na >= 0;
        assert(g * na + na <= cap * na) by (nonlinear_arith) requires g < cap, na >= 0;
    }
    let _l2 = buf.ga.len();
    if !key_match(pl, ids, q as usize, &buf.kw, g, Ghost(n), Ghost(buf.rq@)) {
        return false;
    }
    let c0 = buf.gc[g];
    if c0 < 0 || c0 >= 0x7fff_ffff {
        return false;
    }
    let gbase = g * na;
    let ghost vs = |j: int| mvals(*pl, iv, ms, j);
    let ghost a0 = buf.ga@;
    if !cells_add(pl, pa, len, e, &mut buf.ga, gbase, c0, Ghost(t), Ghost(vs)) {
        return false;
    }
    buf.gc[g] = c0 + 1;
    proof {
        let b = *buf;
        let ms2 = ms.push(q as int);
        let mem2 = mem.update(g as int, ms2);
        reveal(mem_ok);
        assert forall|g2: int, r: int| 0 <= g2 < mem2.len() && 0 <= r < mem2[g2].len() implies #[trigger] mem2[g2][r] < q + 1 by {
            if g2 != g || r < ms.len() {
                assert(mem2[g2][r] == mem[g2][r]);
            }
        }
        assert forall|g1: int, r1: int, g2: int, r2: int| 0 <= g1 < mem2.len() && 0 <= r1 < mem2[g1].len() && 0 <= g2 < mem2.len()
            && 0 <= r2 < mem2[g2].len() && #[trigger] mem2[g1][r1] == #[trigger] mem2[g2][r2] implies g1 == g2 && r1 == r2 by {
            let new1 = g1 == g && r1 == ms.len();
            let new2 = g2 == g && r2 == ms.len();
            if !new1 { assert(mem2[g1][r1] == mem[g1][r1]); assert(mem[g1][r1] < bnd); }
            if !new2 { assert(mem2[g2][r2] == mem[g2][r2]); assert(mem[g2][r2] < bnd); }
            if !new1 && !new2 {
                assert(mem[g1][r1] == mem[g2][r2]);
            }
        }
        assert forall|g2: int| 0 <= g2 < ng implies #[trigger] g3_ok(*pl, iv, n, p, sh, mem2[g2], b.rq@[g2] as int, b.gc@[g2] as int,
            b.gd@[g2] as int, b.ga@, g2 * pl.na, b.eh@[g2]) by {
            if g2 != g {
                assert(mem2[g2] == mem[g2]);
                assert(b.gc@[g2] == b0.gc@[g2]);
                assert(g3_ok(*pl, iv, n, p, sh, mem[g2], b0.rq@[g2] as int, b0.gc@[g2] as int, b0.gd@[g2] as int, b0.ga@, g2 * pl.na, b0.eh@[g2]));
                assert forall|j: int| 0 <= j < pl.na implies #[trigger] b.ga@[g2 * pl.na + j] == b0.ga@[g2 * pl.na + j] by {
                    lemma_cells_disj(g2, g as int, na as int, j);
                    crate::agent::aggregation::general_group_by::lemma_grid(g2, j, na as int, cap as int);
                }
                lemma_g3_frame(*pl, iv, n, p, sh, mem[g2], b0.rq@[g2] as int, b0.gc@[g2] as int, b0.gd@[g2] as int, b0.ga@, b.ga@,
                    g2 * pl.na, b0.eh@[g2]);
            } else {
                assert(mem2[g2] == ms2);
                assert forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 implies
                    cellv(pl.av@[j], pl.tys@[j], b.gc@[g2] as int, b.gc@[g2] as int, b.ga@[g2 * pl.na + j] as int, mvals(*pl, iv, ms2, j)) by {
                    assert(mvals(*pl, iv, ms2, j) =~= vs(j).push(aval(*pl, j, t)));
                }
                assert forall|r: int| 0 <= r < ms2.len() implies 0 <= #[trigger] ms2[r] < n && tgood(*pl, ids_tuple(iv, ms2[r]))
                    && hhash(pl.keys@, ids_tuple(iv, ms2[r])) == b.eh@[g2]
                    && hkrow(pl.keys@, ids_tuple(iv, ms2[r])) == hkrow(pl.keys@, ids_tuple(iv, b.rq@[g2] as int)) by {
                    if r < ms.len() {
                        assert(ms2[r] == ms[r]);
                    }
                }
            }
        }
        assert forall|g2: int, kp: int| 0 <= g2 < ng && 0 <= kp < pl.keys@.len() implies #[trigger] kw_ok(*pl, iv, b.rq@, b.kw@, g2, kp) by {
            assert(kw_ok(*pl, iv, b0.rq@, b0.kw@, g2, kp));
        }
        assert(hbuf3_ok(b, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int));
        assert(st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem2, pos, q + 1, ng as int, b));
    }
    true
}

/// The groups of partition `p` through the table (`false`: a collision, a full table, or not `m` entries).
#[verifier::spinoff_prover]
fn part_hash(pl: &HPlan, ids: &Vec<Vec<u32>>, outs: &Vec<HChunk>, n: usize, p: usize, m: usize, np: usize, sh: u32,
    cap: usize, tsz: usize, buf: &mut HBuf) -> (r: (usize, bool, Ghost<Seq<int>>, Ghost<Seq<int>>))
    requires
        hplan_wf(*pl),
        !pl.hasx,
        ids_len_ok(ids@, n as int),
        n < 0x1_0000_0000,
        outs_ok(*pl, ids@, n as int, np as int, sh, outs@),
        p < np,
        m <= cap,
        m < 0x1_0000_0000,
        cap < 0x1000_0000,
        1 <= tsz,
        tsz + HXTRA <= usize::MAX,
        hbuf3_ok(*old(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        r.1 ==> part_ok(*pl, ids@, n as int, p as int, sh, m as int, r.0 as int, r.3@, r.2@, final(buf).rq@, final(buf).gc@,
            final(buf).ga@, final(buf).gd@)
            && forall|g: int, kp: int| 0 <= g < r.0 && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, ids@, final(buf).rq@, final(buf).kw@, g, kp),
    no_unwind
{
    let ghost iv = ids@;
    let slen = tsz + HXTRA;
    let ghost b00 = *buf;
    let _kal = buf.ka.len();
    let mut z: usize = 0;
    while z < slen
        invariant
            z <= slen, slen == tsz + HXTRA, buf.ka@.len() == slen,
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            forall|s: int| 0 <= s < z ==> #[trigger] buf.ka@[s] == 0,
        decreases slen - z,
    {
        buf.ka[z] = 0;
        z = z + 1;
    }
    let ghost mut mem: Seq<Seq<int>> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut bnd: int = 0;
    proof {
        reveal(st_ok);
        reveal(tab_ok);
        reveal(mem_ok);
        assert(st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, 0, *buf));
    }
    let mut ng: usize = 0;
    let mut cnt: usize = 0;
    let nt = outs.len();
    let mut t: usize = 0;
    while t < nt
        invariant
            hplan_wf(*pl),
            !pl.hasx,
            ids@ == iv,
            ids_len_ok(iv, n as int),
            n < 0x1_0000_0000,
            outs_ok(*pl, iv, n as int, np as int, sh, outs@),
            nt == outs@.len(),
            p < np,
            m <= cap,
            m < 0x1_0000_0000,
            1 <= tsz,
            slen == tsz + HXTRA,
            t <= nt,
            st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf),
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            cap < 0x1000_0000,
            cnt == cat_src(mem, ng as int).len(),
            cnt <= m,
            t < nt ==> bnd <= outs@[t as int].lo,
        decreases nt - t,
    {
        let c = &outs[t];
        proof {
            assert(outs@[t as int].ok && chunk_ok(*pl, iv, np as int, sh, outs@[t as int]) && outs@[t as int].hi <= n);
        }
        let a = c.off[p];
        let b = c.off[p + 1];
        let len = c.hi - c.lo;
        proof {
            lemma_off_le(c.off@, np as int, p + 1, np as int);
            lemma_off_le(c.off@, np as int, p as int, p + 1);
            assert(b <= len);
        }
        let _pql = c.pq.len();
        let _phl = c.ph.len();
        let mut e = a;
        while e < b
            invariant
                hplan_wf(*pl),
                !pl.hasx,
                ids@ == iv,
                ids_len_ok(iv, n as int),
                n < 0x1_0000_0000,
                outs_ok(*pl, iv, n as int, np as int, sh, outs@),
                nt == outs@.len(),
                t < nt,
                *c == outs@[t as int],
                chunk_ok(*pl, iv, np as int, sh, *c),
                c.hi <= n,
                p < np,
                a == c.off@[p as int],
                b == c.off@[p + 1],
                a <= e <= b,
                b <= len,
                len == c.hi - c.lo,
                m <= cap,
                m < 0x1_0000_0000,
                1 <= tsz,
                slen == tsz + HXTRA,
                st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf),
                hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
                cap < 0x1000_0000,
                cnt == cat_src(mem, ng as int).len(),
                cnt <= m,
                e == a ==> bnd <= c.lo,
                e > a ==> bnd == c.pq@[e - 1] + 1,
                bnd <= c.hi,
            decreases b - e,
        {
            if cnt >= m || ng >= cap {
                return (0, false, Ghost(Seq::empty()), Ghost(Seq::empty()));
            }
            let q = c.pq[e];
            let h = c.ph[e];
            proof {
                assert(pent(*pl, iv, c.lo as int, c.hi as int, sh, p as int, c.pq@, c.ph@, c.px@, c.pa@, e as int));
                reveal(pent);
                if e > a {
                    assert(c.pq@[e - 1] < c.pq@[e as int]);
                }
                assert(ent_ok(*pl, iv, n as int, p as int, sh, q as int, h, c.pa@, len as int, e as int));
                reveal(st_ok);
                assert(1 <= tsz);
            }
            let (s, v, okp) = probe(&buf.ka, &buf.eh, h, tsz, Ghost(ng as int), Ghost(pos));
            if !okp {
                return (0, false, Ghost(Seq::empty()), Ghost(Seq::empty()));
            }
            if v == 0 {
                if !p3_new(pl, ids, &c.pa, len, e, q, h, s, ng, cap, tsz, buf, Ghost(n as int), Ghost(p as int), Ghost(sh),
                    Ghost(mem), Ghost(pos), Ghost(bnd)) {
                    return (0, false, Ghost(Seq::empty()), Ghost(Seq::empty()));
                }
                proof {
                    lemma_fl_push(mem, seq![q as int], ng as int);
                    let m2 = mem.push(seq![q as int]);
                    assert(cat_src(m2, ng + 1) == cat_src(m2, ng as int) + m2[ng as int]);
                    mem = m2;
                    pos = pos.push(s as int);
                }
                ng = ng + 1;
            } else {
                let g = (v - 1) as usize;
                if !p3_join(pl, ids, &c.pa, len, e, q, h, g, ng, cap, tsz, buf, Ghost(n as int), Ghost(p as int), Ghost(sh),
                    Ghost(mem), Ghost(pos), Ghost(bnd)) {
                    return (0, false, Ghost(Seq::empty()), Ghost(Seq::empty()));
                }
                proof {
                    lemma_fl_upd(mem, g as int, mem[g as int].push(q as int), ng as int);
                    mem = mem.update(g as int, mem[g as int].push(q as int));
                }
            }
            proof {
                bnd = q + 1;
            }
            cnt = cnt + 1;
            e = e + 1;
        }
        proof {
            if t + 1 < nt {
                assert(outs@[t as int].hi <= outs@[t + 1].lo);
            }
        }
        t = t + 1;
    }
    if cnt != m {
        return (0, false, Ghost(Seq::empty()), Ghost(Seq::empty()));
    }
    proof {
        lemma_st_part(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf, m as int);
        reveal(st_ok);
    }
    (ng, true, Ghost(gsts(mem, ng as int)), Ghost(cat_src(mem, ng as int)))
}

/// One hash pass-2 task: partition `p` (`m` entries) with a worker's buffers.
pub struct HTask3 {
    pub plan: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub outs: Arc<Vec<HChunk>>,
    pub n: usize,
    pub p: usize,
    pub m: usize,
    pub np: usize,
    pub sh: u32,
    pub cap: usize,
    pub tsz: usize,
    pub buf: HBuf,
}

impl WorkerTask for HTask3 {
    type Output = HPart;

    open spec fn pre(&self) -> bool {
        &&& hplan_wf(*self.plan)
        &&& !self.plan.hasx
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& self.n < 0x1_0000_0000
        &&& outs_ok(*self.plan, (*self.ids)@, self.n as int, self.np as int, self.sh, (*self.outs)@)
        &&& self.p < self.np
        &&& self.m <= self.cap
        &&& self.m < 0x1_0000_0000
        &&& self.cap < 0x1000_0000
        &&& 1 <= self.tsz
        &&& self.tsz + HXTRA <= usize::MAX
        &&& hbuf3_ok(self.buf, self.cap as int, self.tsz as int, self.plan.na as int, self.plan.keys@.len() as int)
    }

    open spec fn post(&self, out: HPart) -> bool {
        &&& hbuf3_ok(out.buf, self.cap as int, self.tsz as int, self.plan.na as int, self.plan.keys@.len() as int)
        &&& out.ok ==> part_ok(*self.plan, (*self.ids)@, self.n as int, self.p as int, self.sh, self.m as int, out.ng as int,
                out.src@, out.gst@, out.buf.rq@, out.buf.gc@, out.buf.ga@, out.buf.gd@)
            && forall|g: int, kp: int| 0 <= g < out.ng && 0 <= kp < self.plan.keys@.len() ==>
                #[trigger] kw_ok(*self.plan, (*self.ids)@, out.buf.rq@, out.buf.kw@, g, kp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: HPart) {
        let HTask3 { plan, ids, outs, n, p, m, np, sh, cap, tsz, buf } = self;
        let mut buf = buf;
        let pr: &HPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let orf: &Vec<HChunk> = &*outs;
        let (ng, ok, gst, src) = part_hash(pr, ir, orf, n, p, m, np, sh, cap, tsz, &mut buf);
        HPart { ng, buf, ok, gst, src }
    }
}

} // verus!
