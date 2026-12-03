//! The lineitem scan over the lookups of `psent` and `olook`: tasks over consecutive row ranges, each adding the
//! count, amount and absolute amount of its qualifying rows into a table of `ng x w` slots (group slot `g`, year
//! offset `i`: nation group `greps[g]`, year `ylo + i`; `gtab_ok`), then the merge of the tables in range order
//! (`merge_tables`) and the output entries (`gtable_entries`).
//!
//! A row qualifies only when its part and supplier keys have a partsupp record and its order key an order
//! (`lemma_qual_needs`); with both, it qualifies with the record's group, the order's year and the amount
//! (`lemma_qual_from`). Rows go in blocks through short loops (`stage_*`): the part filter (positional bitmap or
//! hashed key filter), warming reads, the record probe, warming reads, the order lookup, warming reads, the table.
//! A row the scan cannot place (a year outside the table, a value or amount beyond its bounds) stops the task
//! (`ok == false`). Each task allocates its block buffers and its table itself, on the pool thread that runs it.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::numeric::abs;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::put;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::lines::*;
use crate::agent::answer::*;
use crate::agent::columns::*;
use crate::agent::partmatch::*;
use crate::agent::entries::*;
use crate::agent::olook::*;
use crate::agent::psent::*;
use crate::agent::common::bits::*;
use crate::agent::common::split::*;
use crate::agent::common::zeroed::*;
use crate::agent::common::hindex::*;
use crate::agent::itab::*;
use crate::agent::sorting::*;

verus! {

/// Most table slots (`ng * w`).
pub const MAX_SLOTS: usize = 0x40_0000;

// ------------------------------------------------------------------------------------------------ rows

/// The record source of the scan.
pub open spec fn rec_src(ch: Arc<Vec<Vec<i64>>>, nch: usize) -> KeySrc { KeySrc::Chunks { ch, nch } }

/// A qualifying row has a record of its part and supplier keys and an order of its order key.
pub proof fn lemma_qual_needs(ks: KeySrc, greps: Seq<usize>, c: Cols, sv: StoresView, ps: Seq<Literal>, l: int)
    requires cols_ok(c, sv), recs_ok(ks, greps, sv, ps), 0 <= l < n_l(sv), line_qual(sv, ps, l),
    ensures ks_has(ks, lpk(sv)[l], lsk(sv)[l]), has_key(ok(sv), lok(sv)[l]),
{
    let q = l_ps(sv, l);
    lemma_key_row2(pspk(sv), pssk(sv), lpk(sv)[l], lsk(sv)[l]);
    assert(at2(pspk(sv), pssk(sv), lpk(sv)[l], lsk(sv)[l], q));
    assert(pspk(sv)[q] == lpk(sv)[l] && pssk(sv)[q] == lsk(sv)[l]);
    assert(ps_chain(sv, ps, q));
}

/// A row with a record of its keys and an order of its order key qualifies, with the record's group, the order's
/// year and the amount.
pub proof fn lemma_qual_from(v: Seq<i64>, i: int, greps: Seq<usize>, c: Cols, sv: StoresView, ps: Seq<Literal>, l: int, o: int)
    requires
        cols_ok(c, sv), 0 <= l < n_l(sv),
        rec_some(v, i, greps, sv, ps), r4(v, i, 0) == lpk(sv)[l], r4(v, i, 1) == lsk(sv)[l],
        0 <= o < n_o(sv), ok(sv)[o] == lok(sv)[l],
    ensures ({
        &&& line_qual(sv, ps, l)
        &&& 0 <= r4(v, i, 3) < greps.len() && grp(sv, l) == greps[r4(v, i, 3) as int] as int
        &&& yr(sv, l) == day_year(od(sv)[o])
        &&& line_val(sv, l) == amount(lpr(sv)[l] as int, ldc(sv)[l] as int, r4(v, i, 2) as int, lqt(sv)[l] as int)
    }),
{
    let q = choose|q: int| #[trigger] rec_is(v, i, q, greps, sv, ps);
    assert(at2(pspk(sv), pssk(sv), lpk(sv)[l], lsk(sv)[l], q));
    assert(has_key2(pspk(sv), pssk(sv), lpk(sv)[l], lsk(sv)[l]));
    lemma_key_row2(pspk(sv), pssk(sv), lpk(sv)[l], lsk(sv)[l]);
    assert(l_ps(sv, l) == q);
    lemma_key_row(pk(sv), lpk(sv)[l]);
    lemma_key_row(sk(sv), lsk(sv)[l]);
    assert(has_key(ok(sv), lok(sv)[l]));
    lemma_key_row(ok(sv), lok(sv)[l]);
    assert(l_ord(sv, l) == o);
}

// ------------------------------------------------------------------------------------------------ the table

/// The table holds the rows `lo..x`: slot `ix` the count and amount of group `greps[ix / w]`, year
/// `ylo + ix % w`; every qualifying row of them is inside the table; `mass` is their absolute amount.
pub open spec fn gtab_ok(acc: Seq<i128>, cnt: Seq<u64>, mass: u128, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, lo: int, x: int) -> bool
{
    &&& w >= 1 && acc.len() == greps.len() * w && cnt.len() == greps.len() * w
    &&& forall|ix: int| 0 <= ix < acc.len() ==> #[trigger] acc[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x)
        && cnt[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x)
    &&& forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x) > 0 ==>
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w
    &&& mass as int == msum(sv, ps, lo, x) && mass as int <= i128_max()
}

/// The group representatives are distinct.
pub open spec fn greps_distinct(greps: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < greps.len() && 0 <= j < greps.len() && greps[i] == greps[j] ==> i == j
}

/// The slot of group slot `g`, year offset `yi`.
pub proof fn lemma_gslot(g: int, yi: int, w: int, ng: int)
    requires 0 <= g < ng, 0 <= yi < w,
    ensures 0 <= g * w + yi < ng * w, (g * w + yi) / w == g, (g * w + yi) % w == yi,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(g * w + yi, w, g, yi);
    assert(0 <= g * w) by (nonlinear_arith) requires 0 <= g, 0 <= w;
    assert(g * w + w <= ng * w) by (nonlinear_arith) requires g + 1 <= ng, 0 <= w;
}

/// Zero table over the empty range.
pub proof fn lemma_gtab_empty(acc: Seq<i128>, cnt: Seq<u64>, greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int)
    requires w >= 1, acc == Seq::new((greps.len() * w) as nat, |_i: int| 0i128), cnt == Seq::new((greps.len() * w) as nat, |_i: int| 0u64),
    ensures gtab_ok(acc, cnt, 0, greps, ylo, w, sv, ps, lo, lo),
{
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, lo) > 0 implies
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {}
}

/// One more row.
pub proof fn lemma_tsum_next(sv: StoresView, ps: Seq<Literal>, a: int, y: int, wv: int, lo: int, x: int)
    requires lo <= x,
    ensures tsum(sv, ps, a, y, wv, lo, x + 1) == tsum(sv, ps, a, y, wv, lo, x) + tterm(sv, ps, a, y, wv, x),
{
}

/// A row that does not qualify leaves the table as it is.
pub proof fn lemma_gtab_skip(acc: Seq<i128>, cnt: Seq<u64>, mass: u128, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, lo: int, x: int)
    requires gtab_ok(acc, cnt, mass, greps, ylo, w, sv, ps, lo, x), lo <= x, !line_qual(sv, ps, x),
    ensures gtab_ok(acc, cnt, mass, greps, ylo, w, sv, ps, lo, x + 1),
{
    assert forall|ix: int| 0 <= ix < acc.len() implies #[trigger] acc[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x + 1)
        && cnt[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x + 1) by {
        assert(acc[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x));
        lemma_tsum_next(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x);
        lemma_tsum_next(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x);
        assert(tterm(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, x) == 0);
        assert(tterm(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, x) == 0);
    }
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x + 1) > 0 implies
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {
        lemma_tsum_next(sv, ps, a, y, 0, lo, x);
    }
}

/// One qualifying row `x` of group slot `g`, year offset `yi` and amount `v`: the table with the row added.
pub proof fn lemma_gtab_add(acc: Seq<i128>, cnt: Seq<u64>, mass: u128, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, lo: int, x: int, g: int, yi: int, v: int, acc2: Seq<i128>, cnt2: Seq<u64>, mass2: u128)
    requires
        gtab_ok(acc, cnt, mass, greps, ylo, w, sv, ps, lo, x), lo <= x, greps_distinct(greps),
        line_qual(sv, ps, x), 0 <= g < greps.len(), grp(sv, x) == greps[g] as int, yr(sv, x) == ylo + yi, line_val(sv, x) == v,
        0 <= yi < w,
        acc2 == acc.update(g * w + yi, (acc[g * w + yi] + v) as i128),
        cnt2 == cnt.update(g * w + yi, (cnt[g * w + yi] + 1) as u64),
        acc[g * w + yi] + v <= i128::MAX, acc[g * w + yi] + v >= i128::MIN, cnt[g * w + yi] + 1 <= u64::MAX,
        mass2 as int == mass + abs(v), mass2 as int <= i128_max(),
    ensures gtab_ok(acc2, cnt2, mass2, greps, ylo, w, sv, ps, lo, x + 1),
{
    let ix0 = g * w + yi;
    lemma_gslot(g, yi, w, greps.len() as int);
    assert forall|ix: int| 0 <= ix < acc2.len() implies #[trigger] acc2[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x + 1)
        && cnt2[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x + 1) by {
        assert(acc[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x));
        lemma_gtab_add_ix(acc, cnt, greps, ylo, w, sv, ps, lo, x, g, yi, v, acc2, cnt2, ix);
    }
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, x + 1) > 0 implies
        exists|g2: int| 0 <= g2 < greps.len() && greps[g2] == a && ylo <= y < ylo + w by {
        lemma_tsum_next(sv, ps, a, y, 0, lo, x);
        if !(a == greps[g] as int && y == ylo + yi) {
            assert(tterm(sv, ps, a, y, 0, x) == 0);
        }
    }
}

/// Slot `ix` after adding row `x` at slot `g * w + yi`.
proof fn lemma_gtab_add_ix(acc: Seq<i128>, cnt: Seq<u64>, greps: Seq<usize>, ylo: int, w: int,
    sv: StoresView, ps: Seq<Literal>, lo: int, x: int, g: int, yi: int, v: int, acc2: Seq<i128>, cnt2: Seq<u64>, ix: int)
    requires
        w >= 1, acc.len() == greps.len() * w, cnt.len() == greps.len() * w, 0 <= ix < acc.len(), lo <= x, greps_distinct(greps),
        acc[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x),
        cnt[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x),
        line_qual(sv, ps, x), 0 <= g < greps.len(), grp(sv, x) == greps[g] as int, yr(sv, x) == ylo + yi, line_val(sv, x) == v,
        0 <= yi < w,
        acc2 == acc.update(g * w + yi, (acc[g * w + yi] + v) as i128),
        cnt2 == cnt.update(g * w + yi, (cnt[g * w + yi] + 1) as u64),
        acc[g * w + yi] + v <= i128::MAX, acc[g * w + yi] + v >= i128::MIN, cnt[g * w + yi] + 1 <= u64::MAX,
    ensures
        acc2[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, x + 1),
        cnt2[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, x + 1),
{
    let ix0 = g * w + yi;
    lemma_gslot(g, yi, w, greps.len() as int);
    let gi = ix / w;
    let yj = ix % w;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ix, w);
    assert(0 <= yj < w);
    assert(0 <= gi < greps.len()) by (nonlinear_arith) requires 0 <= ix < greps.len() * w, w >= 1, gi == ix / w;
    lemma_tsum_next(sv, ps, greps[gi] as int, ylo + yj, 1, lo, x);
    lemma_tsum_next(sv, ps, greps[gi] as int, ylo + yj, 0, lo, x);
    if ix == ix0 {
        assert(gi == g && yj == yi);
    } else {
        if greps[gi] as int == greps[g] as int && yj == yi {
            assert(gi == g);
            assert(gi * w == w * gi) by (nonlinear_arith);
            assert(ix == gi * w + yj);
        }
        assert(tterm(sv, ps, greps[gi] as int, ylo + yj, 1, x) == 0);
        assert(tterm(sv, ps, greps[gi] as int, ylo + yj, 0, x) == 0);
    }
}

/// Tables of adjacent ranges add.
pub proof fn lemma_gtab_merge(a1: Seq<i128>, c1: Seq<u64>, m1: u128, a2: Seq<i128>, c2: Seq<u64>, m2: u128,
    greps: Seq<usize>, ylo: int, w: int, sv: StoresView, ps: Seq<Literal>, lo: int, mid: int, hi: int,
    a3: Seq<i128>, c3: Seq<u64>, m3: u128)
    requires
        gtab_ok(a1, c1, m1, greps, ylo, w, sv, ps, lo, mid), gtab_ok(a2, c2, m2, greps, ylo, w, sv, ps, mid, hi), lo <= mid <= hi,
        a3.len() == a1.len(), c3.len() == a1.len(),
        forall|ix: int| 0 <= ix < a1.len() ==> #[trigger] a3[ix] as int == a1[ix] + a2[ix] && c3[ix] as int == c1[ix] + c2[ix],
        m3 as int == m1 + m2, m3 as int <= i128_max(),
    ensures gtab_ok(a3, c3, m3, greps, ylo, w, sv, ps, lo, hi),
{
    lemma_msum_split(sv, ps, lo, mid, hi);
    assert forall|ix: int| 0 <= ix < a3.len() implies #[trigger] a3[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, hi)
        && c3[ix] as int == tsum(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, hi) by {
        lemma_tsum_split(sv, ps, greps[ix / w] as int, ylo + ix % w, 1, lo, mid, hi);
        lemma_tsum_split(sv, ps, greps[ix / w] as int, ylo + ix % w, 0, lo, mid, hi);
    }
    assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 0, lo, hi) > 0 implies
        exists|g: int| 0 <= g < greps.len() && greps[g] == a && ylo <= y < ylo + w by {
        lemma_tsum_split(sv, ps, a, y, 0, lo, mid, hi);
        lemma_tsum_bounds(sv, ps, a, y, lo, mid);
        lemma_tsum_bounds(sv, ps, a, y, mid, hi);
        if tsum(sv, ps, a, y, 0, lo, mid) > 0 {} else { assert(tsum(sv, ps, a, y, 0, mid, hi) > 0); }
    }
}

// ------------------------------------------------------------------------------------------------ the stages

/// Rows per block of the staged scan (the buffers' length).
pub const SBLK: usize = 512;

/// The checksum value at which a block is one row long (every block length is correct; testing the checksum keeps
/// the warming reads in the compiled code). The checksum is an XOR of values read from the data. When the XOR over
/// all tasks equals this value, `merge_tables` answers `None` and the query takes the general path (`general`);
/// in `semi::semi_scan` the same test only sends the query to `scan_all`.
pub const ONE_ROW_TOUCH: u64 = 0x9E37_79B9_7F4A_7C15;

/// The block buffers of a task: candidate offsets, record ids, orders rows.
pub struct SBufs {
    pub cand: Vec<u32>,
    pub rid: Vec<u64>,
    pub orow: Vec<u64>,
}

pub open spec fn sbufs_ok(b: SBufs) -> bool {
    b.cand@.len() == SBLK && b.rid@.len() == SBLK && b.orow@.len() == SBLK
}

/// The block buffers of one task, allocated by the task that uses them.
pub fn new_sbufs() -> (b: SBufs)
    ensures sbufs_ok(b),
{
    SBufs { cand: zeros_u32(SBLK), rid: zeros_u64(SBLK), orow: zeros_u64(SBLK) }
}

/// The facts every stage reads: the columns, the record source and its index and filter, the part filter.
pub open spec fn scan_ctx(c: Cols, bits: Seq<u64>, ppos: bool, pbase: i64, kf: KFilter, hps: HIndex, ks: KeySrc,
    greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>) -> bool
{
    &&& cols_ok(c, sv) && recs_ok(ks, greps, sv, ps) && hidx_ok(hps, ks) && kf_ok(kf, ks)
    &&& ppos ==> positional(pk(sv), pbase as int) && 0 <= pbase && pbase + c.np < i64::MAX && bits_ok(bits, sv, ps)
}

/// The rows between candidate `i - 1` and candidate `i`.
pub open spec fn gap_lo(cand: Seq<u32>, b0: int, i: int) -> int { if i == 0 { b0 } else { b0 + cand[i - 1] + 1 } }
pub open spec fn gap_hi(cand: Seq<u32>, n: int, b0: int, b1: int, i: int) -> int { if i < n { b0 + cand[i] } else { b1 } }

/// Row `l` has no record of its part and supplier keys.
pub open spec fn no_rec(ks: KeySrc, sv: StoresView, l: int) -> bool { !ks_has(ks, lpk(sv)[l], lsk(sv)[l]) }

/// `cand[..n]` lists, in increasing order, offsets from `b0` of rows of `b0..b1`; every other row of `b0..b1` has no
/// record of its keys.
pub open spec fn cands_ok(cand: Seq<u32>, n: int, b0: int, b1: int, ks: KeySrc, sv: StoresView) -> bool {
    &&& 0 <= n <= cand.len() && n <= b1 - b0 && b0 <= b1
    &&& forall|i: int| 0 <= i < n ==> b0 + #[trigger] cand[i] < b1
    &&& forall|i: int, j: int| 0 <= i < j < n ==> cand[i] < cand[j]
    &&& forall|i: int, l: int| #[trigger] in_gap(cand, n, b0, b1, i, l) ==> no_rec(ks, sv, l)
}

/// Row `l` lies in gap `i`.
pub open spec fn in_gap(cand: Seq<u32>, n: int, b0: int, b1: int, i: int, l: int) -> bool {
    0 <= i <= n && gap_lo(cand, b0, i) <= l < gap_hi(cand, n, b0, b1, i)
}

/// A row whose part key does not match has no record.
proof fn lemma_filtered(ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>, l: int)
    requires recs_ok(ks, greps, sv, ps), 0 <= l < n_l(sv), !key_matches(sv, ps, lpk(sv)[l]),
    ensures no_rec(ks, sv, l),
{
    if ks_has(ks, lpk(sv)[l], lsk(sv)[l]) {
        let id = choose|id: int| #[trigger] ks_valid(ks, id) && ks_k1(ks, id) == lpk(sv)[l] && ks_k2(ks, id) == lsk(sv)[l];
        let v = ks->ch@[id / (HI as int)]@;
        let i = id % (HI as int);
        assert(rec_some(v, i, greps, sv, ps));
        let q = choose|q: int| #[trigger] rec_is(v, i, q, greps, sv, ps);
        assert(ks_k1(ks, id) == v[4 * i]);
    }
}

/// Stage 1: the rows of `b0..b1` that pass the part filter (positional bitmap or hashed key filter), as offsets.
pub fn stage_filter2(c: &Cols, bits: &Vec<u64>, ppos: bool, pbase: i64, kf: &KFilter, ks: &KeySrc, b0: usize, b1: usize,
    cand: &mut Vec<u32>, Ghost(hps): Ghost<HIndex>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (n: usize)
    requires b0 <= b1 <= c.nl, b1 - b0 <= SBLK, old(cand)@.len() == SBLK, scan_ctx(*c, bits@, ppos, pbase, *kf, hps, *ks, greps, sv, ps),
    ensures final(cand)@.len() == SBLK, cands_ok(final(cand)@, n as int, b0 as int, b1 as int, *ks, sv),
    no_unwind
{
    let np = c.np;
    let mut n: usize = 0;
    let mut l = b0;
    while l < b1
        invariant
            b0 <= l <= b1, b1 <= c.nl, b1 - b0 <= SBLK, cand@.len() == SBLK, n <= l - b0, np == c.np,
            scan_ctx(*c, bits@, ppos, pbase, *kf, hps, *ks, greps, sv, ps),
            cands_ok(cand@, n as int, b0 as int, l as int, *ks, sv),
        decreases b1 - l,
    {
        let pkl = c.lpart[l];
        let pass = if ppos {
            proof { lemma_positional(pk(sv), pbase as int, pkl); }
            if pkl < pbase || pkl - pbase >= np as i64 {
                false
            } else {
                let r = (pkl - pbase) as usize;
                proof { assert(word_bit(bits@, r as int) == match_bit(sv, ps, r as int)); }
                (bits[r / 64] >> ((r % 64) as u64)) & 1 == 1
            }
        } else {
            kf_test(kf, ks, pkl)
        };
        let ghost c0 = cand@;
        if pass {
            put(cand, n, (l - b0) as u32);
            proof {
                assert forall|i: int, x: int| #[trigger] in_gap(cand@, n + 1, b0 as int, l + 1, i, x) implies no_rec(*ks, sv, x) by {
                    if i < n {
                        assert(in_gap(c0, n as int, b0 as int, l as int, i, x));
                        assert(gap_lo(cand@, b0 as int, i) == gap_lo(c0, b0 as int, i));
                        assert(gap_hi(cand@, n + 1, b0 as int, l + 1, i) == gap_hi(c0, n as int, b0 as int, l as int, i));
                    } else if i == n {
                        assert(gap_lo(cand@, b0 as int, i) == gap_lo(c0, b0 as int, i));
                        assert(gap_hi(c0, n as int, b0 as int, l as int, i) == l);
                        assert(in_gap(c0, n as int, b0 as int, l as int, i, x));
                    }
                }
            }
            n = n + 1;
        } else {
            proof {
                if ppos {
                    if key_matches(sv, ps, pkl) { lemma_key_row(pk(sv), pkl); }
                    lemma_filtered(*ks, greps, sv, ps, l as int);
                }
                assert(no_rec(*ks, sv, l as int));
                assert forall|i: int, x: int| #[trigger] in_gap(cand@, n as int, b0 as int, l + 1, i, x) implies no_rec(*ks, sv, x) by {
                    if x < l {
                        if i < n { assert(gap_hi(cand@, n as int, b0 as int, l + 1, i) == gap_hi(c0, n as int, b0 as int, l as int, i)); }
                        else { assert(gap_hi(c0, n as int, b0 as int, l as int, i) == l); }
                        assert(in_gap(c0, n as int, b0 as int, l as int, i, x));
                    }
                }
            }
        }
        l = l + 1;
    }
    n
}

/// Warming: the record table's home slots of the candidates.
pub fn stage_touch_ps(c: &Cols, hps: &HIndex, ks: &KeySrc, b0: usize, cand: &Vec<u32>, n: usize, Ghost(sv): Ghost<StoresView>) -> (t: u64)
    requires hidx_ok(*hps, *ks), n <= cand@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= cand@.len(), hidx_ok(*hps, *ks), cols_ok(*c, sv),
        decreases n - i,
    {
        let x = cand[i] as usize;
        if b0 < c.nl && x < c.nl - b0 {
            let l = b0 + x;
            t = t ^ touch(hps, ks, c.lpart[l], c.lsupp[l]);
        }
        i = i + 1;
    }
    t
}

/// Warming: the records at the candidates' home slots, and the lineitem values the later stages read.
pub fn stage_touch_rec(c: &Cols, hps: &HIndex, ks: &KeySrc, b0: usize, cand: &Vec<u32>, n: usize, Ghost(sv): Ghost<StoresView>) -> (t: u64)
    requires hidx_ok(*hps, *ks), ks_wf(*ks), n <= cand@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= cand@.len(), hidx_ok(*hps, *ks), ks_wf(*ks), cols_ok(*c, sv),
        decreases n - i,
    {
        let x = cand[i] as usize;
        if b0 < c.nl && x < c.nl - b0 {
            let l = b0 + x;
            t = t ^ touch_rec(hps, ks, c.lpart[l], c.lsupp[l]);
            t = t ^ (c.lokey[l] as u64) ^ (c.lprice[l] as u64) ^ (c.ldisc[l] as u64) ^ (c.lqty[l] as u64);
        }
        i = i + 1;
    }
    t
}

/// Warming for the hit pass: the records at the candidates' home slots and the candidates' order keys only (the
/// amount columns are read later, for the rows with a record alone).
pub fn stage_touch_rec_keys(c: &Cols, hps: &HIndex, ks: &KeySrc, b0: usize, cand: &Vec<u32>, n: usize, Ghost(sv): Ghost<StoresView>) -> (t: u64)
    requires hidx_ok(*hps, *ks), ks_wf(*ks), n <= cand@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= cand@.len(), hidx_ok(*hps, *ks), ks_wf(*ks), cols_ok(*c, sv),
        decreases n - i,
    {
        let x = cand[i] as usize;
        if b0 < c.nl && x < c.nl - b0 {
            let l = b0 + x;
            t = t ^ touch_rec(hps, ks, c.lpart[l], c.lsupp[l]);
            t = t ^ (c.lokey[l] as u64);
        }
        i = i + 1;
    }
    t
}

/// `rid[..n]` gives each candidate's record id, `u64::MAX` when no record has its keys.
pub open spec fn rids_ok(rid: Seq<u64>, cand: Seq<u32>, n: int, b0: int, ks: KeySrc, sv: StoresView) -> bool {
    &&& n <= rid.len()
    &&& forall|i: int| 0 <= i < n && (#[trigger] rid[i]) != u64::MAX ==> ks_valid(ks, rid[i] as int)
        && ks_k1(ks, rid[i] as int) == lpk(sv)[b0 + cand[i]] && ks_k2(ks, rid[i] as int) == lsk(sv)[b0 + cand[i]]
    &&& forall|i: int| 0 <= i < n && (#[trigger] rid[i]) == u64::MAX ==> no_rec(ks, sv, b0 + cand[i])
}

/// `rid[..n]` gives each candidate's record position in `it` (an inline table, or the record chunks themselves),
/// `u64::MAX` when no record has its keys.
pub open spec fn irids_ok(rid: Seq<u64>, cand: Seq<u32>, n: int, b0: int, it: Seq<Vec<i64>>, ks: KeySrc, greps: Seq<usize>,
    sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& n <= rid.len()
    &&& forall|i: int| 0 <= i < n && (#[trigger] rid[i]) != u64::MAX ==>
        irec(it, rid[i] as int, greps, sv, ps, lpk(sv)[b0 + cand[i]], lsk(sv)[b0 + cand[i]])
    &&& forall|i: int| 0 <= i < n && (#[trigger] rid[i]) == u64::MAX ==> no_rec(ks, sv, b0 + cand[i])
}

/// Record ids of the chunks are positions in the chunks.
pub proof fn lemma_irids(rid: Seq<u64>, cand: Seq<u32>, n: int, b0: int, ks: KeySrc, greps: Seq<usize>, sv: StoresView, ps: Seq<Literal>)
    requires rids_ok(rid, cand, n, b0, ks, sv), recs_ok(ks, greps, sv, ps),
    ensures irids_ok(rid, cand, n, b0, ks->ch@, ks, greps, sv, ps),
{
    assert forall|i: int| 0 <= i < n && (#[trigger] rid[i]) != u64::MAX implies
        irec(ks->ch@, rid[i] as int, greps, sv, ps, lpk(sv)[b0 + cand[i]], lsk(sv)[b0 + cand[i]]) by {
        assert(ks_valid(ks, rid[i] as int));
    }
}

/// Warming with the inline table: the candidates' home slots, and the lineitem values the later stages read.
pub fn stage_touch_it(c: &Cols, hps: &HIndex, it: &Vec<Vec<i64>>, b0: usize, cand: &Vec<u32>, n: usize, Ghost(ks): Ghost<KeySrc>,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (t: u64)
    requires hidx_ok(*hps, ks), itab_ok(it@, *hps, ks, greps, sv, ps), n <= cand@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant hidx_ok(*hps, ks), itab_ok(it@, *hps, ks, greps, sv, ps), n <= cand@.len(), cols_ok(*c, sv),
        decreases n - i,
    {
        let x = cand[i] as usize;
        if b0 < c.nl && x < c.nl - b0 {
            let l = b0 + x;
            t = t ^ itouch(hps, it, c.lpart[l], c.lsupp[l], Ghost(ks), Ghost(greps), Ghost(sv), Ghost(ps));
            t = t ^ (c.lokey[l] as u64) ^ (c.lprice[l] as u64) ^ (c.ldisc[l] as u64) ^ (c.lqty[l] as u64);
        }
        i = i + 1;
    }
    t
}

/// Stage 2 with the inline table: each candidate's record position (`u64::MAX`: no record has its keys).
pub fn stage_find_it(c: &Cols, hps: &HIndex, it: &Vec<Vec<i64>>, b0: usize, b1: usize, cand: &Vec<u32>, n: usize, rid: &mut Vec<u64>,
    Ghost(ks): Ghost<KeySrc>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    requires
        hidx_ok(*hps, ks), ks_wf(ks), itab_ok(it@, *hps, ks, greps, sv, ps), cols_ok(*c, sv), old(rid)@.len() == SBLK, n <= SBLK,
        b1 <= c.nl, cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv),
    ensures final(rid)@.len() == SBLK, irids_ok(final(rid)@, cand@, n as int, b0 as int, it@, ks, greps, sv, ps),
    no_unwind
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, rid@.len() == SBLK, n <= SBLK, hidx_ok(*hps, ks), ks_wf(ks), itab_ok(it@, *hps, ks, greps, sv, ps),
            cols_ok(*c, sv), b1 <= c.nl, cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv),
            irids_ok(rid@, cand@, i as int, b0 as int, it@, ks, greps, sv, ps),
        decreases n - i,
    {
        let l = b0 + cand[i] as usize;
        let r = ifind(hps, it, Ghost(ks), c.lpart[l], c.lsupp[l], Ghost(greps), Ghost(sv), Ghost(ps));
        let ghost r0 = rid@;
        put(rid, i, r);
        proof {
            assert forall|j: int| 0 <= j < i + 1 && (#[trigger] rid@[j]) != u64::MAX implies
                irec(it@, rid@[j] as int, greps, sv, ps, lpk(sv)[b0 + cand@[j]], lsk(sv)[b0 + cand@[j]]) by {
                if j < i { assert(rid@[j] == r0[j]); }
            }
            assert forall|j: int| 0 <= j < i + 1 && (#[trigger] rid@[j]) == u64::MAX implies no_rec(ks, sv, b0 + cand@[j]) by {
                if j < i { assert(rid@[j] == r0[j]); }
            }
        }
        i = i + 1;
    }
}

/// Stage 2: each candidate's record id (`u64::MAX`: no record has its part and supplier keys).
pub fn stage_find_ps(c: &Cols, hps: &HIndex, ks: &KeySrc, b0: usize, b1: usize, cand: &Vec<u32>, n: usize, rid: &mut Vec<u64>,
    Ghost(sv): Ghost<StoresView>)
    requires
        hidx_ok(*hps, *ks), ks_wf(*ks), ks is Chunks, cols_ok(*c, sv), old(rid)@.len() == SBLK, n <= SBLK, b1 <= c.nl,
        cands_ok(cand@, n as int, b0 as int, b1 as int, *ks, sv),
    ensures final(rid)@.len() == SBLK, rids_ok(final(rid)@, cand@, n as int, b0 as int, *ks, sv),
    no_unwind
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, rid@.len() == SBLK, n <= SBLK, hidx_ok(*hps, *ks), ks_wf(*ks), ks is Chunks, cols_ok(*c, sv), b1 <= c.nl,
            cands_ok(cand@, n as int, b0 as int, b1 as int, *ks, sv),
            rids_ok(rid@, cand@, i as int, b0 as int, *ks, sv),
        decreases n - i,
    {
        let l = b0 + cand[i] as usize;
        let r = match find(hps, ks, c.lpart[l], c.lsupp[l]) {
            Some(id) => {
                proof { assert(id as int / (HI as int) < 64); assert(id < u64::MAX); }
                id
            },
            None => u64::MAX,
        };
        let ghost r0 = rid@;
        put(rid, i, r);
        proof {
            assert forall|j: int| 0 <= j < i + 1 && (#[trigger] rid@[j]) != u64::MAX implies ks_valid(*ks, rid@[j] as int)
                && ks_k1(*ks, rid@[j] as int) == lpk(sv)[b0 + cand@[j]] && ks_k2(*ks, rid@[j] as int) == lsk(sv)[b0 + cand@[j]] by {
                if j < i { assert(rid@[j] == r0[j]); }
            }
            assert forall|j: int| 0 <= j < i + 1 && (#[trigger] rid@[j]) == u64::MAX implies no_rec(*ks, sv, b0 + cand@[j]) by {
                if j < i { assert(rid@[j] == r0[j]); }
            }
        }
        i = i + 1;
    }
}

/// Warming: near the orders rows of the candidates with a record.
pub fn stage_touch_o(c: &Cols, ol: &OLook, b0: usize, cand: &Vec<u32>, rid: &Vec<u64>, n: usize, Ghost(sv): Ghost<StoresView>) -> (t: u64)
    requires olook_ok(*ol, *c), n <= cand@.len(), n <= rid@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= cand@.len(), n <= rid@.len(), olook_ok(*ol, *c), cols_ok(*c, sv),
        decreases n - i,
    {
        let x = cand[i] as usize;
        if rid[i] != u64::MAX && b0 < c.nl && x < c.nl - b0 {
            t = t ^ olook_touch(ol, c, c.lokey[b0 + x]);
        }
        i = i + 1;
    }
    t
}

/// `orow[..n]`: each candidate with a record has its orders row, `u64::MAX` when no order has its key.
pub open spec fn orows_ok(orow: Seq<u64>, rid: Seq<u64>, cand: Seq<u32>, n: int, b0: int, sv: StoresView) -> bool {
    &&& n <= orow.len()
    &&& forall|i: int| 0 <= i < n && rid[i] != u64::MAX && (#[trigger] orow[i]) != u64::MAX ==>
        orow[i] < n_o(sv) && ok(sv)[orow[i] as int] == lok(sv)[b0 + cand[i]]
    &&& forall|i: int| 0 <= i < n && rid[i] != u64::MAX && (#[trigger] orow[i]) == u64::MAX ==> !has_key(ok(sv), lok(sv)[b0 + cand[i]])
}

/// Stage 3: each candidate's orders row (`u64::MAX`: no record, or no order has its key).
pub fn stage_find_o(c: &Cols, ol: &OLook, b0: usize, b1: usize, cand: &Vec<u32>, rid: &Vec<u64>, n: usize, orow: &mut Vec<u64>,
    Ghost(ks): Ghost<KeySrc>, Ghost(sv): Ghost<StoresView>)
    requires
        olook_ok(*ol, *c), cols_ok(*c, sv), n <= rid@.len(), old(orow)@.len() == SBLK, n <= SBLK, b1 <= c.nl,
        cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv),
        forall|i: int| 0 <= i < n && rid@[i] != u64::MAX ==> #[trigger] ol_covers(*ol, lok(sv)[b0 + cand@[i]]),
    ensures final(orow)@.len() == SBLK, orows_ok(final(orow)@, rid@, cand@, n as int, b0 as int, sv),
    no_unwind
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, n <= rid@.len(), orow@.len() == SBLK, n <= SBLK, olook_ok(*ol, *c), cols_ok(*c, sv), b1 <= c.nl,
            cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv),
            forall|i: int| 0 <= i < n && rid@[i] != u64::MAX ==> #[trigger] ol_covers(*ol, lok(sv)[b0 + cand@[i]]),
            orows_ok(orow@, rid@, cand@, i as int, b0 as int, sv),
        decreases n - i,
    {
        let l = b0 + cand[i] as usize;
        let o = if rid[i] != u64::MAX {
            proof { assert(ol_covers(*ol, lok(sv)[b0 + cand@[i as int]])); }
            match olook_find(ol, c, c.lokey[l]) { Some(o) => o as u64, None => u64::MAX }
        } else { u64::MAX };
        let ghost o0 = orow@;
        put(orow, i, o);
        proof {
            assert forall|j: int| 0 <= j < i + 1 && rid@[j] != u64::MAX && (#[trigger] orow@[j]) != u64::MAX implies
                orow@[j] < n_o(sv) && ok(sv)[orow@[j] as int] == lok(sv)[b0 + cand@[j]] by {
                if j < i { assert(orow@[j] == o0[j]); }
            }
            assert forall|j: int| 0 <= j < i + 1 && rid@[j] != u64::MAX && (#[trigger] orow@[j]) == u64::MAX implies
                !has_key(ok(sv), lok(sv)[b0 + cand@[j]]) by {
                if j < i { assert(orow@[j] == o0[j]); }
            }
        }
        i = i + 1;
    }
}

/// Warming: the order dates of the candidates with an orders row.
pub fn stage_touch_od(c: &Cols, orow: &Vec<u64>, n: usize, Ghost(sv): Ghost<StoresView>) -> (t: u64)
    requires n <= orow@.len(), cols_ok(*c, sv),
    no_unwind
{
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n <= orow@.len(), cols_ok(*c, sv),
        decreases n - i,
    {
        let o = orow[i];
        if o < c.no as u64 {
            t = t ^ (c.odate[o as usize] as u64);
        }
        i = i + 1;
    }
    t
}

/// The amount of a row from checked operands (`None` beyond the declared bounds).
pub fn amount_exec(price: i128, disc: i128, cost: i64, qty: i128) -> (r: Option<i128>)
    ensures r matches Some(v) ==> v as int == amount(price as int, disc as int, cost as int, qty as int)
        && -0x20_0000_0000_0000_0000_0000_0000 < v < 0x20_0000_0000_0000_0000_0000_0000,
    no_unwind
{
    if price <= -1_000_000_000_000_000 || price >= 1_000_000_000_000_000 || disc <= -1_000_000_000_000_000
        || disc >= 1_000_000_000_000_000 || qty <= -1_000_000_000_000_000 || qty >= 1_000_000_000_000_000
        || cost <= -1_000_000_000_000_000 || cost >= 1_000_000_000_000_000 {
        return None;
    }
    proof {
        assert(-1_000_000_000_000_000 * 1_000_000_000_000_100 < price * (100 - disc) < 1_000_000_000_000_000 * 1_000_000_000_000_100)
            by (nonlinear_arith) requires -1_000_000_000_000_000 < price < 1_000_000_000_000_000,
                -1_000_000_000_000_000 < disc < 1_000_000_000_000_000;
        assert(-1_000_000_000_000_000 * 1_000_000_000_000_000 < cost * qty < 1_000_000_000_000_000 * 1_000_000_000_000_000)
            by (nonlinear_arith) requires -1_000_000_000_000_000 < cost < 1_000_000_000_000_000,
                -1_000_000_000_000_000 < qty < 1_000_000_000_000_000;
    }
    Some(price * (100 - disc) - (cost as i128) * qty)
}

/// Adds qualifying row `l` (group slot `g`, year offset `yi`, amount `v`) to the table (`false` on overflow).
pub fn table_add(acc: &mut Vec<i128>, cnt: &mut Vec<u64>, mass: &mut u128, g: usize, yi: usize, w: usize, v: i128,
    Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(lo): Ghost<int>, Ghost(l): Ghost<int>) -> (ok: bool)
    requires
        gtab_ok(old(acc)@, old(cnt)@, *old(mass), greps, ylo, w as int, sv, ps, lo, l), lo <= l, greps_distinct(greps),
        line_qual(sv, ps, l), g < greps.len(), grp(sv, l) == greps[g as int] as int, yr(sv, l) == ylo + yi, line_val(sv, l) == v,
        yi < w, greps.len() * w <= MAX_SLOTS, -0x20_0000_0000_0000_0000_0000_0000 < v < 0x20_0000_0000_0000_0000_0000_0000,
    ensures
        final(acc)@.len() == old(acc)@.len(), final(cnt)@.len() == old(cnt)@.len(),
        ok ==> gtab_ok(final(acc)@, final(cnt)@, *final(mass), greps, ylo, w as int, sv, ps, lo, l + 1),
    no_unwind
{
    let av: u128 = if v < 0 { (0 - v) as u128 } else { v as u128 };
    let m0 = *mass;
    if m0 > i128::MAX as u128 || av > i128::MAX as u128 - m0 {
        return false;
    }
    proof { lemma_gslot(g as int, yi as int, w as int, greps.len() as int); }
    let ix = g * w + yi;
    let a0 = acc[ix];
    let c0 = cnt[ix];
    if c0 == u64::MAX || (v > 0 && a0 > i128::MAX - v) || (v < 0 && a0 < i128::MIN - v) {
        return false;
    }
    let ghost acc0 = acc@;
    let ghost cnt0 = cnt@;
    put(acc, ix, a0 + v);
    put(cnt, ix, c0 + 1);
    *mass = m0 + av;
    proof {
        lemma_gtab_add(acc0, cnt0, m0, greps, ylo, w as int, sv, ps, lo, l, g as int, yi as int, v as int, acc@, cnt@, *mass);
    }
    true
}

/// The rows of gap `i` (no record of their keys) leave the table as it is.
pub proof fn lemma_gap_skip(acc: Seq<i128>, cnt: Seq<u64>, mass: u128, greps: Seq<usize>, ylo: int, w: int, c: Cols, ks: KeySrc,
    sv: StoresView, ps: Seq<Literal>, lo: int, cand: Seq<u32>, n: int, b0: int, b1: int, i: int, x: int)
    requires
        cols_ok(c, sv), recs_ok(ks, greps, sv, ps), cands_ok(cand, n, b0, b1, ks, sv), 0 <= i <= n, b1 <= n_l(sv), lo <= b0, 0 <= b0,
        gap_lo(cand, b0, i) <= x <= gap_hi(cand, n, b0, b1, i),
        gtab_ok(acc, cnt, mass, greps, ylo, w, sv, ps, lo, gap_lo(cand, b0, i)),
    ensures gtab_ok(acc, cnt, mass, greps, ylo, w, sv, ps, lo, x),
    decreases x - gap_lo(cand, b0, i),
{
    if x > gap_lo(cand, b0, i) {
        lemma_gap_skip(acc, cnt, mass, greps, ylo, w, c, ks, sv, ps, lo, cand, n, b0, b1, i, x - 1);
        let l = x - 1;
        assert(in_gap(cand, n, b0, b1, i, l));
        assert(no_rec(ks, sv, l));
        if line_qual(sv, ps, l) { lemma_qual_needs(ks, greps, c, sv, ps, l); }
        lemma_gtab_skip(acc, cnt, mass, greps, ylo, w, sv, ps, lo, l);
    }
}

/// The gaps are ordered ranges.
pub proof fn lemma_gap_order(cand: Seq<u32>, n: int, b0: int, b1: int, ks: KeySrc, sv: StoresView, i: int)
    requires cands_ok(cand, n, b0, b1, ks, sv), 0 <= i <= n,
    ensures gap_lo(cand, b0, i) <= gap_hi(cand, n, b0, b1, i), b0 <= gap_lo(cand, b0, i), gap_hi(cand, n, b0, b1, i) <= b1,
{
    if i > 0 && i < n { assert(cand[i - 1] < cand[i]); }
    if i > 0 { assert(b0 + cand[i - 1] < b1); }
    if i < n { assert(b0 + cand[i] < b1); }
}

/// Candidate row `l` (record id `id`, orders row `o`, both found) into the table.
fn acc_row2(c: &Cols, recs: &Vec<Vec<i64>>, yt: &YTab, l: usize, id: u64, o: u64, acc: &mut Vec<i128>, cnt: &mut Vec<u64>, mass: &mut u128,
    Ghost(ks): Ghost<KeySrc>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>)
    -> (ok: bool)
    requires
        cols_ok(*c, sv), ytab2_ok(*yt), greps_distinct(greps),
        greps.len() * yt.w <= MAX_SLOTS, lo <= l < c.nl,
        irec(recs@, id as int, greps, sv, ps, lpk(sv)[l as int], lsk(sv)[l as int]),
        o < n_o(sv), ok(sv)[o as int] == lok(sv)[l as int],
        gtab_ok(old(acc)@, old(cnt)@, *old(mass), greps, yt.ylo as int, yt.w as int, sv, ps, lo, l as int),
    ensures
        final(acc)@.len() == old(acc)@.len(), final(cnt)@.len() == old(cnt)@.len(),
        ok ==> gtab_ok(final(acc)@, final(cnt)@, *final(mass), greps, yt.ylo as int, yt.w as int, sv, ps, lo, l + 1),
    no_unwind
{
    proof { lemma_qual_from(recs@[id as int / (HI as int)]@, id as int % (HI as int), greps, *c, sv, ps, l as int, o as int); }
    let ci = (id / HI) as usize;
    let rec: &Vec<i64> = &recs[ci];
    let rl = rec.len();
    let i4 = 4 * (id % HI);
    proof { assert(4 * (id as int % (HI as int)) + 4 <= rec@.len()); }
    let ri = i4 as usize;
    let cost = rec[ri + 2];
    let slot = rec[ri + 3];
    proof {
        assert(ci as int == id as int / (HI as int));
        assert(rec@ == recs@[ci as int]@);
        assert(r4(rec@, id as int % (HI as int), 3) == slot && r4(rec@, id as int % (HI as int), 2) == cost);
        assert(0 <= slot);
    }
    let yi = match year_off(yt, c.odate[o as usize]) { Some(yi) => yi, None => { return false; } };
    let v = match amount_exec(c.lprice[l], c.ldisc[l], cost, c.lqty[l]) { Some(v) => v, None => { return false; } };
    proof {
        assert(greps.len() <= MAX_SLOTS) by (nonlinear_arith) requires greps.len() * yt.w <= MAX_SLOTS, yt.w >= 1;
        let vv = recs@[id as int / (HI as int)]@;
        assert(vv == rec@);
        assert(0 <= slot < MAX_SLOTS);
    }
    let g = slot as usize;
    proof {
        let vv = recs@[id as int / (HI as int)]@;
        assert(vv == rec@);
        assert(r4(vv, id as int % (HI as int), 3) == slot);
        assert(g as int == slot as int);
        assert(grp(sv, l as int) == greps[g as int] as int);
    }
    table_add(acc, cnt, mass, g, yi, yt.w, v, Ghost(greps), Ghost(yt.ylo as int), Ghost(sv), Ghost(ps), Ghost(lo), Ghost(l as int))
}

/// Stage 4: the rows of `b0..b1` into the table (`false`: a year outside the table or a bound exceeded).
pub fn stage_acc2(c: &Cols, recs: &Vec<Vec<i64>>, yt: &YTab, b0: usize, b1: usize, cand: &Vec<u32>, rid: &Vec<u64>, orow: &Vec<u64>,
    n: usize, acc: &mut Vec<i128>, cnt: &mut Vec<u64>, mass: &mut u128,
    Ghost(ks): Ghost<KeySrc>, Ghost(greps): Ghost<Seq<usize>>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>)
    -> (ok: bool)
    requires
        cols_ok(*c, sv), recs_ok(ks, greps, sv, ps), ytab2_ok(*yt), greps_distinct(greps),
        greps.len() * yt.w <= MAX_SLOTS, b1 <= c.nl, lo <= b0,
        cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv), irids_ok(rid@, cand@, n as int, b0 as int, recs@, ks, greps, sv, ps),
        orows_ok(orow@, rid@, cand@, n as int, b0 as int, sv),
        gtab_ok(old(acc)@, old(cnt)@, *old(mass), greps, yt.ylo as int, yt.w as int, sv, ps, lo, b0 as int),
    ensures
        final(acc)@.len() == old(acc)@.len(), final(cnt)@.len() == old(cnt)@.len(),
        ok ==> gtab_ok(final(acc)@, final(cnt)@, *final(mass), greps, yt.ylo as int, yt.w as int, sv, ps, lo, b1 as int),
    no_unwind
{
    let ghost alen = acc@.len();
    let ghost clen = cnt@.len();
    let ghost ylo = yt.ylo as int;
    let ghost w = yt.w as int;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n, cols_ok(*c, sv), recs_ok(ks, greps, sv, ps), ytab2_ok(*yt), ylo == yt.ylo, w == yt.w,
            greps_distinct(greps), greps.len() * yt.w <= MAX_SLOTS, b1 <= c.nl, lo <= b0, acc@.len() == alen, cnt@.len() == clen,
            alen == old(acc)@.len(), clen == old(cnt)@.len(),
            cands_ok(cand@, n as int, b0 as int, b1 as int, ks, sv), irids_ok(rid@, cand@, n as int, b0 as int, recs@, ks, greps, sv, ps),
            orows_ok(orow@, rid@, cand@, n as int, b0 as int, sv),
            gtab_ok(acc@, cnt@, *mass, greps, ylo, w, sv, ps, lo, gap_lo(cand@, b0 as int, i as int)),
        decreases n - i,
    {
        let l = b0 + cand[i] as usize;
        proof {
            lemma_gap_order(cand@, n as int, b0 as int, b1 as int, ks, sv, i as int);
            lemma_gap_skip(acc@, cnt@, *mass, greps, ylo, w, *c, ks, sv, ps, lo, cand@, n as int, b0 as int, b1 as int, i as int, l as int);
        }
        let id = rid[i];
        let o = orow[i];
        if id != u64::MAX && o != u64::MAX {
            if !acc_row2(c, recs, yt, l, id, o, acc, cnt, mass, Ghost(ks), Ghost(greps), Ghost(sv), Ghost(ps), Ghost(lo)) {
                return false;
            }
        } else {
            proof {
                if line_qual(sv, ps, l as int) {
                    lemma_qual_needs(ks, greps, *c, sv, ps, l as int);
                }
                lemma_gtab_skip(acc@, cnt@, *mass, greps, ylo, w, sv, ps, lo, l as int);
            }
        }
        proof { assert(gap_lo(cand@, b0 as int, i + 1) == l + 1); }
        i = i + 1;
    }
    proof {
        lemma_gap_order(cand@, n as int, b0 as int, b1 as int, ks, sv, n as int);
        lemma_gap_skip(acc@, cnt@, *mass, greps, ylo, w, *c, ks, sv, ps, lo, cand@, n as int, b0 as int, b1 as int, n as int, b1 as int);
    }
    true
}

// ------------------------------------------------------------------------------------------------ the task

/// The table of lineitem rows `lo..hi`; the task allocates its block buffers and its table in `run`.
pub struct LineTask2 {
    pub c: Cols,
    pub bits: Arc<Vec<u64>>,
    pub ppos: bool,
    pub pbase: i64,
    pub kf: Arc<KFilter>,
    pub hps: Arc<HIndex>,
    pub recs: Arc<Vec<Vec<i64>>>,
    pub nch: usize,
    pub it: Arc<Vec<Vec<i64>>>,
    pub use_it: bool,
    pub ol: Arc<OLook>,
    pub yt: Arc<YTab>,
    pub ng: usize,
    pub greps: Ghost<Seq<usize>>,
    pub lo: usize,
    pub hi: usize,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

pub struct LineOut2 {
    pub acc: Vec<i128>,
    pub cnt: Vec<u64>,
    pub mass: u128,
    pub ok: bool,
    pub touch: u64,
}

impl WorkerTask for LineTask2 {
    type Output = LineOut2;

    open spec fn pre(&self) -> bool {
        &&& scan_ctx(self.c, self.bits@, self.ppos, self.pbase, *self.kf, *self.hps, rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.use_it ==> itab_ok(self.it@, *self.hps, rec_src(self.recs, self.nch), self.greps@, self.sv@, self.ps@)
        &&& self.lo <= self.hi <= self.c.nl && olook_ok(*self.ol, self.c) && ol_full(*self.ol) && ytab2_ok(*self.yt) && greps_distinct(self.greps@)
        &&& self.ng == self.greps@.len() && self.ng * self.yt.w <= MAX_SLOTS
    }

    open spec fn post(&self, out: LineOut2) -> bool {
        out.ok ==> gtab_ok(out.acc@, out.cnt@, out.mass, self.greps@, self.yt.ylo as int, self.yt.w as int,
            self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: LineOut2) {
        let LineTask2 { c, bits, ppos, pbase, kf, hps, recs, nch, it, use_it, ol, yt, ng, greps, lo, hi, sv, ps } = self;
        let ghost svv = sv@;
        let ghost psv = ps@;
        let ghost gr = greps@;
        let bits: &Vec<u64> = &*bits;
        let kf: &KFilter = &*kf;
        let hps: &HIndex = &*hps;
        let ol: &OLook = &*ol;
        let yt: &YTab = &*yt;
        let ks = KeySrc::Chunks { ch: recs.clone(), nch };
        let it: &Vec<Vec<i64>> = &*it;
        let rv: &Vec<Vec<i64>> = &*recs;
        let SBufs { mut cand, mut rid, mut orow } = new_sbufs();
        let mut acc = zeros_i128(ng * yt.w);
        let mut cnt = zeros_u64(ng * yt.w);
        let mut mass: u128 = 0;
        let mut tch: u64 = 0;
        proof { lemma_gtab_empty(acc@, cnt@, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int); }
        // one loop per lookup layout: no layout test inside the block loop
        if use_it {
            let mut b0 = lo;
            while b0 < hi
                invariant
                    lo <= b0 <= hi <= c.nl, scan_ctx(c, bits@, ppos, pbase, *kf, *hps, ks, gr, svv, psv), itab_ok(it@, *hps, ks, gr, svv, psv),
                    olook_ok(*ol, c), ol_full(*ol), ytab2_ok(*yt), greps_distinct(gr), gr.len() * yt.w <= MAX_SLOTS,
                    cand@.len() == SBLK, rid@.len() == SBLK, orow@.len() == SBLK,
                    gtab_ok(acc@, cnt@, mass, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int, b0 as int),
                decreases hi - b0,
            {
                let step = if tch == ONE_ROW_TOUCH { 1 } else { SBLK };
                let b1 = if hi - b0 > step { b0 + step } else { hi };
                let n = stage_filter2(&c, bits, ppos, pbase, kf, &ks, b0, b1, &mut cand, Ghost(*hps), Ghost(gr), Ghost(svv), Ghost(psv));
                tch = tch ^ stage_touch_it(&c, hps, it, b0, &cand, n, Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv));
                stage_find_it(&c, hps, it, b0, b1, &cand, n, &mut rid, Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv));
                tch = tch ^ stage_touch_o(&c, ol, b0, &cand, &rid, n, Ghost(svv));
                stage_find_o(&c, ol, b0, b1, &cand, &rid, n, &mut orow, Ghost(ks), Ghost(svv));
                tch = tch ^ stage_touch_od(&c, &orow, n, Ghost(svv));
                if !stage_acc2(&c, it, yt, b0, b1, &cand, &rid, &orow, n, &mut acc, &mut cnt, &mut mass,
                    Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int)) {
                    return LineOut2 { acc, cnt, mass, ok: false, touch: tch };
                }
                b0 = b1;
            }
        } else {
            let mut b0 = lo;
            while b0 < hi
                invariant
                    lo <= b0 <= hi <= c.nl, scan_ctx(c, bits@, ppos, pbase, *kf, *hps, ks, gr, svv, psv), ks->ch@ == rv@,
                    olook_ok(*ol, c), ol_full(*ol), ytab2_ok(*yt), greps_distinct(gr), gr.len() * yt.w <= MAX_SLOTS,
                    cand@.len() == SBLK, rid@.len() == SBLK, orow@.len() == SBLK,
                    gtab_ok(acc@, cnt@, mass, gr, yt.ylo as int, yt.w as int, svv, psv, lo as int, b0 as int),
                decreases hi - b0,
            {
                let step = if tch == ONE_ROW_TOUCH { 1 } else { SBLK };
                let b1 = if hi - b0 > step { b0 + step } else { hi };
                let n = stage_filter2(&c, bits, ppos, pbase, kf, &ks, b0, b1, &mut cand, Ghost(*hps), Ghost(gr), Ghost(svv), Ghost(psv));
                tch = tch ^ stage_touch_ps(&c, hps, &ks, b0, &cand, n, Ghost(svv));
                tch = tch ^ stage_touch_rec(&c, hps, &ks, b0, &cand, n, Ghost(svv));
                stage_find_ps(&c, hps, &ks, b0, b1, &cand, n, &mut rid, Ghost(svv));
                proof { lemma_irids(rid@, cand@, n as int, b0 as int, ks, gr, svv, psv); }
                tch = tch ^ stage_touch_o(&c, ol, b0, &cand, &rid, n, Ghost(svv));
                stage_find_o(&c, ol, b0, b1, &cand, &rid, n, &mut orow, Ghost(ks), Ghost(svv));
                tch = tch ^ stage_touch_od(&c, &orow, n, Ghost(svv));
                if !stage_acc2(&c, rv, yt, b0, b1, &cand, &rid, &orow, n, &mut acc, &mut cnt, &mut mass,
                    Ghost(ks), Ghost(gr), Ghost(svv), Ghost(psv), Ghost(lo as int)) {
                    return LineOut2 { acc, cnt, mass, ok: false, touch: tch };
                }
                b0 = b1;
            }
        }
        LineOut2 { acc, cnt, mass, ok: true, touch: tch }
    }
}

/// The number of lineitem range tasks: at most `workers`, about `2^16` rows or more each, and at most `2^22 / nt + 1`
/// tables of `nt` slots (their memory and their serial merge stay bounded when the table is large).
pub fn task_count(nl: usize, nt: usize, workers: usize) -> (k: usize)
    requires 1 <= workers <= MAX_WORKERS,
    ensures 1 <= k <= workers,
{
    let w = nl / 0x1_0000 + 1;
    let m = if nt == 0 { workers } else { 0x40_0000 / nt + 1 };
    let k = if w < workers { w } else { workers };
    if m < k { m } else { k }
}

/// (About `scan_all`, below: the scan of all lineitem rows gives the merged table, or `None` when a task could not
/// place a row, a sum left its bounds or the tasks' checksums XOR to `ONE_ROW_TOUCH`; the query then takes the
/// general path.)
/// The host's last-level cache per package and cores per package (`performance.json` observed_hardware: 22 MB L3
/// per package, 32 cores in 2 packages). Hardware facts, not facts of the data.
pub const LLC_BYTES: u64 = 0x160_0000;
pub const PKG_CORES: usize = 16;

/// The inline table copies each index slot's record (32 bytes a slot) and saves one dependent read per lookup. It
/// pays unless it would leave the cache that the index and its records fit in: inline when its own bytes fit in the
/// last-level cache of one package (every package caches the whole shared table), or when the index and the records
/// exceed the last-level caches of all packages that `workers` threads span (measured: 26 MB
/// index and records, 45 MB inline: inline 0.82x at 1 worker, 1.1-1.2x at 32 and 64 workers).
pub fn inline_pays(h: &HIndex, recs: &Vec<Vec<i64>>, workers: usize) -> (r: bool)
{
    let mut slots: u64 = 0;
    let mut s: usize = 0;
    while s < h.tabs.len()
        invariant slots < 0x2_0000_0000_0000,
        decreases h.tabs.len() - s,
    {
        let l = h.tabs[s].len() as u64;
        if slots < 0x1_0000_0000_0000 && l < 0x1_0000_0000_0000 { slots = slots + l; }
        s = s + 1;
    }
    let mut vals: u64 = 0;
    let mut i: usize = 0;
    while i < recs.len()
        invariant vals < 0x2_0000_0000_0000,
        decreases recs.len() - i,
    {
        let l = recs[i].len() as u64;
        if vals < 0x1_0000_0000_0000 && l < 0x1_0000_0000_0000 { vals = vals + l; }
        i = i + 1;
    }
    let cache = if workers <= PKG_CORES { LLC_BYTES } else { 2 * LLC_BYTES };
    let inl = 32 * slots;
    let old = 8 * slots + 8 * vals;
    inl <= LLC_BYTES || old > cache
}

pub fn scan_all(c: &Cols, bits: Arc<Vec<u64>>, ppos: bool, pbase: i64, kf: Arc<KFilter>, hps: Arc<HIndex>, recs: Arc<Vec<Vec<i64>>>, nch: usize,
    ol: Arc<OLook>, yt: Arc<YTab>, ng: usize, greps: &Vec<usize>, workers: usize, dispatch: &mut Dispatch,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Result<Option<(Vec<i128>, Vec<u64>, u128)>, WorkerFailure>)
    requires
        scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps), olook_ok(*ol, *c), ol_full(*ol), ytab2_ok(*yt),
        greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= MAX_SLOTS, 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some((acc, cnt, mass))) ==> gtab_ok(acc@, cnt@, mass, greps@, yt.ylo as int, yt.w as int, sv, ps, 0, n_l(sv)),
{
    let (it, use_it) = if inline_pays(&*hps, &*recs, workers) {
        match ibuild(hps.clone(), &KeySrc::Chunks { ch: recs.clone(), nch }, workers, dispatch, Ghost(greps@), Ghost(sv), Ghost(ps)) {
            Ok(Some(x)) => (Arc::new(x), true),
            Ok(None) => (Arc::new(Vec::new()), false),
            Err(e) => { return Err(e); },
        }
    } else {
        (Arc::new(Vec::new()), false)
    };
    let nl = c.nl;
    let nt = ng * yt.w;
    let k = task_count(nl, nt, workers);
    let mut tasks: Vec<LineTask2> = Vec::new();
    let mut t: usize = 0;
    while t < k
        invariant
            t <= k, 1 <= k <= workers, workers <= MAX_WORKERS, tasks@.len() == t, nl == c.nl, nt == ng * yt.w,
            scan_ctx(*c, bits@, ppos, pbase, *kf, *hps, rec_src(recs, nch), greps@, sv, ps), olook_ok(*ol, *c), ol_full(*ol), ytab2_ok(*yt),
            use_it ==> itab_ok(it@, *hps, rec_src(recs, nch), greps@, sv, ps),
            greps_distinct(greps@), ng == greps@.len(), ng * yt.w <= MAX_SLOTS,
            forall|j: int| 0 <= j < t ==> (#[trigger] tasks@[j]).pre() && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps
                && tasks@[j].greps@ == greps@ && tasks@[j].yt == yt
                && tasks@[j].lo == split(nl as int, k as int, j) && tasks@[j].hi == split(nl as int, k as int, j + 1),
        decreases k - t,
    {
        proof { lemma_split(nl as int, k as int, t as int, t + 1); lemma_split(nl as int, k as int, t + 1, k as int); }
        let lo = split_exec(nl, k, t);
        let hi = split_exec(nl, k, t + 1);
        let task = LineTask2 { c: *c, bits: bits.clone(), ppos, pbase, kf: kf.clone(), hps: hps.clone(), recs: recs.clone(), nch, it: it.clone(), use_it, ol: ol.clone(),
            yt: yt.clone(), ng, greps: Ghost(greps@), lo, hi, sv: Ghost(sv), ps: Ghost(ps) };
        tasks.push(task);
        t = t + 1;
    }
    let ghost tv = tasks@;
    let outs = match run_tasks(tasks, workers, dispatch) { Ok(o) => o, Err(e) => { return Err(e); } };
    proof {
        assert forall|j: int| 0 <= j < k && (#[trigger] outs@[j]).ok implies gtab_ok(outs@[j].acc@, outs@[j].cnt@, outs@[j].mass, greps@,
            yt.ylo as int, yt.w as int, sv, ps, split(nl as int, k as int, j), split(nl as int, k as int, j + 1)) by {
            assert(tv[j].post(outs@[j]));
        }
    }
    merge_tables(outs, nt, Ghost(greps@), Ghost(yt.ylo as int), Ghost(yt.w as int), Ghost(sv), Ghost(ps), Ghost(nl as int), Ghost(k as int))
}

/// The tables of consecutive row ranges (`split(nl, k, j) .. split(nl, k, j + 1)`) merged in range order into the
/// first range's table, whose pages its task has touched already (a fresh table would fault every page on the
/// calling thread); `None` when a task failed, a sum leaves its bounds, or the XOR of the tasks' checksums is
/// `ONE_ROW_TOUCH`.
pub fn merge_tables(outs: Vec<LineOut2>, nt: usize, Ghost(greps): Ghost<Seq<usize>>, Ghost(ylo): Ghost<int>, Ghost(w): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(nl): Ghost<int>, Ghost(k): Ghost<int>)
    -> (r: Result<Option<(Vec<i128>, Vec<u64>, u128)>, WorkerFailure>)
    requires
        outs@.len() == k, k >= 1, nl >= 0, nt == greps.len() * w, w >= 1,
        forall|j: int| 0 <= j < k && (#[trigger] outs@[j]).ok ==> gtab_ok(outs@[j].acc@, outs@[j].cnt@, outs@[j].mass, greps,
            ylo, w, sv, ps, split(nl, k, j), split(nl, k, j + 1)),
    ensures r matches Ok(Some((acc, cnt, mass))) ==> gtab_ok(acc@, cnt@, mass, greps, ylo, w, sv, ps, 0, nl),
{
    let ghost ov = outs@;
    let mut outs = outs;
    let o0 = outs.remove(0);
    proof {
        assert(o0 == ov[0]);
        assert forall|q: int| 0 <= q < k - 1 implies outs@[q] == ov[q + 1] by {}
        lemma_split(nl, k, 0, 1);
    }
    let LineOut2 { acc, cnt, mass, ok, touch } = o0;
    if !ok || acc.len() != nt || cnt.len() != nt || mass > i128::MAX as u128 {
        return Ok(None);
    }
    let mut acc = acc;
    let mut cnt = cnt;
    let mut mass = mass;
    let mut tch: u64 = touch;
    proof {
        assert(gtab_ok(acc@, cnt@, mass, greps, ylo, w, sv, ps, split(nl, k, 0), split(nl, k, 1)));
    }
    let mut j: usize = 0;
    while j < outs.len()
        invariant
            j <= outs@.len(), outs@.len() == k - 1, k >= 1, nl >= 0, nt == greps.len() * w, w >= 1, acc@.len() == nt, cnt@.len() == nt,
            forall|q: int| 0 <= q < k - 1 ==> outs@[q] == ov[q + 1],
            forall|q: int| 0 <= q < k && (#[trigger] ov[q]).ok ==> gtab_ok(ov[q].acc@, ov[q].cnt@, ov[q].mass, greps,
                ylo, w, sv, ps, split(nl, k, q), split(nl, k, q + 1)),
            gtab_ok(acc@, cnt@, mass, greps, ylo, w, sv, ps, 0, split(nl, k, j + 1)),
        decreases outs@.len() - j,
    {
        proof { lemma_split(nl, k, j + 1, j + 2); lemma_split(nl, k, 0, j + 1); }
        let o = &outs[j];
        proof { assert(*o == ov[j + 1]); }
        tch = tch ^ o.touch;
        if !o.ok || o.acc.len() != nt || o.cnt.len() != nt {
            return Ok(None);
        }
        if mass > i128::MAX as u128 || o.mass > i128::MAX as u128 - mass {
            return Ok(None);
        }
        let m3 = mass + o.mass;
        let ghost a1 = acc@;
        let ghost c1 = cnt@;
        let mut ix: usize = 0;
        while ix < nt
            invariant
                ix <= nt, acc@.len() == nt, cnt@.len() == nt, o.acc@.len() == nt, o.cnt@.len() == nt, a1.len() == nt, c1.len() == nt,
                forall|x: int| 0 <= x < ix ==> #[trigger] acc@[x] as int == a1[x] + o.acc@[x],
                forall|x: int| 0 <= x < ix ==> #[trigger] cnt@[x] as int == c1[x] + o.cnt@[x],
                forall|x: int| ix <= x < nt ==> #[trigger] acc@[x] == a1[x],
                forall|x: int| ix <= x < nt ==> #[trigger] cnt@[x] == c1[x],
            decreases nt - ix,
        {
            let a0 = acc[ix];
            let x1 = o.acc[ix];
            let c0 = cnt[ix];
            let y1 = o.cnt[ix];
            if (x1 > 0 && a0 > i128::MAX - x1) || (x1 < 0 && a0 < i128::MIN - x1) || c0 > u64::MAX - y1 { return Ok(None); }
            let ghost ab = acc@;
            let ghost cb = cnt@;
            proof { assert(ab[ix as int] == a1[ix as int]); assert(cb[ix as int] == c1[ix as int]); }
            put(&mut acc, ix, a0 + x1);
            put(&mut cnt, ix, c0 + y1);
            proof {
                assert(acc@[ix as int] as int == a1[ix as int] + o.acc@[ix as int]);
                assert(cnt@[ix as int] as int == c1[ix as int] + o.cnt@[ix as int]);
                assert forall|x: int| 0 <= x < ix + 1 implies #[trigger] acc@[x] as int == a1[x] + o.acc@[x] by {
                    if x < ix { assert(acc@[x] == ab[x]); }
                }
                assert forall|x: int| 0 <= x < ix + 1 implies #[trigger] cnt@[x] as int == c1[x] + o.cnt@[x] by {
                    if x < ix { assert(cnt@[x] == cb[x]); }
                }
                assert forall|x: int| ix + 1 <= x < nt implies #[trigger] acc@[x] == a1[x] by { assert(acc@[x] == ab[x]); }
                assert forall|x: int| ix + 1 <= x < nt implies #[trigger] cnt@[x] == c1[x] by { assert(cnt@[x] == cb[x]); }
            }
            ix = ix + 1;
        }
        proof {
            assert(ov[j + 1].ok);
            lemma_gtab_merge(a1, c1, mass, o.acc@, o.cnt@, o.mass, greps, ylo, w, sv, ps, 0, split(nl, k, j + 1), split(nl, k, j + 2),
                acc@, cnt@, m3);
        }
        mass = m3;
        j = j + 1;
    }
    proof { lemma_split(nl, k, k, k); }
    if tch == ONE_ROW_TOUCH { return Ok(None); }
    Ok(Some((acc, cnt, mass)))
}

// ------------------------------------------------------------------------------------------------ entries

/// The entries of the table of all rows: its slots with a non-zero count, groups by name and years descending, which is the output order (`entries::sort_entries` checks it).
pub fn gtable_entries(c: &Cols, acc: &Vec<i128>, cnt: &Vec<u64>, mass: u128, greps: &Vec<usize>, rord: &Vec<usize>, ylo: i64, w: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (es: Vec<Entry>)
    requires
        cols_ok(*c, sv), gtab_ok(acc@, cnt@, mass, greps@, ylo as int, w as int, sv, ps, 0, n_l(sv)), greps_distinct(greps@),
        forall|g: int| 0 <= g < greps@.len() ==> #[trigger] greps@[g] < c.nn && nrep(sv, greps@[g] as int) == greps@[g],
        greps@.len() * w <= MAX_SLOTS, -0x1_0000_0000 < ylo < 0x1_0000_0000,
    ensures elist_ok(es@, sv, ps, n_l(sv)),
{
    let ng = greps.len();
    let gord = group_order(c, greps, rord, Ghost(sv));
    let nt = acc.len();
    let ghost n = n_l(sv);
    let mut es: Vec<Entry> = Vec::new();
    let ghost mut ixs: Seq<int> = Seq::empty();
    let mut q: usize = 0;
    while q < ng
        invariant
            q <= ng, ng == greps@.len(), gord@.len() == ng, nt == acc@.len(), nt == cnt@.len(), nt == ng * w, w >= 1, ng * w <= MAX_SLOTS,
            -0x1_0000_0000 < ylo < 0x1_0000_0000, n == n_l(sv),
            gtab_ok(acc@, cnt@, mass, greps@, ylo as int, w as int, sv, ps, 0, n), greps_distinct(greps@),
            forall|x: int| 0 <= x < ng ==> #[trigger] gord@[x] < ng,
            forall|x: int, y: int| 0 <= x < y < ng ==> gord@[x] != gord@[y],
            forall|g: int| 0 <= g < ng ==> #[trigger] has_slot(gord@, g),
            es@.len() == ixs.len(),
            forall|i: int| 0 <= i < es@.len() ==> 0 <= #[trigger] ixs[i] < nt && cnt@[ixs[i]] > 0
                && es@[i].a as int == greps@[ixs[i] / w as int] && es@[i].y as int == ylo + ixs[i] % w as int && es@[i].sum == acc@[ixs[i]],
            forall|i: int, j: int| 0 <= i < j < es@.len() ==> #[trigger] ixs[i] != #[trigger] ixs[j],
            forall|i: int| 0 <= i < es@.len() ==> #[trigger] from_done(gord@, q as int, ixs[i] / w as int),
            forall|x: int, yi: int| 0 <= x < q && 0 <= yi < w && #[trigger] cnt@[gord@[x] * w + yi] > 0 ==>
                exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == gord@[x] * w + yi,
        decreases ng - q,
    {
        let g = gord[q];
        let mut yi = w;
        while yi > 0
            invariant
                yi <= w, q < ng, g == gord@[q as int], g < ng, ng == greps@.len(), gord@.len() == ng, nt == acc@.len(), nt == cnt@.len(), nt == ng * w, w >= 1,
                ng * w <= MAX_SLOTS, -0x1_0000_0000 < ylo < 0x1_0000_0000,
                forall|x: int, y: int| 0 <= x < y < ng ==> gord@[x] != gord@[y],
                es@.len() == ixs.len(),
                forall|i: int| 0 <= i < es@.len() ==> 0 <= #[trigger] ixs[i] < nt && cnt@[ixs[i]] > 0
                    && es@[i].a as int == greps@[ixs[i] / w as int] && es@[i].y as int == ylo + ixs[i] % w as int && es@[i].sum == acc@[ixs[i]],
                forall|i: int, j: int| 0 <= i < j < es@.len() ==> #[trigger] ixs[i] != #[trigger] ixs[j],
                forall|i: int| 0 <= i < es@.len() ==> #[trigger] from_done(gord@, q as int, ixs[i] / w as int)
                    || (ixs[i] / w as int == g && ixs[i] % w as int >= yi),
                forall|x: int, y2: int| 0 <= x < q && 0 <= y2 < w && #[trigger] cnt@[gord@[x] * w + y2] > 0 ==>
                    exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == gord@[x] * w + y2,
                forall|y2: int| yi <= y2 < w && #[trigger] cnt@[g * w + y2] > 0 ==> exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == g * w + y2,
            decreases yi,
        {
            yi = yi - 1;
            proof { lemma_gslot(g as int, yi as int, w as int, ng as int); }
            let ix = g * w + yi;
            let ghost es0 = es@;
            let ghost ixs0 = ixs;
            if cnt[ix] > 0 {
                es.push(Entry { a: greps[g], y: ylo + yi as i64, sum: acc[ix] });
                proof {
                    ixs = ixs0.push(ix as int);
                    assert forall|i: int| 0 <= i < es0.len() implies #[trigger] ixs[i] == ixs0[i] && es@[i] == es0[i] by {}
                    assert forall|i: int, j: int| 0 <= i < j < es@.len() implies #[trigger] ixs[i] != #[trigger] ixs[j] by {
                        if j == es0.len() {
                            assert(ixs[j] == ix);
                            if ixs0[i] / w as int == g as int && ixs0[i] % w as int >= yi + 1 {
                                assert((ix as int) % (w as int) == yi as int);
                            } else {
                                assert(from_done(gord@, q as int, ixs0[i] / w as int));
                                let x = choose|x: int| 0 <= x < q && #[trigger] gord@[x] as int == ixs0[i] / w as int;
                                assert(gord@[x] != gord@[q as int]);
                                assert((ix as int) / (w as int) == g as int);
                            }
                        }
                    }
                    assert forall|y2: int| yi <= y2 < w && #[trigger] cnt@[g * w + y2] > 0 implies exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == g * w + y2 by {
                        if y2 == yi { assert(ixs[es0.len() as int] == g * w + y2); } else {
                            let i = choose|i: int| 0 <= i < es0.len() && #[trigger] ixs0[i] == g * w + y2;
                            assert(ixs[i] == ixs0[i]);
                        }
                    }
                    assert forall|x: int, y2: int| 0 <= x < q && 0 <= y2 < w && #[trigger] cnt@[gord@[x] * w + y2] > 0 implies
                        exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == gord@[x] * w + y2 by {
                        let i = choose|i: int| 0 <= i < es0.len() && #[trigger] ixs0[i] == gord@[x] * w + y2;
                        assert(ixs[i] == ixs0[i]);
                    }
                }
            }
        }
        proof {
            assert forall|x: int, y2: int| 0 <= x < q + 1 && 0 <= y2 < w && #[trigger] cnt@[gord@[x] * w + y2] > 0 implies
                exists|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == gord@[x] * w + y2 by {
                if x == q {}
            }
            assert forall|i: int| 0 <= i < es@.len() implies #[trigger] from_done(gord@, q + 1, ixs[i] / w as int) by {
                if from_done(gord@, q as int, ixs[i] / w as int) {
                    let x = choose|x: int| 0 <= x < q && #[trigger] gord@[x] as int == ixs[i] / w as int;
                    assert(0 <= x < q + 1 && gord@[x] as int == ixs[i] / w as int);
                } else {
                    assert(gord@[q as int] as int == ixs[i] / w as int);
                }
            }
        }
        q = q + 1;
    }
    proof {
        assert forall|i: int| 0 <= i < es@.len() implies 0 <= (#[trigger] es@[i]).a < n_n(sv) && nrep(sv, es@[i].a as int) == es@[i].a
            && tsum(sv, ps, es@[i].a as int, es@[i].y as int, 0, 0, n) > 0
            && es@[i].sum as int == tsum(sv, ps, es@[i].a as int, es@[i].y as int, 1, 0, n) by {
            let x = ixs[i];
            let gi = x / w as int;
            assert(0 <= gi < ng) by (nonlinear_arith) requires 0 <= x < ng * w, w >= 1, gi == x / w as int;
            assert(acc@[x] as int == tsum(sv, ps, greps@[gi] as int, ylo + x % w as int, 1, 0, n));
        }
        assert forall|i: int, j: int| 0 <= i < es@.len() && 0 <= j < es@.len() && i != j implies ekey(#[trigger] es@[i]) != ekey(#[trigger] es@[j]) by {
            let (x1, x2) = (ixs[i], ixs[j]);
            if i < j { assert(x1 != x2); } else { assert(x2 != x1); }
            let (g1, g2) = (x1 / w as int, x2 / w as int);
            assert(0 <= g1 < ng && 0 <= g2 < ng) by (nonlinear_arith) requires 0 <= x1 < ng * w, 0 <= x2 < ng * w, w >= 1, g1 == x1 / w as int, g2 == x2 / w as int;
            if es@[i].a == es@[j].a && es@[i].y == es@[j].y {
                assert(g1 == g2);
                assert(x1 == g1 * w + x1 % w as int) by (nonlinear_arith) requires w >= 1, g1 == x1 / w as int, 0 <= x1;
                assert(x2 == g2 * w + x2 % w as int) by (nonlinear_arith) requires w >= 1, g2 == x2 / w as int, 0 <= x2;
            }
        }
        assert forall|a: int, y: int| 0 <= a < n_n(sv) && nrep(sv, a) == a && #[trigger] tsum(sv, ps, a, y, 0, 0, n) > 0
            implies exists|i: int| 0 <= i < es@.len() && ekey(es@[i]) == (a, y) by {
            let g = choose|g: int| 0 <= g < greps@.len() && greps@[g] == a && ylo <= y < ylo + w;
            let yi = y - ylo;
            lemma_gslot(g, yi, w as int, ng as int);
            assert(has_slot(gord@, g));
            let x = choose|x: int| 0 <= x < gord@.len() && #[trigger] gord@[x] == g;
            let ix = g * w + yi;
            assert(acc@[ix] as int == tsum(sv, ps, a, y, 1, 0, n));
            assert(cnt@[ix] as int == tsum(sv, ps, a, y, 0, 0, n));
            assert(cnt@[gord@[x] * w + yi] > 0);
            let i = choose|i: int| 0 <= i < es@.len() && #[trigger] ixs[i] == gord@[x] * w + yi;
            assert(ekey(es@[i]) == (a, y));
        }
        assert forall|a: int, y: int| #[trigger] tsum(sv, ps, a, y, 2, 0, n) <= i128_max() by {
            lemma_tsum_bounds(sv, ps, a, y, 0, n);
        }
    }
    es
}

/// Group slot `v` is among the first `q` of the order.
pub open spec fn from_done(gord: Seq<usize>, q: int, v: int) -> bool {
    exists|x: int| 0 <= x < q && #[trigger] gord[x] as int == v
}

/// Slot `g` appears in the order.
pub open spec fn has_slot(gord: Seq<usize>, g: int) -> bool {
    exists|x: int| 0 <= x < gord.len() && #[trigger] gord[x] == g
}

/// The group slots in the order of their names: the group rows as they occur in `rord` (the nation rows sorted by
/// name, `nations::nation_reps`), when that checks out as a permutation of the slots (else, which a correct order
/// never gives, in slot order; `entries::sort_entries` checks the order). `O(nation rows)`.
pub fn group_order(c: &Cols, greps: &Vec<usize>, rord: &Vec<usize>, Ghost(sv): Ghost<StoresView>) -> (gord: Vec<usize>)
    requires cols_ok(*c, sv),
    ensures
        gord@.len() == greps@.len(),
        forall|x: int| 0 <= x < gord@.len() ==> #[trigger] gord@[x] < greps@.len(),
        forall|x: int, y: int| 0 <= x < y < gord@.len() ==> gord@[x] != gord@[y],
        forall|g: int| 0 <= g < greps@.len() ==> #[trigger] has_slot(gord@, g),
{
    let ng = greps.len();
    let nn = c.nn;
    // the slot of each group row
    let mut slot_of: Vec<usize> = Vec::with_capacity(nn);
    let mut r: usize = 0;
    while r < nn
        invariant r <= nn, slot_of@.len() == r,
        decreases nn - r,
    {
        slot_of.push(usize::MAX);
        r = r + 1;
    }
    let mut g: usize = 0;
    while g < ng
        invariant g <= ng, ng == greps@.len(), slot_of@.len() == nn,
        decreases ng - g,
    {
        let rg = greps[g];
        if rg < nn { slot_of.set(rg, g); }
        g = g + 1;
    }
    let mut gord: Vec<usize> = Vec::with_capacity(ng);
    let mut x: usize = 0;
    while x < rord.len()
        invariant x <= rord@.len(), slot_of@.len() == nn,
        decreases rord@.len() - x,
    {
        let rx = rord[x];
        if rx < nn && slot_of[rx] != usize::MAX {
            gord.push(slot_of[rx]);
        }
        x = x + 1;
    }
    if is_perm(&gord, ng) {
        proof {
            assert forall|g: int| 0 <= g < ng implies #[trigger] has_slot(gord@, g) by {
                assert(holds(gord@, ng as int, g));
                let i = choose|i: int| 0 <= i < ng && #[trigger] gord@[i] == g;
            }
        }
        return gord;
    }
    let mut ident: Vec<usize> = Vec::new();
    let mut g: usize = 0;
    while g < ng
        invariant g <= ng, ng == greps@.len(), ident@.len() == g, forall|x: int| 0 <= x < g ==> #[trigger] ident@[x] == x,
        decreases ng - g,
    {
        ident.push(g);
        g = g + 1;
    }
    proof {
        assert forall|g2: int| 0 <= g2 < ng implies #[trigger] has_slot(ident@, g2) by { assert(ident@[g2] == g2); }
    }
    ident
}

} // verus!
