//! The lineitem scan of one task (`ScanTask`): its blocks of `BLK` rows (block `b` belongs to task `b % nt`), each
//! accumulating per group (`lines::lsum`) the count, the volume and the absolute volume.
//!
//! Lookups (`looks_ok`): the suppliers' map (key -> nation tag, `lines::stag_k`), and for the orders either the
//! orders' map (key -> customer tag, `lines::otag_k`) or, in search mode, a search of the orders' key column through
//! its index (`oindex`) followed by the orders' row tags (`orow_ok`) or the customers' map (`lines::ctag_k`).
//!
//! A block runs in rounds; each round takes rows `b..e` (`collect`: 64-row words until the candidate buffers, `CAP`
//! entries, might overflow) through branch-light loops over small buffers, so that the loads of different rows
//! overlap:
//! 1. candidates (`collect`): per 64-row word a mask of the rows shipped in the window (`mask64`, branch-free and
//!    vectorized over a 64-day slice), then for its set bits the supplier's tag (`word_cands`; every row of a word
//!    with at least 40 set bits, without branches: `word_cands_dense`); the candidates (`cand`: in the
//!    window, a non-zero supplier tag) are listed in row order with their supplier tags (`cands_ok`). Every other row
//!    contributes nothing (`lemma_not_cand`).
//! 2. keys (`cand_keys`): each candidate's `l_orderkey`;
//! 3. order tags (`cand_otags`): each candidate's order tag (`otags_ok`); in search mode (`cand_probes`: a guess and
//!    two steps, each a tight loop over the candidates, then a bisection for the keys they missed) a key that the
//!    search does not find stops the task (`fail`), and the query then builds the orders' map;
//! 4. qualifying rows (`cand_quals`): the tag match and the group (`lines::lemma_line_tags`, `quals_ok`);
//! 5. sums (`qual_sums`): the listed rows' volumes added to the accumulators. An absolute sum beyond `i128::MAX` stops
//!    the task (`over`), which makes the query answer `Capacity`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::numeric::abs;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::gendb_entry::work::filled;
use crate::link::expr::i128_max;
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::lines::*;
use crate::agent::keymap::*;
use crate::agent::oindex::*;
use crate::agent::common::bits::*;
use crate::agent::common::tz::{tz64, tz_table_array};

verus! {

/// Entries of each candidate buffer of a task; a round stops collecting before a 64-row word could overflow them.
pub const CAP: usize = 512;

/// Rows per block of the scan (a multiple of 64; blocks are dealt to the tasks in turn).
pub const BLK: usize = 65536;

/// The stored columns a scan reads (whole columns).
#[derive(Clone, Copy)]
pub struct ScanCols {
    pub lship: &'static [i32],
    pub lsupp: &'static [i64],
    pub lokey: &'static [i64],
    pub lprice: &'static [i128],
    pub ldisc: &'static [i128],
    pub okey: &'static [i64],
    pub ocust: &'static [i64],
    pub nl: usize,
    pub no: usize,
    pub ns: usize,
    pub nc: usize,
}

/// The slices are the stored lineitem and orders columns of `sv` (with the numeric bounds and the primary key of
/// orders).
pub open spec fn line_cols_ok(c: ScanCols, sv: StoresView) -> bool {
    &&& c.lship@ == lsd(sv) && c.lsupp@ == lsk(sv) && c.lokey@ == lok(sv) && c.lprice@ == lpr(sv) && c.ldisc@ == ldc(sv)
    &&& c.okey@ == ok(sv) && c.ocust@ == oc(sv)
    &&& c.nl as int == n_l(sv) && c.no as int == n_o(sv) && c.ns as int == n_s(sv) && c.nc as int == n_c(sv)
    &&& lsk(sv).len() == n_l(sv) && lpr(sv).len() == n_l(sv) && ldc(sv).len() == n_l(sv) && lsd(sv).len() == n_l(sv)
    &&& oc(sv).len() == n_o(sv) && sn(sv).len() == n_s(sv) && cn(sv).len() == n_c(sv)
    &&& keys_unique(ok(sv))
    &&& forall|l: int| 0 <= l < n_l(sv) ==> num15(#[trigger] lpr(sv)[l]) && num15(ldc(sv)[l])
}

/// The maps a scan reads: suppliers always; customers in search mode, orders otherwise.
pub open spec fn looks_ok(smap: TagMap, cmap: TagMap, omap: TagMap, search: bool, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& tm_ok(smap, sg(sv, ps))
    &&& search ==> tm_ok(cmap, cg(sv, ps))
    &&& !search ==> tm_ok(omap, og(sv, ps))
}

/// `orow` holds each orders row's customer tag (`keymap::rtag`): the orders' row tags of `tags::fk_tag_pass`.
pub open spec fn orow_ok(orow: Seq<u64>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& orow.len() == n_o(sv) / 32 + 1
    &&& forall|j: int| 0 <= j < n_o(sv) ==> #[trigger] rtag(orow, j) == ctag_k(sv, ps, oc(sv)[j])
}

/// Row `l` is a candidate: shipped in the window, with a non-zero supplier tag.
pub open spec fn cand(sv: StoresView, ps: Seq<Literal>, l: int) -> bool {
    &&& ship_in(lsd(sv)[l] as int)
    &&& stag_k(sv, ps, lsk(sv)[l]) != 0
}

/// A row that is not a candidate does not qualify.
pub proof fn lemma_not_cand(sv: StoresView, ps: Seq<Literal>, l: int)
    requires !cand(sv, ps, l),
    ensures !line_qual(sv, ps, l),
{
    lemma_line_tags(sv, ps, l);
}

/// Rows `x..y` none of which qualifies contribute nothing.
pub proof fn lemma_no_qual(sv: StoresView, ps: Seq<Literal>, g: int, w: int, x: int, y: int)
    requires x <= y, forall|l: int| x <= l < y ==> !#[trigger] line_qual(sv, ps, l),
    ensures lsum(sv, ps, g, w, x, y) == 0,
    decreases y - x,
{
    if y > x {
        lemma_no_qual(sv, ps, g, w, x, y - 1);
        assert(!line_qual(sv, ps, y - 1));
    }
}

// ------------------------------------------------------------------------------------------------ 1: candidates

/// `buf[0..n]` lists, in increasing order, exactly the candidates among the rows `b..e`; `tb[t]` is the tag of the
/// supplier key of row `buf[t]`.
pub open spec fn cands_ok(buf: Seq<usize>, tb: Seq<u8>, n: int, sv: StoresView, ps: Seq<Literal>, b: int, e: int) -> bool {
    &&& 0 <= n <= buf.len() && n <= tb.len()
    &&& forall|t: int| 0 <= t < n ==> b <= #[trigger] buf[t] < e && cand(sv, ps, buf[t] as int)
        && tb[t] as int == stag_k(sv, ps, lsk(sv)[buf[t] as int])
    &&& forall|t: int, u: int| 0 <= t < u < n ==> #[trigger] buf[t] < #[trigger] buf[u]
    &&& forall|l: int| b <= l < e && #[trigger] cand(sv, ps, l) ==> exists|t: int| 0 <= t < n && buf[t] == l
}

/// The window test of 64 consecutive stored days as a mask: bit `u` is day `ch[u]` (branch-free; the compiler
/// vectorizes it since the slice length is known).
fn mask64(ch: &[i32]) -> (m: u64)
    requires ch@.len() == 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == ship_in(ch@[u as int] as int),
    no_unwind
{
    let mut m: u64 = 0;
    let mut u: usize = 0;
    proof {
        assert forall|v: u64| v < 64 implies !#[trigger] bit(0u64, v) by { lemma_bit_zero(v); }
    }
    while u < 64
        invariant
            ch@.len() == 64, u <= 64,
            forall|v: u64| v < 64 ==> #[trigger] bit(m, v) == (v < u && ship_in(ch@[v as int] as int)),
        decreases 64 - u,
    {
        let d = ch[u];
        let lo_ok = (d >= 9131) as u64;
        let hi_ok = (d <= 9861) as u64;
        let x = lo_ok & hi_ok;
        proof {
            assert(x <= 1 && (x == 1) == (lo_ok == 1 && hi_ok == 1)) by (bit_vector)
                requires lo_ok <= 1, hi_ok <= 1, x == lo_ok & hi_ok;
        }
        let ghost m0 = m;
        m = m | (x << (u as u64));
        proof {
            assert forall|v: u64| v < 64 implies #[trigger] bit(m, v) == (v < u + 1 && ship_in(ch@[v as int] as int)) by {
                lemma_bit_set(m0, x, u as u64, v);
            }
        }
        u = u + 1;
    }
    m
}

/// The window test of rows `w..we` (at most 64) as a mask, one row at a time: bit `u` is row `w + u`.
fn date_mask(c: &ScanCols, w: usize, we: usize, Ghost(sv): Ghost<StoresView>) -> (m: u64)
    requires line_cols_ok(*c, sv), w < we <= c.nl, we - w <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)),
    no_unwind
{
    let mut m: u64 = 0;
    let mut j = w;
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    while j < we
        invariant
            line_cols_ok(*c, sv), w <= j <= we <= c.nl, we - w <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < j - w && ship_in(lsd(sv)[w + u] as int)),
        decreases we - j,
    {
        let d = c.lship[j];
        let x = (d >= 9131 && d <= 9861) as u64;
        let t = (j - w) as u64;
        let ghost m0 = m;
        m = m | (x << t);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (u < j + 1 - w && ship_in(lsd(sv)[w + u] as int)) by {
                lemma_bit_set(m0, x, t, u);
            }
        }
        j = j + 1;
    }
    m
}

/// The window mask of the word at row `w` (rows `w..we`): `mask64` over the 64 stored days of a full word, else
/// `date_mask`.
fn word_mask(c: &ScanCols, w: usize, we: usize, Ghost(sv): Ghost<StoresView>) -> (m: u64)
    requires line_cols_ok(*c, sv), w < we <= c.nl, we - w <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)),
    no_unwind
{
    if we - w == 64 {
        let (_, tail) = c.lship.split_at(w);
        let (ch, _) = tail.split_at(64);
        let m = mask64(ch);
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)) by {
                assert(ch@[u as int] == tail@[u as int]);
                assert(tail@[u as int] == lsd(sv)[w + u]);
            }
        }
        m
    } else {
        date_mask(c, w, we, Ghost(sv))
    }
}

/// The tag of the supplier key of lineitem row `i`.
#[inline(always)]
fn supp_tag_at(c: &ScanCols, smap: &TagMap, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: u8)
    requires line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), i < c.nl,
    ensures r as int == stag_k(sv, ps, lsk(sv)[i as int]),
    no_unwind
{
    tm_get(smap, c.lsupp[i], Ghost(sg(sv, ps))) as u8
}

/// Append the candidates among the date-mask rows of the word at `w` (rows `w..we`), at most 64 of them.
fn word_cands(c: &ScanCols, smap: &TagMap, table: &[u8; 64], m0: u64, w: usize, we: usize, b: usize,
    buf: &mut Vec<usize>, tb: &mut Vec<u8>, n0: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (n: usize)
    requires
        line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), table@.len() == 64,
        b <= w < we <= c.nl, we - w <= 64, old(buf)@.len() == CAP, old(tb)@.len() == CAP, n0 + 64 <= CAP,
        forall|u: u64| u < 64 ==> #[trigger] bit(m0, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)),
        cands_ok(old(buf)@, old(tb)@, n0 as int, sv, ps, b as int, w as int),
    ensures
        final(buf)@.len() == CAP, final(tb)@.len() == CAP, n <= n0 + 64,
        cands_ok(final(buf)@, final(tb)@, n as int, sv, ps, b as int, we as int),
    no_unwind
{
    let mut m = m0;
    let mut n = n0;
    let ghost mut p: int = 0;
    while m != 0
        invariant
            line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), table@.len() == 64,
            b <= w < we <= c.nl, we - w <= 64, buf@.len() == CAP, tb@.len() == CAP, n0 + 64 <= CAP,
            0 <= p <= we - w, n0 <= n <= n0 + p,
            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (p <= u < we - w && ship_in(lsd(sv)[w + u] as int)),
            cands_ok(buf@, tb@, n as int, sv, ps, b as int, w + p),
        decreases we - w - p,
    {
        proof { lemma_first_bit(m); }
        let t = tz64(m, table) as u64;
        proof {
            assert(bit(m, t));
            // rows w + p .. w + t are outside the window
            assert forall|l: int| w + p <= l < w + t implies !#[trigger] cand(sv, ps, l) by {
                let u = (l - w) as u64;
                assert(!bit(m, u));
            }
        }
        let ghost m1 = m;
        m = m & (m - 1);
        proof {
            assert(m1 - 1 == sub(m1, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u < we - w && ship_in(lsd(sv)[w + u] as int)) by {
                lemma_clear_lowest(m1, t, u);
            }
        }
        let i = w + t as usize;
        let st = supp_tag_at(c, smap, i, Ghost(sv), Ghost(ps));
        let ghost (buf0, tb0) = (buf@, tb@);
        buf[n] = i;
        tb[n] = st;
        let x: usize = if st != 0 { 1 } else { 0 };
        proof {
            let nn = n + x;
            assert(cand(sv, ps, i as int) == (x == 1));
            assert forall|tt: int| 0 <= tt < nn implies b <= #[trigger] buf@[tt] < we && cand(sv, ps, buf@[tt] as int)
                && tb@[tt] as int == stag_k(sv, ps, lsk(sv)[buf@[tt] as int]) by {
                if tt < n { assert(buf@[tt] == buf0[tt] && tb@[tt] == tb0[tt]); }
            }
            assert forall|tt: int, uu: int| 0 <= tt < uu < nn implies #[trigger] buf@[tt] < #[trigger] buf@[uu] by {
                if uu < n { assert(buf@[tt] == buf0[tt] && buf@[uu] == buf0[uu]); } else { assert(buf@[tt] == buf0[tt]); }
            }
            assert forall|l: int| b <= l < w + t + 1 && #[trigger] cand(sv, ps, l) implies
                exists|tt: int| 0 <= tt < nn && buf@[tt] == l by {
                if l < w + p {
                    let tt = choose|tt: int| 0 <= tt < n && buf0[tt] == l;
                    assert(buf@[tt] == buf0[tt]);
                } else {
                    assert(l == i);
                    assert(buf@[n as int] == l);
                }
            }
            p = t + 1;
        }
        n = n + x;
    }
    proof {
        assert forall|l: int| w + p <= l < we implies !#[trigger] cand(sv, ps, l) by {
            let u = (l - w) as u64;
            lemma_bit_zero(u);
            assert(!bit(m, u));
        }
        assert forall|l: int| b <= l < we && #[trigger] cand(sv, ps, l) implies
            exists|tt: int| 0 <= tt < n && buf@[tt] == l by {
            if l >= w + p {
                assert(!cand(sv, ps, l));
            }
        }
    }
    n
}

/// Append the candidates among the date-mask rows of the word at `w` (rows `w..we`) by testing every row, without
/// branches (for words with many rows in the window: no per-bit search).
fn word_cands_dense(c: &ScanCols, smap: &TagMap, m0: u64, w: usize, we: usize, b: usize,
    buf: &mut Vec<usize>, tb: &mut Vec<u8>, n0: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (n: usize)
    requires
        line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)),
        b <= w < we <= c.nl, we - w <= 64, old(buf)@.len() == CAP, old(tb)@.len() == CAP, n0 + 64 <= CAP,
        forall|u: u64| u < 64 ==> #[trigger] bit(m0, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)),
        cands_ok(old(buf)@, old(tb)@, n0 as int, sv, ps, b as int, w as int),
    ensures
        final(buf)@.len() == CAP, final(tb)@.len() == CAP, n <= n0 + 64,
        cands_ok(final(buf)@, final(tb)@, n as int, sv, ps, b as int, we as int),
    no_unwind
{
    let mut n = n0;
    let mut i = w;
    while i < we
        invariant
            line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)),
            b <= w <= i <= we <= c.nl, we - w <= 64, buf@.len() == CAP, tb@.len() == CAP, n0 + 64 <= CAP,
            n0 <= n <= n0 + (i - w),
            forall|u: u64| u < 64 ==> #[trigger] bit(m0, u) == (u < we - w && ship_in(lsd(sv)[w + u] as int)),
            cands_ok(buf@, tb@, n as int, sv, ps, b as int, i as int),
        decreases we - i,
    {
        let u = (i - w) as u64;
        let st0 = supp_tag_at(c, smap, i, Ghost(sv), Ghost(ps));
        let inw = (m0 >> u) & 1u64 == 1u64;
        proof { assert(bit(m0, u) == ship_in(lsd(sv)[i as int] as int)); }
        let st: u8 = if inw { st0 } else { 0 };
        let ghost (buf0, tb0) = (buf@, tb@);
        buf[n] = i;
        tb[n] = st;
        let x: usize = if st != 0 { 1 } else { 0 };
        proof {
            let nn = n + x;
            assert(cand(sv, ps, i as int) == (x == 1));
            assert forall|tt: int| 0 <= tt < nn implies b <= #[trigger] buf@[tt] < we && cand(sv, ps, buf@[tt] as int)
                && tb@[tt] as int == stag_k(sv, ps, lsk(sv)[buf@[tt] as int]) by {
                if tt < n { assert(buf@[tt] == buf0[tt] && tb@[tt] == tb0[tt]); }
            }
            assert forall|tt: int, uu: int| 0 <= tt < uu < nn implies #[trigger] buf@[tt] < #[trigger] buf@[uu] by {
                if uu < n { assert(buf@[tt] == buf0[tt] && buf@[uu] == buf0[uu]); } else { assert(buf@[tt] == buf0[tt]); }
            }
            assert forall|l: int| b <= l < i + 1 && #[trigger] cand(sv, ps, l) implies
                exists|tt: int| 0 <= tt < nn && buf@[tt] == l by {
                if l < i {
                    let tt = choose|tt: int| 0 <= tt < n && buf0[tt] == l;
                    assert(buf@[tt] == buf0[tt]);
                } else {
                    assert(buf@[n as int] == l);
                }
            }
        }
        n = n + x;
        i = i + 1;
    }
    n
}

/// The number of set bits of `m` (SWAR); it only chooses between the two candidate loops.
#[inline(always)]
fn ones(m: u64) -> (r: u64)
    no_unwind
{
    let x = m.wrapping_sub((m >> 1u64) & 0x5555_5555_5555_5555u64);
    let x = (x & 0x3333_3333_3333_3333u64).wrapping_add((x >> 2u64) & 0x3333_3333_3333_3333u64);
    let x = x.wrapping_add(x >> 4u64) & 0x0F0F_0F0F_0F0F_0F0Fu64;
    x.wrapping_mul(0x0101_0101_0101_0101u64) >> 56u64
}

/// Stage 1 of a round: the candidates of rows `b..e`, taking 64-row words from `b` on while `CAP` entries may still
/// hold a whole word's candidates (at least one word, so `e > b`).
fn collect(c: &ScanCols, smap: &TagMap, table: &[u8; 64], b: usize, hi: usize, buf: &mut Vec<usize>, tb: &mut Vec<u8>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (usize, usize))
    requires
        line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), table@.len() == 64,
        b < hi <= c.nl, old(buf)@.len() == CAP, old(tb)@.len() == CAP,
    ensures
        final(buf)@.len() == CAP, final(tb)@.len() == CAP, b < r.1 <= hi, r.0 <= CAP,
        cands_ok(final(buf)@, final(tb)@, r.0 as int, sv, ps, b as int, r.1 as int),
    no_unwind
{
    let mut n: usize = 0;
    let mut w = b;
    while w < hi && n + 64 <= CAP
        invariant
            line_cols_ok(*c, sv), tm_ok(*smap, sg(sv, ps)), table@.len() == 64,
            b <= w <= hi <= c.nl, buf@.len() == CAP, tb@.len() == CAP, n <= CAP,
            w == b ==> n == 0,
            cands_ok(buf@, tb@, n as int, sv, ps, b as int, w as int),
        decreases hi - w,
    {
        let we = if hi - w > 64 { w + 64 } else { hi };
        let m = word_mask(c, w, we, Ghost(sv));
        // words with many rows in the window test every row; sparse words visit their set bits
        if ones(m) >= 40 {
            n = word_cands_dense(c, smap, m, w, we, b, buf, tb, n, Ghost(sv), Ghost(ps));
        } else {
            n = word_cands(c, smap, table, m, w, we, b, buf, tb, n, Ghost(sv), Ghost(ps));
        }
        w = we;
    }
    (n, w)
}

// ------------------------------------------------------------------------------------------------ 2, 3: keys, order tags

/// Stage 2: `kb[t]` is the `l_orderkey` of candidate `buf[t]`.
fn cand_keys(c: &ScanCols, buf: &Vec<usize>, n: usize, kb: &mut Vec<i64>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), buf@.len() == CAP, old(kb)@.len() == CAP, n <= CAP,
        forall|t: int| 0 <= t < n ==> #[trigger] buf@[t] < c.nl,
    ensures
        final(kb)@.len() == CAP,
        forall|t: int| 0 <= t < n ==> #[trigger] final(kb)@[t] == lok(sv)[buf@[t] as int],
    no_unwind
{
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), buf@.len() == CAP, kb@.len() == CAP, n <= CAP, t <= n,
            forall|u: int| 0 <= u < n ==> #[trigger] buf@[u] < c.nl,
            forall|u: int| 0 <= u < t ==> #[trigger] kb@[u] == lok(sv)[buf@[u] as int],
        decreases n - t,
    {
        let k = c.lokey[buf[t]];
        kb[t] = k;
        t = t + 1;
    }
}

/// `ob[t]` is the tag of the order key of candidate `buf[t]`.
pub open spec fn otags_ok(ob: Seq<u8>, buf: Seq<usize>, n: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|t: int| 0 <= t < n ==> #[trigger] ob[t] as int == otag_k(sv, ps, lok(sv)[buf[t] as int])
}


/// `jb[t]` is an orders row and `xb[t]` its key, for each of the first `n` candidates.
pub open spec fn probed(jb: Seq<usize>, xb: Seq<i64>, n: int, c: ScanCols, sv: StoresView) -> bool {
    forall|t: int| 0 <= t < n ==> #[trigger] jb[t] < c.no && xb[t] == ok(sv)[jb[t] as int]
}

/// One probe round for the candidates whose probed key is not theirs: one step from the probed row towards the key
/// (`oindex::oix_step`), branch-free, so that the loads of different candidates overlap.
fn probe_round(c: &ScanCols, kb: &Vec<i64>, n: usize, jb: &mut Vec<usize>, xb: &mut Vec<i64>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), kb@.len() == CAP, old(jb)@.len() == CAP, old(xb)@.len() == CAP, n <= CAP,
        probed(old(jb)@, old(xb)@, n as int, *c, sv),
    ensures final(jb)@.len() == CAP, final(xb)@.len() == CAP, probed(final(jb)@, final(xb)@, n as int, *c, sv),
    no_unwind
{
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), kb@.len() == CAP, jb@.len() == CAP, xb@.len() == CAP, n <= CAP, t <= n,
            probed(jb@, xb@, n as int, *c, sv),
        decreases n - t,
    {
        let h = jb[t];
        let x = xb[t];
        let k = kb[t];
        let h2 = if x != k { oix_step(0, c.no, h, x, k) } else { h };
        let x2 = c.okey[h2];
        let ghost (jb0, xb0) = (jb@, xb@);
        jb[t] = h2;
        xb[t] = x2;
        proof {
            assert forall|u: int| 0 <= u < n implies #[trigger] jb@[u] < c.no && xb@[u] == ok(sv)[jb@[u] as int] by {
                if u != t { assert(jb@[u] == jb0[u] && xb@[u] == xb0[u]); }
            }
        }
        t = t + 1;
    }
}

/// Stage 3a (search mode): for each candidate a probed orders row (`probed`): the guess in its index segment
/// (`oindex`), then two steps towards the key. Each pass is a tight loop over the candidates whose loads do not
/// depend on each other, so that many of them are in flight at once.
fn cand_probes(c: &ScanCols, ox: &OIndex, kb: &Vec<i64>, n: usize, jb: &mut Vec<usize>, xb: &mut Vec<i64>, Ghost(sv): Ghost<StoresView>)
    requires
        line_cols_ok(*c, sv), oix_ok(*ox, c.no as int), ox.ok, kb@.len() == CAP, old(jb)@.len() == CAP,
        old(xb)@.len() == CAP, n <= CAP,
    ensures final(jb)@.len() == CAP, final(xb)@.len() == CAP, probed(final(jb)@, final(xb)@, n as int, *c, sv),
    no_unwind
{
    // the guesses (the index only)
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), oix_ok(*ox, c.no as int), ox.ok, kb@.len() == CAP, jb@.len() == CAP, n <= CAP, t <= n,
            forall|u: int| 0 <= u < t ==> #[trigger] jb@[u] < c.no,
        decreases n - t,
    {
        let k = kb[t];
        let sg = oix_seg(ox, k);
        let (_lo, _hi, h1) = oix_guess(ox, sg, k);
        let ghost jb0 = jb@;
        jb[t] = h1;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] jb@[u] < c.no by {
                if u < t { assert(jb@[u] == jb0[u]); }
            }
        }
        t = t + 1;
    }
    // the first probes
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), kb@.len() == CAP, jb@.len() == CAP, xb@.len() == CAP, n <= CAP, t <= n,
            forall|u: int| 0 <= u < n ==> #[trigger] jb@[u] < c.no,
            probed(jb@, xb@, t as int, *c, sv),
        decreases n - t,
    {
        let ghost xb0 = xb@;
        xb[t] = c.okey[jb[t]];
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] jb@[u] < c.no && xb@[u] == ok(sv)[jb@[u] as int] by {
                if u < t { assert(xb@[u] == xb0[u]); }
            }
        }
        t = t + 1;
    }
    probe_round(c, kb, n, jb, xb, Ghost(sv));
    probe_round(c, kb, n, jb, xb, Ghost(sv));
}

/// Stage 3: each candidate's order tag (`otags_ok`); `false` when a search does not find an order key (search mode).
fn cand_otags(c: &ScanCols, cmap: &TagMap, omap: &TagMap, search: bool, buf: &Vec<usize>, kb: &Vec<i64>, n: usize,
    jb: &mut Vec<usize>, cb: &mut Vec<i64>, ob: &mut Vec<u8>, ox: &OIndex, orow: &Vec<u64>, userow: bool,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (ok: bool)
    requires
        line_cols_ok(*c, sv), search ==> tm_ok(*cmap, cg(sv, ps)), !search ==> tm_ok(*omap, og(sv, ps)), oix_ok(*ox, c.no as int),
        userow ==> orow_ok(orow@, sv, ps),
        buf@.len() == CAP, kb@.len() == CAP, old(jb)@.len() == CAP, old(cb)@.len() == CAP, old(ob)@.len() == CAP, n <= CAP,
        forall|t: int| 0 <= t < n ==> #[trigger] buf@[t] < c.nl && kb@[t] == lok(sv)[buf@[t] as int],
    ensures
        final(ob)@.len() == CAP, final(jb)@.len() == CAP, final(cb)@.len() == CAP,
        ok ==> otags_ok(final(ob)@, buf@, n as int, sv, ps),
    no_unwind
{
    if !search {
        let mut t: usize = 0;
        while t < n
            invariant
                line_cols_ok(*c, sv), tm_ok(*omap, og(sv, ps)),
                buf@.len() == CAP, kb@.len() == CAP, ob@.len() == CAP, n <= CAP, t <= n,
                forall|u: int| 0 <= u < n ==> #[trigger] buf@[u] < c.nl && kb@[u] == lok(sv)[buf@[u] as int],
                otags_ok(ob@, buf@, t as int, sv, ps),
            decreases n - t,
        {
            let ct = tm_get(omap, kb[t], Ghost(og(sv, ps))) as u8;
            let ghost ob0 = ob@;
            ob[t] = ct;
            proof {
                assert forall|u: int| 0 <= u < t + 1 implies #[trigger] ob@[u] as int == otag_k(sv, ps, lok(sv)[buf@[u] as int]) by {
                    if u < t { assert(ob@[u] == ob0[u]); }
                }
            }
            t = t + 1;
        }
        return true;
    }
    if !ox.ok {
        return n == 0;
    }
    cand_probes(c, ox, kb, n, jb, cb, Ghost(sv));
    // the keys that the probes missed: bisection in the key's segment, between the rows that the distance of the keys
    // allows; a key that is not there means that the orders are not sorted by key, so the task stops and the query
    // builds the orders' map
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), oix_ok(*ox, c.no as int), ox.ok, kb@.len() == CAP, jb@.len() == CAP, ob@.len() == CAP,
            cb@.len() == CAP, n <= CAP, t <= n,
            probed(jb@, cb@, n as int, *c, sv),
            forall|u: int| 0 <= u < t ==> #[trigger] jb@[u] < c.no && ok(sv)[jb@[u] as int] == kb@[u],
        decreases n - t,
    {
        let k = kb[t];
        if cb[t] != k {
            let sg = oix_seg(ox, k);
            let (lo, hi, h1) = oix_guess(ox, sg, k);
            let (l, r) = oix_bracket(lo, hi, h1, c.okey[h1], k);
            match seg_find(c.okey, c.no, k, l, r) {
                Some(j1) => {
                    let ghost (jb0, cb0) = (jb@, cb@);
                    jb[t] = j1;
                    cb[t] = k;
                    proof {
                        assert forall|u: int| 0 <= u < n implies #[trigger] jb@[u] < c.no && cb@[u] == ok(sv)[jb@[u] as int] by {
                            if u != t { assert(jb@[u] == jb0[u] && cb@[u] == cb0[u]); }
                        }
                        assert forall|u: int| 0 <= u < t + 1 implies #[trigger] jb@[u] < c.no && ok(sv)[jb@[u] as int] == kb@[u] by {
                            if u != t { assert(jb@[u] == jb0[u]); }
                        }
                    }
                },
                None => { return false; },
            }
        } else {
            proof {
                assert(probed(jb@, cb@, n as int, *c, sv));
                assert(jb@[t as int] < c.no && cb@[t as int] == ok(sv)[jb@[t as int] as int]);
            }
        }
        t = t + 1;
    }
    if userow {
        // the orders' row tags
        let mut t: usize = 0;
        while t < n
            invariant
                line_cols_ok(*c, sv), orow_ok(orow@, sv, ps),
                buf@.len() == CAP, kb@.len() == CAP, jb@.len() == CAP, ob@.len() == CAP, n <= CAP, t <= n,
                forall|u: int| 0 <= u < n ==> #[trigger] buf@[u] < c.nl && kb@[u] == lok(sv)[buf@[u] as int],
                forall|u: int| 0 <= u < n ==> #[trigger] jb@[u] < c.no && ok(sv)[jb@[u] as int] == kb@[u],
                otags_ok(ob@, buf@, t as int, sv, ps),
            decreases n - t,
        {
            let j = jb[t];
            proof {
                assert(j < c.no);
                assert(j / 32 < orow@.len());
            }
            let ct = row_tag(orow, j) as u8;
            proof {
                let k = kb@[t as int];
                assert(ok(sv)[j as int] == k);
                lemma_key_row(ok(sv), k);
                assert(has_key(ok(sv), k));
                assert(key_row(ok(sv), k) == j as int);
                assert(rtag(orow@, j as int) == ctag_k(sv, ps, oc(sv)[j as int]));
            }
            let ghost ob0 = ob@;
            ob[t] = ct;
            proof {
                assert forall|u: int| 0 <= u < t + 1 implies #[trigger] ob@[u] as int == otag_k(sv, ps, lok(sv)[buf@[u] as int]) by {
                    if u < t { assert(ob@[u] == ob0[u]); }
                }
            }
            t = t + 1;
        }
        return true;
    }
    // the orders' customer keys, then their tags (independent loads in each loop)
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), kb@.len() == CAP, jb@.len() == CAP, cb@.len() == CAP, n <= CAP, t <= n,
            forall|u: int| 0 <= u < n ==> #[trigger] jb@[u] < c.no,
            forall|u: int| 0 <= u < t ==> #[trigger] cb@[u] == oc(sv)[jb@[u] as int],
        decreases n - t,
    {
        let ghost cb0 = cb@;
        cb[t] = c.ocust[jb[t]];
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] cb@[u] == oc(sv)[jb@[u] as int] by {
                if u < t { assert(cb@[u] == cb0[u]); }
            }
        }
        t = t + 1;
    }
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), tm_ok(*cmap, cg(sv, ps)),
            buf@.len() == CAP, kb@.len() == CAP, jb@.len() == CAP, cb@.len() == CAP, ob@.len() == CAP, n <= CAP, t <= n,
            forall|u: int| 0 <= u < n ==> #[trigger] buf@[u] < c.nl && kb@[u] == lok(sv)[buf@[u] as int],
            forall|u: int| 0 <= u < n ==> #[trigger] jb@[u] < c.no && ok(sv)[jb@[u] as int] == kb@[u],
            forall|u: int| 0 <= u < n ==> #[trigger] cb@[u] == oc(sv)[jb@[u] as int],
            otags_ok(ob@, buf@, t as int, sv, ps),
        decreases n - t,
    {
        let ct = tm_get(cmap, cb[t], Ghost(cg(sv, ps))) as u8;
        proof {
            let k = kb@[t as int];
            let j = jb@[t as int];
            assert(j < c.no && ok(sv)[j as int] == k);
            lemma_key_row(ok(sv), k);
            assert(has_key(ok(sv), k));
            assert(key_row(ok(sv), k) == j as int);
            assert(cb@[t as int] == oc(sv)[j as int]);
        }
        let ghost ob0 = ob@;
        ob[t] = ct;
        proof {
            assert forall|u: int| 0 <= u < t + 1 implies #[trigger] ob@[u] as int == otag_k(sv, ps, lok(sv)[buf@[u] as int]) by {
                if u < t { assert(ob@[u] == ob0[u]); }
            }
        }
        t = t + 1;
    }
    true
}

// ------------------------------------------------------------------------------------------------ 4: qualifying rows

/// `qb[0..nq]` lists, in increasing order, exactly the qualifying rows among `b..e`; `gb[t]` is the group of row
/// `qb[t]`.
pub open spec fn quals_ok(qb: Seq<usize>, gb: Seq<u8>, nq: int, sv: StoresView, ps: Seq<Literal>, b: int, e: int) -> bool {
    &&& 0 <= nq <= qb.len() && nq <= gb.len()
    &&& forall|t: int| 0 <= t < nq ==> b <= #[trigger] qb[t] < e && line_qual(sv, ps, qb[t] as int)
        && gb[t] < 4 && gb[t] as int == line_grp(sv, ps, qb[t] as int)
    &&& forall|t: int, u: int| 0 <= t < u < nq ==> #[trigger] qb[t] < #[trigger] qb[u]
    &&& forall|l: int| b <= l < e && #[trigger] line_qual(sv, ps, l) ==> exists|t: int| 0 <= t < nq && qb[t] == l
}

/// Whether candidate row `i` (supplier tag `st`, order tag `ot`) qualifies, and its group.
fn qual_of(c: &ScanCols, i: usize, st: u8, ot: u8, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: (bool, u8))
    requires
        line_cols_ok(*c, sv), i < c.nl,
        st as int == stag_k(sv, ps, lsk(sv)[i as int]), ot as int == otag_k(sv, ps, lok(sv)[i as int]),
        ship_in(lsd(sv)[i as int] as int),
    ensures
        r.0 == line_qual(sv, ps, i as int),
        r.0 ==> r.1 < 4 && r.1 as int == line_grp(sv, ps, i as int),
    no_unwind
{
    proof { lemma_line_tags(sv, ps, i as int); }
    let q1 = st % 2 == 1 && ot >= 2;
    let q = q1 || (st >= 2 && ot % 2 == 1);
    let g: u8 = (if q1 { 0u8 } else { 2u8 }) + (if c.lship[i] >= 9496 { 1u8 } else { 0u8 });
    (q, g)
}

/// Stage 4: the qualifying candidates and their groups (`quals_ok`).
fn cand_quals(c: &ScanCols, buf: &Vec<usize>, tb: &Vec<u8>, ob: &Vec<u8>, n: usize, qb: &mut Vec<usize>,
    gb: &mut Vec<u8>, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(b): Ghost<int>, Ghost(e): Ghost<int>) -> (nq: usize)
    requires
        line_cols_ok(*c, sv), 0 <= b <= e <= c.nl,
        buf@.len() == CAP, tb@.len() == CAP, ob@.len() == CAP, old(qb)@.len() == CAP, old(gb)@.len() == CAP, n <= CAP,
        cands_ok(buf@, tb@, n as int, sv, ps, b, e),
        otags_ok(ob@, buf@, n as int, sv, ps),
    ensures
        final(qb)@.len() == CAP, final(gb)@.len() == CAP,
        quals_ok(final(qb)@, final(gb)@, nq as int, sv, ps, b, e),
    no_unwind
{
    let mut nq: usize = 0;
    let mut t: usize = 0;
    while t < n
        invariant
            line_cols_ok(*c, sv), 0 <= b <= e <= c.nl,
            buf@.len() == CAP, tb@.len() == CAP, ob@.len() == CAP, qb@.len() == CAP, gb@.len() == CAP, n <= CAP,
            cands_ok(buf@, tb@, n as int, sv, ps, b, e),
            otags_ok(ob@, buf@, n as int, sv, ps),
            t <= n, nq <= t,
            forall|u: int| 0 <= u < nq ==> b <= #[trigger] qb@[u] < e && line_qual(sv, ps, qb@[u] as int)
                && gb@[u] < 4 && gb@[u] as int == line_grp(sv, ps, qb@[u] as int),
            forall|u: int, v: int| 0 <= u < v < nq ==> #[trigger] qb@[u] < #[trigger] qb@[v],
            t < n ==> forall|u: int| 0 <= u < nq ==> #[trigger] qb@[u] < buf@[t as int],
            forall|u: int| 0 <= u < t && #[trigger] line_qual(sv, ps, buf@[u] as int) ==> exists|v: int| 0 <= v < nq && qb@[v] == buf@[u],
        decreases n - t,
    {
        let i = buf[t];
        assert(b <= buf@[t as int] < e && cand(sv, ps, i as int));
        assert(ob@[t as int] as int == otag_k(sv, ps, lok(sv)[i as int]));
        let (q, g) = qual_of(c, i, tb[t], ob[t], Ghost(sv), Ghost(ps));
        let ghost (qb0, gb0) = (qb@, gb@);
        qb[nq] = i;
        gb[nq] = g;
        let x: usize = if q { 1 } else { 0 };
        proof {
            let nn = nq + x;
            assert forall|u: int| 0 <= u < nn implies b <= #[trigger] qb@[u] < e && line_qual(sv, ps, qb@[u] as int)
                && gb@[u] < 4 && gb@[u] as int == line_grp(sv, ps, qb@[u] as int) by {
                if u < nq { assert(qb@[u] == qb0[u] && gb@[u] == gb0[u]); }
            }
            assert forall|u: int, v: int| 0 <= u < v < nn implies #[trigger] qb@[u] < #[trigger] qb@[v] by {
                if v < nq { assert(qb@[u] == qb0[u] && qb@[v] == qb0[v]); } else { assert(qb@[u] == qb0[u]); }
            }
            if t + 1 < n {
                assert(buf@[t as int] < buf@[t + 1]);
                assert forall|u: int| 0 <= u < nn implies #[trigger] qb@[u] < buf@[t + 1] by {
                    if u < nq { assert(qb@[u] == qb0[u]); }
                }
            }
            assert forall|u: int| 0 <= u < t + 1 && #[trigger] line_qual(sv, ps, buf@[u] as int) implies
                exists|v: int| 0 <= v < nn && qb@[v] == buf@[u] by {
                if u < t {
                    let v = choose|v: int| 0 <= v < nq && qb0[v] == buf@[u];
                    assert(qb@[v] == qb0[v]);
                } else {
                    assert(qb@[nq as int] == buf@[u]);
                }
            }
        }
        nq = nq + x;
        t = t + 1;
    }
    proof {
        assert forall|l: int| b <= l < e && #[trigger] line_qual(sv, ps, l) implies exists|v: int| 0 <= v < nq && qb@[v] == l by {
            if !cand(sv, ps, l) {
                lemma_not_cand(sv, ps, l);
            }
            let u = choose|u: int| 0 <= u < n && buf@[u] == l;
            assert(line_qual(sv, ps, buf@[u] as int));
        }
    }
    nq
}

// ------------------------------------------------------------------------------------------------ 5: sums

/// Per-group accumulators: count, volume and absolute volume (scale 4) of groups 0..4.
pub struct Acc {
    pub cnt: Vec<usize>,
    pub sum: Vec<i128>,
    pub abs: Vec<i128>,
}

/// The accumulators are the sums over the rows `lo..hi`.
pub open spec fn acc_ok(a: Acc, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& a.cnt@.len() == 4 && a.sum@.len() == 4 && a.abs@.len() == 4
    &&& forall|g: int| #![trigger a.cnt@[g]] #![trigger a.sum@[g]] #![trigger a.abs@[g]] 0 <= g < 4 ==> {
        &&& a.cnt@[g] as int == lsum(sv, ps, g, 0, lo, hi)
        &&& a.sum@[g] as int == lsum(sv, ps, g, 1, lo, hi)
        &&& a.abs@[g] as int == lsum(sv, ps, g, 2, lo, hi)
    }
}

/// `|l_extendedprice * (100 - l_discount)| < 10^31` for numeric(15,2) values.
pub proof fn lemma_val_bound(p: i128, d: i128)
    requires num15(p), num15(d),
    ensures abs(p as int * (100 - d as int)) < 10_000_000_000_000_000_000_000_000_000_000,
{
    let x = abs(p as int);
    let y = abs(100 - d as int);
    assert(abs(p as int * (100 - d as int)) == x * y) by (nonlinear_arith)
        requires x == abs(p as int), y == abs(100 - d as int);
    assert(x < 1_000_000_000_000_000);
    assert(y < 10_000_000_000_000_000);
    assert(x * y < 10_000_000_000_000_000_000_000_000_000_000) by (nonlinear_arith)
        requires 0 <= x < 1_000_000_000_000_000, 0 <= y < 10_000_000_000_000_000;
}

/// Add row `i`'s contribution to the accumulators of rows `lo..i` (rows between the last row added and `i`
/// contribute nothing). `None` when an absolute sum would exceed `i128::MAX` (then `lsum(g, 2, lo, i + 1)` does).
pub fn acc_add(acc: &mut Acc, c: &ScanCols, q: bool, g: usize, i: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>,
    Ghost(lo): Ghost<int>) -> (over: Option<usize>)
    requires
        line_cols_ok(*c, sv), 0 <= lo <= i < c.nl,
        acc_ok(*old(acc), sv, ps, lo, i as int),
        q == line_qual(sv, ps, i as int),
        q ==> g < 4 && g as int == line_grp(sv, ps, i as int),
    ensures
        over is None ==> acc_ok(*final(acc), sv, ps, lo, i + 1),
        over matches Some(h) ==> h < 4 && lsum(sv, ps, h as int, 2, lo, i + 1) > i128_max(),
        final(acc).cnt@.len() == 4 && final(acc).sum@.len() == 4 && final(acc).abs@.len() == 4,
    no_unwind
{
    let ghost a0 = *acc;
    if !q {
        proof {
            assert forall|h: int, w: int| 0 <= h < 4 implies #[trigger] lsum(sv, ps, h, w, lo, i + 1)
                == lsum(sv, ps, h, w, lo, i as int) by {
                assert(lterm(sv, ps, h, w, i as int) == 0);
            }
            assert forall|h: int| 0 <= h < 4 implies {
                &&& #[trigger] acc.cnt@[h] as int == lsum(sv, ps, h, 0, lo, i + 1)
                &&& acc.sum@[h] as int == lsum(sv, ps, h, 1, lo, i + 1)
                &&& acc.abs@[h] as int == lsum(sv, ps, h, 2, lo, i + 1)
            } by {}
        }
        return None;
    }
    let p = c.lprice[i];
    let d = c.ldisc[i];
    proof {
        lemma_val_bound(p, d);
    }
    let v: i128 = p * (100 - d);
    let av: i128 = if v < 0 { -v } else { v };
    let ghost val = line_val(sv, i as int);
    assert(v as int == val && av as int == abs(val));
    let a = acc.abs[g];
    let s = acc.sum[g];
    let n = acc.cnt[g];
    proof {
        lemma_lsum_bounds(sv, ps, g as int, lo, i as int);
        lemma_lsum_count(sv, ps, g as int, lo, i as int);
    }
    if a > i128::MAX - av {
        proof {
            assert(lsum(sv, ps, g as int, 2, lo, i + 1) == lsum(sv, ps, g as int, 2, lo, i as int) + abs(val));
        }
        return Some(g);
    }
    acc.abs[g] = a + av;
    acc.sum[g] = s + v;
    acc.cnt[g] = n + 1;
    proof {
        assert forall|h: int| 0 <= h < 4 implies {
            &&& #[trigger] acc.cnt@[h] as int == lsum(sv, ps, h, 0, lo, i + 1)
            &&& acc.sum@[h] as int == lsum(sv, ps, h, 1, lo, i + 1)
            &&& acc.abs@[h] as int == lsum(sv, ps, h, 2, lo, i + 1)
        } by {
            if h != g {
                assert(acc.cnt@[h] == a0.cnt@[h] && acc.sum@[h] == a0.sum@[h] && acc.abs@[h] == a0.abs@[h]);
            }
        }
    }
    None
}

/// Counts are bounded by the number of rows.
pub proof fn lemma_lsum_count(sv: StoresView, ps: Seq<Literal>, g: int, lo: int, hi: int)
    requires lo <= hi,
    ensures lsum(sv, ps, g, 0, lo, hi) <= hi - lo,
    decreases hi - lo,
{
    if hi > lo {
        lemma_lsum_count(sv, ps, g, lo, hi - 1);
    }
}

/// The accumulators of `lo..x` are those of `lo..y` when no row of `x..y` qualifies.
proof fn lemma_acc_skip(a: Acc, sv: StoresView, ps: Seq<Literal>, lo: int, x: int, y: int)
    requires
        lo <= x <= y, acc_ok(a, sv, ps, lo, x),
        forall|l: int| x <= l < y ==> !#[trigger] line_qual(sv, ps, l),
    ensures acc_ok(a, sv, ps, lo, y),
{
    assert forall|h: int| 0 <= h < 4 implies {
        &&& #[trigger] a.cnt@[h] as int == lsum(sv, ps, h, 0, lo, y)
        &&& a.sum@[h] as int == lsum(sv, ps, h, 1, lo, y)
        &&& a.abs@[h] as int == lsum(sv, ps, h, 2, lo, y)
    } by {
        lemma_no_qual(sv, ps, h, 0, x, y);
        lemma_no_qual(sv, ps, h, 1, x, y);
        lemma_no_qual(sv, ps, h, 2, x, y);
        lemma_lsum_split(sv, ps, h, 0, lo, x, y);
        lemma_lsum_split(sv, ps, h, 1, lo, x, y);
        lemma_lsum_split(sv, ps, h, 2, lo, x, y);
    }
}

/// Stage 5: the listed qualifying rows of `b..e` added to the accumulators of `lo..b`.
fn qual_sums(c: &ScanCols, qb: &Vec<usize>, gb: &Vec<u8>, nq: usize, b: usize, e: usize, acc: &mut Acc,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>, Ghost(lo): Ghost<int>) -> (over: Option<usize>)
    requires
        line_cols_ok(*c, sv), 0 <= lo <= b < e <= c.nl,
        qb@.len() == CAP, gb@.len() == CAP,
        quals_ok(qb@, gb@, nq as int, sv, ps, b as int, e as int),
        acc_ok(*old(acc), sv, ps, lo, b as int),
    ensures
        over is None ==> acc_ok(*final(acc), sv, ps, lo, e as int),
        over matches Some(h) ==> h < 4 && exists|x: int| lo <= x <= e && lsum(sv, ps, h as int, 2, lo, x) > i128_max(),
        final(acc).cnt@.len() == 4 && final(acc).sum@.len() == 4 && final(acc).abs@.len() == 4,
    no_unwind
{
    let mut t: usize = 0;
    let ghost mut next: int = b as int;
    while t < nq
        invariant
            line_cols_ok(*c, sv), 0 <= lo <= b < e <= c.nl,
            qb@.len() == CAP, gb@.len() == CAP, t <= nq,
            quals_ok(qb@, gb@, nq as int, sv, ps, b as int, e as int),
            b <= next <= e,
            t < nq ==> next <= qb@[t as int],
            t > 0 ==> next == qb@[t - 1] + 1,
            t == 0 ==> next == b,
            acc_ok(*acc, sv, ps, lo, next),
        decreases nq - t,
    {
        let i = qb[t];
        let g = gb[t] as usize;
        // rows next..i do not qualify
        proof {
            assert forall|l: int| next <= l < i implies !#[trigger] line_qual(sv, ps, l) by {
                if line_qual(sv, ps, l) {
                    let tt = choose|tt: int| 0 <= tt < nq && qb@[tt] == l;
                    if tt < t - 1 {
                        assert(qb@[tt] < qb@[t - 1]);
                    } else if tt > t {
                        assert(qb@[t as int] < qb@[tt]);
                    }
                }
            }
            lemma_acc_skip(*acc, sv, ps, lo, next, i as int);
        }
        match acc_add(acc, c, true, g, i, Ghost(sv), Ghost(ps), Ghost(lo)) {
            Some(h) => { return Some(h); },
            None => {},
        }
        proof { next = i + 1; }
        t = t + 1;
    }
    proof {
        assert forall|l: int| next <= l < e implies !#[trigger] line_qual(sv, ps, l) by {
            if line_qual(sv, ps, l) {
                let tt = choose|tt: int| 0 <= tt < nq && qb@[tt] == l;
                if tt < nq - 1 { assert(qb@[tt] < qb@[nq - 1]); }
            }
        }
        lemma_acc_skip(*acc, sv, ps, lo, next, e as int);
    }
    None
}

// ------------------------------------------------------------------------------------------------ the task

/// The candidate buffers of a task (`CAP` entries each).
pub struct Bufs {
    pub buf: Vec<usize>,
    pub tb: Vec<u8>,
    pub kb: Vec<i64>,
    pub jb: Vec<usize>,
    pub cb: Vec<i64>,
    pub ob: Vec<u8>,
    pub qb: Vec<usize>,
    pub gb: Vec<u8>,
}

pub open spec fn bufs_ok(x: Bufs) -> bool {
    &&& x.buf@.len() == CAP && x.tb@.len() == CAP && x.kb@.len() == CAP && x.jb@.len() == CAP
    &&& x.cb@.len() == CAP && x.ob@.len() == CAP && x.qb@.len() == CAP && x.gb@.len() == CAP
}

/// Fresh buffers (calling thread).
pub fn bufs_new() -> (x: Bufs)
    ensures bufs_ok(x),
{
    Bufs { buf: filled(CAP, 0usize), tb: filled(CAP, 0u8), kb: filled(CAP, 0i64), jb: filled(CAP, 0usize), cb: filled(CAP, 0i64), ob: filled(CAP, 0u8), qb: filled(CAP, 0usize),
        gb: filled(CAP, 0u8) }
}

/// Zero accumulators (four groups).
pub open spec fn acc_zeroed(a: Acc) -> bool {
    &&& a.cnt@ == Seq::new(4, |_i: int| 0usize)
    &&& a.sum@ == Seq::new(4, |_i: int| 0i128)
    &&& a.abs@ == Seq::new(4, |_i: int| 0i128)
}

/// Fresh zero accumulators (calling thread).
pub fn acc_zero() -> (a: Acc)
    ensures acc_zeroed(a),
{
    Acc { cnt: filled(4, 0usize), sum: filled(4, 0i128), abs: filled(4, 0i128) }
}

/// Zero accumulators are the sums over an empty range.
pub proof fn lemma_acc_empty(a: Acc, sv: StoresView, ps: Seq<Literal>, lo: int)
    requires acc_zeroed(a),
    ensures acc_ok(a, sv, ps, lo, lo),
{
    assert forall|g: int| 0 <= g < 4 implies {
        &&& #[trigger] a.cnt@[g] as int == lsum(sv, ps, g, 0, lo, lo)
        &&& a.sum@[g] as int == lsum(sv, ps, g, 1, lo, lo)
        &&& a.abs@[g] as int == lsum(sv, ps, g, 2, lo, lo)
    } by {}
}

/// Zero the accumulators in place (worker bodies cannot allocate).
fn acc_reset(acc: &mut Acc)
    requires old(acc).cnt@.len() == 4 && old(acc).sum@.len() == 4 && old(acc).abs@.len() == 4,
    ensures acc_zeroed(*final(acc)),
    no_unwind
{
    let mut g: usize = 0;
    while g < 4
        invariant
            g <= 4, acc.cnt@.len() == 4 && acc.sum@.len() == 4 && acc.abs@.len() == 4,
            forall|h: int| 0 <= h < g ==> acc.cnt@[h] == 0usize && acc.sum@[h] == 0i128 && acc.abs@[h] == 0i128,
        decreases 4 - g,
    {
        acc.cnt[g] = 0;
        acc.sum[g] = 0;
        acc.abs[g] = 0;
        g = g + 1;
    }
    proof {
        assert(acc.cnt@ =~= Seq::new(4, |_i: int| 0usize));
        assert(acc.sum@ =~= Seq::new(4, |_i: int| 0i128));
        assert(acc.abs@ =~= Seq::new(4, |_i: int| 0i128));
    }
}

/// The scan of rows `lo..hi` (one block) in rounds, into the accumulators (reset first). `None` and `true` when the
/// rows' sums are in `acc`; `Some(g)` when group `g`'s absolute sum over some prefix exceeds `i128::MAX`; `false` when a
/// search failed.
fn scan_range(c: &ScanCols, smap: &TagMap, cmap: &TagMap, omap: &TagMap, search: bool, lo: usize, hi: usize,
    bufs: &mut Bufs, acc: &mut Acc, ox: &OIndex, orow: &Vec<u64>, userow: bool, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (Option<usize>, bool))
    requires
        line_cols_ok(*c, sv), looks_ok(*smap, *cmap, *omap, search, sv, ps), oix_ok(*ox, c.no as int),
        userow ==> orow_ok(orow@, sv, ps),
        lo <= hi <= c.nl, bufs_ok(*old(bufs)),
        old(acc).cnt@.len() == 4 && old(acc).sum@.len() == 4 && old(acc).abs@.len() == 4,
    ensures
        bufs_ok(*final(bufs)),
        final(acc).cnt@.len() == 4 && final(acc).sum@.len() == 4 && final(acc).abs@.len() == 4,
        r.1 && r.0 is None ==> acc_ok(*final(acc), sv, ps, lo as int, hi as int),
        r.0 matches Some(h) ==> h < 4 && exists|x: int| lo <= x <= hi && lsum(sv, ps, h as int, 2, lo as int, x) > i128_max(),
    no_unwind
{
    acc_reset(acc);
    proof { lemma_acc_empty(*acc, sv, ps, lo as int); }
    let table = tz_table_array();
    let mut b = lo;
    while b < hi
        invariant
            line_cols_ok(*c, sv), looks_ok(*smap, *cmap, *omap, search, sv, ps), table@.len() == 64, oix_ok(*ox, c.no as int),
            userow ==> orow_ok(orow@, sv, ps),
            lo <= b <= hi <= c.nl, bufs_ok(*bufs),
            acc_ok(*acc, sv, ps, lo as int, b as int),
        decreases hi - b,
    {
        let (n, e) = collect(c, smap, &table, b, hi, &mut bufs.buf, &mut bufs.tb, Ghost(sv), Ghost(ps));
        cand_keys(c, &bufs.buf, n, &mut bufs.kb, Ghost(sv));
        if !cand_otags(c, cmap, omap, search, &bufs.buf, &bufs.kb, n, &mut bufs.jb, &mut bufs.cb, &mut bufs.ob, ox, orow, userow, Ghost(sv), Ghost(ps)) {
            return (None, false);
        }
        let nq = cand_quals(c, &bufs.buf, &bufs.tb, &bufs.ob, n, &mut bufs.qb, &mut bufs.gb, Ghost(sv), Ghost(ps), Ghost(b as int), Ghost(e as int));
        match qual_sums(c, &bufs.qb, &bufs.gb, nq, b, e, acc, Ghost(sv), Ghost(ps), Ghost(lo as int)) {
            Some(h) => {
                proof {
                    let x = choose|x: int| lo <= x <= e && lsum(sv, ps, h as int, 2, lo as int, x) > i128_max();
                    assert(lo <= x <= hi && lsum(sv, ps, h as int, 2, lo as int, x) > i128_max());
                }
                return (Some(h), true);
            },
            None => {},
        }
        b = e;
    }
    (None, true)
}

/// The blocks of task `t` among `nt` tasks: blocks `t, t + nt, ...` below `nblk`.
pub open spec fn nblocks(t: int, nt: int, nblk: int) -> int {
    if t < nblk { (nblk - 1 - t) / nt + 1 } else { 0 }
}

/// The first row of block `b`, and the end of its rows.
pub open spec fn blk_lo(b: int) -> int { b * BLK }
pub open spec fn blk_hi(b: int, n: int) -> int { if (b + 1) * BLK < n { (b + 1) * BLK } else { n } }

/// Group `g`'s three sums at `j + g`.
pub open spec fn grp_sums_ok(cnt: Seq<usize>, sum: Seq<i128>, abs: Seq<i128>, j: int, g: int, sv: StoresView,
    ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& cnt[j + g] as int == lsum(sv, ps, g, 0, lo, hi)
    &&& sum[j + g] as int == lsum(sv, ps, g, 1, lo, hi)
    &&& abs[j + g] as int == lsum(sv, ps, g, 2, lo, hi)
}

/// Entries `4 i .. 4 i + 4` are the sums of the `i`-th block of task `t`.
pub open spec fn blk_ok(cnt: Seq<usize>, sum: Seq<i128>, abs: Seq<i128>, i: int, t: int, nt: int, sv: StoresView,
    ps: Seq<Literal>, n: int) -> bool {
    let b = t + i * nt;
    &&& grp_sums_ok(cnt, sum, abs, 4 * i, 0, sv, ps, blk_lo(b), blk_hi(b, n))
    &&& grp_sums_ok(cnt, sum, abs, 4 * i, 1, sv, ps, blk_lo(b), blk_hi(b, n))
    &&& grp_sums_ok(cnt, sum, abs, 4 * i, 2, sv, ps, blk_lo(b), blk_hi(b, n))
    &&& grp_sums_ok(cnt, sum, abs, 4 * i, 3, sv, ps, blk_lo(b), blk_hi(b, n))
}

/// One task of the scan: its blocks, with its preallocated buffers, accumulators and outputs.
pub struct ScanTask {
    pub cols: ScanCols,
    pub smap: Arc<TagMap>,
    pub cmap: Arc<TagMap>,
    pub omap: Arc<TagMap>,
    pub oix: Arc<OIndex>,
    pub orow: Arc<Vec<u64>>,
    pub userow: bool,
    pub search: bool,
    pub t: usize,
    pub nt: usize,
    pub nblk: usize,
    pub bufs: Bufs,
    pub acc: Acc,
    pub cnt: Vec<usize>,
    pub sum: Vec<i128>,
    pub abs: Vec<i128>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// A task's result: the sums of each of its blocks; or a group whose absolute sum over some rows exceeds
/// `i128::MAX`; or a failed search.
pub struct ScanOut {
    pub cnt: Vec<usize>,
    pub sum: Vec<i128>,
    pub abs: Vec<i128>,
    pub over: Option<usize>,
    pub fail: bool,
}

pub open spec fn scan_out_ok(o: ScanOut, sv: StoresView, ps: Seq<Literal>, t: int, nt: int, nblk: int, n: int) -> bool {
    &&& o.cnt@.len() == 4 * nblocks(t, nt, nblk) && o.sum@.len() == o.cnt@.len() && o.abs@.len() == o.cnt@.len()
    &&& (!o.fail && o.over is None) ==> forall|i: int| 0 <= i < nblocks(t, nt, nblk) ==>
        #[trigger] blk_ok(o.cnt@, o.sum@, o.abs@, i, t, nt, sv, ps, n)
    &&& o.over matches Some(h) ==> h < 4 && exists|lo: int, x: int| 0 <= lo <= x <= n && lsum(sv, ps, h as int, 2, lo, x) > i128_max()
}

pub open spec fn scan_pre(x: ScanTask) -> bool {
    &&& line_cols_ok(x.cols, x.sv@)
    &&& looks_ok(*x.smap, *x.cmap, *x.omap, x.search, x.sv@, x.ps@)
    &&& oix_ok(*x.oix, x.cols.no as int)
    &&& x.userow ==> orow_ok(x.orow@, x.sv@, x.ps@)
    &&& 1 <= x.nt <= 64 && x.t < x.nt
    &&& x.nblk as int * BLK < x.cols.nl + BLK && x.nblk <= x.cols.nl
    &&& bufs_ok(x.bufs)
    &&& x.acc.cnt@.len() == 4 && x.acc.sum@.len() == 4 && x.acc.abs@.len() == 4
    &&& x.cnt@.len() == 4 * nblocks(x.t as int, x.nt as int, x.nblk as int)
    &&& x.sum@.len() == x.cnt@.len() && x.abs@.len() == x.cnt@.len()
}

/// Copy the accumulators into entries `4 i .. 4 i + 4` of the outputs.
fn put_block(cnt: &mut Vec<usize>, sum: &mut Vec<i128>, abs: &mut Vec<i128>, acc: &Acc, i: usize)
    requires
        4 * i + 4 <= old(cnt)@.len(), old(sum)@.len() == old(cnt)@.len(), old(abs)@.len() == old(cnt)@.len(),
        acc.cnt@.len() == 4 && acc.sum@.len() == 4 && acc.abs@.len() == 4,
    ensures
        final(cnt)@.len() == old(cnt)@.len() && final(sum)@.len() == old(cnt)@.len() && final(abs)@.len() == old(cnt)@.len(),
        forall|j: int| 0 <= j < old(cnt)@.len() && !(4 * i <= j < 4 * i + 4) ==>
            #[trigger] final(cnt)@[j] == old(cnt)@[j] && final(sum)@[j] == old(sum)@[j] && final(abs)@[j] == old(abs)@[j],
        forall|g: int| 0 <= g < 4 ==> #[trigger] final(cnt)@[4 * i + g] == acc.cnt@[g] && final(sum)@[4 * i + g] == acc.sum@[g]
            && final(abs)@[4 * i + g] == acc.abs@[g],
    no_unwind
{
    let len = cnt.len();
    let mut g: usize = 0;
    while g < 4
        invariant
            g <= 4, 4 * i + 4 <= cnt@.len(), len == cnt@.len(), sum@.len() == cnt@.len(), abs@.len() == cnt@.len(), cnt@.len() == old(cnt)@.len(),
            acc.cnt@.len() == 4 && acc.sum@.len() == 4 && acc.abs@.len() == 4,
            forall|j: int| 0 <= j < cnt@.len() && !(4 * i <= j < 4 * i + g) ==>
                #[trigger] cnt@[j] == old(cnt)@[j] && sum@[j] == old(sum)@[j] && abs@[j] == old(abs)@[j],
            forall|h: int| 0 <= h < g ==> #[trigger] cnt@[4 * i + h] == acc.cnt@[h] && sum@[4 * i + h] == acc.sum@[h]
                && abs@[4 * i + h] == acc.abs@[h],
        decreases 4 - g,
    {
        let ghost (c0, s0, a0) = (cnt@, sum@, abs@);
        cnt[4 * i + g] = acc.cnt[g];
        sum[4 * i + g] = acc.sum[g];
        abs[4 * i + g] = acc.abs[g];
        proof {
            assert forall|j: int| 0 <= j < cnt@.len() && !(4 * i <= j < 4 * i + g + 1) implies
                #[trigger] cnt@[j] == old(cnt)@[j] && sum@[j] == old(sum)@[j] && abs@[j] == old(abs)@[j] by {
                assert(cnt@[j] == c0[j] && sum@[j] == s0[j] && abs@[j] == a0[j]);
                assert(c0[j] == old(cnt)@[j]);
            }
            assert forall|h: int| 0 <= h < g + 1 implies #[trigger] cnt@[4 * i + h] == acc.cnt@[h] && sum@[4 * i + h] == acc.sum@[h]
                && abs@[4 * i + h] == acc.abs@[h] by {
                if h < g {
                    assert(cnt@[4 * i + h] == c0[4 * i + h]);
                }
            }
        }
        g = g + 1;
    }
}

impl WorkerTask for ScanTask {
    type Output = ScanOut;

    open spec fn pre(&self) -> bool {
        scan_pre(*self)
    }

    open spec fn post(&self, out: ScanOut) -> bool {
        scan_out_ok(out, self.sv@, self.ps@, self.t as int, self.nt as int, self.nblk as int, self.cols.nl as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.t as u64, self.nblk as u64)
    }

    fn run(self) -> (out: ScanOut) {
        let ghost x = self;
        let ScanTask { cols, smap, cmap, omap, oix, orow, userow, search, t, nt, nblk, bufs, acc, cnt, sum, abs, sv, ps } = self;
        let ghost (sv, ps) = (sv@, ps@);
        let sm: &TagMap = &*smap;
        let cm: &TagMap = &*cmap;
        let om: &TagMap = &*omap;
        let ox: &OIndex = &*oix;
        let orw: &Vec<u64> = &*orow;
        let mut bufs = bufs;
        let mut acc = acc;
        let mut cnt = cnt;
        let mut sum = sum;
        let mut abs = abs;
        let nb: usize = if t < nblk { (nblk - 1 - t) / nt + 1 } else { 0 };
        let mut i: usize = 0;
        while i < nb
            invariant
                scan_pre(x), x == self, cols == x.cols, search == x.search, t == x.t, nt == x.nt, nblk == x.nblk,
                sv == x.sv@, ps == x.ps@, *sm == *x.smap, *cm == *x.cmap, *om == *x.omap, *ox == *x.oix, *orw == *x.orow, userow == x.userow,
                nb as int == nblocks(t as int, nt as int, nblk as int), i <= nb,
                bufs_ok(bufs), acc.cnt@.len() == 4 && acc.sum@.len() == 4 && acc.abs@.len() == 4,
                cnt@.len() == 4 * nb && sum@.len() == cnt@.len() && abs@.len() == cnt@.len(),
                forall|q: int| 0 <= q < i ==> #[trigger] blk_ok(cnt@, sum@, abs@, q, t as int, nt as int, sv, ps, cols.nl as int),
            decreases nb - i,
        {
            proof {
                assert(t + i * nt <= nblk - 1) by (nonlinear_arith)
                    requires i < nb, nb == (nblk - 1 - t) / (nt as int) + 1, t < nblk, nt >= 1;
                assert((t + i * nt) * BLK < cols.nl) by (nonlinear_arith)
                    requires t + i * nt <= nblk - 1, nblk * BLK < cols.nl + BLK;
            }
            let b = t + i * nt;
            let lo = b * BLK;
            let hi = if cols.nl - lo > BLK { lo + BLK } else { cols.nl };
            let (over, ok) = scan_range(&cols, sm, cm, om, search, lo, hi, &mut bufs, &mut acc, ox, orw, userow, Ghost(sv), Ghost(ps));
            if !ok {
                return ScanOut { cnt, sum, abs, over: None, fail: true };
            }
            match over {
                Some(h) => {
                    return ScanOut { cnt, sum, abs, over: Some(h), fail: false };
                },
                None => {},
            }
            let ghost (c0, s0, a0) = (cnt@, sum@, abs@);
            proof {
                assert(4 * i + 4 <= 4 * nb);
            }
            put_block(&mut cnt, &mut sum, &mut abs, &acc, i);
            proof {
                assert(blk_lo(b as int) == lo as int);
                assert(blk_hi(b as int, cols.nl as int) == hi as int);
                assert forall|q: int| 0 <= q < i + 1 implies #[trigger] blk_ok(cnt@, sum@, abs@, q, t as int, nt as int, sv, ps, cols.nl as int) by {
                    if q < i {
                        assert(blk_ok(c0, s0, a0, q, t as int, nt as int, sv, ps, cols.nl as int));
                        assert forall|g: int| 0 <= g < 4 implies #[trigger] cnt@[4 * q + g] == c0[4 * q + g]
                            && sum@[4 * q + g] == s0[4 * q + g] && abs@[4 * q + g] == a0[4 * q + g] by {
                            assert(!(4 * i <= 4 * q + g < 4 * i + 4));
                        }
                        assert(cnt@[4 * q + 0] == c0[4 * q + 0]);
                        assert(cnt@[4 * q + 1] == c0[4 * q + 1]);
                        assert(cnt@[4 * q + 2] == c0[4 * q + 2]);
                        assert(cnt@[4 * q + 3] == c0[4 * q + 3]);
                    } else {
                        assert(cnt@[4 * q + 0] == acc.cnt@[0]);
                        assert(cnt@[4 * q + 1] == acc.cnt@[1]);
                        assert(cnt@[4 * q + 2] == acc.cnt@[2]);
                        assert(cnt@[4 * q + 3] == acc.cnt@[3]);
                        assert(acc.cnt@[0] as int == lsum(sv, ps, 0, 0, lo as int, hi as int));
                        assert(acc.cnt@[1] as int == lsum(sv, ps, 1, 0, lo as int, hi as int));
                        assert(acc.cnt@[2] as int == lsum(sv, ps, 2, 0, lo as int, hi as int));
                        assert(acc.cnt@[3] as int == lsum(sv, ps, 3, 0, lo as int, hi as int));
                    }
                }
            }
            i = i + 1;
        }
        ScanOut { cnt, sum, abs, over: None, fail: false }
    }
}

} // verus!
