//! One range partition's outcome and result rows (`Chunk`), and the statement's outcome from all partitions.
//!
//! `finish_part` finishes one range partition's table (inside its merge task): a COUNT beyond int8, a group outside
//! the capacity domain, or a `Chunk` of its rows sorted by `sort::sort_slots`, one vector per output column.
//! `combine_chunks` (calling thread) decides the outcome from all chunks (a COUNT error first, then a capacity
//! violation) and appends their columns in partition order: range partitions follow the key order
//! (`merge::lemma_part_order`), so the appended rows are sorted. The answer is columnar (`Answer::Columns`): no
//! allocation per row.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::limits::*;
use crate::spec::ast::*;
use crate::spec::order::*;
use crate::spec::fns::div::num_div_fits;
use crate::exec::value::*;
use crate::link::query::*;
use crate::link::expr::i128_max;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::sort::*;
use crate::agent::table::*;
use crate::agent::merge::*;
use crate::agent::part::*;
use crate::agent::output::*;
use crate::gendb_entry::results::*;

verus! {

/// One partition's outcome and, for status 0, its result rows in key order, one vector per output column.
pub struct Chunk {
    /// 0: result rows; 1: some group counts more than int8 rows; 2: some group is outside the capacity domain.
    pub status: u8,
    /// Returnflag and linestatus texts: row `t` is `bytes[off[t]..off[t + 1])`.
    pub rf_off: Vec<usize>,
    pub rf_b: Vec<u8>,
    pub ls_off: Vec<usize>,
    pub ls_b: Vec<u8>,
    /// SUM coefficients: quantity and price (scale 2), disc_price (scale 4), charge (scale 6).
    pub sum_qty: Vec<i128>,
    pub sum_price: Vec<i128>,
    pub sum_dp: Vec<i128>,
    pub sum_ch: Vec<i128>,
    /// AVG of quantity, price and discount.
    pub avg_qty: Vec<EVal>,
    pub avg_price: Vec<EVal>,
    pub avg_disc: Vec<EVal>,
    pub cnt: Vec<i64>,
    /// The partition's groups: row by row for status 0, in any order otherwise.
    pub gs: Ghost<Seq<Acc>>,
}

/// A text column of `n` values, from offset 0 to the end of its bytes.
pub open spec fn text_ok(off: Seq<usize>, b: Seq<u8>, n: int) -> bool {
    &&& off.len() == n + 1
    &&& off[0] == 0
    &&& off[n] == b.len()
    &&& forall|i: int| 0 <= i < n ==> #[trigger] text_le(off, b, i)
}

/// Value `i` of a text column lies inside its bytes.
pub open spec fn text_le(off: Seq<usize>, b: Seq<u8>, i: int) -> bool {
    off[i] <= off[i + 1] && off[i + 1] <= b.len()
}

/// Value `t` of a text column.
pub open spec fn text_val(off: Seq<usize>, b: Seq<u8>, t: int) -> Seq<u8> {
    b.subrange(off[t] as int, off[t + 1] as int)
}

/// Every column of the chunk holds `n` values.
pub open spec fn cols_ok(ch: Chunk, n: int) -> bool {
    &&& text_ok(ch.rf_off@, ch.rf_b@, n)
    &&& text_ok(ch.ls_off@, ch.ls_b@, n)
    &&& ch.sum_qty@.len() == n
    &&& ch.sum_price@.len() == n
    &&& ch.sum_dp@.len() == n
    &&& ch.sum_ch@.len() == n
    &&& ch.avg_qty@.len() == n
    &&& ch.avg_price@.len() == n
    &&& ch.avg_disc@.len() == n
    &&& ch.cnt@.len() == n
}

/// Result row `t` of the chunk.
pub open spec fn chunk_row(ch: Chunk, t: int) -> Row {
    seq![
        Val::Text(text_val(ch.rf_off@, ch.rf_b@, t)),
        Val::Text(text_val(ch.ls_off@, ch.ls_b@, t)),
        Val::Num { coeff: ch.sum_qty@[t] as int, scale: 2 },
        Val::Num { coeff: ch.sum_price@[t] as int, scale: 2 },
        Val::Num { coeff: ch.sum_dp@[t] as int, scale: 4 },
        Val::Num { coeff: ch.sum_ch@[t] as int, scale: 6 },
        ch.avg_qty@[t]@,
        ch.avg_price@[t]@,
        ch.avg_disc@[t]@,
        Val::Int(ch.cnt@[t] as int)
    ]
}

/// The facts of group `a` that its result row needs (`lemma_group_caps`).
pub open spec fn row_facts(pd: int, c: Cols, a: Acc) -> bool {
    &&& !a.over_dp && !a.over_ch
    &&& forall|j: int| 4 <= j <= 6 ==> num_div_fits(#[trigger] gsum(q1_spec(pd), crows(c), slot_key(c, a), j), 2, a.cnt as int, 0)
}

/// Rows `[0, n)` of the chunk are the result rows of the groups `gs`, in strictly increasing key order.
pub open spec fn chunk_rows_ok(pd: int, c: Cols, ch: Chunk, gs: Seq<Acc>, n: int) -> bool {
    &&& cols_ok(ch, n)
    &&& gs.len() == n
    &&& forall|t: int| 0 <= t < n ==> #[trigger] chunk_row(ch, t) == group_row(pd, crows(c), slot_key(c, gs[t]))
    &&& forall|t: int| 0 <= t < n ==> row_facts(pd, c, #[trigger] gs[t])
    &&& forall|i: int, j: int| 0 <= i < j < n ==> key_cmp_rows(c, (#[trigger] gs[i]).rep as int, (#[trigger] gs[j]).rep as int) < 0
}

/// Partition `p`'s chunk: its groups over all rows (`gs`) and its outcome.
pub open spec fn chunk_ok(pd: int, c: Cols, pf: Seq<usize>, p: u64, ch: Chunk) -> bool {
    &&& rtable_ok(pd, c, 0, c.n as int, ch.gs@, pf, p, (p + 1) as u64)
    &&& ch.status <= 2
    &&& (ch.status == 1 ==> exists|k: Row| #[trigger] gcount(q1_spec(pd), crows(c), k) > int8_max())
    &&& (ch.status != 1 ==> forall|t: int| 0 <= t < ch.gs@.len() ==> (#[trigger] ch.gs@[t]).cnt <= int8_max())
    &&& (ch.status == 2 ==> exists|k: Row, j: int| #[trigger] group_violation(pd, crows(c), k, j))
    &&& (ch.status == 0 ==> chunk_rows_ok(pd, c, ch, ch.gs@, ch.gs@.len() as int))
}

/// A chunk without rows, with room for `n` rows of `nb` key bytes.
fn new_chunk(status: u8, Ghost(gs): Ghost<Seq<Acc>>, n: usize, nb: usize) -> (ch: Chunk)
    ensures ch.status == status, ch.gs@ == gs, cols_ok(ch, 0),
{
    let mut rf_off: Vec<usize> = Vec::with_capacity(if n < usize::MAX { n + 1 } else { n });
    rf_off.push(0);
    let mut ls_off: Vec<usize> = Vec::with_capacity(if n < usize::MAX { n + 1 } else { n });
    ls_off.push(0);
    let ch = Chunk {
        status,
        rf_off,
        rf_b: Vec::with_capacity(nb),
        ls_off,
        ls_b: Vec::with_capacity(nb),
        sum_qty: Vec::with_capacity(n),
        sum_price: Vec::with_capacity(n),
        sum_dp: Vec::with_capacity(n),
        sum_ch: Vec::with_capacity(n),
        avg_qty: Vec::with_capacity(n),
        avg_price: Vec::with_capacity(n),
        avg_disc: Vec::with_capacity(n),
        cnt: Vec::with_capacity(n),
        gs: Ghost(gs),
    };
    proof {
        assert(ch.rf_off@ =~= seq![0usize]);
        assert(ch.ls_off@ =~= seq![0usize]);
    }
    ch
}

/// A text column after appending the bytes `x` as one more value.
pub proof fn lemma_text_push(off: Seq<usize>, b: Seq<u8>, n: int, x: Seq<u8>, off2: Seq<usize>, b2: Seq<u8>)
    requires
        n >= 0,
        text_ok(off, b, n),
        b2 == b + x,
        b2.len() <= usize::MAX,
        off2 == off.push(b2.len() as usize),
    ensures
        text_ok(off2, b2, n + 1),
        forall|t: int| 0 <= t < n ==> #[trigger] text_val(off2, b2, t) == text_val(off, b, t),
        text_val(off2, b2, n) == x,
{
    assert forall|i: int| 0 <= i < n + 1 implies #[trigger] text_le(off2, b2, i) by {
        if i < n {
            assert(text_le(off, b, i));
            assert(off2[i] == off[i] && off2[i + 1] == off[i + 1]);
        } else {
            assert(off2[i] == off[n]);
        }
    }
    assert forall|t: int| 0 <= t < n implies #[trigger] text_val(off2, b2, t) == text_val(off, b, t) by {
        assert(off2[t] == off[t] && off2[t + 1] == off[t + 1]);
        assert(text_le(off, b, t));
        assert(b2.subrange(off[t] as int, off[t + 1] as int) =~= b.subrange(off[t] as int, off[t + 1] as int));
    }
    assert(off2[n] == off[n]);
    assert(off2[0] == off[0]);
    assert(off2[n + 1] == b2.len());
    assert(b2.subrange(b.len() as int, b2.len() as int) =~= x);
}

/// Appends the result row of slot `s` of `g`: its key copy, the sums and count of `a`, and the averages.
#[inline(always)]
fn push_row(ch: &mut Chunk, g: &Groups, s: usize, a: Acc, aq: EVal, ae: EVal, ad: EVal, Ghost(n): Ghost<int>)
    requires
        n >= 0,
        cols_ok(*old(ch), n),
        s < g.keys@.len(),
        g.keys@[s as int].o <= g.keys@[s as int].m <= g.keys@[s as int].e <= g.kb@.len(),
        a.cnt <= i64::MAX,
    ensures
        cols_ok(*final(ch), n + 1),
        final(ch).status == old(ch).status,
        final(ch).gs == old(ch).gs,
        forall|t: int| 0 <= t < n ==> #[trigger] chunk_row(*final(ch), t) == chunk_row(*old(ch), t),
        chunk_row(*final(ch), n) == row_lit(*g, s as int, a, aq@, ae@, ad@),
{
    let ghost c0 = *ch;
    let kb = g.kb.as_slice();
    let ka = g.keys[s];
    append_bytes(&mut ch.rf_b, kb, ka.o, ka.m);
    let lr = ch.rf_b.len();
    ch.rf_off.push(lr);
    append_bytes(&mut ch.ls_b, kb, ka.m, ka.e);
    let ll = ch.ls_b.len();
    ch.ls_off.push(ll);
    ch.sum_qty.push(a.sum_qty);
    ch.sum_price.push(a.sum_price);
    ch.sum_dp.push(a.sum_dp);
    ch.sum_ch.push(a.sum_ch);
    ch.avg_qty.push(aq);
    ch.avg_price.push(ae);
    ch.avg_disc.push(ad);
    ch.cnt.push(a.cnt as i64);
    proof {
        lemma_text_push(c0.rf_off@, c0.rf_b@, n, kb@.subrange(ka.o as int, ka.m as int), ch.rf_off@, ch.rf_b@);
        lemma_text_push(c0.ls_off@, c0.ls_b@, n, kb@.subrange(ka.m as int, ka.e as int), ch.ls_off@, ch.ls_b@);
        assert forall|t: int| 0 <= t < n implies #[trigger] chunk_row(*ch, t) == chunk_row(c0, t) by {
            assert(ch.sum_qty@[t] == c0.sum_qty@[t] && ch.sum_price@[t] == c0.sum_price@[t]);
            assert(ch.sum_dp@[t] == c0.sum_dp@[t] && ch.sum_ch@[t] == c0.sum_ch@[t]);
            assert(ch.avg_qty@[t] == c0.avg_qty@[t] && ch.avg_price@[t] == c0.avg_price@[t]);
            assert(ch.avg_disc@[t] == c0.avg_disc@[t] && ch.cnt@[t] == c0.cnt@[t]);
            assert(chunk_row(*ch, t) =~= chunk_row(c0, t));
        }
        assert(chunk_row(*ch, n) =~= row_lit(*g, s as int, a, aq@, ae@, ad@));
    }
}

/// The result row of slot `s` of `g` (group `a`): its key copy, the sums and count of `a`, and the averages.
pub open spec fn row_lit(g: Groups, s: int, a: Acc, aq: Val, ae: Val, ad: Val) -> Row {
    seq![
        Val::Text(arena_rf(g, s)),
        Val::Text(arena_ls(g, s)),
        Val::Num { coeff: a.sum_qty as int, scale: 2 },
        Val::Num { coeff: a.sum_price as int, scale: 2 },
        Val::Num { coeff: a.sum_dp as int, scale: 4 },
        Val::Num { coeff: a.sum_ch as int, scale: 6 },
        aq,
        ae,
        ad,
        Val::Int(a.cnt as int)
    ]
}

/// A group's row from its key copy and accumulators is its result row.
pub proof fn lemma_row_lit(pd: int, c: Cols, g: Groups, s: int, a: Acc, aq: Val, ae: Val, ad: Val)
    requires
        group_at(c, g, s),
        a == g.slots@[s],
        acc_ok(pd, crows(c), slot_key(c, a), a),
        !a.over_dp && !a.over_ch,
        aq == avg_of(gsum(q1_spec(pd), crows(c), slot_key(c, a), 4), 2, a.cnt as nat),
        ae == avg_of(gsum(q1_spec(pd), crows(c), slot_key(c, a), 5), 2, a.cnt as nat),
        ad == avg_of(gsum(q1_spec(pd), crows(c), slot_key(c, a), 6), 2, a.cnt as nat),
    ensures row_lit(g, s, a, aq, ae, ad) == group_row(pd, crows(c), slot_key(c, a)),
{
    lemma_crow(c, a.rep as int);
    lemma_key_of(c, a.rep as int);
    assert(row_lit(g, s, a, aq, ae, ad) =~= group_row(pd, crows(c), slot_key(c, a)));
}

/// The three averages of one group (`None` when an AVG division leaves its executable domain).
fn group_avgs(c: &Cols, Ghost(pd): Ghost<int>, a: Acc) -> (r: Option<(EVal, EVal, EVal)>)
    requires
        acc_ok(pd, crows(*c), slot_key(*c, a), a),
        a.cnt <= int8_max(),
    ensures
        r matches Some(v) ==> v.0@ == avg_of(gsum(q1_spec(pd), crows(*c), slot_key(*c, a), 4), 2, a.cnt as nat)
            && v.1@ == avg_of(gsum(q1_spec(pd), crows(*c), slot_key(*c, a), 5), 2, a.cnt as nat)
            && v.2@ == avg_of(gsum(q1_spec(pd), crows(*c), slot_key(*c, a), 6), 2, a.cnt as nat)
            && forall|j: int| 4 <= j <= 6 ==> num_div_fits(#[trigger] gsum(q1_spec(pd), crows(*c), slot_key(*c, a), j), 2, a.cnt as int, 0),
        r is None ==> exists|j: int| 4 <= j <= 6
            && !num_div_fits(#[trigger] gsum(q1_spec(pd), crows(*c), slot_key(*c, a), j), 2, a.cnt as int, 0),
{
    let ghost xs = crows(*c);
    let ghost k = slot_key(*c, a);
    proof {
        lemma_gsum_alias(pd, xs, k);
    }
    let avg_qty = match exec_avg_finalize(a.sum_qty, 2, a.cnt) {
        Ok(v) => v,
        Err(_) => {
            proof { assert(!num_div_fits(gsum(q1_spec(pd), xs, k, 4), 2, a.cnt as int, 0)); }
            return None;
        },
    };
    let avg_price = match exec_avg_finalize(a.sum_price, 2, a.cnt) {
        Ok(v) => v,
        Err(_) => {
            proof { assert(!num_div_fits(gsum(q1_spec(pd), xs, k, 5), 2, a.cnt as int, 0)); }
            return None;
        },
    };
    let avg_disc = match exec_avg_finalize(a.sum_disc, 2, a.cnt) {
        Ok(v) => v,
        Err(_) => {
            proof { assert(!num_div_fits(gsum(q1_spec(pd), xs, k, 6), 2, a.cnt as int, 0)); }
            return None;
        },
    };
    proof {
        assert forall|j: int| 4 <= j <= 6 implies num_div_fits(#[trigger] gsum(q1_spec(pd), xs, k, j), 2, a.cnt as int, 0) by {}
    }
    Some((avg_qty, avg_price, avg_disc))
}

/// The facts of every slot of a partition table over all rows.
pub proof fn lemma_part_table(pd: int, c: Cols, gt: Seq<Acc>, pf: Seq<usize>, p: u64)
    requires rtable_ok(pd, c, 0, c.n as int, gt, pf, p, (p + 1) as u64),
    ensures
        range_rows(c, 0, c.n as int) == crows(c),
        forall|s: int| 0 <= s < gt.len() ==> acc_ok(pd, crows(c), slot_key(c, #[trigger] gt[s]), gt[s]),
        forall|s: int| 0 <= s < gt.len() ==> gcount(q1_spec(pd), crows(c), slot_key(c, #[trigger] gt[s])) > 0,
        forall|s: int| 0 <= s < gt.len() ==> (#[trigger] gt[s]).rep < c.n,
        keys_distinct(c, gt),
{
    let g = q1_spec(pd);
    let xs = crows(c);
    lemma_crows(c);
    assert(range_rows(c, 0, c.n as int) =~= crows(c));
    assert forall|s: int| 0 <= s < gt.len() implies gcount(g, xs, slot_key(c, #[trigger] gt[s])) > 0 by {
        let r = gt[s].rep as int;
        lemma_crow(c, r);
        assert(xs[r] == crow(c, r));
        assert(hit(g, xs[r], slot_key(c, gt[s])));
        lemma_hit_count(g, xs, r, slot_key(c, gt[s]));
    }
}

/// A partition table listed in an order of all its slots, each once, is the same partition table.
pub proof fn lemma_sorted_rtable(pd: int, c: Cols, gt: Seq<Acc>, ord: Seq<usize>, pf: Seq<usize>, p: u64)
    requires
        rtable_ok(pd, c, 0, c.n as int, gt, pf, p, (p + 1) as u64),
        gt.len() <= usize::MAX,
        ord.len() == gt.len(),
        in_slots(gt, ord),
        sorted_slots(c, gt, ord),
        forall|s: int| 0 <= s < gt.len() ==> #[trigger] ord.contains(s as usize),
    ensures
        rtable_ok(pd, c, 0, c.n as int, sorted_table(gt, ord), pf, p, (p + 1) as u64),
        sorted_table(gt, ord).len() == gt.len(),
        forall|t: int| 0 <= t < gt.len() ==> #[trigger] sorted_table(gt, ord)[t] == gt[ord[t] as int],
        forall|i: int, j: int| 0 <= i < j < gt.len() ==>
            key_cmp_rows(c, (#[trigger] sorted_table(gt, ord)[i]).rep as int, (#[trigger] sorted_table(gt, ord)[j]).rep as int) < 0,
{
    let gs = sorted_table(gt, ord);
    assert forall|t: int| 0 <= t < gs.len() implies #[trigger] gs[t] == gt[ord[t] as int] by {}
    assert forall|i: int, j: int| 0 <= i < j < gt.len() implies key_cmp_rows(c, (#[trigger] gs[i]).rep as int, (#[trigger] gs[j]).rep as int) < 0 by {
        assert(key_lt(c, gt, ord[i], ord[j]));
    }
    assert forall|s: int, t: int| 0 <= s < gs.len() && 0 <= t < gs.len() && s != t implies
        slot_key(c, #[trigger] gs[s]) != slot_key(c, #[trigger] gs[t]) by {
        let (x, y) = if s < t { (s, t) } else { (t, s) };
        assert(key_lt(c, gt, ord[x], ord[y]));
        lemma_key_cmp_rows(c, gt[ord[x] as int].rep as int, gt[ord[y] as int].rep as int);
    }
    assert forall|r: int| 0 <= r < c.n && q1_qual(pd, #[trigger] crow(c, r)) && p <= key_part(c, r, pf) < p + 1 implies
        exists|s: int| 0 <= s < gs.len() && key_of(c, r) == slot_key(c, #[trigger] gs[s]) by {
        let s = choose|s: int| 0 <= s < gt.len() && key_of(c, r) == slot_key(c, #[trigger] gt[s]);
        assert(ord.contains(s as usize));
        let t = choose|t: int| 0 <= t < ord.len() && ord[t] == s as usize;
        assert(gs[t] == gt[ord[t] as int]);
        assert(ord[t] as int == s);
    }
    assert forall|s: int| 0 <= s < gs.len() implies 0 <= (#[trigger] gs[s]).rep < c.n && q1_qual(pd, crow(c, gs[s].rep as int))
        && p <= key_part(c, gs[s].rep as int, pf) < p + 1 by {
        assert(gs[s] == gt[ord[s] as int]);
    }
    assert forall|s: int| 0 <= s < gs.len() implies acc_ok(pd, range_rows(c, 0, c.n as int), slot_key(c, #[trigger] gs[s]), gs[s]) by {
        assert(gs[s] == gt[ord[s] as int]);
    }
    assert forall|s: int| 0 <= s < gs.len() implies (#[trigger] gs[s]).cnt <= c.n by {
        assert(gs[s] == gt[ord[s] as int]);
    }
}

/// Partition `p`'s groups over all rows finished: its outcome and, with status 0, its result rows in key order.
pub fn finish_part(c: &Cols, Ghost(pd): Ghost<int>, Ghost(pf): Ghost<Seq<usize>>, p: u64, g: &Groups) -> (ch: Chunk)
    requires
        cols_wf(*c),
        groups_ok(*c, *g),
        rtable_ok(pd, *c, 0, c.n as int, g.slots@, pf, p, (p + 1) as u64),
    ensures chunk_ok(pd, *c, pf, p, ch),
{
    let gt = &g.slots;
    let ghost xs = crows(*c);
    proof {
        lemma_part_table(pd, *c, gt@, pf, p);
    }
    // COUNT beyond int8: the statement's meaning is the error 22003.
    if let Some(s) = count_overflow_slot(gt) {
        proof {
            let k = slot_key(*c, gt@[s as int]);
            assert(acc_ok(pd, xs, k, gt@[s as int]));
            assert(gcount(q1_spec(pd), xs, k) > int8_max());
        }
        return new_chunk(1, Ghost(gt@), 0, 0);
    }
    // SUM mass beyond i128.
    if let Some(s) = mass_overflow_slot(gt) {
        proof {
            let k = slot_key(*c, gt@[s as int]);
            assert(acc_ok(pd, xs, k, gt@[s as int]));
            let j = if gt@[s as int].over_dp { 2int } else { 3int };
            assert(gcount(q1_spec(pd), xs, k) > 0 && gabs(q1_spec(pd), xs, k, j) > i128_max());
            assert(group_violation(pd, xs, k, j));
        }
        return new_chunk(2, Ghost(gt@), 0, 0);
    }
    // Every group's row (AVG divisions inside their domain), in key order.
    let ng = gt.len();
    let ord = sort_slots(c, g);
    let ghost gs = sorted_table(gt@, ord@);
    proof {
        lemma_sorted_rtable(pd, *c, gt@, ord@, pf, p);
    }
    let mut ch = new_chunk(0, Ghost(gs), ng, g.kb.len());
    let mut k: usize = 0;
    while k < ng
        invariant
            cols_wf(*c),
            groups_ok(*c, *g),
            gt == &g.slots,
            ng == gt@.len(),
            k <= ng,
            ord@.len() == ng,
            in_slots(gt@, ord@),
            gs == sorted_table(gt@, ord@),
            gs.len() == ng,
            forall|t: int| 0 <= t < ng ==> #[trigger] gs[t] == gt@[ord@[t] as int],
            forall|t: int| 0 <= t < ng ==> (#[trigger] gt@[t]).cnt <= int8_max(),
            forall|t: int| 0 <= t < ng ==> !(#[trigger] gt@[t]).over_dp && !gt@[t].over_ch,
            forall|s: int| 0 <= s < ng ==> acc_ok(pd, crows(*c), slot_key(*c, #[trigger] gt@[s]), gt@[s]),
            forall|s: int| 0 <= s < ng ==> gcount(q1_spec(pd), crows(*c), slot_key(*c, #[trigger] gt@[s])) > 0,
            xs == crows(*c),
            rtable_ok(pd, *c, 0, c.n as int, gt@, pf, p, (p + 1) as u64),
            rtable_ok(pd, *c, 0, c.n as int, gs, pf, p, (p + 1) as u64),
            sorted_reps(*c, gs),
            ch.status == 0,
            ch.gs@ == gs,
            cols_ok(ch, k as int),
            forall|t: int| 0 <= t < k ==> #[trigger] chunk_row(ch, t) == group_row(pd, crows(*c), slot_key(*c, gs[t])),
            forall|t: int| 0 <= t < k ==> row_facts(pd, *c, #[trigger] gs[t]),
        decreases ng - k,
    {
        let s = ord[k];
        let a = gt[s];
        proof {
            assert(a == gs[k as int]);
            assert(group_at(*c, *g, s as int));
            assert(acc_ok(pd, crows(*c), slot_key(*c, gt@[s as int]), gt@[s as int]));
        }
        match group_avgs(c, Ghost(pd), a) {
            Some((aq, ae, ad)) => {
                push_row(&mut ch, g, s, a, aq, ae, ad, Ghost(k as int));
                proof {
                    lemma_row_lit(pd, *c, *g, s as int, a, aq@, ae@, ad@);
                    assert(row_facts(pd, *c, gs[k as int]));
                }
            },
            None => {
                proof {
                    let kk = slot_key(*c, a);
                    let j = choose|j: int| 4 <= j <= 6
                        && !num_div_fits(#[trigger] gsum(q1_spec(pd), crows(*c), kk, j), 2, a.cnt as int, 0);
                    assert(gcount(q1_spec(pd), xs, kk) > 0);
                    assert(group_violation(pd, xs, kk, j));
                }
                return new_chunk(2, Ghost(gt@), 0, 0);
            },
        }
        k = k + 1;
    }
    ch
}

/// Appends the `m` values of the text column `(soff, sb)` after the `n` values of `(off, b)` (`sb` is emptied).
fn append_text(off: &mut Vec<usize>, b: &mut Vec<u8>, soff: &Vec<usize>, sb: &mut Vec<u8>, Ghost(n): Ghost<int>, Ghost(m): Ghost<int>)
    requires
        n >= 0, m >= 0,
        text_ok(old(off)@, old(b)@, n),
        text_ok(soff@, old(sb)@, m),
    ensures
        text_ok(final(off)@, final(b)@, n + m),
        forall|t: int| 0 <= t < n ==> #[trigger] text_val(final(off)@, final(b)@, t) == text_val(old(off)@, old(b)@, t),
        forall|t: int| 0 <= t < m ==> #[trigger] text_val(final(off)@, final(b)@, n + t) == text_val(soff@, old(sb)@, t),
{
    let ghost off0 = off@;
    let ghost b0 = b@;
    let ghost sb0 = sb@;
    let base = b.len();
    b.append(sb);
    let total = b.len();
    proof {
        assert(b@ == b0 + sb0);
        assert(total == base + sb0.len());
    }
    let ms = soff.len() - 1;
    let mut i: usize = 1;
    while i <= ms
        invariant
            n >= 0, m >= 0,
            ms == m, soff@.len() == m + 1, soff@.len() <= usize::MAX,
            text_ok(soff@, sb0, m),
            text_ok(off0, b0, n),
            b@ == b0 + sb0, base == b0.len(), total == b@.len(), total == base + sb0.len(),
            1 <= i <= ms + 1,
            off@.len() == n + i,
            forall|j: int| 0 <= j <= n ==> #[trigger] off@[j] == off0[j],
            forall|j: int| 0 <= j < i ==> #[trigger] off@[n + j] == base + soff@[j],
        decreases ms + 1 - i,
    {
        proof {
            assert(text_le(soff@, sb0, i - 1));
        }
        let v = base + soff[i];
        let ghost o1 = off@;
        off.push(v);
        proof {
            assert forall|j: int| 0 <= j <= n implies #[trigger] off@[j] == off0[j] by {
                assert(off@[j] == o1[j]);
            }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] off@[n + j] == base + soff@[j] by {
                if j < i { assert(off@[n + j] == o1[n + j]); }
            }
        }
        i = i + 1;
    }
    proof {
        let off1 = off@;
        let b1 = b@;
        assert forall|k: int| 0 <= k < n + m implies #[trigger] text_le(off1, b1, k) by {
            if k < n {
                assert(text_le(off0, b0, k));
                assert(off1[k] == off0[k] && off1[k + 1] == off0[k + 1]);
            } else {
                assert(off1[n + (k - n)] == base + soff@[k - n]);
                assert(off1[n + (k + 1 - n)] == base + soff@[k + 1 - n]);
                assert(text_le(soff@, sb0, k - n));
            }
        }
        assert(off1[n + m] == base + soff@[m]);
        assert(off1[0] == off0[0]);
        assert forall|t: int| 0 <= t < n implies #[trigger] text_val(off1, b1, t) == text_val(off0, b0, t) by {
            assert(off1[t] == off0[t] && off1[t + 1] == off0[t + 1]);
            assert(text_le(off0, b0, t));
            assert(b1.subrange(off0[t] as int, off0[t + 1] as int) =~= b0.subrange(off0[t] as int, off0[t + 1] as int));
        }
        assert forall|t: int| 0 <= t < m implies #[trigger] text_val(off1, b1, n + t) == text_val(soff@, sb0, t) by {
            assert(off1[n + t] == base + soff@[t]);
            assert(off1[n + (t + 1)] == base + soff@[t + 1]);
            assert(text_le(soff@, sb0, t));
            assert(b1.subrange(base + soff@[t], base + soff@[t + 1]) =~= sb0.subrange(soff@[t] as int, soff@[t + 1] as int));
        }
    }
}

/// Appends the `m` rows of `src` after the `n` rows of `dst`.
fn append_chunk(dst: &mut Chunk, src: Chunk, Ghost(n): Ghost<int>, Ghost(m): Ghost<int>)
    requires n >= 0, m >= 0, cols_ok(*old(dst), n), cols_ok(src, m),
    ensures
        cols_ok(*final(dst), n + m),
        final(dst).status == old(dst).status,
        final(dst).gs == old(dst).gs,
        forall|t: int| 0 <= t < n ==> #[trigger] chunk_row(*final(dst), t) == chunk_row(*old(dst), t),
        forall|t: int| 0 <= t < m ==> #[trigger] chunk_row(*final(dst), n + t) == chunk_row(src, t),
{
    let ghost d0 = *dst;
    let ghost s0 = src;
    let mut src = src;
    append_text(&mut dst.rf_off, &mut dst.rf_b, &src.rf_off, &mut src.rf_b, Ghost(n), Ghost(m));
    append_text(&mut dst.ls_off, &mut dst.ls_b, &src.ls_off, &mut src.ls_b, Ghost(n), Ghost(m));
    dst.sum_qty.append(&mut src.sum_qty);
    dst.sum_price.append(&mut src.sum_price);
    dst.sum_dp.append(&mut src.sum_dp);
    dst.sum_ch.append(&mut src.sum_ch);
    dst.avg_qty.append(&mut src.avg_qty);
    dst.avg_price.append(&mut src.avg_price);
    dst.avg_disc.append(&mut src.avg_disc);
    dst.cnt.append(&mut src.cnt);
    proof {
        assert forall|t: int| 0 <= t < n implies #[trigger] chunk_row(*dst, t) == chunk_row(d0, t) by {
            assert(dst.sum_qty@[t] == d0.sum_qty@[t] && dst.sum_price@[t] == d0.sum_price@[t]);
            assert(dst.sum_dp@[t] == d0.sum_dp@[t] && dst.sum_ch@[t] == d0.sum_ch@[t]);
            assert(dst.avg_qty@[t] == d0.avg_qty@[t] && dst.avg_price@[t] == d0.avg_price@[t]);
            assert(dst.avg_disc@[t] == d0.avg_disc@[t] && dst.cnt@[t] == d0.cnt@[t]);
            assert(chunk_row(*dst, t) =~= chunk_row(d0, t));
        }
        assert forall|t: int| 0 <= t < m implies #[trigger] chunk_row(*dst, n + t) == chunk_row(s0, t) by {
            assert(dst.sum_qty@[n + t] == s0.sum_qty@[t] && dst.sum_price@[n + t] == s0.sum_price@[t]);
            assert(dst.sum_dp@[n + t] == s0.sum_dp@[t] && dst.sum_ch@[n + t] == s0.sum_ch@[t]);
            assert(dst.avg_qty@[n + t] == s0.avg_qty@[t] && dst.avg_price@[n + t] == s0.avg_price@[t]);
            assert(dst.avg_disc@[n + t] == s0.avg_disc@[t] && dst.cnt@[n + t] == s0.cnt@[t]);
            assert(chunk_row(*dst, n + t) =~= chunk_row(s0, t));
        }
    }
}

/// The groups of chunks `[0, m)`, chunk after chunk.
pub open spec fn gall_of(chs: Seq<Chunk>, m: int) -> Seq<Acc>
    decreases m,
{
    if m <= 0 { Seq::empty() } else { gall_of(chs, m - 1) + chs[m - 1].gs@ }
}

/// The groups of the chunks of partitions `[0, m)` form the table of those partitions; without a COUNT error,
/// every count is within int8.
pub proof fn lemma_gall(pd: int, c: Cols, pf: Seq<usize>, chs: Seq<Chunk>, m: int)
    requires
        0 <= m <= chs.len(),
        m <= pnum(pf),
        pf.len() < 64,
        forall|q: int| 0 <= q < chs.len() ==> chunk_ok(pd, c, pf, q as u64, #[trigger] chs[q]),
        forall|q: int| 0 <= q < m ==> (#[trigger] chs[q]).status != 1,
    ensures
        rtable_ok(pd, c, 0, c.n as int, gall_of(chs, m), pf, 0, m as u64),
        forall|t: int| 0 <= t < gall_of(chs, m).len() ==> (#[trigger] gall_of(chs, m)[t]).cnt <= int8_max(),
    decreases m,
{
    if m == 0 {
        assert(gall_of(chs, 0) =~= Seq::<Acc>::empty());
    } else {
        lemma_gall(pd, c, pf, chs, m - 1);
        let a = gall_of(chs, m - 1);
        let b = chs[m - 1].gs@;
        assert(chunk_ok(pd, c, pf, (m - 1) as u64, chs[m - 1]));
        lemma_rtable_concat(pd, c, 0, c.n as int, a, b, pf, 0, (m - 1) as u64, m as u64);
        assert forall|t: int| 0 <= t < (a + b).len() implies #[trigger] (a + b)[t].cnt <= int8_max() by {
            if t < a.len() { assert((a + b)[t] == a[t]); } else { assert((a + b)[t] == b[t - a.len()]); }
        }
    }
}

/// The rows of all chunks and the most key bytes of one key column over all chunks (`usize::MAX` saturated to 0).
fn chunk_sizes(chunks: &Vec<Chunk>) -> (r: (usize, usize)) {
    let np = chunks.len();
    let mut rows: usize = 0;
    let mut nrf: usize = 0;
    let mut nls: usize = 0;
    let mut p: usize = 0;
    while p < np
        invariant np == chunks@.len(), p <= np,
        decreases np - p,
    {
        let a = chunks[p].cnt.len();
        let b = chunks[p].rf_b.len();
        let d = chunks[p].ls_b.len();
        rows = if rows > usize::MAX - a { usize::MAX } else { rows + a };
        nrf = if nrf > usize::MAX - b { usize::MAX } else { nrf + b };
        nls = if nls > usize::MAX - d { usize::MAX } else { nls + d };
        p = p + 1;
    }
    let nb = if nrf > nls { nrf } else { nls };
    (if rows == usize::MAX { 0 } else { rows }, if nb == usize::MAX { 0 } else { nb })
}

/// What the statement answers, from the chunks of every partition.
pub enum Outcome {
    /// The result rows, sorted, as columns.
    Cols(ResultColumns),
    /// Some group counts more than int8 rows.
    CountError,
    /// Some group is outside the capacity domain (`group_capacity`).
    GroupCapacity,
}

/// The result rows of the groups `gs`, in their order.
pub open spec fn rows_of(pd: int, c: Cols, gs: Seq<Acc>) -> Seq<Row> {
    Seq::new(gs.len(), |t: int| group_row(pd, crows(c), slot_key(c, gs[t])))
}

/// A well-formed text column is a well-formed answer column.
pub proof fn lemma_text_col(off: Vec<usize>, b: Vec<u8>, n: int)
    requires n >= 0, text_ok(off@, b@, n),
    ensures column_wf(ResultColumn::Text { offsets: off, bytes: b }, n as nat),
{
    assert forall|i: int| 0 <= i < n implies #[trigger] off@[i] <= off@[i + 1] && off@[i + 1] <= b@.len() by {
        assert(text_le(off@, b@, i));
    }
}

/// The rows `[0, n)` of a chunk.
pub open spec fn chunk_rows(ch: Chunk, n: int) -> Seq<Row> {
    Seq::new(n as nat, |t: int| chunk_row(ch, t))
}

/// The answer columns of a chunk holding `n` rows.
#[verifier::spinoff_prover]
fn chunk_columns(ch: Chunk, Ghost(n): Ghost<int>) -> (r: ResultColumns)
    requires n >= 0, cols_ok(ch, n), n == ch.cnt@.len(),
    ensures
        columns_wf(r),
        r.rows == n,
        columns_view(r) == chunk_rows(ch, n),
{
    let rows = ch.cnt.len();
    let ghost ch0 = ch;
    let ghost c0 = ResultColumn::Text { offsets: ch.rf_off, bytes: ch.rf_b };
    let ghost c1 = ResultColumn::Text { offsets: ch.ls_off, bytes: ch.ls_b };
    let ghost c2 = ResultColumn::Num { coeffs: ch.sum_qty, scale: 2 };
    let ghost c3 = ResultColumn::Num { coeffs: ch.sum_price, scale: 2 };
    let ghost c4 = ResultColumn::Num { coeffs: ch.sum_dp, scale: 4 };
    let ghost c5 = ResultColumn::Num { coeffs: ch.sum_ch, scale: 6 };
    let ghost c6 = ResultColumn::Values(ch.avg_qty);
    let ghost c7 = ResultColumn::Values(ch.avg_price);
    let ghost c8 = ResultColumn::Values(ch.avg_disc);
    let ghost c9 = ResultColumn::Int(ch.cnt);
    let mut cols: Vec<ResultColumn> = Vec::with_capacity(10);
    cols.push(ResultColumn::Text { offsets: ch.rf_off, bytes: ch.rf_b });
    cols.push(ResultColumn::Text { offsets: ch.ls_off, bytes: ch.ls_b });
    cols.push(ResultColumn::Num { coeffs: ch.sum_qty, scale: 2 });
    cols.push(ResultColumn::Num { coeffs: ch.sum_price, scale: 2 });
    cols.push(ResultColumn::Num { coeffs: ch.sum_dp, scale: 4 });
    cols.push(ResultColumn::Num { coeffs: ch.sum_ch, scale: 6 });
    cols.push(ResultColumn::Values(ch.avg_qty));
    cols.push(ResultColumn::Values(ch.avg_price));
    cols.push(ResultColumn::Values(ch.avg_disc));
    cols.push(ResultColumn::Int(ch.cnt));
    let r = ResultColumns { rows, columns: cols };
    proof {
        let cs = seq![c0, c1, c2, c3, c4, c5, c6, c7, c8, c9];
        assert(r.columns@ =~= cs);
        lemma_text_col(ch0.rf_off, ch0.rf_b, n);
        lemma_text_col(ch0.ls_off, ch0.ls_b, n);
        assert forall|k: int| 0 <= k < r.columns@.len() implies column_wf(#[trigger] r.columns@[k], r.rows as nat) by {
            assert(r.columns@[k] == cs[k]);
        }
        let u = chunk_rows(ch0, n);
        assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i].len() == r.columns@.len() by {}
        assert forall|i: int, k: int| 0 <= i < u.len() && 0 <= k < r.columns@.len() implies
            #[trigger] u[i][k] == column_value(r.columns@[k], i) by {
            assert(r.columns@[k] == cs[k]);
            let row = chunk_row(ch0, i);
            assert(u[i] == row);
            if k == 0 { assert(row[0] == column_value(c0, i)); }
            else if k == 1 { assert(row[1] == column_value(c1, i)); }
            else if k == 2 { assert(row[2] == column_value(c2, i)); }
            else if k == 3 { assert(row[3] == column_value(c3, i)); }
            else if k == 4 { assert(row[4] == column_value(c4, i)); }
            else if k == 5 { assert(row[5] == column_value(c5, i)); }
            else if k == 6 { assert(row[6] == column_value(c6, i)); }
            else if k == 7 { assert(row[7] == column_value(c7, i)); }
            else if k == 8 { assert(row[8] == column_value(c8, i)); }
            else { assert(row[9] == column_value(c9, i)); }
        }
        lemma_columns_view_eq(r, u);
    }
    r
}

/// Rows `[0, gs.len())` of `out` are the result rows of the groups `gs`.
pub open spec fn rows_match(pd: int, c: Cols, out: Chunk, gs: Seq<Acc>) -> bool {
    forall|t: int| 0 <= t < gs.len() ==> #[trigger] chunk_row(out, t) == group_row(pd, crows(c), slot_key(c, gs[t]))
}

/// Every group of `gs` has the facts its row needs.
pub open spec fn all_facts(pd: int, c: Cols, gs: Seq<Acc>) -> bool {
    forall|t: int| 0 <= t < gs.len() ==> row_facts(pd, c, #[trigger] gs[t])
}

/// The groups' keys strictly increase.
pub open spec fn sorted_reps(c: Cols, gs: Seq<Acc>) -> bool {
    forall|i: int, j: int| 0 <= i < j < gs.len() ==> key_cmp_rows(c, (#[trigger] gs[i]).rep as int, (#[trigger] gs[j]).rep as int) < 0
}

/// Appending the rows of partition `p`'s chunk (groups `b`) after those of partitions `[0, p)` (groups `a`) gives
/// the rows of `a + b`, still sorted.
pub proof fn lemma_append_step(pd: int, c: Cols, pf: Seq<usize>, p: u64, a: Seq<Acc>, ch: Chunk, o0: Chunk, out: Chunk)
    requires
        pf_ok(c, pf),
        p < pnum(pf),
        rtable_ok(pd, c, 0, c.n as int, a, pf, 0, p),
        chunk_ok(pd, c, pf, p, ch),
        ch.status == 0,
        rows_match(pd, c, o0, a),
        all_facts(pd, c, a),
        sorted_reps(c, a),
        forall|t: int| 0 <= t < a.len() ==> #[trigger] chunk_row(out, t) == chunk_row(o0, t),
        forall|t: int| 0 <= t < ch.gs@.len() ==> #[trigger] chunk_row(out, a.len() + t) == chunk_row(ch, t),
    ensures
        rtable_ok(pd, c, 0, c.n as int, a + ch.gs@, pf, 0, (p + 1) as u64),
        rows_match(pd, c, out, a + ch.gs@),
        all_facts(pd, c, a + ch.gs@),
        sorted_reps(c, a + ch.gs@),
{
    let b = ch.gs@;
    let ab = a + b;
    let na = a.len() as int;
    assert(chunk_rows_ok(pd, c, ch, b, b.len() as int));
    lemma_rtable_concat(pd, c, 0, c.n as int, a, b, pf, 0, p, (p + 1) as u64);
    assert forall|t: int| 0 <= t < ab.len() implies #[trigger] chunk_row(out, t) == group_row(pd, crows(c), slot_key(c, ab[t])) by {
        if t < na {
            assert(ab[t] == a[t]);
            assert(chunk_row(out, t) == chunk_row(o0, t));
        } else {
            assert(ab[t] == b[t - na]);
            assert(chunk_row(out, na + (t - na)) == chunk_row(ch, t - na));
        }
    }
    assert forall|t: int| 0 <= t < ab.len() implies row_facts(pd, c, #[trigger] ab[t]) by {
        if t < na { assert(ab[t] == a[t]); } else { assert(ab[t] == b[t - na]); }
    }
    assert forall|i: int, j: int| 0 <= i < j < ab.len() implies
        key_cmp_rows(c, (#[trigger] ab[i]).rep as int, (#[trigger] ab[j]).rep as int) < 0 by {
        if j < na {
            assert(ab[i] == a[i] && ab[j] == a[j]);
        } else if i >= na {
            assert(ab[i] == b[i - na] && ab[j] == b[j - na]);
        } else {
            assert(ab[i] == a[i] && ab[j] == b[j - na]);
            let (r1, r2) = (a[i].rep as int, b[j - na].rep as int);
            assert(key_part(c, r1, pf) < p);
            assert(key_part(c, r2, pf) == p);
            lemma_part_order(c, pf, text_at(rf_view(c), r1), text_at(ls_view(c), r1),
                text_at(rf_view(c), r2), text_at(ls_view(c), r2));
        }
    }
}

/// Inside the checked conditions (counts within int8, the facts of every row) the groups are inside `group_caps`.
pub proof fn lemma_caps_of(pd: int, c: Cols, gall: Seq<Acc>)
    requires
        cols_wf(c),
        full_table(pd, c, gall),
        forall|t: int| 0 <= t < gall.len() ==> (#[trigger] gall[t]).cnt <= int8_max(),
        all_facts(pd, c, gall),
    ensures group_caps(q1_spec(pd), crows(c)),
{
    assert forall|t: int| 0 <= t < gall.len() implies !(#[trigger] gall[t]).over_dp && !gall[t].over_ch by {
        assert(row_facts(pd, c, gall[t]));
    }
    assert forall|s: int, j: int| 0 <= s < gall.len() && 4 <= j <= 6 implies
        num_div_fits(#[trigger] gsum(q1_spec(pd), crows(c), slot_key(c, gall[s]), j), 2, gall[s].cnt as int, 0) by {
        assert(row_facts(pd, c, gall[s]));
    }
    lemma_group_caps(pd, c, gall);
}

/// The rows of groups in strictly increasing key order are sorted by the ORDER BY keys.
pub proof fn lemma_rows_sorted(pd: int, c: Cols, gall: Seq<Acc>, u: Seq<Row>)
    requires
        sorted_reps(c, gall),
        u == rows_of(pd, c, gall),
    ensures sorted_by(ast_order_keys(), u),
{
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies keys_cmp(ast_order_keys(), #[trigger] u[i], #[trigger] u[j]) <= 0 by {
        let (ri, rj) = (gall[i].rep as int, gall[j].rep as int);
        lemma_key_of(c, ri);
        lemma_key_of(c, rj);
        assert(key_cmp_rows(c, ri, rj) < 0);
        lemma_keys_cmp_text(u[i], u[j], text_at(rf_view(c), ri), text_at(ls_view(c), ri), text_at(rf_view(c), rj), text_at(ls_view(c), rj));
    }
}

/// The rows of a full table's groups in sorted order are an allowed output, inside the group capacity.
pub proof fn lemma_final_rows(pd: int, c: Cols, gall: Seq<Acc>, u: Seq<Row>)
    requires
        cols_wf(c),
        full_table(pd, c, gall),
        forall|t: int| 0 <= t < gall.len() ==> (#[trigger] gall[t]).cnt <= int8_max(),
        all_facts(pd, c, gall),
        sorted_reps(c, gall),
        u == rows_of(pd, c, gall),
    ensures
        group_caps(q1_spec(pd), crows(c)),
        result_ok(q1_spec(pd), ast_order_keys(), 0, None, crows(c), u),
{
    lemma_caps_of(pd, c, gall);
    lemma_rows_sorted(pd, c, gall, u);
    assert forall|t: int| 0 <= t < gall.len() implies #[trigger] u[t] == group_row(pd, crows(c), slot_key(c, gall[t])) by {}
    lemma_rows_result(pd, c, gall, u);
}

/// The statement's outcome from the chunks of all partitions, in partition order: a COUNT error in any partition
/// first, then a capacity violation in any partition, otherwise the partitions' rows one after the other.
pub fn combine_chunks(c: &Cols, Ghost(pd): Ghost<int>, Ghost(pf): Ghost<Seq<usize>>, chunks: Vec<Chunk>) -> (r: Outcome)
    requires
        cols_wf(*c),
        pf_ok(*c, pf),
        chunks@.len() == pnum(pf),
        forall|q: int| 0 <= q < chunks@.len() ==> chunk_ok(pd, *c, pf, q as u64, #[trigger] chunks@[q]),
    ensures
        r matches Outcome::Cols(rc) ==> columns_wf(rc) && group_caps(q1_spec(pd), crows(*c))
            && result_ok(q1_spec(pd), ast_order_keys(), 0, None, crows(*c), columns_view(rc)),
        r is CountError ==> exists|k: Row| #[trigger] gcount(q1_spec(pd), crows(*c), k) > int8_max(),
        r is GroupCapacity ==> group_capacity(pd, crows(*c)),
{
    let ghost chs = chunks@;
    let np = chunks.len();
    // A COUNT beyond int8 in any partition decides first.
    let mut p: usize = 0;
    while p < np
        invariant
            np == chs.len(), chunks@ == chs, p <= np,
            forall|q: int| 0 <= q < chs.len() ==> chunk_ok(pd, *c, pf, q as u64, #[trigger] chs[q]),
            forall|q: int| 0 <= q < p ==> (#[trigger] chs[q]).status != 1,
        decreases np - p,
    {
        if chunks[p].status == 1 {
            proof {
                assert(chunk_ok(pd, *c, pf, p as u64, chs[p as int]));
            }
            return Outcome::CountError;
        }
        p = p + 1;
    }
    let ghost gall = gall_of(chs, np as int);
    proof {
        lemma_gall(pd, *c, pf, chs, np as int);
        lemma_rtable_all(pd, *c, 0, c.n as int, gall, pf);
        lemma_counts_bounded(pd, *c, gall);
    }
    // Then a group outside the capacity domain.
    let mut p: usize = 0;
    while p < np
        invariant
            np == chs.len(), chunks@ == chs, p <= np,
            forall|q: int| 0 <= q < chs.len() ==> chunk_ok(pd, *c, pf, q as u64, #[trigger] chs[q]),
            forall|q: int| 0 <= q < chs.len() ==> (#[trigger] chs[q]).status != 1,
            forall|q: int| 0 <= q < p ==> (#[trigger] chs[q]).status == 0,
            forall|k: Row| #[trigger] gcount(q1_spec(pd), crows(*c), k) <= int8_max(),
        decreases np - p,
    {
        if chunks[p].status == 2 {
            proof {
                assert(chunk_ok(pd, *c, pf, p as u64, chs[p as int]));
            }
            return Outcome::GroupCapacity;
        }
        p = p + 1;
    }
    // Every partition has rows: append them in partition (= key) order, into columns sized for all of them.
    let (rows, nb) = chunk_sizes(&chunks);
    let mut out = new_chunk(0, Ghost(Seq::empty()), rows, nb);
    let mut rest = chunks;
    let mut total: usize = 0;
    let mut p: usize = 0;
    proof {
        assert(gall_of(chs, 0) =~= Seq::<Acc>::empty());
        lemma_gall(pd, *c, pf, chs, 0);
    }
    while p < np
        invariant
            cols_wf(*c), pf_ok(*c, pf),
            np == chs.len(), np == pnum(pf), p <= np,
            rest@ == chs.subrange(p as int, np as int),
            forall|q: int| 0 <= q < chs.len() ==> chunk_ok(pd, *c, pf, q as u64, #[trigger] chs[q]),
            forall|q: int| 0 <= q < chs.len() ==> (#[trigger] chs[q]).status == 0,
            total == gall_of(chs, p as int).len(),
            cols_ok(out, total as int),
            total == out.cnt@.len(),
            rtable_ok(pd, *c, 0, c.n as int, gall_of(chs, p as int), pf, 0, p as u64),
            rows_match(pd, *c, out, gall_of(chs, p as int)),
            all_facts(pd, *c, gall_of(chs, p as int)),
            sorted_reps(*c, gall_of(chs, p as int)),
        decreases np - p,
    {
        let ghost rv = rest@;
        let ghost a = gall_of(chs, p as int);
        let ghost o0 = out;
        proof {
            assert(rv[0] == chs[p as int]);
        }
        let ch = rest.remove(0);
        let ghost ch0 = ch;
        proof {
            assert(rest@ =~= chs.subrange(p + 1, np as int));
            assert(chunk_ok(pd, *c, pf, p as u64, ch));
            assert(chunk_rows_ok(pd, *c, ch, ch.gs@, ch.gs@.len() as int));
        }
        let m = ch.cnt.len();
        append_chunk(&mut out, ch, Ghost(total as int), Ghost(m as int));
        total = out.cnt.len();
        proof {
            assert(gall_of(chs, p + 1) == a + ch0.gs@);
            lemma_append_step(pd, *c, pf, p as u64, a, ch0, o0, out);
        }
        p = p + 1;
    }
    proof {
        lemma_rtable_all(pd, *c, 0, c.n as int, gall, pf);
        lemma_gall(pd, *c, pf, chs, np as int);
        lemma_final_rows(pd, *c, gall, rows_of(pd, *c, gall));
    }
    let ghost out0 = out;
    let rc = chunk_columns(out, Ghost(total as int));
    proof {
        let u = rows_of(pd, *c, gall);
        assert(columns_view(rc) =~= u) by {
            assert forall|t: int| 0 <= t < u.len() implies #[trigger] chunk_rows(out0, total as int)[t] == u[t] by {
                assert(rows_match(pd, *c, out0, gall));
            }
        }
    }
    Outcome::Cols(rc)
}

} // verus!
