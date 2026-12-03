//! The facts that link a merged group table to the statement's outcome: a COUNT beyond int8 (the SQL error 22003),
//! a group outside the capacity domain (SUM mass beyond `i128` or an AVG division outside its executable domain), or
//! the result rows: one row per group (`group_row`), sorted by the key (returnflag, then linestatus, bytewise).
//! `chunk` builds the outcome from these facts.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::limits::*;
use crate::spec::numeric::abs;
use crate::spec::ast::*;
use crate::spec::order::*;
use crate::spec::fns::div::num_div_fits;
use crate::exec::value::*;
use crate::spec::text::lex_cmp;
use crate::link::query::*;
use crate::link::expr::i128_max;
use crate::agent::normal::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::sort::*;
use crate::agent::table::*;

verus! {

/// The merged table of all rows.
pub open spec fn full_table(pd: int, c: Cols, gt: Seq<Acc>) -> bool {
    table_ok(pd, c, 0, c.n as int, gt, gt.len() as int)
}

/// The group keys of the table, slot by slot.
pub open spec fn table_keys(c: Cols, gt: Seq<Acc>) -> Seq<Row> {
    gt.map_values(|a: Acc| slot_key(c, a))
}

/// Witness of `Capacity` from the groups: every group within int8, and one group's aggregate `j` outside its
/// capacity condition (SUM mass of disc_price / charge beyond `i128`, or an AVG division outside its domain).
pub open spec fn group_capacity(pd: int, xs: Seq<Row>) -> bool {
    &&& forall|k: Row| #[trigger] gcount(q1_spec(pd), xs, k) <= int8_max()
    &&& exists|k: Row, j: int| #[trigger] group_violation(pd, xs, k, j)
}

/// Group `k`'s aggregate `j` leaves its capacity condition.
pub open spec fn group_violation(pd: int, xs: Seq<Row>, k: Row, j: int) -> bool {
    let g = q1_spec(pd);
    &&& 2 <= j <= 6
    &&& gcount(g, xs, k) > 0
    &&& (j == 2 || j == 3) ==> gabs(g, xs, k, j) > i128_max()
    &&& (4 <= j <= 6) ==> !num_div_fits(gsum(g, xs, k, j), 2, gcount(g, xs, k) as int, 0)
}

/// A row of group `k` gives it a positive count.
pub proof fn lemma_hit_count(g: QuerySpec, rows: Seq<Row>, m: int, k: Row)
    requires 0 <= m < rows.len(), hit(g, rows[m], k),
    ensures gcount(g, rows, k) > 0,
    decreases rows.len(),
{
    if m < rows.len() - 1 {
        assert(rows.drop_last()[m] == rows[m]);
        lemma_hit_count(g, rows.drop_last(), m, k);
    }
}

/// The merged table: its slots are the groups of all rows, exactly once each, with their accumulators.
pub proof fn lemma_full_table(pd: int, c: Cols, gt: Seq<Acc>)
    requires full_table(pd, c, gt),
    ensures
        range_rows(c, 0, c.n as int) == crows(c),
        forall|s: int| 0 <= s < gt.len() ==> acc_ok(pd, crows(c), slot_key(c, #[trigger] gt[s]), gt[s]),
        table_keys(c, gt).len() == gt.len(),
        forall|s: int| 0 <= s < gt.len() ==> #[trigger] table_keys(c, gt)[s] == slot_key(c, gt[s]),
        table_keys(c, gt).no_duplicates(),
        forall|k: Row| #[trigger] table_keys(c, gt).contains(k) <==> gcount(q1_spec(pd), crows(c), k) > 0,
        forall|s: int| 0 <= s < gt.len() ==> gcount(q1_spec(pd), crows(c), slot_key(c, #[trigger] gt[s])) > 0,
        forall|s: int| 0 <= s < gt.len() ==> (#[trigger] gt[s]).rep < c.n,
{
    let g = q1_spec(pd);
    let xs = crows(c);
    let ks = table_keys(c, gt);
    lemma_crows(c);
    assert(range_rows(c, 0, c.n as int) =~= crows(c));
    assert forall|k: Row| #[trigger] ks.contains(k) <==> gcount(g, xs, k) > 0 by {
        if ks.contains(k) {
            let s = choose|s: int| 0 <= s < ks.len() && ks[s] == k;
            let r = gt[s].rep as int;
            assert(hit(g, xs[r], k));
            lemma_hit_count(g, xs, r, k);
        }
        if gcount(g, xs, k) > 0 {
            lemma_count_witness(g, xs, k);
            let m = choose|m: int| 0 <= m < xs.len() && #[trigger] hit(g, xs[m], k);
            assert(q1_qual(pd, crow(c, m)));
            let s = choose|s: int| 0 <= s < gt.len() && key_of(c, m) == slot_key(c, #[trigger] gt[s]);
            assert(ks[s] == k);
        }
    }
    assert forall|a: int, b: int| 0 <= a < ks.len() && 0 <= b < ks.len() && a != b implies ks[a] != ks[b] by {
        assert(slot_key(c, gt[a]) != slot_key(c, gt[b]));
    }
    assert forall|s: int| 0 <= s < gt.len() implies gcount(g, xs, slot_key(c, #[trigger] gt[s])) > 0 by {
        assert(ks[s] == slot_key(c, gt[s]));
        assert(ks.contains(ks[s]));
    }
}

/// Groups not in the table have no rows; so the table's counts bound every group's count.
pub proof fn lemma_counts_bounded(pd: int, c: Cols, gt: Seq<Acc>)
    requires
        full_table(pd, c, gt),
        forall|s: int| 0 <= s < gt.len() ==> (#[trigger] gt[s]).cnt <= int8_max(),
    ensures forall|k: Row| #[trigger] gcount(q1_spec(pd), crows(c), k) <= int8_max(),
{
    lemma_full_table(pd, c, gt);
    assert forall|k: Row| #[trigger] gcount(q1_spec(pd), crows(c), k) <= int8_max() by {
        if gcount(q1_spec(pd), crows(c), k) > 0 {
            let ks = table_keys(c, gt);
            assert(ks.contains(k));
            let s = choose|s: int| 0 <= s < ks.len() && ks[s] == k;
            assert(acc_ok(pd, crows(c), slot_key(c, gt[s]), gt[s]));
        }
    }
}

/// Aggregates 4 and 5 (AVG of quantity and price) have the arguments of aggregates 0 and 1.
pub proof fn lemma_gsum_alias(pd: int, xs: Seq<Row>, k: Row)
    ensures
        gsum(q1_spec(pd), xs, k, 4) == gsum(q1_spec(pd), xs, k, 0),
        gsum(q1_spec(pd), xs, k, 5) == gsum(q1_spec(pd), xs, k, 1),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_gsum_alias(pd, xs.drop_last(), k);
    }
}

/// The absolute mass of a column-coefficient aggregate is at most `count * 10^15`.
pub proof fn lemma_gabs_columns(pd: int, xs: Seq<Row>, k: Row, j: int)
    requires
        j == 0 || j == 1 || j == 4 || j == 5 || j == 6,
        forall|i: int| 0 <= i < xs.len() ==> src_row_ok(#[trigger] xs[i]),
    ensures gabs(q1_spec(pd), xs, k, j) <= gcount(q1_spec(pd), xs, k) * coeff_bound(),
    decreases xs.len(),
{
    let g = q1_spec(pd);
    if xs.len() > 0 {
        let d = xs.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies src_row_ok(#[trigger] d[i]) by {
            assert(d[i] == xs[i]);
        }
        lemma_gabs_columns(pd, d, k, j);
        let x = xs.last();
        assert(src_row_ok(xs[xs.len() - 1]));
        assert(abs(q1_arg(j, x)) < coeff_bound());
    }
}

/// Inside the checked conditions the groups are inside `group_caps`.
pub proof fn lemma_group_caps(pd: int, c: Cols, gt: Seq<Acc>)
    requires
        cols_wf(c),
        full_table(pd, c, gt),
        forall|s: int| 0 <= s < gt.len() ==> (#[trigger] gt[s]).cnt <= int8_max(),
        forall|s: int| 0 <= s < gt.len() ==> !(#[trigger] gt[s]).over_dp && !gt[s].over_ch,
        forall|s: int, j: int| 0 <= s < gt.len() && 4 <= j <= 6 ==>
            num_div_fits(#[trigger] gsum(q1_spec(pd), crows(c), slot_key(c, gt[s]), j), 2, gt[s].cnt as int, 0),
    ensures group_caps(q1_spec(pd), crows(c)),
{
    let g = q1_spec(pd);
    let xs = crows(c);
    let ks = table_keys(c, gt);
    lemma_full_table(pd, c, gt);
    lemma_counts_bounded(pd, c, gt);
    lemma_crows(c);
    assert forall|i: int| 0 <= i < xs.len() implies src_row_ok(#[trigger] xs[i]) by {
        lemma_crow_ok(c, i);
    }
    assert forall|k: Row, j: int| 0 <= j < g.aggs.len() && !(g.aggs[j] is Count) implies #[trigger] gabs(g, xs, k, j) <= i128_max() by {
        if gcount(g, xs, k) == 0 {
            lemma_zero_count(g, xs, k, j);
        } else if j == 2 || j == 3 {
            assert(ks.contains(k));
            let s = choose|s: int| 0 <= s < ks.len() && ks[s] == k;
            assert(acc_ok(pd, xs, slot_key(c, gt[s]), gt[s]));
        } else {
            lemma_gabs_columns(pd, xs, k, j);
            assert(gcount(g, xs, k) * coeff_bound() <= int8_max() * coeff_bound()) by (nonlinear_arith)
                requires gcount(g, xs, k) <= int8_max();
        }
    }
    assert forall|k: Row, j: int| 0 <= j < g.aggs.len() && g.aggs[j] is Avg implies
        num_div_fits(#[trigger] gsum(g, xs, k, j), g.aggs[j]->Avg_scale, gcount(g, xs, k) as int, 0) by {
        if gcount(g, xs, k) > 0 {
            assert(ks.contains(k));
            let s = choose|s: int| 0 <= s < ks.len() && ks[s] == k;
            assert(acc_ok(pd, xs, slot_key(c, gt[s]), gt[s]));
            assert(num_div_fits(gsum(g, xs, slot_key(c, gt[s]), j), 2, gt[s].cnt as int, 0));
        }
    }
}

/// The output row of a group, spelled out.
pub open spec fn group_row(pd: int, xs: Seq<Row>, k: Row) -> Row {
    let g = q1_spec(pd);
    let n = gcount(g, xs, k);
    seq![
        k[0], k[1],
        Val::Num { coeff: gsum(g, xs, k, 0), scale: 2 },
        Val::Num { coeff: gsum(g, xs, k, 1), scale: 2 },
        Val::Num { coeff: gsum(g, xs, k, 2), scale: 4 },
        Val::Num { coeff: gsum(g, xs, k, 3), scale: 6 },
        avg_of(gsum(g, xs, k, 4), 2, n),
        avg_of(gsum(g, xs, k, 5), 2, n),
        avg_of(gsum(g, xs, k, 6), 2, n),
        Val::Int(n as int)
    ]
}

/// `out_row` of a group with rows and a two-column key.
pub proof fn lemma_out_row(pd: int, xs: Seq<Row>, k: Row)
    requires gcount(q1_spec(pd), xs, k) > 0, k.len() == 2,
    ensures out_row(q1_spec(pd), xs, k) == group_row(pd, xs, k),
{
    let g = q1_spec(pd);
    let f = full_row(g, xs, k);
    let a = agg_outs(g, xs, k);
    assert(a.len() == 8);
    lemma_select_identity(f, q1_outs());
    assert(f =~= group_row(pd, xs, k));
}

/// The first slot counting more than int8 rows, if any.
pub fn count_overflow_slot(gt: &Vec<Acc>) -> (r: Option<usize>)
    ensures
        r matches Some(s) ==> s < gt@.len() && gt@[s as int].cnt > int8_max(),
        r is None ==> forall|t: int| 0 <= t < gt@.len() ==> (#[trigger] gt@[t]).cnt <= int8_max(),
{
    let mut s: usize = 0;
    while s < gt.len()
        invariant
            s <= gt@.len(),
            forall|t: int| 0 <= t < s ==> (#[trigger] gt@[t]).cnt <= int8_max(),
        decreases gt@.len() - s,
    {
        if gt[s].cnt > 0x7fff_ffff_ffff_ffff {
            return Some(s);
        }
        s = s + 1;
    }
    None
}

/// The first slot whose disc_price or charge mass exceeds `i128`, if any.
pub fn mass_overflow_slot(gt: &Vec<Acc>) -> (r: Option<usize>)
    ensures
        r matches Some(s) ==> s < gt@.len() && (gt@[s as int].over_dp || gt@[s as int].over_ch),
        r is None ==> forall|t: int| 0 <= t < gt@.len() ==> !(#[trigger] gt@[t]).over_dp && !gt@[t].over_ch,
{
    let mut s: usize = 0;
    while s < gt.len()
        invariant
            s <= gt@.len(),
            forall|t: int| 0 <= t < s ==> !(#[trigger] gt@[t]).over_dp && !gt@[t].over_ch,
        decreases gt@.len() - s,
    {
        if gt[s].over_dp || gt[s].over_ch {
            return Some(s);
        }
        s = s + 1;
    }
    None
}

/// The table `gt` in the slot order `ord`.
pub open spec fn sorted_table(gt: Seq<Acc>, ord: Seq<usize>) -> Seq<Acc> {
    ord.map_values(|s: usize| gt[s as int])
}

/// The ORDER BY comparison of two rows whose first two columns are texts.
pub proof fn lemma_keys_cmp_text(r1: Row, r2: Row, x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>)
    requires
        r1.len() >= 2, r2.len() >= 2,
        r1[0] == Val::Text(x1), r1[1] == Val::Text(y1),
        r2[0] == Val::Text(x2), r2[1] == Val::Text(y2),
    ensures
        keys_cmp(ast_order_keys(), r1, r2) == (if lex_cmp(x1, x2) != 0 { lex_cmp(x1, x2) } else { lex_cmp(y1, y2) }),
{
    let keys = ast_order_keys();
    let rest = keys.drop_first();
    assert(rest.drop_first().len() == 0);
    assert(keys_cmp(rest.drop_first(), r1, r2) == 0);
    assert(key_cmp(keys[0], r1, r2) == lex_cmp(x1, x2));
    assert(rest[0] == keys[1]);
    assert(key_cmp(rest[0], r1, r2) == lex_cmp(y1, y2));
    assert(keys_cmp(rest, r1, r2) == lex_cmp(y1, y2));
}

/// Capacity witness from the AVG division of slot key `k`.
pub proof fn lemma_capacity_witness(pd: int, xs: Seq<Row>, k: Row, j: int)
    requires
        4 <= j <= 6,
        gcount(q1_spec(pd), xs, k) > 0,
        forall|k2: Row| #[trigger] gcount(q1_spec(pd), xs, k2) <= int8_max(),
        !num_div_fits(gsum(q1_spec(pd), xs, k, j), 2, gcount(q1_spec(pd), xs, k) as int, 0),
    ensures group_capacity(pd, xs),
{
    assert(group_violation(pd, xs, k, j));
}

/// The table's rows, sorted by the ORDER BY keys, are an allowed output.
pub proof fn lemma_rows_result(pd: int, c: Cols, gt: Seq<Acc>, u: Seq<Row>)
    requires
        full_table(pd, c, gt),
        u.len() == gt.len(),
        forall|t: int| 0 <= t < gt.len() ==> #[trigger] u[t] == group_row(pd, crows(c), slot_key(c, gt[t])),
        sorted_by(ast_order_keys(), u),
    ensures result_ok(q1_spec(pd), ast_order_keys(), 0, None, crows(c), u),
{
    hide(acc_ok);
    hide(table_ok);
    let g = q1_spec(pd);
    let xs = crows(c);
    let ks = table_keys(c, gt);
    let keys = ast_order_keys();
    lemma_full_table(pd, c, gt);
    // The table's rows are the result rows, as a multiset.
    lemma_gkeys(g, xs);
    lemma_nodup_same_multiset(ks, gkeys(g, xs));
    let f = |k: Row| out_row(g, xs, k);
    lemma_map_multiset(ks, gkeys(g, xs), f);
    assert forall|t: int| 0 <= t < u.len() implies #[trigger] u[t] == ks.map_values(f)[t] by {
        let k = slot_key(c, gt[t]);
        assert(ks.contains(k));
        lemma_crow(c, gt[t].rep as int);
        lemma_out_row(pd, xs, k);
    }
    assert(u =~= ks.map_values(f));
    assert(result_rows(g, xs) == gkeys(g, xs).map_values(f));
    lemma_result_ok_from(g, keys, 0, None, xs, u);
    lemma_slice_all(u);
}

} // verus!
