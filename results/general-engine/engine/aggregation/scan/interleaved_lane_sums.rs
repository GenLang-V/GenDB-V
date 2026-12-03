//! Few-group accumulation of one summed aggregate over a block of the fused scan (`fused_scan_aggregation`, fast path).
//!
//! With few dense groups consecutive rows mostly hit the same accumulator, so one `i128` checked add per row and
//! aggregate forms a dependency chain through memory. Here the block's `i64` values (at most `BW` rows, each checked
//! against `LBOUND` so no partial sum can overflow) are summed per group into four interleaved `i64` lanes
//! (`lanes[4 g + i % 4]`); then each group's four lanes are added once to its `i128` sum, and its largest scale is
//! the aggregate's constant scale when the group has a row (its count, already accumulated), else 0.
//!
//! Meaning: the lanes of group `g` sum to `hsum(p, bl.take(i), g, j)`; on the fast path every good row has the
//! aggregate's constant scale (`lemma_fast_scale`), so a group's largest scale is that scale exactly when the group
//! has a row (`lemma_hmsc_const`), and `lemma_hmerge` adds the block to the accumulators of the rows before it.
use vstd::prelude::*;
use crate::agent::expressions::compiled_expressions::ax_spec;
use crate::agent::expressions::block_evaluation::BW;
use crate::agent::aggregation::dense::computed_key_group_by::{GPlan, asc, good, args_good, plan_wf, al, lemma_digs_ok};
use crate::agent::aggregation::general_group_by::{lemma_grid, lemma_grid_inj};
use crate::agent::aggregation::scan::fused_scan_aggregation::{
    ascale, hmsc, hcnt, lemma_hcnt_bound, afast, blk_rows64, col_ok, col_frame, hsum, hing, lemma_hpush, lemma_hmerge,
    lemma_frame_at
};
use crate::gendb_entry::work::put;
use crate::agent::aggregation::dense::dense_group_by::cix;
use crate::agent::support::checked_arithmetic::add_ck;
use crate::agent::relations::tuple_lists::rt;

verus! {

/// Largest group space summed in lanes.
pub const LSPACE: usize = 64;
/// Largest magnitude of a value summed in lanes (`BW` rows of it stay below `2^62`).
pub const LBOUND: i64 = 0x40_0000_0000_0000;
/// Length of the lane buffer: four lanes per group (also the dense group buffer of `dense_block_accumulation`: one per block row).
pub const LBUF: usize = 0x400;

pub open spec fn const_scale(p: GPlan, j: int, bl: Seq<u32>) -> bool {
    forall|i: int| 0 <= i < bl.len() ==> asc(p, j, rt(#[trigger] bl[i])) == ascale(p, j)
}

pub proof fn lemma_hmsc_const(p: GPlan, j: int, s: Seq<u32>, g: int)
    requires const_scale(p, j, s), 0 <= ascale(p, j),
    ensures hmsc(p, s, g, j) == if hcnt(p, s, g) > 0 { ascale(p, j) } else { 0 },
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies asc(p, j, rt(#[trigger] d[i])) == ascale(p, j) by {
            assert(d[i] == s[i]);
        }
        lemma_hmsc_const(p, j, d, g);
        lemma_hcnt_bound(p, d, g);
        assert(asc(p, j, rt(s.last())) == ascale(p, j));
    }
}

/// The four lanes of group `g`.
pub open spec fn lsum(lanes: Seq<i64>, g: int) -> int {
    lanes[4 * g] as int + lanes[4 * g + 1] as int + lanes[4 * g + 2] as int + lanes[4 * g + 3] as int
}

pub proof fn lemma_fast_scale(p: GPlan, j: int, x: u32)
    requires 0 <= j < p.na, afast(p, j), good(p, rt(x)), p.args@.len() == p.na,
    ensures asc(p, j, rt(x)) == ascale(p, j),
{
    if p.ops@[j] == 3 {
        assert(args_good(p, rt(x)));
        assert(ax_spec(p.args@[j], rt(x)) is Some);
    }
}

/// `acc_col64` for at most `LSPACE` groups through lanes: `2` (and nothing changed) when a value exceeds `LBOUND`,
/// `0` on a sum outside `i128`, else `1` with aggregate `j`'s cells those of `cur + bl` (`cnt`: the groups' counts
/// of `cur + bl`, every row of which has the aggregate's constant scale).
#[verifier::spinoff_prover]
pub fn acc_col_lanes(p: &GPlan, j: usize, gix: &Vec<usize>, bv: &Vec<i64>, c: usize, lanes: &mut Vec<i64>,
    cnt: &Vec<i64>, sum: &mut Vec<i128>, msc: &mut Vec<u32>, Ghost(cur): Ghost<Seq<u32>>, Ghost(bl): Ghost<Seq<u32>>)
    -> (r: u8)
    requires
        plan_wf(*p),
        p.space <= LSPACE,
        j < p.na,
        p.ops@[j as int] >= 2,
        blk_rows64(*p, bl, gix@, bv@),
        bl.len() == c,
        const_scale(*p, j as int, cur + bl),
        cnt@.len() == p.space,
        forall|g: int| 0 <= g < p.space ==> #[trigger] cnt@[g] as int == hcnt(*p, cur + bl, g),
        old(lanes)@.len() == LBUF,
        old(sum)@.len() == p.space * p.na,
        old(msc)@.len() == p.space * p.na,
        col_ok(*p, j as int, cur, old(sum)@, old(msc)@),
    ensures
        final(lanes)@.len() == LBUF,
        final(sum)@.len() == p.space * p.na,
        final(msc)@.len() == p.space * p.na,
        r <= 2,
        r == 2 ==> final(sum)@ == old(sum)@ && final(msc)@ == old(msc)@,
        r == 1 ==> col_ok(*p, j as int, cur + bl, final(sum)@, final(msc)@),
        r != 0 ==> col_frame(*p, j as int, old(sum)@, final(sum)@, old(msc)@, final(msc)@),
    no_unwind
{
    let space = p.space;
    let na = p.na;
    proof {
        assert(space * na <= 0x1000_0000) by (nonlinear_arith) requires space * (na + 1) <= 0x1000_0000, space >= 1, na >= 0;
        assert(na * BW < 0x1000_0000) by (nonlinear_arith) requires na < 0x1000;
        assert(j * BW + BW <= na * BW) by (nonlinear_arith) requires j < na;
    }
    let base = j * BW;
    // the block's rows are in the buffers (a test the per-row bounds tests can lean on)
    if c > gix.len() || base + c > bv.len() {
        return 2;
    }
    let nl = 4 * space;
    let mut x: usize = 0;
    while x < nl
        invariant x <= nl, nl == 4 * space, space <= LSPACE, lanes@.len() == LBUF,
            sum@ == old(sum)@, msc@ == old(msc)@,
            forall|y: int| 0 <= y < x ==> #[trigger] lanes@[y] == 0,
        decreases nl - x,
    {
        put(lanes, x, 0);
        x = x + 1;
    }
    proof {
        reveal_with_fuel(hsum, 1);
        assert(bl.take(0) =~= Seq::<u32>::empty());
    }
    let mut i: usize = 0;
    while i < c
        invariant
            plan_wf(*p),
            space == p.space,
            space <= LSPACE,
            nl == 4 * space,
            na == p.na,
            j < na,
            p.ops@[j as int] >= 2,
            base == j * BW,
            base + BW <= na * BW,
            blk_rows64(*p, bl, gix@, bv@),
            bl.len() == c,
            c <= BW,
            i <= c,
            lanes@.len() == LBUF,
            sum@ == old(sum)@,
            msc@ == old(msc)@,
            sum@.len() == space * na,
            msc@.len() == space * na,
            forall|g: int| 0 <= g < space ==> #[trigger] lsum(lanes@, g) == hsum(*p, bl.take(i as int), g, j as int),
            forall|y: int| 0 <= y < nl ==> -(i as int) * LBOUND <= #[trigger] lanes@[y] <= (i as int) * LBOUND,
        decreases c - i,
    {
        let g = gix[i];
        let v = bv[base + i];
        if v > LBOUND || v < -LBOUND {
            return 2;
        }
        let ghost x0 = bl[i as int];
        let ghost l0 = lanes@;
        proof {
            assert(g < p.space && hing(*p, g as int, x0));
            assert(bv@[j * BW + i] as int == al(*p, j as int, rt(x0)));
            assert(-(i as int) * LBOUND - LBOUND >= -(BW as int) * LBOUND) by (nonlinear_arith) requires i < BW;
            assert((i as int) * LBOUND + LBOUND <= (BW as int) * LBOUND) by (nonlinear_arith) requires i < BW;
        }
        let y = 4 * g + i % 4;
        let a = lanes[y];
        put(lanes, y, a + v);
        proof {
            let s = bl.take(i as int);
            assert(bl.take(i + 1) =~= s.push(x0));
            assert forall|g2: int| 0 <= g2 < space implies #[trigger] lsum(lanes@, g2) == hsum(*p, bl.take(i + 1), g2, j as int) by {
                lemma_hpush(*p, s, x0, g2, j as int);
                lemma_digs_ok(*p, rt(x0));
                assert(hing(*p, g2, x0) == (g2 == g));
                assert(lsum(l0, g2) == hsum(*p, s, g2, j as int));
                if g2 != g {
                    assert(lanes@[4 * g2] == l0[4 * g2]);
                    assert(lanes@[4 * g2 + 1] == l0[4 * g2 + 1]);
                    assert(lanes@[4 * g2 + 2] == l0[4 * g2 + 2]);
                    assert(lanes@[4 * g2 + 3] == l0[4 * g2 + 3]);
                }
            }
            assert forall|y2: int| 0 <= y2 < nl implies -((i + 1) as int) * LBOUND <= #[trigger] lanes@[y2]
                <= ((i + 1) as int) * LBOUND by {
                assert(-(l0[y2] as int) <= (i as int) * LBOUND);
            }
        }
        i = i + 1;
    }
    proof {
        assert(bl.take(c as int) =~= bl);
    }
    // each group's lanes added once to its sum; its largest scale from its count
    let sc: u32 = if p.ops[j] == 3 { p.sc[j] } else { 0 };
    let ghost s0 = sum@;
    let ghost m0 = msc@;
    let mut g: usize = 0;
    while g < space
        invariant
            plan_wf(*p),
            space == p.space,
            space <= LSPACE,
            nl == 4 * space,
            na == p.na,
            j < na,
            space * na <= 0x1000_0000,
            sc as int == ascale(*p, j as int),
            const_scale(*p, j as int, cur + bl),
            cnt@.len() == space,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] cnt@[g2] as int == hcnt(*p, cur + bl, g2),
            g <= space,
            lanes@.len() == LBUF,
            forall|g2: int| 0 <= g2 < space ==> #[trigger] lsum(lanes@, g2) == hsum(*p, bl, g2, j as int),
            forall|y: int| 0 <= y < nl ==> -(BW as int) * LBOUND <= #[trigger] lanes@[y] <= (BW as int) * LBOUND,
            sum@.len() == space * na,
            msc@.len() == space * na,
            s0.len() == space * na,
            m0.len() == space * na,
            col_ok(*p, j as int, cur, s0, m0),
            forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                0 <= g2 < g ==> sum@[cix(g2, j as int, na as int)] as int == hsum(*p, cur + bl, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, cur + bl, g2, j as int),
            forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                g <= g2 < space ==> sum@[cix(g2, j as int, na as int)] == s0[cix(g2, j as int, na as int)]
                && msc@[cix(g2, j as int, na as int)] == m0[cix(g2, j as int, na as int)],
            col_frame(*p, j as int, s0, sum@, m0, msc@),
        decreases space - g,
    {
        proof {
            lemma_grid(g as int, j as int, na as int, space as int);
            assert(4 * g + 3 < nl);
        }
        let t = lanes[4 * g] as i128 + lanes[4 * g + 1] as i128 + lanes[4 * g + 2] as i128 + lanes[4 * g + 3] as i128;
        let yy = g * na + j;
        proof {
            assert(sum@[cix(g as int, j as int, na as int)] == s0[cix(g as int, j as int, na as int)]);
            assert(s0[cix(g as int, j as int, na as int)] as int == hsum(*p, cur, g as int, j as int));
        }
        let ns = match add_ck(sum[yy], t) {
            Some(z) => z,
            None => { return 0; },
        };
        let ghost sb = sum@;
        let ghost mb = msc@;
        put(sum, yy, ns);
        let ms: u32 = if cnt[g] > 0 { sc } else { 0 };
        put(msc, yy, ms);
        proof {
            lemma_hmerge(*p, cur, bl, g as int, j as int);
            lemma_hmsc_const(*p, j as int, cur + bl, g as int);
            assert(lsum(lanes@, g as int) == hsum(*p, bl, g as int, j as int));
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                0 <= g2 < g + 1 implies sum@[cix(g2, j as int, na as int)] as int == hsum(*p, cur + bl, g2, j as int)
                && msc@[cix(g2, j as int, na as int)] as int == hmsc(*p, cur + bl, g2, j as int) by {
                if g2 < g {
                    lemma_grid(g2, j as int, na as int, space as int);
                    if cix(g2, j as int, na as int) == yy as int {
                        lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                    assert(msc@[cix(g2, j as int, na as int)] == mb[cix(g2, j as int, na as int)]);
                }
            }
            assert forall|g2: int| #![trigger sum@[cix(g2, j as int, na as int)]] #![trigger msc@[cix(g2, j as int, na as int)]]
                g + 1 <= g2 < space implies sum@[cix(g2, j as int, na as int)] == s0[cix(g2, j as int, na as int)]
                && msc@[cix(g2, j as int, na as int)] == m0[cix(g2, j as int, na as int)] by {
                lemma_grid(g2, j as int, na as int, space as int);
                if cix(g2, j as int, na as int) == yy as int {
                    lemma_grid_inj(g2, j as int, g as int, j as int, na as int);
                }
                assert(sum@[cix(g2, j as int, na as int)] == sb[cix(g2, j as int, na as int)]);
                assert(msc@[cix(g2, j as int, na as int)] == mb[cix(g2, j as int, na as int)]);
            }
            assert(col_frame(*p, j as int, s0, sum@, m0, msc@)) by {
                assert forall|g2: int, j2: int| #![trigger sum@[cix(g2, j2, p.na as int)]] #![trigger msc@[cix(g2, j2, p.na as int)]]
                    0 <= g2 < p.space && 0 <= j2 < p.na && j2 != j implies
                    sum@[cix(g2, j2, p.na as int)] == s0[cix(g2, j2, p.na as int)]
                    && msc@[cix(g2, j2, p.na as int)] == m0[cix(g2, j2, p.na as int)] by {
                    lemma_grid(g2, j2, na as int, space as int);
                    if cix(g2, j2, na as int) == yy as int {
                        lemma_grid_inj(g2, j2, g as int, j as int, na as int);
                    }
                    assert(sum@[cix(g2, j2, na as int)] == sb[cix(g2, j2, na as int)]);
                    assert(msc@[cix(g2, j2, na as int)] == mb[cix(g2, j2, na as int)]);
                    lemma_frame_at(*p, j as int, s0, sb, m0, mb, g2, j2);
                }
            }
        }
        g = g + 1;
    }
    proof {
        assert(col_ok(*p, j as int, cur + bl, sum@, msc@));
    }
    1
}

} // verus!
