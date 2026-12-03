//! The part pass: the keys and branch codes of the part rows satisfying some branch (`PartTask`, one task per range
//! of 64-row words). A task writes, for each such row of its range in order, the row's `p_partkey` and its branch code
//! (bit `k` for branch `k`) to the bucket of the key's hash partition (`keymap::hpart`; the task's own growing lists,
//! so any share of qualifying rows fits, and each build task later reads only its partition's buckets); `plist_ok`
//! states the buckets: every listed key has its code and lies in its partition's bucket, and every qualifying row of
//! the range has its key listed.
//!
//! Per 64-row word (`part_word`): the brand masks first (`brand_word`), then, for the rows with some branch's brand,
//! the size and the container. When every brand parameter has 8 bytes and the word's brand bytes span 512 bytes
//! (64 brands of 8 bytes back to back: `fast_brand` checks it), `fast_brand` compares the 512 bytes word by word
//! with the parameters; otherwise `gen_brand`
//! compares each row's first (at most 8) brand bytes and length with each parameter's, branch-free, and only the
//! candidates of a parameter longer than 8 bytes are compared whole. The size is read only for brand matches.
use vstd::prelude::*;
use vstd::arithmetic::power2::pow2;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::spec::ast::Literal;
use crate::agent::tables::*;
use crate::agent::line::*;
use crate::agent::cols::*;
use crate::agent::bind::*;
use crate::agent::common::bits::*;
use crate::agent::common::text_eq::*;
use crate::agent::common::tz::{tz64, tz_table_array};
use crate::agent::keymap::*;

verus! {

/// Number of 64-row words of `n` rows.
pub open spec fn nwords(n: int) -> int { n / 64 + if n % 64 != 0 { 1int } else { 0int } }

// ------------------------------------------------------------------------------------------------ one row

/// The container literals of branch `k`, padded to 24 bytes, with their lengths.
fn cont_lits(k: usize) -> (r: ([u8; 24], usize, [u8; 24], usize, [u8; 24], usize, [u8; 24], usize))
    requires k < 3,
    ensures
        r.1 <= 24 && r.3 <= 24 && r.5 <= 24 && r.7 <= 24,
        lit_of(r.0, r.1) == cont_lit(k as int, 0), lit_of(r.2, r.3) == cont_lit(k as int, 1),
        lit_of(r.4, r.5) == cont_lit(k as int, 2), lit_of(r.6, r.7) == cont_lit(k as int, 3),
    no_unwind
{
    let r = if k == 0 {
        ([83, 77, 32, 67, 65, 83, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [83, 77, 32, 66, 79, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6,
         [83, 77, 32, 80, 65, 67, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [83, 77, 32, 80, 75, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6)
    } else if k == 1 {
        ([77, 69, 68, 32, 66, 65, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [77, 69, 68, 32, 66, 79, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [77, 69, 68, 32, 80, 75, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [77, 69, 68, 32, 80, 65, 67, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 8)
    } else {
        ([76, 71, 32, 67, 65, 83, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [76, 71, 32, 66, 79, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6,
         [76, 71, 32, 80, 65, 67, 75, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 7,
         [76, 71, 32, 80, 75, 71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 6)
    };
    proof {
        assert(lit_of(r.0, r.1) =~= cont_lit(k as int, 0));
        assert(lit_of(r.2, r.3) =~= cont_lit(k as int, 1));
        assert(lit_of(r.4, r.5) =~= cont_lit(k as int, 2));
        assert(lit_of(r.6, r.7) =~= cont_lit(k as int, 3));
    }
    r
}

/// Part row `r`'s container is one of branch `k`'s.
fn cont_in(c: &PartCols, r: usize, k: usize, Ghost(sv): Ghost<StoresView>) -> (b: bool)
    requires part_cols_ok(*c, sv), r < c.np, k < 3,
    ensures b == cont_ok(k as int, p_cont(sv, r as int)),
    no_unwind
{
    let o = c.cont.offs;
    let by = c.cont.bytes;
    let ghost n = c.np as int;
    let (l0, n0, l1, n1, l2, n2, l3, n3) = cont_lits(k);
    text_is_lit(o, by, r, &l0, n0, Ghost(n)) || text_is_lit(o, by, r, &l1, n1, Ghost(n))
        || text_is_lit(o, by, r, &l2, n2, Ghost(n)) || text_is_lit(o, by, r, &l3, n3, Ghost(n))
}

/// Part row `r`'s container against the three branches' container lists: one 8-byte load and the twelve literals
/// as masked words, selected by the length, without a branch (byte comparisons, by first byte and length, for a value
/// within 8 bytes of the end of the column's bytes).
fn cont_class(c: &PartCols, r: usize, Ghost(sv): Ghost<StoresView>) -> (b: (bool, bool, bool))
    requires part_cols_ok(*c, sv), r < c.np,
    ensures
        b.0 == cont_ok(0, p_cont(sv, r as int)),
        b.1 == cont_ok(1, p_cont(sv, r as int)),
        b.2 == cont_ok(2, p_cont(sv, r as int)),
    no_unwind
{
    let o = c.cont.offs;
    let by = c.cont.bytes;
    proof {
        assert(0 <= o@[r as int] <= o@[r + 1] <= by@.len());
        assert(vstd::slice::spec_slice_len(by) as int == by@.len());
    }
    let s = o[r] as usize;
    let e = o[r + 1] as usize;
    let n = e - s;
    let ghost v = p_cont(sv, r as int);
    proof {
        assert(v == by@.subrange(s as int, e as int));
        assert forall|k: int, j: int| 0 <= k < 3 && 0 <= j < 4 implies 6 <= (#[trigger] cont_lit(k, j)).len() <= 8 by {}
    }
    if c.cont.nb >= 8 && s <= c.cont.nb - 8 {
        let w = load8(by, s);
        let sm_case: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x45534143204d53u64 { 1 } else { 0 };
        let sm_box: u64 = if n == 6 && w & 0xffffffffffffu64 == 0x584f42204d53u64 { 1 } else { 0 };
        let sm_pack: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x4b434150204d53u64 { 1 } else { 0 };
        let sm_pkg: u64 = if n == 6 && w & 0xffffffffffffu64 == 0x474b50204d53u64 { 1 } else { 0 };
        let med_bag: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x4741422044454du64 { 1 } else { 0 };
        let med_box: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x584f422044454du64 { 1 } else { 0 };
        let med_pkg: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x474b502044454du64 { 1 } else { 0 };
        let med_pack: u64 = if n == 8 && w & 0xffffffffffffffffu64 == 0x4b4341502044454du64 { 1 } else { 0 };
        let lg_case: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x4553414320474cu64 { 1 } else { 0 };
        let lg_box: u64 = if n == 6 && w & 0xffffffffffffu64 == 0x584f4220474cu64 { 1 } else { 0 };
        let lg_pack: u64 = if n == 7 && w & 0xffffffffffffffu64 == 0x4b43415020474cu64 { 1 } else { 0 };
        let lg_pkg: u64 = if n == 6 && w & 0xffffffffffffu64 == 0x474b5020474cu64 { 1 } else { 0 };
        let c0 = sm_case | sm_box | sm_pack | sm_pkg;
        let c1 = med_bag | med_box | med_pkg | med_pack;
        let c2 = lg_case | lg_box | lg_pack | lg_pkg;
        proof {
            let x = by@.subrange(s as int, s + 8);
            let (x0, x1, x2, x3, x4, x5, x6, x7) = (x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]);
            assert(w == pack8_spec(x));
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x45534143204d53u64 <==> (x0 == 83u8 && x1 == 77u8 && x2 == 32u8 && x3 == 67u8 && x4 == 65u8 && x5 == 83u8 && x6 == 69u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffu64 == 0x584f42204d53u64 <==> (x0 == 83u8 && x1 == 77u8 && x2 == 32u8 && x3 == 66u8 && x4 == 79u8 && x5 == 88u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x4b434150204d53u64 <==> (x0 == 83u8 && x1 == 77u8 && x2 == 32u8 && x3 == 80u8 && x4 == 65u8 && x5 == 67u8 && x6 == 75u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffu64 == 0x474b50204d53u64 <==> (x0 == 83u8 && x1 == 77u8 && x2 == 32u8 && x3 == 80u8 && x4 == 75u8 && x5 == 71u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x4741422044454du64 <==> (x0 == 77u8 && x1 == 69u8 && x2 == 68u8 && x3 == 32u8 && x4 == 66u8 && x5 == 65u8 && x6 == 71u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x584f422044454du64 <==> (x0 == 77u8 && x1 == 69u8 && x2 == 68u8 && x3 == 32u8 && x4 == 66u8 && x5 == 79u8 && x6 == 88u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x474b502044454du64 <==> (x0 == 77u8 && x1 == 69u8 && x2 == 68u8 && x3 == 32u8 && x4 == 80u8 && x5 == 75u8 && x6 == 71u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffffu64 == 0x4b4341502044454du64 <==> (x0 == 77u8 && x1 == 69u8 && x2 == 68u8 && x3 == 32u8 && x4 == 80u8 && x5 == 65u8 && x6 == 67u8 && x7 == 75u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x4553414320474cu64 <==> (x0 == 76u8 && x1 == 71u8 && x2 == 32u8 && x3 == 67u8 && x4 == 65u8 && x5 == 83u8 && x6 == 69u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffu64 == 0x584f4220474cu64 <==> (x0 == 76u8 && x1 == 71u8 && x2 == 32u8 && x3 == 66u8 && x4 == 79u8 && x5 == 88u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffffu64 == 0x4b43415020474cu64 <==> (x0 == 76u8 && x1 == 71u8 && x2 == 32u8 && x3 == 80u8 && x4 == 65u8 && x5 == 67u8 && x6 == 75u8)) by (bit_vector);
            assert(((x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64))
                & 0xffffffffffffu64 == 0x474b5020474cu64 <==> (x0 == 76u8 && x1 == 71u8 && x2 == 32u8 && x3 == 80u8 && x4 == 75u8 && x5 == 71u8)) by (bit_vector);
            assert forall|k: int, j: int| 0 <= k < 3 && 0 <= j < 4 && (#[trigger] cont_lit(k, j)).len() == n implies
                (v == cont_lit(k, j) <==> forall|i: int| 0 <= i < n ==> x[i] == cont_lit(k, j)[i]) by {
                if forall|i: int| 0 <= i < n ==> x[i] == cont_lit(k, j)[i] {
                    assert forall|i: int| 0 <= i < n implies v[i] == cont_lit(k, j)[i] by { assert(v[i] == x[i]); }
                    assert(v =~= cont_lit(k, j));
                }
                if v == cont_lit(k, j) {
                    assert forall|i: int| 0 <= i < n implies x[i] == cont_lit(k, j)[i] by { assert(v[i] == x[i]); }
                }
            }
            assert forall|a: u64, bb: u64, cc: u64, d: u64| (a == 0u64 || a == 1u64) && (bb == 0u64 || bb == 1u64)
                && (cc == 0u64 || cc == 1u64) && (d == 0u64 || d == 1u64) implies
                ((a | bb | cc | d) != 0u64 <==> (a == 1u64 || bb == 1u64 || cc == 1u64 || d == 1u64)) by {
                assert((a == 0u64 || a == 1u64) && (bb == 0u64 || bb == 1u64) && (cc == 0u64 || cc == 1u64)
                    && (d == 0u64 || d == 1u64) ==> ((a | bb | cc | d) != 0u64 <==> (a == 1u64 || bb == 1u64 || cc == 1u64
                    || d == 1u64))) by (bit_vector);
            }
        }
        (c0 != 0, c1 != 0, c2 != 0)
    } else {
        cont_class_bytes(c, r, Ghost(sv))
    }
}

/// `cont_class` by bytes. Every literal of branch 0 starts with `S`,
/// of branch 1 with `M`, of branch 2 with `L`, and has 6 to 8 bytes: only the literals of the container's first byte
/// and length are compared, byte by byte without a branch.
fn cont_class_bytes(c: &PartCols, r: usize, Ghost(sv): Ghost<StoresView>) -> (b: (bool, bool, bool))
    requires part_cols_ok(*c, sv), r < c.np,
    ensures
        b.0 == cont_ok(0, p_cont(sv, r as int)),
        b.1 == cont_ok(1, p_cont(sv, r as int)),
        b.2 == cont_ok(2, p_cont(sv, r as int)),
    no_unwind
{
    let o = c.cont.offs;
    let by = c.cont.bytes;
    proof {
        assert(0 <= o@[r as int] <= o@[r + 1] <= by@.len());
        assert(vstd::slice::spec_slice_len(by) as int == by@.len());
    }
    let s = o[r] as usize;
    let e = o[r + 1] as usize;
    let ghost v = p_cont(sv, r as int);
    proof {
        assert(v == by@.subrange(s as int, e as int));
        assert forall|k: int, j: int| 0 <= k < 3 && 0 <= j < 4 implies (#[trigger] cont_lit(k, j)).len() >= 6
            && cont_lit(k, j)[0] == (if k == 0 { 83u8 } else if k == 1 { 77u8 } else { 76u8 }) by {}
    }
    let n = e - s;
    if n < 6 || n > 8 {
        return (false, false, false);
    }
    let f = by[s];
    proof {
        assert(v[0] == f);
        assert(v.len() == n);
    }
    // the literals of the SQL's container lists, by branch and length
    let sm_case: [u8; 7] = [83, 77, 32, 67, 65, 83, 69];
    let sm_pack: [u8; 7] = [83, 77, 32, 80, 65, 67, 75];
    let sm_box: [u8; 6] = [83, 77, 32, 66, 79, 88];
    let sm_pkg: [u8; 6] = [83, 77, 32, 80, 75, 71];
    let med_bag: [u8; 7] = [77, 69, 68, 32, 66, 65, 71];
    let med_box: [u8; 7] = [77, 69, 68, 32, 66, 79, 88];
    let med_pkg: [u8; 7] = [77, 69, 68, 32, 80, 75, 71];
    let med_pack: [u8; 8] = [77, 69, 68, 32, 80, 65, 67, 75];
    let lg_case: [u8; 7] = [76, 71, 32, 67, 65, 83, 69];
    let lg_pack: [u8; 7] = [76, 71, 32, 80, 65, 67, 75];
    let lg_box: [u8; 6] = [76, 71, 32, 66, 79, 88];
    let lg_pkg: [u8; 6] = [76, 71, 32, 80, 75, 71];
    proof {
        assert(sm_case@ =~= cont_lit(0, 0) && sm_box@ =~= cont_lit(0, 1) && sm_pack@ =~= cont_lit(0, 2) && sm_pkg@ =~= cont_lit(0, 3));
        assert(med_bag@ =~= cont_lit(1, 0) && med_box@ =~= cont_lit(1, 1) && med_pkg@ =~= cont_lit(1, 2) && med_pack@ =~= cont_lit(1, 3));
        assert(lg_case@ =~= cont_lit(2, 0) && lg_box@ =~= cont_lit(2, 1) && lg_pack@ =~= cont_lit(2, 2) && lg_pkg@ =~= cont_lit(2, 3));
    }
    if f == 83u8 {
        let b0 = if n == 7 { eq_at7(by, s, sm_case) || eq_at7(by, s, sm_pack) }
            else if n == 6 { eq_at6(by, s, sm_box) || eq_at6(by, s, sm_pkg) } else { false };
        (b0, false, false)
    } else if f == 77u8 {
        let b1 = if n == 7 { eq_at7(by, s, med_bag) || eq_at7(by, s, med_box) || eq_at7(by, s, med_pkg) }
            else if n == 8 { eq_at8(by, s, med_pack) } else { false };
        (false, b1, false)
    } else if f == 76u8 {
        let b2 = if n == 7 { eq_at7(by, s, lg_case) || eq_at7(by, s, lg_pack) }
            else if n == 6 { eq_at6(by, s, lg_box) || eq_at6(by, s, lg_pkg) } else { false };
        (false, false, b2)
    } else {
        (false, false, false)
    }
}

/// Branch `k`'s size range on part row `r`.
pub open spec fn size_ok(sv: StoresView, k: int, r: int) -> bool { 1 <= p_size(sv)[r] <= size_hi(k) }

/// Part row `r`'s brand has branch `k`'s length and agrees with it in its first (at most 8) bytes: implied by
/// equality, and equality itself for a parameter of at most 8 bytes.
pub open spec fn pfx(sv: StoresView, ps: Seq<Literal>, k: int, r: int) -> bool {
    &&& p_brand(sv, r).len() == pb(ps, k).len()
    &&& pack8_spec(pad8(p_brand(sv, r), min8(pb(ps, k).len() as int)))
        == pack8_spec(pad8(pb(ps, k), min8(pb(ps, k).len() as int)))
}

/// Equal brands agree in their prefix words; for a parameter of at most 8 bytes the prefix word decides.
proof fn lemma_pfx(sv: StoresView, ps: Seq<Literal>, k: int, r: int)
    ensures
        p_brand(sv, r) == pb(ps, k) ==> pfx(sv, ps, k, r),
        pb(ps, k).len() <= 8 ==> (pfx(sv, ps, k, r) == (p_brand(sv, r) == pb(ps, k))),
{
    if pb(ps, k).len() <= 8 && p_brand(sv, r).len() == pb(ps, k).len() {
        lemma_pad_eq(p_brand(sv, r), pb(ps, k), pb(ps, k).len() as int);
    }
}

/// The brand mask `m` of branch `k` over the rows `lo .. hi`: bit `u` for row `lo + u` with the branch's brand.
pub open spec fn bmask(m: u64, k: int, lo: int, hi: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (lo + u < hi && p_brand(sv, lo + u) == pb(ps, k))
}

/// The brand of row `lo + u` is the word at `8 u` of the 512 bytes `ch` that start at the brand offset of row `lo`,
/// when the row's offsets are `8 u` and `8 u + 8` past that offset.
proof fn lemma_chunk_brand(c: PartCols, sv: StoresView, lo: int, u: int, base: int, ch: Seq<u8>)
    requires
        part_cols_ok(c, sv), 0 <= lo, lo + 64 <= c.np, 0 <= u < 64,
        base == c.brand.offs@[lo], ch == c.brand.bytes@.subrange(base, base + 512), base + 512 <= c.brand.bytes@.len(),
        c.brand.offs@[lo + u] - base == 8 * u, c.brand.offs@[lo + u + 1] - c.brand.offs@[lo + u] == 8,
    ensures p_brand(sv, lo + u) == ch.subrange(8 * u, 8 * u + 8),
{
    let s = c.brand.offs@[lo + u] as int;
    assert(p_brand(sv, lo + u) == c.brand.bytes@.subrange(s, s + 8));
    assert(c.brand.bytes@.subrange(s, s + 8) =~= ch.subrange(8 * u, 8 * u + 8));
}

/// The brand masks of the full word `lo .. lo + 64` when every brand parameter has 8 bytes and the word's brands are
/// 8 bytes each, stored back to back (`None` otherwise): the 64 brands are then the 512 bytes from the word's first
/// offset, compared word by word with the parameters, without a branch per row.
fn fast_brand(c: &PartCols, x: &Bind, lo: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(u64, u64, u64)>)
    requires part_cols_ok(*c, sv), bind_ok(*x, ps), lo + 64 <= c.np, x.e0, x.e1, x.e2,
    ensures
        r matches Some((m0, m1, m2)) ==> bmask(m0, 0, lo as int, lo + 64, sv, ps)
            && bmask(m1, 1, lo as int, lo + 64, sv, ps) && bmask(m2, 2, lo as int, lo + 64, sv, ps),
    no_unwind
{
    let (_, ot) = c.brand.offs.split_at(lo);
    let (o, _) = ot.split_at(65);
    proof {
        assert(o@[0] == c.brand.offs@[lo as int]);
        assert(0 <= c.brand.offs@[lo as int]);
    }
    let base = o[0];
    let (_, bt) = match c.brand.bytes.split_at_checked(base as usize) { Some(p) => p, None => { return None; } };
    let (ch, _) = match bt.split_at_checked(512) { Some(p) => p, None => { return None; } };
    proof {
        assert(ch@ =~= c.brand.bytes@.subrange(base as int, base + 512));
    }
    let (k0, k1, k2) = (x.k0, x.k1, x.k2);
    let mut m0: u64 = 0;
    let mut m1: u64 = 0;
    let mut m2: u64 = 0;
    let mut bad: u64 = 0;
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    let mut u: usize = 0;
    while u < 64
        invariant
            part_cols_ok(*c, sv), bind_ok(*x, ps), lo + 64 <= c.np, x.e0, x.e1, x.e2,
            k0 == x.k0, k1 == x.k1, k2 == x.k2, u <= 64,
            o@ == c.brand.offs@.subrange(lo as int, lo + 65),
            base == c.brand.offs@[lo as int], ch@ == c.brand.bytes@.subrange(base as int, base + 512),
            base + 512 <= c.brand.bytes@.len(),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m0, v) == (v < u && p_brand(sv, lo + v) == pb(ps, 0)),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m1, v) == (v < u && p_brand(sv, lo + v) == pb(ps, 1)),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m2, v) == (v < u && p_brand(sv, lo + v) == pb(ps, 2)),
        decreases 64 - u,
    {
        let ghost r = lo + u;
        proof {
            assert(o@[u as int] == c.brand.offs@[r] && o@[u + 1] == c.brand.offs@[r + 1]);
            assert(0 <= c.brand.offs@[r] <= c.brand.offs@[r + 1]);
        }
        let s = o[u];
        let e = o[u + 1];
        // the row's brand is the chunk's word `u`
        let off: u64 = if s - base == 8 * u as i64 && e - s == 8 { 0 } else { 1 };
        let v = load8(ch, 8 * u);
        let e0: u64 = if v == k0 { 1 } else { 0 };
        let e1: u64 = if v == k1 { 1 } else { 0 };
        let e2: u64 = if v == k2 { 1 } else { 0 };
        let ghost bad0 = bad;
        bad = bad | off;
        proof {
            assert((bad0 | off) == 0u64 ==> bad0 == 0u64 && off == 0u64) by (bit_vector);
            if bad == 0 {
                lemma_chunk_brand(*c, sv, lo as int, u as int, base as int, ch@);
                assert(v == pack8_spec(p_brand(sv, r)));
                lemma_pack8_eq(p_brand(sv, r), pb(ps, 0));
                lemma_pack8_eq(p_brand(sv, r), pb(ps, 1));
                lemma_pack8_eq(p_brand(sv, r), pb(ps, 2));
                assert forall|w: u64| w < 64 implies #[trigger] bit(m0 | (e0 << (u as u64)), w) == (w < u + 1 && p_brand(sv, lo + w) == pb(ps, 0)) by {
                    lemma_bit_set(m0, e0, u as u64, w);
                }
                assert forall|w: u64| w < 64 implies #[trigger] bit(m1 | (e1 << (u as u64)), w) == (w < u + 1 && p_brand(sv, lo + w) == pb(ps, 1)) by {
                    lemma_bit_set(m1, e1, u as u64, w);
                }
                assert forall|w: u64| w < 64 implies #[trigger] bit(m2 | (e2 << (u as u64)), w) == (w < u + 1 && p_brand(sv, lo + w) == pb(ps, 2)) by {
                    lemma_bit_set(m2, e2, u as u64, w);
                }
            }
        }
        m0 = m0 | (e0 << (u as u64));
        m1 = m1 | (e1 << (u as u64));
        m2 = m2 | (e2 << (u as u64));
        u = u + 1;
    }
    if bad != 0 {
        return None;
    }
    Some((m0, m1, m2))
}

/// The prefix masks (`pfx`) of the full word `lo .. lo + 64` for brand parameters of any length (`None` when some
/// row's brand starts within 8 bytes of the end of the brand bytes): per row one 8-byte load at the brand's start,
/// masked to the brand's length, against each parameter's prefix word, without a branch.
fn gen_brand(c: &PartCols, x: &Bind, lo: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    -> (r: Option<(u64, u64, u64)>)
    requires part_cols_ok(*c, sv), bind_ok(*x, ps), lo + 64 <= c.np,
    ensures
        r matches Some((m0, m1, m2)) ==> {
            &&& forall|u: u64| u < 64 ==> #[trigger] bit(m0, u) == pfx(sv, ps, 0, lo + u)
            &&& forall|u: u64| u < 64 ==> #[trigger] bit(m1, u) == pfx(sv, ps, 1, lo + u)
            &&& forall|u: u64| u < 64 ==> #[trigger] bit(m2, u) == pfx(sv, ps, 2, lo + u)
        },
    no_unwind
{
    let nb = c.brand.nb;
    if nb < 8 {
        return None;
    }
    let (_, ot) = c.brand.offs.split_at(lo);
    let (o, _) = ot.split_at(65);
    let bb = c.brand.bytes;
    let (n0, n1, n2) = (x.n0, x.n1, x.n2);
    let (q0, q1, q2) = (x.pk0, x.pk1, x.pk2);
    // each parameter's prefix mask: a brand of the parameter's length keeps as many bytes
    let a0 = mask_exec(if n0 > 8 { 8 } else { n0 });
    let a1 = mask_exec(if n1 > 8 { 8 } else { n1 });
    let a2 = mask_exec(if n2 > 8 { 8 } else { n2 });
    let mut m0: u64 = 0;
    let mut m1: u64 = 0;
    let mut m2: u64 = 0;
    let mut bad: u64 = 0;
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    let mut u: usize = 0;
    while u < 64
        invariant
            part_cols_ok(*c, sv), bind_ok(*x, ps), lo + 64 <= c.np, nb == c.brand.nb, nb >= 8, bb == c.brand.bytes,
            n0 == x.n0 && n1 == x.n1 && n2 == x.n2 && q0 == x.pk0 && q1 == x.pk1 && q2 == x.pk2, u <= 64,
            a0 == mask_spec(min8(n0 as int)), a1 == mask_spec(min8(n1 as int)), a2 == mask_spec(min8(n2 as int)),
            o@ == c.brand.offs@.subrange(lo as int, lo + 65),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m0, v) == (v < u && pfx(sv, ps, 0, lo + v)),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m1, v) == (v < u && pfx(sv, ps, 1, lo + v)),
            bad == 0 ==> forall|v: u64| v < 64 ==> #[trigger] bit(m2, v) == (v < u && pfx(sv, ps, 2, lo + v)),
        decreases 64 - u,
    {
        let ghost r = lo + u;
        proof {
            assert(o@[u as int] == c.brand.offs@[r] && o@[u + 1] == c.brand.offs@[r + 1]);
            assert(0 <= c.brand.offs@[r] <= c.brand.offs@[r + 1] <= bb@.len());
        }
        let s = o[u] as usize;
        let len = o[u + 1] as usize - s;
        let inb = s <= nb - 8;
        let off: u64 = if inb { 0 } else { 1 };
        let s8 = if inb { s } else { 0 };
        let w = load8(bb, s8);
        let ghost ln = if len > 8 { 8 } else { len };
        let ghost v = w & mask_spec(ln as int);
        let e0: u64 = if len == n0 && w & a0 == q0 { 1 } else { 0 };
        let e1: u64 = if len == n1 && w & a1 == q1 { 1 } else { 0 };
        let e2: u64 = if len == n2 && w & a2 == q2 { 1 } else { 0 };
        let ghost bad0 = bad;
        bad = bad | off;
        proof {
            assert((bad0 | off) == 0u64 ==> bad0 == 0u64 && off == 0u64) by (bit_vector);
            if bad == 0 {
                let xw = bb@.subrange(s as int, s + 8);
                let br = p_brand(sv, r);
                assert(br == bb@.subrange(s as int, s + len));
                lemma_mask_pad(xw, ln as int);
                assert(pad8(xw, ln as int) =~= pad8(br, ln as int));
                assert forall|k: int| 0 <= k < 3 implies
                    (len == pb(ps, k).len() && pack8_spec(pad8(xw, ln as int)) == pack8_spec(pad8(pb(ps, k), min8(pb(ps, k).len() as int))))
                    == pfx(sv, ps, k, r) by {
                    if len == pb(ps, k).len() {
                        assert(ln as int == min8(pb(ps, k).len() as int));
                    }
                }
                assert(len == n0 ==> a0 == mask_spec(ln as int));
                assert(len == n1 ==> a1 == mask_spec(ln as int));
                assert(len == n2 ==> a2 == mask_spec(ln as int));
                assert(e0 == 1 <==> pfx(sv, ps, 0, r));
                assert(e1 == 1 <==> pfx(sv, ps, 1, r));
                assert(e2 == 1 <==> pfx(sv, ps, 2, r));
                assert forall|t: u64| t < 64 implies #[trigger] bit(m0 | (e0 << (u as u64)), t) == (t < u + 1 && pfx(sv, ps, 0, lo + t)) by {
                    lemma_bit_set(m0, e0, u as u64, t);
                }
                assert forall|t: u64| t < 64 implies #[trigger] bit(m1 | (e1 << (u as u64)), t) == (t < u + 1 && pfx(sv, ps, 1, lo + t)) by {
                    lemma_bit_set(m1, e1, u as u64, t);
                }
                assert forall|t: u64| t < 64 implies #[trigger] bit(m2 | (e2 << (u as u64)), t) == (t < u + 1 && pfx(sv, ps, 2, lo + t)) by {
                    lemma_bit_set(m2, e2, u as u64, t);
                }
            }
        }
        m0 = m0 | (e0 << (u as u64));
        m1 = m1 | (e1 << (u as u64));
        m2 = m2 | (e2 << (u as u64));
        u = u + 1;
    }
    if bad != 0 {
        return None;
    }
    Some((m0, m1, m2))
}

/// The mask of the first `n` bits.
fn low_mask(n: usize) -> (m: u64)
    requires 1 <= n <= 64,
    ensures forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < n),
    no_unwind
{
    if n == 64 {
        proof {
            assert forall|u: u64| u < 64 implies #[trigger] bit(0xffff_ffff_ffff_ffffu64, u) by {
                assert(u < 64 ==> (0xffff_ffff_ffff_ffffu64 >> u) & 1u64 == 1u64) by (bit_vector);
            }
        }
        0xffff_ffff_ffff_ffffu64
    } else {
        let s = n as u64;
        proof {
            assert(s < 64 ==> (1u64 << s) >= 1u64) by (bit_vector);
            assert forall|u: u64| u < 64 implies #[trigger] bit(((1u64 << s) - 1) as u64, u) == (u < s) by {
                assert((s < 64 && u < 64) ==> (((((1u64 << s) - 1) as u64) >> u) & 1u64 == 1u64) == (u < s)) by (bit_vector);
            }
        }
        (1u64 << s) - 1
    }
}

/// Branch `k`'s brand mask of the rows `lo .. hi` from a candidate mask that holds every such row with the branch's
/// brand: the candidates' brands are compared whole, lowest bit first.
fn exact_brand(c: &PartCols, x: &Bind, table: &[u8; 64], lo: usize, hi: usize, cand: u64, k: usize,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (r: u64)
    requires
        part_cols_ok(*c, sv), bind_ok(*x, ps), lo < hi <= c.np, hi - lo <= 64, table@.len() == 64, k < 3,
        forall|u: u64| u < 64 && #[trigger] bit(cand, u) ==> lo + u < hi,
        forall|u: u64| u < 64 && lo + u < hi && p_brand(sv, lo + u) == pb(ps, k as int) ==> #[trigger] bit(cand, u),
    ensures bmask(r, k as int, lo as int, hi as int, sv, ps),
    no_unwind
{
    let (b, n) = if k == 0 { (x.b0, x.n0) } else if k == 1 { (x.b1, x.n1) } else { (x.b2, x.n2) };
    let ghost kk = k as int;
    let mut todo = cand;
    let mut m: u64 = 0;
    let ghost mut q: int = 0;
    proof {
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    while todo != 0
        invariant
            part_cols_ok(*c, sv), bind_ok(*x, ps), lo < hi <= c.np, hi - lo <= 64, table@.len() == 64, k < 3,
            kk == k as int, b@ == pb(ps, kk), n == b@.len(),
            forall|u: u64| u < 64 && #[trigger] bit(cand, u) ==> lo + u < hi,
            forall|u: u64| u < 64 && lo + u < hi && p_brand(sv, lo + u) == pb(ps, kk) ==> #[trigger] bit(cand, u),
            0 <= q <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(todo, u) == (q <= u && bit(cand, u)),
            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (u < q && lo + u < hi && p_brand(sv, lo + u) == pb(ps, kk)),
        decreases 64 - q,
    {
        proof { lemma_first_bit(todo); }
        let t = tz64(todo, table) as u64;
        let ghost todo0 = todo;
        proof {
            assert(bit(todo, t));
            assert forall|u: u64| q <= u < t implies !#[trigger] bit(cand, u) by { assert(!bit(todo, u)); }
        }
        todo = todo & (todo - 1);
        proof {
            assert(todo0 - 1 == sub(todo0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(todo, u) == (t + 1 <= u && bit(cand, u)) by {
                lemma_clear_lowest(todo0, t, u);
            }
            assert(bit(cand, t));
            assert(lo + t < hi);
        }
        let e = text_is(c.brand.offs, c.brand.bytes, lo + t as usize, b, n, Ghost(c.np as int));
        let xb: u64 = if e { 1 } else { 0 };
        let ghost m0 = m;
        m = m | (xb << t);
        proof {
            assert(e == (p_brand(sv, lo + t) == pb(ps, kk)));
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (u < t + 1 && lo + u < hi && p_brand(sv, lo + u) == pb(ps, kk)) by {
                lemma_bit_set(m0, xb, t, u);
                if q <= u && u < t {
                    assert(!bit(cand, u));
                }
            }
            q = t + 1;
        }
    }
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (lo + u < hi && p_brand(sv, lo + u) == pb(ps, kk)) by {
            if q <= u {
                lemma_bit_zero(u);
                assert(!bit(todo, u));
                assert(!bit(cand, u));
            }
        }
    }
    m
}

/// The brand masks of the rows `lo .. hi` (at most 64). A full word: `fast_brand` when every parameter has 8 bytes
/// and the word's brand bytes span 512 bytes, else `gen_brand` (whose prefix masks are exact for parameters of at
/// most 8 bytes; a longer parameter's candidates are compared whole); otherwise (the table's last word, or a brand
/// within 8 bytes of the end of the column) each row's brand is compared whole.
fn brand_word(c: &PartCols, x: &Bind, table: &[u8; 64], lo: usize, hi: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (u64, u64, u64))
    requires part_cols_ok(*c, sv), bind_ok(*x, ps), lo < hi <= c.np, hi - lo <= 64, table@.len() == 64,
    ensures
        bmask(r.0, 0, lo as int, hi as int, sv, ps), bmask(r.1, 1, lo as int, hi as int, sv, ps),
        bmask(r.2, 2, lo as int, hi as int, sv, ps),
    no_unwind
{
    if hi - lo == 64 {
        proof {
            assert(0 <= c.brand.offs@[lo as int] <= c.brand.offs@[lo + 1]);
            assert(0 <= c.brand.offs@[lo + 63] <= c.brand.offs@[lo + 64]);
        }
        let span = c.brand.offs[lo + 64] - c.brand.offs[lo];
        let fw = if x.e0 && x.e1 && x.e2 && span == 512 { fast_brand(c, x, lo, Ghost(sv), Ghost(ps)) } else { None };
        if let Some(m) = fw {
            return m;
        }
        if let Some((g0, g1, g2)) = gen_brand(c, x, lo, Ghost(sv), Ghost(ps)) {
            proof {
                assert forall|u: u64| u < 64 implies
                    (p_brand(sv, lo + u) == pb(ps, 0) ==> #[trigger] bit(g0, u))
                    && (pb(ps, 0).len() <= 8 ==> (bit(g0, u) == (p_brand(sv, lo + u) == pb(ps, 0)))) by {
                    lemma_pfx(sv, ps, 0, lo + u);
                }
                assert forall|u: u64| u < 64 implies
                    (p_brand(sv, lo + u) == pb(ps, 1) ==> #[trigger] bit(g1, u))
                    && (pb(ps, 1).len() <= 8 ==> (bit(g1, u) == (p_brand(sv, lo + u) == pb(ps, 1)))) by {
                    lemma_pfx(sv, ps, 1, lo + u);
                }
                assert forall|u: u64| u < 64 implies
                    (p_brand(sv, lo + u) == pb(ps, 2) ==> #[trigger] bit(g2, u))
                    && (pb(ps, 2).len() <= 8 ==> (bit(g2, u) == (p_brand(sv, lo + u) == pb(ps, 2)))) by {
                    lemma_pfx(sv, ps, 2, lo + u);
                }
            }
            let m0 = if x.n0 <= 8 { g0 } else { exact_brand(c, x, table, lo, hi, g0, 0, Ghost(sv), Ghost(ps)) };
            let m1 = if x.n1 <= 8 { g1 } else { exact_brand(c, x, table, lo, hi, g1, 1, Ghost(sv), Ghost(ps)) };
            let m2 = if x.n2 <= 8 { g2 } else { exact_brand(c, x, table, lo, hi, g2, 2, Ghost(sv), Ghost(ps)) };
            return (m0, m1, m2);
        }
    }
    let all = low_mask(hi - lo);
    (exact_brand(c, x, table, lo, hi, all, 0, Ghost(sv), Ghost(ps)),
        exact_brand(c, x, table, lo, hi, all, 1, Ghost(sv), Ghost(ps)),
        exact_brand(c, x, table, lo, hi, all, 2, Ghost(sv), Ghost(ps)))
}

/// The result word `rk` of branch `k` holds, below bit `q`, the rows of the brand mask `bk` whose size and container
/// are the branch's.
pub open spec fn res_ok(rk: u64, bk: u64, k: int, lo: int, q: int, sv: StoresView) -> bool {
    forall|u: u64| u < 64 ==> #[trigger] bit(rk, u)
        == (u < q && bit(bk, u) && size_ok(sv, k, lo + u) && cont_ok(k, p_cont(sv, lo + u)))
}

/// Sets bit `t` of the result word `rk` of branch `k` to `a` (`a`: row `lo + t` has the branch's brand, size and
/// container); the rows of `q .. t` are not in the brand mask.
fn res_bit(k: usize, lo: usize, t: u64, bk: u64, rk: u64, a: bool, Ghost(q): Ghost<int>, Ghost(sv): Ghost<StoresView>)
    -> (r: u64)
    requires
        k < 3, t < 64, q <= t,
        a == (bit(bk, t) && size_ok(sv, k as int, lo + t) && cont_ok(k as int, p_cont(sv, lo + t))),
        res_ok(rk, bk, k as int, lo as int, q, sv),
        forall|u: u64| q <= u < t ==> !#[trigger] bit(bk, u),
    ensures res_ok(r, bk, k as int, lo as int, t + 1, sv),
    no_unwind
{
    let x: u64 = if a { 1 } else { 0 };
    let r = rk | (x << t);
    proof {
        assert(!bit(rk, t));
        assert forall|u: u64| u < 64 implies #[trigger] bit(r, u)
            == (u < t + 1 && bit(bk, u) && size_ok(sv, k as int, lo + u) && cont_ok(k as int, p_cont(sv, lo + u))) by {
            lemma_bit_set(rk, x, t, u);
        }
    }
    r
}

/// The three branch words of the rows `64 w .. min(64 w + 64, np)` (bits past the last row clear): the brand masks
/// (`brand_word`), then, for the rows with some branch's brand, the size and, when still possible, the container.
fn part_word(c: &PartCols, x: &Bind, table: &[u8; 64], w: usize, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: (u64, u64, u64))
    requires part_cols_ok(*c, sv), bind_ok(*x, ps), 64 * w < c.np, table@.len() == 64,
    ensures
        forall|u: u64| u < 64 ==> #[trigger] bit(r.0, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 0, 64 * w + u)),
        forall|u: u64| u < 64 ==> #[trigger] bit(r.1, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 1, 64 * w + u)),
        forall|u: u64| u < 64 ==> #[trigger] bit(r.2, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 2, 64 * w + u)),
    no_unwind
{
    let lo = 64 * w;
    let hi = if c.np - lo > 64 { lo + 64 } else { c.np };
    let (b0, b1, b2) = brand_word(c, x, table, lo, hi, Ghost(sv), Ghost(ps));
    let mut todo = b0 | b1 | b2;
    let mut r0: u64 = 0;
    let mut r1: u64 = 0;
    let mut r2: u64 = 0;
    let ghost mut q: int = 0;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(todo, u) == (bit(b0, u) || bit(b1, u) || bit(b2, u)) by {
            lemma_bit_or3(b0, b1, b2, u);
        }
        assert forall|u: u64| u < 64 implies !#[trigger] bit(0u64, u) by { lemma_bit_zero(u); }
    }
    while todo != 0
        invariant
            part_cols_ok(*c, sv), lo == 64 * w, lo < hi <= c.np, hi <= lo + 64, table@.len() == 64,
            0 <= q <= 64,
            bmask(b0, 0, lo as int, hi as int, sv, ps), bmask(b1, 1, lo as int, hi as int, sv, ps),
            bmask(b2, 2, lo as int, hi as int, sv, ps),
            forall|u: u64| u < 64 ==> #[trigger] bit(todo, u) == (q <= u && (bit(b0, u) || bit(b1, u) || bit(b2, u))),
            res_ok(r0, b0, 0, lo as int, q, sv), res_ok(r1, b1, 1, lo as int, q, sv), res_ok(r2, b2, 2, lo as int, q, sv),
        decreases 64 - q,
    {
        proof { lemma_first_bit(todo); }
        let t = tz64(todo, table) as u64;
        let ghost todo0 = todo;
        proof {
            assert(bit(todo, t));
            assert forall|u: u64| q <= u < t implies !#[trigger] bit(b0, u) by { assert(!bit(todo, u)); }
            assert forall|u: u64| q <= u < t implies !#[trigger] bit(b1, u) by { assert(!bit(todo, u)); }
            assert forall|u: u64| q <= u < t implies !#[trigger] bit(b2, u) by { assert(!bit(todo, u)); }
        }
        todo = todo & (todo - 1);
        proof {
            assert(todo0 - 1 == sub(todo0, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(todo, u) == (t + 1 <= u && (bit(b0, u) || bit(b1, u) || bit(b2, u))) by {
                lemma_clear_lowest(todo0, t, u);
            }
            assert(bit(b0, t) || bit(b1, t) || bit(b2, t));
            assert(lo + t < hi);
        }
        let r = lo + t as usize;
        let z = c.size[r];
        let a0 = (b0 >> t) & 1u64 == 1u64 && 1 <= z && z <= 5;
        let a1 = (b1 >> t) & 1u64 == 1u64 && 1 <= z && z <= 10;
        let a2 = (b2 >> t) & 1u64 == 1u64 && 1 <= z && z <= 15;
        let (c0, c1, c2) = if a0 || a1 || a2 { cont_class(c, r, Ghost(sv)) } else { (false, false, false) };
        proof {
            assert(z == p_size(sv)[r as int]);
        }
        r0 = res_bit(0, lo, t, b0, r0, a0 && c0, Ghost(q), Ghost(sv));
        r1 = res_bit(1, lo, t, b1, r1, a1 && c1, Ghost(q), Ghost(sv));
        r2 = res_bit(2, lo, t, b2, r2, a2 && c2, Ghost(q), Ghost(sv));
        proof { q = t + 1; }
    }
    proof {
        assert(hi == n_p(sv) || (hi == lo + 64 && lo + 64 <= n_p(sv)));
        assert forall|u: u64| u < 64 && q <= u implies !#[trigger] bit(b0, u) by { lemma_bit_zero(u); assert(!bit(todo, u)); }
        assert forall|u: u64| u < 64 && q <= u implies !#[trigger] bit(b1, u) by { lemma_bit_zero(u); assert(!bit(todo, u)); }
        assert forall|u: u64| u < 64 && q <= u implies !#[trigger] bit(b2, u) by { lemma_bit_zero(u); assert(!bit(todo, u)); }
        assert forall|u: u64| u < 64 implies #[trigger] bit(r0, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 0, 64 * w + u)) by {
            if q <= u { assert(!bit(b0, u)); }
        }
        assert forall|u: u64| u < 64 implies #[trigger] bit(r1, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 1, 64 * w + u)) by {
            if q <= u { assert(!bit(b1, u)); }
        }
        assert forall|u: u64| u < 64 implies #[trigger] bit(r2, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 2, 64 * w + u)) by {
            if q <= u { assert(!bit(b2, u)); }
        }
    }
    (r0, r1, r2)
}

// ------------------------------------------------------------------------------------------------ one task

/// Some key among the first `n` of `keys` is `x`.
pub open spec fn listed(keys: Seq<i64>, n: int, x: i64) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] keys[i] == x
}

/// A listed key stays listed when the list grows and keeps its first `n0` keys.
pub proof fn lemma_listed_grow(k0: Seq<i64>, n0: int, k1: Seq<i64>, n1: int, x: i64)
    requires listed(k0, n0, x), n0 <= n1, forall|i: int| 0 <= i < n0 ==> #[trigger] k1[i] == k0[i],
    ensures listed(k1, n1, x),
{
    let i = choose|i: int| 0 <= i < n0 && #[trigger] k0[i] == x;
    assert(k1[i] == x);
}

/// Key `x` is in its partition's bucket (`hpart(lp, x)`).
pub open spec fn blisted(bk: Seq<Vec<i64>>, lp: u64, x: i64) -> bool {
    exists|i: int| 0 <= i < bk[hpart(lp, x)]@.len() && #[trigger] bk[hpart(lp, x)]@[i] == x
}

/// The buckets of a part task (one per partition): each key with its (nonzero) branch code, in its partition's
/// bucket, and every part row of `lo .. hi` satisfying some branch has its key listed (opaque: revealed where the
/// buckets are written or read).
#[verifier::opaque]
pub open spec fn plist_ok(bk: Seq<Vec<i64>>, bc: Seq<Vec<u8>>, lp: u64, sv: StoresView, ps: Seq<Literal>, lo: int,
    hi: int) -> bool {
    &&& lp <= 6 && bk.len() == nparts(lp) && bc.len() == nparts(lp)
    &&& forall|p: int| 0 <= p < bk.len() ==> (#[trigger] bk[p])@.len() == bc[p]@.len()
    &&& forall|p: int, i: int| 0 <= p < bk.len() && 0 <= i < bk[p]@.len() ==>
        bc[p]@[i] == code(sv, ps, #[trigger] bk[p]@[i]) && bc[p]@[i] != 0u8 && hpart(lp, bk[p]@[i]) == p
    &&& forall|a: int| lo <= a < hi && #[trigger] (anyp(sv, ps))(a) ==> blisted(bk, lp, p_key(sv)[a])
}

/// Every key in the buckets lies in `kl ..= kh`.
pub open spec fn prange_ok(bk: Seq<Vec<i64>>, kl: i64, kh: i64) -> bool {
    forall|p: int, i: int| 0 <= p < bk.len() && 0 <= i < bk[p]@.len() ==> kl <= #[trigger] bk[p]@[i] <= kh
}

/// Empty buckets cover an empty range of rows.
pub proof fn lemma_plist_empty(bk: Seq<Vec<i64>>, bc: Seq<Vec<u8>>, lp: u64, sv: StoresView, ps: Seq<Literal>, lo: int)
    requires
        lp <= 6, bk.len() == nparts(lp), bc.len() == nparts(lp),
        forall|p: int| 0 <= p < bk.len() ==> (#[trigger] bk[p])@.len() == 0 && bc[p]@.len() == 0,
    ensures plist_ok(bk, bc, lp, sv, ps, lo, lo),
{
    reveal(plist_ok);
}

/// Buckets covering `lo .. hi` cover `lo .. hi2` when no row of `hi .. hi2` satisfies a branch.
pub proof fn lemma_plist_extend(bk: Seq<Vec<i64>>, bc: Seq<Vec<u8>>, lp: u64, sv: StoresView, ps: Seq<Literal>, lo: int,
    hi: int, hi2: int)
    requires
        plist_ok(bk, bc, lp, sv, ps, lo, hi), hi <= hi2,
        forall|a: int| hi <= a < hi2 ==> !#[trigger] (anyp(sv, ps))(a),
    ensures plist_ok(bk, bc, lp, sv, ps, lo, hi2),
{
    reveal(plist_ok);
}

/// Appends the key and branch code of part row `r` (which satisfies some branch) to its partition's bucket: the
/// buckets then cover the rows up to `r` when they covered those before `from` and none of `from .. r` satisfies a
/// branch.
fn put_key(c: &PartCols, bk: &mut Vec<Vec<i64>>, bc: &mut Vec<Vec<u8>>, kl: &mut i64, kh: &mut i64, r: usize,
    b0: bool, b1: bool, b2: bool, cw: u64, Ghost(lp): Ghost<u64>, Ghost(lo): Ghost<int>, Ghost(from): Ghost<int>,
    Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>)
    requires
        part_cols_ok(*c, sv), model_ok(sv), r < c.np, lo <= from <= r, cw == 16 - lp,
        b0 == pcond(sv, ps, 0, r as int), b1 == pcond(sv, ps, 1, r as int), b2 == pcond(sv, ps, 2, r as int),
        b0 || b1 || b2,
        plist_ok(old(bk)@, old(bc)@, lp, sv, ps, lo, from),
        prange_ok(old(bk)@, *old(kl), *old(kh)),
        forall|a: int| from <= a < r ==> !#[trigger] (anyp(sv, ps))(a),
    ensures
        plist_ok(final(bk)@, final(bc)@, lp, sv, ps, lo, r + 1),
        prange_ok(final(bk)@, *final(kl), *final(kh)),
{
    reveal(plist_ok);
    let ghost pa = anyp(sv, ps);
    let cd: u8 = (if b0 { 1u8 } else { 0u8 }) | (if b1 { 2u8 } else { 0u8 }) | (if b2 { 4u8 } else { 0u8 });
    let key = c.key[r];
    let (p, _) = hsplit(hf_exec(key), cw, Ghost(lp), Ghost(key));
    let ghost (k0, c0) = (bk@, bc@);
    bk[p].push(key);
    bc[p].push(cd);
    let ghost (l0, h0) = (*kl, *kh);
    if key < *kl {
        *kl = key;
    }
    if key > *kh {
        *kh = key;
    }
    proof {
        assert forall|q: int, i: int| 0 <= q < bk@.len() && 0 <= i < bk@[q]@.len() implies *kl <= #[trigger] bk@[q]@[i] <= *kh by {
            if q != p as int {
                assert(bk@[q] == k0[q]);
                assert(l0 <= k0[q]@[i] <= h0);
            } else if i < k0[q]@.len() {
                assert(bk@[q]@[i] == k0[q]@[i]);
                assert(l0 <= k0[q]@[i] <= h0);
            } else {
                assert(bk@[q]@[i] == key);
            }
        }
    }
    proof {
        lemma_kbit_row(sv, ps, 0, r as int);
        lemma_kbit_row(sv, ps, 1, r as int);
        lemma_kbit_row(sv, ps, 2, r as int);
        lemma_code3(b0, b1, b2);
        assert(cd == code(sv, ps, key));
        let k1 = bk@;
        let c1 = bc@;
        let pi = p as int;
        assert(k1[pi]@ == k0[pi]@.push(key));
        assert(c1[pi]@ == c0[pi]@.push(cd));
        assert forall|q: int| 0 <= q < k1.len() && q != pi implies k1[q] == k0[q] && c1[q] == c0[q] by {}
        assert forall|q: int| 0 <= q < k1.len() implies (#[trigger] k1[q])@.len() == c1[q]@.len() by {
            if q != pi { assert(k1[q] == k0[q] && c1[q] == c0[q]); assert(k0[q]@.len() == c0[q]@.len()); }
        }
        assert forall|q: int, i: int| 0 <= q < k1.len() && 0 <= i < k1[q]@.len() implies
            c1[q]@[i] == code(sv, ps, #[trigger] k1[q]@[i]) && c1[q]@[i] != 0u8 && hpart(lp, k1[q]@[i]) == q by {
            if q != pi {
                assert(k1[q] == k0[q] && c1[q] == c0[q]);
                assert(k0[q]@[i] == k1[q]@[i]);
            } else if i < k0[pi]@.len() {
                assert(k1[q]@[i] == k0[q]@[i] && c1[q]@[i] == c0[q]@[i]);
            } else {
                assert(k1[q]@[i] == key && c1[q]@[i] == cd);
            }
        }
        assert forall|a: int| lo <= a < r + 1 && #[trigger] pa(a) implies blisted(k1, lp, p_key(sv)[a]) by {
            let x = p_key(sv)[a];
            let q = hpart(lp, x);
            if a < from {
                assert(blisted(k0, lp, x));
                let i = choose|i: int| 0 <= i < k0[q]@.len() && #[trigger] k0[q]@[i] == x;
                if q != pi {
                    assert(k1[q] == k0[q]);
                    assert(k1[q]@[i] == x);
                } else {
                    assert(k1[q]@[i] == x);
                }
            } else {
                assert(a == r);
                assert(q == pi);
                assert(k1[pi]@[k0[pi]@.len() as int] == x);
            }
        }
    }
}

/// Appends the key and branch code of every row of word `w` with a branch bit (`r0`, `r1`, `r2`: the word's branch
/// words) to the buckets.
fn word_keys(c: &PartCols, table: &[u8; 64], w: usize, r0: u64, r1: u64, r2: u64, bk: &mut Vec<Vec<i64>>,
    bc: &mut Vec<Vec<u8>>, kl: &mut i64, kh: &mut i64, cw: u64, Ghost(lp): Ghost<u64>, Ghost(lo): Ghost<int>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>)
    requires
        part_cols_ok(*c, sv), model_ok(sv), table@.len() == 64, 64 * w < c.np, lo <= 64 * w, cw == 16 - lp,
        forall|u: u64| u < 64 ==> #[trigger] bit(r0, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 0, 64 * w + u)),
        forall|u: u64| u < 64 ==> #[trigger] bit(r1, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 1, 64 * w + u)),
        forall|u: u64| u < 64 ==> #[trigger] bit(r2, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 2, 64 * w + u)),
        plist_ok(old(bk)@, old(bc)@, lp, sv, ps, lo, 64 * w),
        prange_ok(old(bk)@, *old(kl), *old(kh)),
    ensures
        plist_ok(final(bk)@, final(bc)@, lp, sv, ps, lo, 64 * w + 64),
        prange_ok(final(bk)@, *final(kl), *final(kh)),
{
    let ghost p = anyp(sv, ps);
    let mut m = r0 | r1 | r2;
    proof {
        assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == p(64 * w + u) by {
            lemma_bit_or3(r0, r1, r2, u);
        }
    }
    let ghost mut q: int = 0;
    while m != 0
        invariant
            part_cols_ok(*c, sv), model_ok(sv), table@.len() == 64, 64 * w < c.np, lo <= 64 * w, p == anyp(sv, ps),
            cw == 16 - lp,
            forall|u: u64| u < 64 ==> #[trigger] bit(r0, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 0, 64 * w + u)),
            forall|u: u64| u < 64 ==> #[trigger] bit(r1, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 1, 64 * w + u)),
            forall|u: u64| u < 64 ==> #[trigger] bit(r2, u) == (64 * w + u < n_p(sv) && pcond(sv, ps, 2, 64 * w + u)),
            0 <= q <= 64,
            forall|u: u64| u < 64 ==> #[trigger] bit(m, u) == (q <= u && p(64 * w + u)),
            plist_ok(bk@, bc@, lp, sv, ps, lo, 64 * w + q),
            prange_ok(bk@, *kl, *kh),
        decreases 64 - q,
    {
        proof { lemma_first_bit(m); }
        let t = tz64(m, table) as u64;
        let ghost m1 = m;
        m = m & (m - 1);
        proof {
            assert(bit(m1, t));
            assert(m1 - 1 == sub(m1, 1));
            assert forall|u: u64| u < 64 implies #[trigger] bit(m, u) == (t + 1 <= u && p(64 * w + u)) by {
                lemma_clear_lowest(m1, t, u);
            }
            assert(q <= t && t < 64);
            assert forall|a: int| 64 * w + q <= a < 64 * w + t implies !#[trigger] p(a) by {
                let u = (a - 64 * w) as u64;
                assert(!bit(m1, u));
            }
        }
        let r = 64 * w + t as usize;
        let b0 = (r0 >> t) & 1u64 == 1u64;
        let b1 = (r1 >> t) & 1u64 == 1u64;
        let b2 = (r2 >> t) & 1u64 == 1u64;
        proof {
            assert(b0 == bit(r0, t) && b1 == bit(r1, t) && b2 == bit(r2, t));
            assert(r as int == 64 * w + t);
            assert(p(r as int));
        }
        put_key(c, bk, bc, kl, kh, r, b0, b1, b2, cw, Ghost(lp), Ghost(lo), Ghost(64 * w + q), Ghost(sv), Ghost(ps));
        proof { q = t + 1; }
    }
    proof {
        assert forall|a: int| 64 * w + q <= a < 64 * w + 64 implies !#[trigger] p(a) by {
            let u = (a - 64 * w) as u64;
            lemma_bit_zero(u);
            assert(!bit(m, u));
        }
        lemma_plist_extend(bk@, bc@, lp, sv, ps, lo, 64 * w + q, 64 * w + 64);
    }
}

/// A part task's output: the keys and branch codes of its rows with a branch bit, one bucket per partition.
pub struct PartOut {
    pub bk: Vec<Vec<i64>>,
    pub bc: Vec<Vec<u8>>,
    /// The least and the greatest listed key (`i64::MAX` and `i64::MIN` without a key).
    pub kl: i64,
    pub kh: i64,
}

/// One task: the words `w_lo..w_hi`, its keys in `2^lp` buckets.
pub struct PartTask {
    pub cols: PartCols,
    pub bind: Bind,
    pub w_lo: usize,
    pub w_hi: usize,
    pub lp: u64,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The output of a task covering the words `w_lo .. w_hi`.
pub open spec fn pout_ok(o: PartOut, lp: u64, sv: StoresView, ps: Seq<Literal>, w_lo: int, w_hi: int) -> bool {
    &&& plist_ok(o.bk@, o.bc@, lp, sv, ps, 64 * w_lo, 64 * w_hi)
    &&& prange_ok(o.bk@, o.kl, o.kh)
}

/// `2^lp` empty buckets.
fn empty_buckets(lp: u64) -> (r: (Vec<Vec<i64>>, Vec<Vec<u8>>))
    requires lp <= 6,
    ensures
        r.0@.len() == nparts(lp), r.1@.len() == nparts(lp),
        forall|p: int| 0 <= p < r.0@.len() ==> (#[trigger] r.0@[p])@.len() == 0 && r.1@[p]@.len() == 0,
{
    proof {
        lemma_seg(lp);
        vstd::bits::lemma_u64_pow2_no_overflow(lp as nat);
        assert(1 * pow2(lp as nat) == pow2(lp as nat));
        vstd::bits::lemma_u64_shl_is_mul(1u64, lp);
    }
    let np: usize = (1u64 << lp) as usize;
    let mut bk: Vec<Vec<i64>> = Vec::new();
    let mut bc: Vec<Vec<u8>> = Vec::new();
    let mut p: usize = 0;
    while p < np
        invariant
            np == nparts(lp), p <= np, bk@.len() == p, bc@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] bk@[q])@.len() == 0 && bc@[q]@.len() == 0,
        decreases np - p,
    {
        bk.push(Vec::new());
        bc.push(Vec::new());
        p = p + 1;
    }
    (bk, bc)
}

impl WorkerTask for PartTask {
    type Output = PartOut;

    open spec fn pre(&self) -> bool {
        &&& part_cols_ok(self.cols, self.sv@)
        &&& model_ok(self.sv@)
        &&& bind_ok(self.bind, self.ps@)
        &&& self.w_lo <= self.w_hi
        &&& 64 * self.w_hi <= self.cols.np + 63
        &&& self.lp <= 6
    }

    open spec fn post(&self, out: PartOut) -> bool {
        pout_ok(out, self.lp, self.sv@, self.ps@, self.w_lo as int, self.w_hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.w_lo as u64, self.w_hi as u64)
    }

    fn run(self) -> (out: PartOut) {
        let c = self.cols;
        let x = self.bind;
        let lp = self.lp;
        let ghost sv = self.sv@;
        let ghost ps = self.ps@;
        let w_lo = self.w_lo;
        let w_hi = self.w_hi;
        let cw = 16 - lp;
        let (mut bk, mut bc) = empty_buckets(lp);
        let mut kl: i64 = i64::MAX;
        let mut kh: i64 = i64::MIN;
        let ghost lo = 64 * w_lo as int;
        let table = tz_table_array();
        let mut w = w_lo;
        proof { lemma_plist_empty(bk@, bc@, lp, sv, ps, lo); }
        while w < w_hi
            invariant
                part_cols_ok(c, sv), model_ok(sv), bind_ok(x, ps), w_lo <= w <= w_hi, 64 * w_hi <= c.np + 63,
                table@.len() == 64, lo == 64 * w_lo, lp <= 6, cw == 16 - lp,
                plist_ok(bk@, bc@, lp, sv, ps, lo, 64 * w),
                prange_ok(bk@, kl, kh),
            decreases w_hi - w,
        {
            proof { assert(64 * w < c.np); }
            let (r0, r1, r2) = part_word(&c, &x, &table, w, Ghost(sv), Ghost(ps));
            word_keys(&c, &table, w, r0, r1, r2, &mut bk, &mut bc, &mut kl, &mut kh, cw, Ghost(lp), Ghost(lo), Ghost(sv), Ghost(ps));
            w = w + 1;
        }
        PartOut { bk, bc, kl, kh }
    }
}

// ------------------------------------------------------------------------------------------------ the pass

/// Start of part `k` when `n` items are split into `w` parts: `k * (n / w) + min(k, n % w)`.
pub open spec fn split_at(n: int, w: int, k: int) -> int {
    k * (n / w) + if k < n % w { k } else { n % w }
}

/// The part boundaries are non-decreasing and end at `n`.
pub proof fn lemma_split(n: int, w: int, k: int)
    requires 0 <= n, 1 <= w, 0 <= k < w,
    ensures
        split_at(n, w, k + 1) == split_at(n, w, k) + n / w + if k < n % w { 1int } else { 0int },
        0 <= split_at(n, w, k) <= split_at(n, w, k + 1) <= n,
        split_at(n, w, 0) == 0,
        split_at(n, w, w) == n,
{
    let (q, r) = (n / w, n % w);
    assert(n == w * q + r && 0 <= r < w && 0 <= q) by (nonlinear_arith) requires q == n / w, r == n % w, 0 <= n, 1 <= w;
    assert((k + 1) * q == k * q + q) by (nonlinear_arith);
    assert(w * q == q * w) by (nonlinear_arith);
    assert(0 <= k * q) by (nonlinear_arith) requires 0 <= k, 0 <= q;
    assert((k + 1) * q <= w * q) by (nonlinear_arith) requires k + 1 <= w, 0 <= q;
    assert(0 * q == 0);
}

/// The outputs of the part pass: one set of buckets per task, task `t` covering the words
/// `split_at(nw, nt, t) .. split_at(nw, nt, t + 1)` of the `nw = nwords(np)` words.
pub open spec fn ptasks_ok(outs: Seq<PartOut>, nt: int, lp: u64, sv: StoresView, ps: Seq<Literal>) -> bool {
    let nw = nwords(n_p(sv) as int);
    &&& 1 <= nt
    &&& outs.len() == nt
    &&& forall|t: int| 0 <= t < nt ==> pout_ok(#[trigger] outs[t], lp, sv, ps, split_at(nw, nt, t), split_at(nw, nt, t + 1))
}

/// Part tasks per worker (even word ranges, taken by the workers as they become free).
pub const PART_TASKS_PER_WORKER: usize = 4;

/// The fewest words of a part task (16384 rows).
pub const MIN_PART_WORDS: usize = 256;

/// The part pass: the keys and branch codes of the part rows satisfying some branch, one list per task.
pub fn part_pass(pc: PartCols, x: Bind, workers: usize, lp: u64, dispatch: &mut Dispatch, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Result<(Vec<PartOut>, usize), WorkerFailure>)
    requires part_cols_ok(pc, sv), model_ok(sv), bind_ok(x, ps), 1 <= workers <= MAX_WORKERS, lp <= 6,
    ensures r matches Ok((outs, nt)) ==> ptasks_ok(outs@, nt as int, lp, sv, ps),
{
    let nw = pc.np / 64 + if pc.np % 64 != 0 { 1 } else { 0 };
    // several tasks per worker, so that a slower worker (a busy core, remote memory) takes fewer of them
    let mut nt = if workers == 1 { 1 } else { workers * PART_TASKS_PER_WORKER };
    if nw / MIN_PART_WORDS < nt {
        nt = nw / MIN_PART_WORDS;
    }
    if nt == 0 {
        nt = 1;
    }
    let q = nw / nt;
    let rm = nw % nt;
    let mut tasks: Vec<PartTask> = Vec::new();
    let mut w_lo: usize = 0;
    let mut k: usize = 0;
    while k < nt
        invariant
            part_cols_ok(pc, sv), model_ok(sv), bind_ok(x, ps), 1 <= nt, k <= nt,
            nw == nwords(pc.np as int), q == nw / nt, rm == nw % nt,
            lp <= 6,
            tasks@.len() == k,
            w_lo == split_at(nw as int, nt as int, k as int),
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre()
                && tasks@[t].sv@ == sv && tasks@[t].ps@ == ps && tasks@[t].lp == lp
                && tasks@[t].w_lo == split_at(nw as int, nt as int, t)
                && tasks@[t].w_hi == split_at(nw as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nw as int, nt as int, k as int); }
        let w_hi = w_lo + q + if k < rm { 1 } else { 0 };
        assert(64 * w_hi <= pc.np + 63);
        let task = PartTask { cols: pc, bind: x, w_lo, w_hi, lp, sv: Ghost(sv), ps: Ghost(ps) };
        tasks.push(task);
        w_lo = w_hi;
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    proof {
        assert forall|u: int| 0 <= u < nt implies pout_ok(#[trigger] outs@[u], lp, sv, ps,
            split_at(nw as int, nt as int, u), split_at(nw as int, nt as int, u + 1)) by {
            assert(tasks0[u].post(outs@[u]));
        }
    }
    Ok((outs, nt))
}

} // verus!
