//! Build keys of hash join steps in the probe side's key space. Integer key columns are their own keys. Two
//! dictionary-code columns (sorted dictionaries, one per stored column) have different code spaces: the build
//! side's codes are translated once per step into the probe side's codes by one linear merge of the two sorted
//! dictionaries (`dk_map`); a build text absent from the probe dictionary, and NULL, become -1, a key no probe row
//! holds (probe codes are `0 ..= entry count`), so NULL never matches. Probe rows then hash and compare their stored
//! codes unchanged.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::text::lex_cmp;
use crate::agent::joins::from_block::{
    KCol, kc_dk, kc_offs, kc_bytes, bkey_rel, kc_val, kc_dict, kc_count, kc_range, kc_n32, fam_val, kc_compat, kcol_len,
    kcol_at, kc_is_int, kc_int, kcol_get, lemma_bkey_int, kc_is_dk
};
use crate::agent::storage_access::base_tables::{dk_entry, dk_dict_wf, lemma_dk_order, lemma_dk_sorted_lt};
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};

verus! {

proof fn lemma_lt_chain(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires lex_cmp(a, b) <= 0, lex_cmp(b, c) <= 0, lex_cmp(a, b) < 0 || lex_cmp(b, c) < 0,
    ensures lex_cmp(a, c) < 0,
{
    crate::bridge::order::lemma_lex_cmp_trans(a, b, c);
    crate::bridge::equality::lemma_lex_cmp_zero(a, c);
    crate::bridge::equality::lemma_lex_cmp_zero(a, b);
    crate::bridge::equality::lemma_lex_cmp_zero(b, c);
    crate::bridge::order::lemma_lex_cmp_antisym(a, b);
    crate::bridge::order::lemma_lex_cmp_antisym(b, c);
}

fn kc_dict_of(c: &KCol) -> (r: (&'static [u64], &'static [u8]))
    requires kc_dk(*c),
    ensures r.0@ == kc_offs(*c), r.1@ == kc_bytes(*c),
{
    match c {
        KCol::D8(_, o, b) => (*o, *b),
        KCol::D16(_, o, b) => (*o, *b),
        KCol::D32(_, o, b) => (*o, *b),
        KCol::I32(_) => vstd::pervasive::unreached(),
        KCol::I64(_) => vstd::pervasive::unreached(),
        KCol::N32(..) => vstd::pervasive::unreached(),
    }
}

/// Map entry `v` of build code `y` (opaque: revealed with `reveal(map_ok)`).
#[verifier::opaque]
pub open spec fn map_ok(pc: KCol, bc: KCol, y: int, v: i64) -> bool {
    bkey_rel(pc, false, kc_val(bc, false, y as i64), v)
}

proof fn lemma_found(pc: KCol, x: int, t: Seq<u8>)
    requires
        kc_dk(pc),
        kc_dict(pc),
        0 <= x < kc_count(pc),
        dk_entry(kc_offs(pc), kc_bytes(pc), x) == t,
    ensures
        bkey_rel(pc, false, Val::Text(t), x as i64),
{
    assert forall|x2: i64| kc_range(pc, x2) implies ((#[trigger] kc_val(pc, false, x2) == Val::Text(t)
        && !(Val::Text(t) is Null)) == (x2 == x as i64)) by {
        if 0 <= x2 < kc_count(pc) {
            lemma_dk_order(kc_offs(pc), kc_bytes(pc), x2 as int, x);
        }
    }
}

/// No probe entry is the build text `t`: -1 (held by no probe row) stands for it.
proof fn lemma_absent(pc: KCol, t: Seq<u8>)
    requires
        kc_dk(pc),
        forall|c: int| 0 <= c < kc_count(pc) ==> #[trigger] dk_entry(kc_offs(pc), kc_bytes(pc), c) != t,
    ensures
        bkey_rel(pc, false, Val::Text(t), -1i64),
{
    assert forall|x2: i64| kc_range(pc, x2) implies ((#[trigger] kc_val(pc, false, x2) == Val::Text(t)
        && !(Val::Text(t) is Null)) == (x2 == -1i64)) by {
        if 0 <= x2 < kc_count(pc) {
            assert(dk_entry(kc_offs(pc), kc_bytes(pc), x2 as int) != t);
        }
    }
}

/// NULL matches no probe key.
proof fn lemma_null_key(pc: KCol)
    requires kc_dk(pc),
    ensures bkey_rel(pc, false, Val::Null, -1i64),
{
    assert forall|x2: i64| kc_range(pc, x2) implies ((#[trigger] kc_val(pc, false, x2) == Val::Null
        && !(Val::Null is Null)) == (x2 == -1i64)) by {}
}

proof fn lemma_none_eq(po: Seq<u64>, pb: Seq<u8>, x: int, t: Seq<u8>)
    requires
        dk_dict_wf(po, pb),
        0 <= x <= po.len() - 1,
        forall|c2: int| 0 <= c2 < x ==> lex_cmp(#[trigger] dk_entry(po, pb, c2), t) < 0,
        x < po.len() - 1 ==> lex_cmp(dk_entry(po, pb, x), t) > 0,
    ensures
        forall|c: int| 0 <= c < po.len() - 1 ==> #[trigger] dk_entry(po, pb, c) != t,
{
    assert forall|c2: int| 0 <= c2 < po.len() - 1 implies #[trigger] dk_entry(po, pb, c2) != t by {
        if c2 < x {
            crate::bridge::equality::lemma_lex_cmp_zero(dk_entry(po, pb, c2), t);
        } else {
            crate::bridge::order::lemma_lex_cmp_antisym(dk_entry(po, pb, x), t);
            if c2 > x {
                lemma_dk_sorted_lt(po, pb, x, c2);
                lemma_lt_chain(t, dk_entry(po, pb, x), dk_entry(po, pb, c2));
            }
            crate::bridge::equality::lemma_lex_cmp_zero(t, dk_entry(po, pb, c2));
        }
    }
}

proof fn lemma_next_below(po: Seq<u64>, pb: Seq<u8>, bo: Seq<u64>, bb: Seq<u8>, x: int, y: int)
    requires
        dk_dict_wf(bo, bb),
        0 <= y,
        y + 1 < bo.len() - 1,
        forall|c2: int| 0 <= c2 < x ==> lex_cmp(#[trigger] dk_entry(po, pb, c2), dk_entry(bo, bb, y)) < 0,
    ensures
        forall|c2: int| 0 <= c2 < x ==> lex_cmp(#[trigger] dk_entry(po, pb, c2), dk_entry(bo, bb, y + 1)) < 0,
{
    lemma_dk_sorted_lt(bo, bb, y, y + 1);
    assert forall|c2: int| 0 <= c2 < x implies lex_cmp(#[trigger] dk_entry(po, pb, c2), dk_entry(bo, bb, y + 1)) < 0 by {
        lemma_lt_chain(dk_entry(po, pb, c2), dk_entry(bo, bb, y), dk_entry(bo, bb, y + 1));
    }
}

/// The dictionary of a code column with its byte count (slice lengths are not read inside worker tasks).
#[derive(Clone, Copy)]
pub struct DictRef {
    pub offs: &'static [u64],
    pub bytes: &'static [u8],
    pub blen: usize,
    pub cnt: usize,
}

pub open spec fn dref_ok(d: DictRef, c: KCol) -> bool {
    &&& kc_dk(c)
    &&& kc_dict(c)
    &&& d.offs@ == kc_offs(c)
    &&& d.bytes@ == kc_bytes(c)
    &&& d.blen == d.bytes@.len()
    &&& d.cnt as int == kc_count(c)
}

fn dict_ref(c: &KCol) -> (r: DictRef)
    requires kc_dk(*c), kc_dict(*c),
    ensures dref_ok(r, *c),
{
    let (offs, bytes) = kc_dict_of(c);
    let blen = bytes.len();
    let cnt = offs.len() - 1;
    DictRef { offs, bytes, blen, cnt }
}

pub proof fn lemma_lex_skip(a: Seq<u8>, b: Seq<u8>, n: int)
    requires 0 <= n <= a.len(), n <= b.len(), forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures lex_cmp(a, b) == lex_cmp(a.subrange(n, a.len() as int), b.subrange(n, b.len() as int)),
    decreases n,
{
    if n > 0 {
        assert(a[0] == b[0]);
        assert(lex_cmp(a, b) == lex_cmp(a.drop_first(), b.drop_first()));
        assert forall|k: int| 0 <= k < n - 1 implies a.drop_first()[k] == b.drop_first()[k] by {
            assert(a[k + 1] == b[k + 1]);
        }
        lemma_lex_skip(a.drop_first(), b.drop_first(), n - 1);
        assert(a.drop_first().subrange(n - 1, a.len() - 1) =~= a.subrange(n, a.len() as int));
        assert(b.drop_first().subrange(n - 1, b.len() - 1) =~= b.subrange(n, b.len() as int));
    } else {
        assert(a.subrange(0, a.len() as int) =~= a);
        assert(b.subrange(0, b.len() as int) =~= b);
    }
}

fn cmp_ent(p: &DictRef, x: usize, b: &DictRef, y: usize, Ghost(pc): Ghost<KCol>, Ghost(bc): Ghost<KCol>) -> (r: i8)
    requires
        dref_ok(*p, pc),
        dref_ok(*b, bc),
        x < p.cnt,
        y < b.cnt,
    ensures
        r as int == lex_cmp(dk_entry(p.offs@, p.bytes@, x as int), dk_entry(b.offs@, b.bytes@, y as int)),
    no_unwind
{
    let a0 = p.offs[x] as usize;
    let a1 = p.offs[x + 1] as usize;
    let b0 = b.offs[y] as usize;
    let b1 = b.offs[y + 1] as usize;
    let ghost ea = dk_entry(p.offs@, p.bytes@, x as int);
    let ghost eb = dk_entry(b.offs@, b.bytes@, y as int);
    let na = a1 - a0;
    let nb = b1 - b0;
    proof {
        assert(ea.len() == na && eb.len() == nb);
        assert(ea.subrange(0, na as int) =~= ea);
        assert(eb.subrange(0, nb as int) =~= eb);
    }
    let mut i: usize = 0;
    while na - i >= 8 && nb - i >= 8
        invariant
            dref_ok(*p, pc),
            dref_ok(*b, bc),
            a0 + na == a1, a1 <= p.bytes@.len(),
            b0 + nb == b1, b1 <= b.bytes@.len(),
            ea == p.bytes@.subrange(a0 as int, a1 as int),
            eb == b.bytes@.subrange(b0 as int, b1 as int),
            x < p.cnt,
            y < b.cnt,
            ea == dk_entry(p.offs@, p.bytes@, x as int),
            eb == dk_entry(b.offs@, b.bytes@, y as int),
            i <= na,
            i <= nb,
            lex_cmp(ea.subrange(i as int, na as int), eb.subrange(i as int, nb as int)) == lex_cmp(ea, eb),
        decreases na - i,
    {
        let ia = a0 + i;
        let ib = b0 + i;
        let x0 = p.bytes[ia]; let x1 = p.bytes[ia + 1]; let x2 = p.bytes[ia + 2]; let x3 = p.bytes[ia + 3];
        let x4 = p.bytes[ia + 4]; let x5 = p.bytes[ia + 5]; let x6 = p.bytes[ia + 6]; let x7 = p.bytes[ia + 7];
        let y0 = b.bytes[ib]; let y1 = b.bytes[ib + 1]; let y2 = b.bytes[ib + 2]; let y3 = b.bytes[ib + 3];
        let y4 = b.bytes[ib + 4]; let y5 = b.bytes[ib + 5]; let y6 = b.bytes[ib + 6]; let y7 = b.bytes[ib + 7];
        let wa: u64 = (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
            | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64);
        let wb: u64 = (y0 as u64) | ((y1 as u64) << 8u64) | ((y2 as u64) << 16u64) | ((y3 as u64) << 24u64)
            | ((y4 as u64) << 32u64) | ((y5 as u64) << 40u64) | ((y6 as u64) << 48u64) | ((y7 as u64) << 56u64);
        if wa != wb {
            break;
        }
        proof {
            assert(x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 && x4 == y4 && x5 == y5 && x6 == y6 && x7 == y7) by (bit_vector)
                requires
                    wa == (x0 as u64) | ((x1 as u64) << 8u64) | ((x2 as u64) << 16u64) | ((x3 as u64) << 24u64)
                        | ((x4 as u64) << 32u64) | ((x5 as u64) << 40u64) | ((x6 as u64) << 48u64) | ((x7 as u64) << 56u64),
                    wb == (y0 as u64) | ((y1 as u64) << 8u64) | ((y2 as u64) << 16u64) | ((y3 as u64) << 24u64)
                        | ((y4 as u64) << 32u64) | ((y5 as u64) << 40u64) | ((y6 as u64) << 48u64) | ((y7 as u64) << 56u64),
                    wa == wb;
            let sa = ea.subrange(i as int, na as int);
            let sb = eb.subrange(i as int, nb as int);
            assert(sa[0] == x0 && sb[0] == y0);
            assert(sa[1] == x1 && sb[1] == y1);
            assert(sa[2] == x2 && sb[2] == y2);
            assert(sa[3] == x3 && sb[3] == y3);
            assert(sa[4] == x4 && sb[4] == y4);
            assert(sa[5] == x5 && sb[5] == y5);
            assert(sa[6] == x6 && sb[6] == y6);
            assert(sa[7] == x7 && sb[7] == y7);
            lemma_lex_skip(sa, sb, 8);
            assert(sa.subrange(8, sa.len() as int) =~= ea.subrange(i + 8, na as int));
            assert(sb.subrange(8, sb.len() as int) =~= eb.subrange(i + 8, nb as int));
        }
        i = i + 8;
    }
    while i < na && i < nb
        invariant
            dref_ok(*p, pc),
            dref_ok(*b, bc),
            a0 + na == a1, a1 <= p.bytes@.len(),
            b0 + nb == b1, b1 <= b.bytes@.len(),
            ea == p.bytes@.subrange(a0 as int, a1 as int),
            eb == b.bytes@.subrange(b0 as int, b1 as int),
            x < p.cnt,
            y < b.cnt,
            ea == dk_entry(p.offs@, p.bytes@, x as int),
            eb == dk_entry(b.offs@, b.bytes@, y as int),
            i <= na,
            i <= nb,
            lex_cmp(ea.subrange(i as int, na as int), eb.subrange(i as int, nb as int)) == lex_cmp(ea, eb),
        decreases na - i,
    {
        let u = p.bytes[a0 + i];
        let v = b.bytes[b0 + i];
        let ghost sa = ea.subrange(i as int, na as int);
        let ghost sb = eb.subrange(i as int, nb as int);
        assert(sa.len() > 0 && sb.len() > 0);
        assert(sa[0] == u && sb[0] == v);
        if u < v {
            assert(lex_cmp(sa, sb) == -1);
            return -1;
        }
        if u > v {
            assert(lex_cmp(sa, sb) == 1);
            return 1;
        }
        assert(sa.drop_first() =~= ea.subrange(i + 1, na as int));
        assert(sb.drop_first() =~= eb.subrange(i + 1, nb as int));
        i = i + 1;
    }
    let ghost sa = ea.subrange(i as int, na as int);
    let ghost sb = eb.subrange(i as int, nb as int);
    if i == na {
        if i == nb {
            assert(sa.len() == 0 && sb.len() == 0);
            0
        } else {
            assert(sa.len() == 0 && sb.len() > 0);
            -1
        }
    } else {
        assert(sa.len() > 0 && sb.len() == 0);
        1
    }
}

/// The first probe entry at or after `x0` that is not below build entry `y` (all entries before `x0` are below it),
/// and its comparison with that entry (when one remains; `no_unwind`).
fn advance(p: &DictRef, x0: usize, b: &DictRef, y: usize, Ghost(pc): Ghost<KCol>, Ghost(bc): Ghost<KCol>) -> (r: (usize, i8))
    requires
        dref_ok(*p, pc),
        dref_ok(*b, bc),
        x0 <= p.cnt,
        y < b.cnt,
        forall|c2: int| 0 <= c2 < x0 ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c2), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
    ensures
        x0 <= r.0 <= p.cnt,
        r.0 < p.cnt ==> r.1 as int == lex_cmp(dk_entry(p.offs@, p.bytes@, r.0 as int), dk_entry(b.offs@, b.bytes@, y as int)) && r.1 >= 0,
        forall|c2: int| 0 <= c2 < r.0 ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c2), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
    no_unwind
{
    let np = p.cnt;
    let mut x = x0;
    let mut c: i8 = 1;
    if x < np {
        c = cmp_ent(p, x, b, y, Ghost(pc), Ghost(bc));
    }
    while x < np && c < 0
        invariant
            dref_ok(*p, pc),
            dref_ok(*b, bc),
            np == p.cnt,
            y < b.cnt,
            x0 <= x <= np,
            x < np ==> c as int == lex_cmp(dk_entry(p.offs@, p.bytes@, x as int), dk_entry(b.offs@, b.bytes@, y as int)),
            forall|c2: int| 0 <= c2 < x ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c2), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
        decreases np - x,
    {
        x = x + 1;
        if x < np {
            c = cmp_ent(p, x, b, y, Ghost(pc), Ghost(bc));
        }
    }
    (x, c)
}

/// The map entries of build codes `ylo .. yhi` (`out[y - ylo]`), merging from probe entry `xlo` (every probe entry
/// before it is below build entry `ylo`; `no_unwind`).
fn map_range(p: &DictRef, b: &DictRef, ylo: usize, yhi: usize, xlo: usize, out: &mut Vec<i64>,
    Ghost(pc): Ghost<KCol>, Ghost(bc): Ghost<KCol>)
    requires
        dref_ok(*p, pc),
        dref_ok(*b, bc),
        ylo <= yhi <= b.cnt,
        xlo <= p.cnt,
        old(out)@.len() == yhi - ylo,
        ylo < yhi ==> forall|c: int| 0 <= c < xlo ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c), dk_entry(b.offs@, b.bytes@, ylo as int)) < 0,
    ensures
        final(out)@.len() == yhi - ylo,
        forall|y: int| ylo <= y < yhi ==> #[trigger] map_ok(pc, bc, y, final(out)@[y - ylo]),
    no_unwind
{
    let np = p.cnt;
    let mut x: usize = xlo;
    let mut y: usize = ylo;
    while y < yhi
        invariant
            dref_ok(*p, pc),
            dref_ok(*b, bc),
            np == p.cnt,
            ylo <= y <= yhi,
            yhi <= b.cnt,
            x <= np,
            out@.len() == yhi - ylo,
            y < yhi ==> forall|c: int| 0 <= c < x ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
            forall|y2: int| ylo <= y2 < y ==> #[trigger] map_ok(pc, bc, y2, out@[y2 - ylo]),
        decreases yhi - y,
    {
        let ghost t = dk_entry(b.offs@, b.bytes@, y as int);
        let (x2, c) = advance(p, x, b, y, Ghost(pc), Ghost(bc));
        x = x2;
        let ghost r0 = out@;
        let v: i64 = if x < np && c == 0 { x as i64 } else { -1 };
        proof {
            assert(kc_count(pc) <= 0xffff_ffff);
            if x < np && c == 0 {
                crate::bridge::equality::lemma_lex_cmp_zero(dk_entry(p.offs@, p.bytes@, x as int), t);
                lemma_found(pc, x as int, t);
            } else {
                lemma_none_eq(p.offs@, p.bytes@, x as int, t);
                lemma_absent(pc, t);
            }
            assert(kc_val(bc, false, y as i64) == Val::Text(t));
            reveal(map_ok);
            assert(map_ok(pc, bc, y as int, v));
        }
        out[y - ylo] = v;
        proof {
            assert forall|y2: int| ylo <= y2 < y + 1 implies #[trigger] map_ok(pc, bc, y2, out@[y2 - ylo]) by {
                if y2 < y { assert(out@[y2 - ylo] == r0[y2 - ylo]); }
            }
            if y + 1 < yhi {
                lemma_next_below(p.offs@, p.bytes@, b.offs@, b.bytes@, x as int, y as int);
            }
        }
        y = y + 1;
    }
}

/// The first probe entry not below build entry `y` (binary search; every probe entry before it is below).
fn lower_bound(p: &DictRef, b: &DictRef, y: usize, Ghost(pc): Ghost<KCol>, Ghost(bc): Ghost<KCol>) -> (x: usize)
    requires
        dref_ok(*p, pc),
        dref_ok(*b, bc),
        y < b.cnt,
    ensures
        x <= p.cnt,
        forall|c: int| 0 <= c < x ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
{
    let mut lo: usize = 0;
    let mut hi: usize = p.cnt;
    while lo < hi
        invariant
            dref_ok(*p, pc),
            dref_ok(*b, bc),
            y < b.cnt,
            lo <= hi <= p.cnt,
            forall|c: int| 0 <= c < lo ==> lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c), dk_entry(b.offs@, b.bytes@, y as int)) < 0,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let c = cmp_ent(p, mid, b, y, Ghost(pc), Ghost(bc));
        if c < 0 {
            proof {
                assert forall|c2: int| 0 <= c2 < mid + 1 implies lex_cmp(#[trigger] dk_entry(p.offs@, p.bytes@, c2), dk_entry(b.offs@, b.bytes@, y as int)) < 0 by {
                    if c2 < mid {
                        lemma_dk_sorted_lt(p.offs@, p.bytes@, c2, mid as int);
                        lemma_lt_chain(dk_entry(p.offs@, p.bytes@, c2), dk_entry(p.offs@, p.bytes@, mid as int), dk_entry(b.offs@, b.bytes@, y as int));
                    }
                }
            }
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// One range of build codes of `dk_map`.
pub struct MapTask {
    pub p: DictRef,
    pub b: DictRef,
    pub ylo: usize,
    pub yhi: usize,
    pub xlo: usize,
    pub out: Vec<i64>,
    pub pc: Ghost<KCol>,
    pub bc: Ghost<KCol>,
}

impl WorkerTask for MapTask {
    type Output = Vec<i64>;

    open spec fn pre(&self) -> bool {
        &&& dref_ok(self.p, self.pc@)
        &&& dref_ok(self.b, self.bc@)
        &&& self.ylo <= self.yhi <= self.b.cnt
        &&& self.xlo <= self.p.cnt
        &&& self.out@.len() == self.yhi - self.ylo
        &&& self.ylo < self.yhi ==> forall|c: int| 0 <= c < self.xlo ==> lex_cmp(#[trigger] dk_entry(self.p.offs@, self.p.bytes@, c), dk_entry(self.b.offs@, self.b.bytes@, self.ylo as int)) < 0
    }

    open spec fn post(&self, o: Vec<i64>) -> bool {
        &&& o@.len() == self.yhi - self.ylo
        &&& forall|y: int| self.ylo <= y < self.yhi ==> #[trigger] map_ok(self.pc@, self.bc@, y, o@[y - self.ylo])
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.ylo as u64, self.yhi as u64)
    }

    fn run(self) -> (o: Vec<i64>) {
        let MapTask { p, b, ylo, yhi, xlo, out, pc, bc } = self;
        let mut out = out;
        map_range(&p, &b, ylo, yhi, xlo, &mut out, pc, bc);
        out
    }
}

/// Build entries from which the dictionary merge runs on worker tasks.
pub const MAP_PAR: usize = 0x8000;

/// The translation of every code of build column `bc` (entries and the NULL code) into the key space of probe
/// column `pc`, both code columns: a merge of the sorted dictionaries, in ranges of build entries on worker tasks
/// when the build dictionary is big (each range starts at the binary-searched first probe entry not below it).
pub fn dk_map(pc: &KCol, bc: &KCol, workers: usize, dispatch: &mut Dispatch) -> (r: Vec<i64>)
    requires
        kc_dk(*pc),
        kc_dk(*bc),
        kc_dict(*pc),
        kc_dict(*bc),
        1 <= workers <= MAX_WORKERS,
    ensures
        r@.len() == kc_count(*bc) + 1,
        forall|y: int| 0 <= y <= kc_count(*bc) ==> #[trigger] bkey_rel(*pc, false, kc_val(*bc, false, y as i64), r@[y]),
{
    let p = dict_ref(pc);
    let b = dict_ref(bc);
    let nb = b.cnt;
    let mut r: Vec<i64> = Vec::with_capacity(nb + 1);
    let mut done = false;
    if workers >= 2 && nb >= MAP_PAR {
        let seg: usize = nb / workers + 1;
        let mut tasks: Vec<MapTask> = Vec::new();
        let mut lo: usize = 0;
        while lo < nb && tasks.len() < workers
            invariant
                dref_ok(p, *pc),
                dref_ok(b, *bc),
                nb == b.cnt,
                1 <= workers <= MAX_WORKERS,
                seg >= 1,
                lo <= nb,
                tasks@.len() <= workers,
                tasks@.len() == 0 ==> lo == 0,
                forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre() && tasks@[t].pc@ == *pc && tasks@[t].bc@ == *bc
                    && tasks@[t].ylo < tasks@[t].yhi
                    && (t == 0 ==> tasks@[t].ylo == 0)
                    && (t + 1 < tasks@.len() ==> tasks@[t].yhi == tasks@[t + 1].ylo)
                    && (t + 1 == tasks@.len() ==> tasks@[t].yhi == lo),
            decreases nb - lo,
        {
            let hi: usize = if nb - lo < seg { nb } else { lo + seg };
            let xlo = lower_bound(&p, &b, lo, Ghost(*pc), Ghost(*bc));
            let out: Vec<i64> = crate::agent::support::zeroed_buffers::zv_i64(hi - lo);
            let ghost t0 = tasks@;
            tasks.push(MapTask { p, b, ylo: lo, yhi: hi, xlo, out, pc: Ghost(*pc), bc: Ghost(*bc) });
            proof {
                assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() && tasks@[t].pc@ == *pc && tasks@[t].bc@ == *bc
                    && tasks@[t].ylo < tasks@[t].yhi
                    && (t == 0 ==> tasks@[t].ylo == 0)
                    && (t + 1 < tasks@.len() ==> tasks@[t].yhi == tasks@[t + 1].ylo)
                    && (t + 1 == tasks@.len() ==> tasks@[t].yhi == hi) by {
                    if t < t0.len() { assert(tasks@[t] == t0[t]); }
                    if t + 1 < tasks@.len() && t + 1 == t0.len() { assert(tasks@[t] == t0[t]); }
                }
            }
            lo = hi;
        }
        if lo == nb {
            let ghost ts = tasks@;
            let nt = tasks.len();
            match fork_join(dispatch, tasks) {
                Ok(outs) => {
                    let ghost ov = outs@;
                    let mut outs = outs;
                    let mut t: usize = 0;
                    while t < nt
                        invariant
                            nt == ts.len(),
                            ov.len() == nt,
                            outs@.len() == nt,
                            t <= nt,
                            forall|t2: int| t <= t2 < nt ==> outs@[t2] == ov[t2],
                            forall|t2: int| 0 <= t2 < nt ==> (#[trigger] ts[t2]).post(ov[t2]) && ts[t2].pc@ == *pc && ts[t2].bc@ == *bc
                                && ts[t2].ylo < ts[t2].yhi
                                && (t2 == 0 ==> ts[t2].ylo == 0)
                                && (t2 + 1 < nt ==> ts[t2].yhi == ts[t2 + 1].ylo)
                                && (t2 + 1 == nt ==> ts[t2].yhi == nb),
                            t < nt ==> r@.len() == ts[t as int].ylo,
                            t == nt ==> r@.len() == nb,
                            forall|y: int| 0 <= y < r@.len() ==> #[trigger] map_ok(*pc, *bc, y, r@[y]),
                        decreases nt - t,
                    {
                        let mut o: Vec<i64> = Vec::new();
                        outs.set_and_swap(t, &mut o);
                        let ghost r0 = r@;
                        proof {
                            assert(o == ov[t as int]);
                            assert(ts[t as int].post(ov[t as int]));
                        }
                        r.append(&mut o);
                        proof {
                            let tk = ts[t as int];
                            assert forall|y: int| 0 <= y < r@.len() implies #[trigger] map_ok(*pc, *bc, y, r@[y]) by {
                                if y >= r0.len() {
                                    assert(r@[y] == ov[t as int]@[y - tk.ylo]);
                                }
                            }
                            assert forall|t2: int| t + 1 <= t2 < nt implies outs@[t2] == ov[t2] by {}
                        }
                        t = t + 1;
                    }
                    done = true;
                },
                Err(_) => {},
            }
        }
    }
    if !done {
        let mut out: Vec<i64> = vec![0i64; nb];
        map_range(&p, &b, 0, nb, 0, &mut out, Ghost(*pc), Ghost(*bc));
        proof {
            assert forall|y: int| 0 <= y < nb implies #[trigger] map_ok(*pc, *bc, y, out@[y]) by {
                assert(map_ok(*pc, *bc, y, out@[y - 0]));
                assert(y - 0 == y);
            }
        }
        r = out;
    }
    proof {
        assert(r@.len() == nb);
        assert(forall|y: int| 0 <= y < nb ==> #[trigger] map_ok(*pc, *bc, y, r@[y]));
    }
    let ghost r0 = r@;
    r.push(-1);
    proof {
        lemma_null_key(*pc);
        assert(kc_val(*bc, false, nb as i64) == Val::Null);
        reveal(map_ok);
        assert forall|y2: int| 0 <= y2 <= kc_count(*bc) implies #[trigger] bkey_rel(*pc, false, kc_val(*bc, false, y2 as i64), r@[y2]) by {
            if y2 < nb {
                assert(map_ok(*pc, *bc, y2, r0[y2]));
                assert(r@[y2] == r0[y2]);
            }
        }
    }
    r
}

pub open spec fn map_all(pc: KCol, bc: KCol, m: Seq<i64>) -> bool {
    &&& m.len() == kc_count(bc) + 1
    &&& forall|y: int| 0 <= y <= kc_count(bc) ==> #[trigger] bkey_rel(pc, false, kc_val(bc, false, y as i64), m[y])
}

/// The tasks `s .. e` of `ts` cover the build entries `0 .. n` of the translation of `bc` into `pc`, in order.
pub open spec fn mt_seg(ts: Seq<MapTask>, s: int, e: int, pc: KCol, bc: KCol, n: int) -> bool {
    &&& 0 <= s <= e <= ts.len()
    &&& (s == e ==> n == 0)
    &&& forall|t: int| s <= t < e ==> (#[trigger] ts[t]).pre() && ts[t].pc@ == pc && ts[t].bc@ == bc
        && ts[t].ylo < ts[t].yhi
        && (t == s ==> ts[t].ylo == 0)
        && (t + 1 < e ==> ts[t].yhi == ts[t + 1].ylo)
        && (t + 1 == e ==> ts[t].yhi == n)
}

/// Appends the merge tasks of the translation of `bc` into `pc` (ranges of `seg` build entries) while fewer than
/// `cap` tasks are listed; `true` when they cover every build entry.
fn push_map_tasks(pc: &KCol, bc: &KCol, seg: usize, cap: usize, tasks: &mut Vec<MapTask>) -> (ok: bool)
    requires kc_dk(*pc), kc_dk(*bc), kc_dict(*pc), kc_dict(*bc), seg >= 1,
    ensures
        final(tasks)@.len() >= old(tasks)@.len(),
        old(tasks)@.len() <= cap ==> final(tasks)@.len() <= cap,
        final(tasks)@.subrange(0, old(tasks)@.len() as int) == old(tasks)@,
        forall|t: int| 0 <= t < final(tasks)@.len() ==> (#[trigger] final(tasks)@[t]).pre() || t < old(tasks)@.len(),
        ok ==> mt_seg(final(tasks)@, old(tasks)@.len() as int, final(tasks)@.len() as int, *pc, *bc, kc_count(*bc)),
{
    let p = dict_ref(pc);
    let b = dict_ref(bc);
    let nb = b.cnt;
    let ghost t0 = tasks@;
    let s = tasks.len();
    let mut lo: usize = 0;
    while lo < nb && tasks.len() < cap
        invariant
            dref_ok(p, *pc),
            dref_ok(b, *bc),
            nb == b.cnt,
            seg >= 1,
            lo <= nb,
            s == t0.len(),
            tasks@.len() >= s,
            s <= cap ==> tasks@.len() <= cap,
            tasks@.subrange(0, s as int) == t0,
            tasks@.len() == s ==> lo == 0,
            forall|t: int| s <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre() && tasks@[t].pc@ == *pc && tasks@[t].bc@ == *bc
                && tasks@[t].ylo < tasks@[t].yhi
                && (t == s ==> tasks@[t].ylo == 0)
                && (t + 1 < tasks@.len() ==> tasks@[t].yhi == tasks@[t + 1].ylo)
                && (t + 1 == tasks@.len() ==> tasks@[t].yhi == lo),
        decreases nb - lo,
    {
        let hi: usize = if nb - lo < seg { nb } else { lo + seg };
        let xlo = lower_bound(&p, &b, lo, Ghost(*pc), Ghost(*bc));
        let out: Vec<i64> = crate::agent::support::zeroed_buffers::zv_i64(hi - lo);
        let ghost tv = tasks@;
        tasks.push(MapTask { p, b, ylo: lo, yhi: hi, xlo, out, pc: Ghost(*pc), bc: Ghost(*bc) });
        proof {
            assert forall|t: int| s <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() && tasks@[t].pc@ == *pc && tasks@[t].bc@ == *bc
                && tasks@[t].ylo < tasks@[t].yhi
                && (t == s ==> tasks@[t].ylo == 0)
                && (t + 1 < tasks@.len() ==> tasks@[t].yhi == tasks@[t + 1].ylo)
                && (t + 1 == tasks@.len() ==> tasks@[t].yhi == hi) by {
                if t < tv.len() { assert(tasks@[t] == tv[t]); }
                if t + 1 < tasks@.len() && t + 1 == tv.len() { assert(tasks@[t] == tv[t]); }
            }
            assert(tasks@.subrange(0, s as int) =~= tv.subrange(0, s as int));
        }
        lo = hi;
    }
    proof {
        assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() || t < t0.len() by {}
    }
    lo == nb
}

/// The translation of the tasks `s .. e` of `ts` (outputs `outs`, taken out of it), with the NULL code's key.
fn collect_map(pc: &KCol, bc: &KCol, outs: &mut Vec<Vec<i64>>, s: usize, e: usize, Ghost(ts): Ghost<Seq<MapTask>>,
    Ghost(ov): Ghost<Seq<Vec<i64>>>) -> (r: Vec<i64>)
    requires
        kc_dk(*pc), kc_dk(*bc),
        ov.len() == ts.len(),
        old(outs)@.len() == ts.len(),
        forall|t: int| s <= t < e ==> old(outs)@[t] == ov[t],
        forall|t: int| s <= t < e ==> (#[trigger] ts[t]).post(ov[t]),
        mt_seg(ts, s as int, e as int, *pc, *bc, kc_count(*bc)),
    ensures
        final(outs)@.len() == old(outs)@.len(),
        forall|t: int| 0 <= t < old(outs)@.len() && !(s <= t < e) ==> final(outs)@[t] == old(outs)@[t],
        map_all(*pc, *bc, r@),
{
    let ghost nb = kc_count(*bc);
    let mut r: Vec<i64> = Vec::new();
    let mut t: usize = s;
    let ghost o0 = outs@;
    while t < e
        invariant
            kc_dk(*pc), kc_dk(*bc), nb == kc_count(*bc),
            ov.len() == ts.len(),
            o0.len() == ts.len(),
            outs@.len() == ts.len(),
            s <= t <= e,
            mt_seg(ts, s as int, e as int, *pc, *bc, nb),
            forall|t2: int| t <= t2 < e ==> outs@[t2] == ov[t2],
            forall|t2: int| s <= t2 < e ==> (#[trigger] ts[t2]).post(ov[t2]),
            forall|t2: int| 0 <= t2 < o0.len() && !(s <= t2 < e) ==> outs@[t2] == o0[t2],
            t < e ==> r@.len() == ts[t as int].ylo,
            t == e ==> r@.len() == nb,
            forall|y: int| 0 <= y < r@.len() ==> #[trigger] map_ok(*pc, *bc, y, r@[y]),
        decreases e - t,
    {
        let mut o: Vec<i64> = Vec::new();
        outs.set_and_swap(t, &mut o);
        let ghost r0 = r@;
        proof {
            assert(o == ov[t as int]);
            assert(ts[t as int].post(ov[t as int]));
        }
        r.append(&mut o);
        proof {
            let tk = ts[t as int];
            assert forall|y: int| 0 <= y < r@.len() implies #[trigger] map_ok(*pc, *bc, y, r@[y]) by {
                if y >= r0.len() {
                    assert(r@[y] == ov[t as int]@[y - tk.ylo]);
                }
            }
        }
        t = t + 1;
    }
    let ghost r1 = r@;
    r.push(-1);
    proof {
        lemma_null_key(*pc);
        assert(kc_val(*bc, false, nb as i64) == Val::Null);
        reveal(map_ok);
        assert forall|y2: int| 0 <= y2 <= kc_count(*bc) implies #[trigger] bkey_rel(*pc, false, kc_val(*bc, false, y2 as i64), r@[y2]) by {
            if y2 < nb {
                assert(map_ok(*pc, *bc, y2, r1[y2]));
                assert(r@[y2] == r1[y2]);
            }
        }
    }
    r
}

/// The task segments of the first `k` keys: monotone bounds `sv`, each wanted key's tasks covering its entries.
pub open spec fn segs_ok(ts: Seq<MapTask>, sv: Seq<usize>, k: int, want: Seq<bool>, ps: Seq<KCol>, bs: Seq<KCol>) -> bool {
    &&& sv.len() == k + 1
    &&& sv[k] <= ts.len()
    &&& forall|k2: int| 0 <= k2 < k ==> #[trigger] sv[k2] <= sv[k2 + 1]
    &&& forall|k2: int| 0 <= k2 < k && #[trigger] want[k2] ==> mt_seg(ts, sv[k2] as int, sv[k2 + 1] as int, ps[k2], bs[k2], kc_count(bs[k2]))
}

proof fn lemma_mt_prefix(tv: Seq<MapTask>, ts: Seq<MapTask>, s: int, e: int, pc: KCol, bc: KCol, n: int)
    requires mt_seg(tv, s, e, pc, bc, n), tv.len() <= ts.len(), ts.subrange(0, tv.len() as int) == tv,
    ensures mt_seg(ts, s, e, pc, bc, n),
{
    assert forall|t: int| s <= t < e implies ts[t] == tv[t] by {
        assert(ts.subrange(0, tv.len() as int)[t] == ts[t]);
    }
    assert forall|t: int| s <= t < e implies (#[trigger] ts[t]).pre() && ts[t].pc@ == pc && ts[t].bc@ == bc
        && ts[t].ylo < ts[t].yhi
        && (t == s ==> ts[t].ylo == 0)
        && (t + 1 < e ==> ts[t].yhi == ts[t + 1].ylo)
        && (t + 1 == e ==> ts[t].yhi == n) by {
        assert(ts[t] == tv[t]);
        if t + 1 < e { assert(ts[t + 1] == tv[t + 1]); }
    }
}

proof fn lemma_segs_push(tv: Seq<MapTask>, ts: Seq<MapTask>, sv: Seq<usize>, k: int, want: Seq<bool>, ps: Seq<KCol>, bs: Seq<KCol>)
    requires
        0 <= k < want.len(), ps.len() == want.len(), bs.len() == want.len(),
        segs_ok(tv, sv, k, want, ps, bs),
        sv[k] == tv.len(),
        tv.len() <= ts.len(),
        ts.subrange(0, tv.len() as int) == tv,
        ts.len() <= usize::MAX,
        want[k] ==> mt_seg(ts, tv.len() as int, ts.len() as int, ps[k], bs[k], kc_count(bs[k])),
        !want[k] ==> ts.len() == tv.len(),
    ensures
        segs_ok(ts, sv.push(ts.len() as usize), k + 1, want, ps, bs),
{
    let s2 = sv.push(ts.len() as usize);
    assert forall|k2: int| 0 <= k2 < k + 1 implies #[trigger] s2[k2] <= s2[k2 + 1] by {
        if k2 < k { assert(s2[k2] == sv[k2] && s2[k2 + 1] == sv[k2 + 1]); }
    }
    assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] want[k2] implies mt_seg(ts, s2[k2] as int, s2[k2 + 1] as int, ps[k2], bs[k2], kc_count(bs[k2])) by {
        if k2 < k {
            assert(s2[k2] == sv[k2] && s2[k2 + 1] == sv[k2 + 1]);
            assert(mt_seg(tv, sv[k2] as int, sv[k2 + 1] as int, ps[k2], bs[k2], kc_count(bs[k2])));
            lemma_mt_prefix(tv, ts, sv[k2] as int, sv[k2 + 1] as int, ps[k2], bs[k2], kc_count(bs[k2]));
        }
    }
}

/// The translations (`dk_map`) of the code columns `bs[k]` into `ps[k]` for every wanted `k`, the dictionary merges
/// of every key in ONE round of worker tasks (ranges of about `1 / workers` of all their build entries); an empty
/// vector for the other keys. Small totals, one worker or a failed round take `dk_map` per key.
pub fn dk_maps(ps: &Vec<KCol>, bs: &Vec<KCol>, want: &Vec<bool>, workers: usize, dispatch: &mut Dispatch) -> (r: Vec<Vec<i64>>)
    requires
        ps@.len() == want@.len(),
        bs@.len() == want@.len(),
        1 <= workers <= MAX_WORKERS,
        forall|k: int| 0 <= k < want@.len() && #[trigger] want@[k] ==> kc_dk(ps@[k]) && kc_dk(bs@[k]) && kc_dict(ps@[k]) && kc_dict(bs@[k]),
    ensures
        r@.len() == want@.len(),
        forall|k: int| 0 <= k < want@.len() && #[trigger] want@[k] ==> map_all(ps@[k], bs@[k], r@[k]@),
{
    let n = want.len();
    let mut tot: usize = 0;
    let mut nw: usize = 0;
    let mut k: usize = 0;
    while k < n
        invariant n == want@.len(), bs@.len() == n, k <= n, nw <= k,
            forall|k2: int| 0 <= k2 < n && #[trigger] want@[k2] ==> kc_dk(ps@[k2]) && kc_dk(bs@[k2]) && kc_dict(ps@[k2]) && kc_dict(bs@[k2]),
        decreases n - k,
    {
        if want[k] {
            let b = dict_ref(&bs[k]);
            tot = tot.saturating_add(b.cnt);
            nw = nw + 1;
        }
        k = k + 1;
    }
    if workers >= 2 && nw < workers - 1 && nw >= 2 && tot >= MAP_PAR {
        // At most `tot / seg + nw` tasks: fewer than `workers`.
        let d: usize = workers - nw;
        let q: usize = tot / d;
        proof { assert(q <= tot) by (nonlinear_arith) requires d >= 1, q == tot / d; }
        let seg: usize = if q < tot { q + 1 } else { tot };
        let mut tasks: Vec<MapTask> = Vec::new();
        let mut starts: Vec<usize> = Vec::new();
        starts.push(0);
        let mut ok = true;
        k = 0;
        while k < n && ok
            invariant
                n == want@.len(), ps@.len() == n, bs@.len() == n, k <= n, seg >= 1,
                forall|k2: int| 0 <= k2 < n && #[trigger] want@[k2] ==> kc_dk(ps@[k2]) && kc_dk(bs@[k2]) && kc_dict(ps@[k2]) && kc_dict(bs@[k2]),
                forall|t: int| 0 <= t < tasks@.len() ==> (#[trigger] tasks@[t]).pre(),
                tasks@.len() <= workers,
                workers <= MAX_WORKERS,
                ok ==> starts@.len() == k + 1,
                ok ==> starts@[k as int] == tasks@.len(),
                ok ==> segs_ok(tasks@, starts@, k as int, want@, ps@, bs@),
            decreases n - k,
        {
            if want[k] {
                let ghost tv = tasks@;
                let ghost sv = starts@;
                let done = push_map_tasks(&ps[k], &bs[k], seg, workers, &mut tasks);
                proof {
                    assert forall|t: int| 0 <= t < tasks@.len() implies (#[trigger] tasks@[t]).pre() by {
                        if t < tv.len() { assert(tasks@.subrange(0, tv.len() as int)[t] == tasks@[t]); }
                    }
                }
                if done {
                    starts.push(tasks.len());
                    proof {
                        if ok { lemma_segs_push(tv, tasks@, sv, k as int, want@, ps@, bs@); }
                        assert(ok ==> starts@ == sv.push(tasks@.len() as usize));
                    }
                } else {
                    ok = false;
                }
            } else {
                let ghost sv = starts@;
                starts.push(tasks.len());
                proof {
                    assert(tasks@.subrange(0, tasks@.len() as int) =~= tasks@);
                    if ok { lemma_segs_push(tasks@, tasks@, sv, k as int, want@, ps@, bs@); }
                }
            }
            k = k + 1;
        }
        if ok {
            let ghost ts = tasks@;
            let ghost sv = starts@;
            match fork_join(dispatch, tasks) {
                Ok(outs) => {
                    let ghost ov = outs@;
                    let mut outs = outs;
                    let mut r: Vec<Vec<i64>> = Vec::with_capacity(n);
                    let mut k: usize = 0;
                    while k < n
                        invariant
                            n == want@.len(), ps@.len() == n, bs@.len() == n, k <= n,
                            forall|k2: int| 0 <= k2 < n && #[trigger] want@[k2] ==> kc_dk(ps@[k2]) && kc_dk(bs@[k2]),
                            sv.len() == n + 1,
                            starts@ == sv,
                            segs_ok(ts, sv, n as int, want@, ps@, bs@),
                            ov.len() == ts.len(),
                            outs@.len() == ts.len(),
                            forall|t: int| 0 <= t < ts.len() ==> (#[trigger] ts[t]).post(ov[t]),
                            forall|t: int| sv[k as int] <= t < ts.len() ==> outs@[t] == ov[t],
                            r@.len() == k,
                            forall|k2: int| 0 <= k2 < k && #[trigger] want@[k2] ==> map_all(ps@[k2], bs@[k2], r@[k2]@),
                        decreases n - k,
                    {
                        proof {
                            assert(sv[k as int] <= sv[k + 1]);
                            if want@[k as int] {
                                assert(mt_seg(ts, sv[k as int] as int, sv[k + 1] as int, ps@[k as int], bs@[k as int], kc_count(bs@[k as int])));
                            }
                        }
                        if want[k] {
                            let ghost o0 = outs@;
                            let m = collect_map(&ps[k], &bs[k], &mut outs, starts[k], starts[k + 1], Ghost(ts), Ghost(ov));
                            proof {
                                assert forall|t: int| sv[k + 1] <= t < ts.len() implies outs@[t] == ov[t] by {
                                    assert(o0[t] == ov[t]);
                                }
                            }
                            r.push(m);
                        } else {
                            r.push(Vec::new());
                        }
                        proof {
                            assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] want@[k2] implies map_all(ps@[k2], bs@[k2], r@[k2]@) by {
                                if k2 < k { assert(r@[k2] == r@.subrange(0, k as int)[k2]); }
                            }
                        }
                        k = k + 1;
                    }
                    return r;
                },
                Err(_) => {},
            }
        }
    }
    let mut r: Vec<Vec<i64>> = Vec::with_capacity(n);
    let mut k: usize = 0;
    while k < n
        invariant
            n == want@.len(), ps@.len() == n, bs@.len() == n, k <= n,
            1 <= workers <= MAX_WORKERS,
            forall|k2: int| 0 <= k2 < n && #[trigger] want@[k2] ==> kc_dk(ps@[k2]) && kc_dk(bs@[k2]) && kc_dict(ps@[k2]) && kc_dict(bs@[k2]),
            r@.len() == k,
            forall|k2: int| 0 <= k2 < k && #[trigger] want@[k2] ==> map_all(ps@[k2], bs@[k2], r@[k2]@),
        decreases n - k,
    {
        let ghost r0 = r@;
        if want[k] {
            let m = dk_map(&ps[k], &bs[k], workers, dispatch);
            r.push(m);
        } else {
            r.push(Vec::new());
        }
        proof {
            assert forall|k2: int| 0 <= k2 < k + 1 && #[trigger] want@[k2] implies map_all(ps@[k2], bs@[k2], r@[k2]@) by {
                if k2 < k { assert(r@[k2] == r0[k2]); }
            }
        }
        k = k + 1;
    }
    r
}


/// A 32-bit integer build key stands for its value; NULL (`i64::MIN`) becomes `i64::MIN + 1`, which no probe key of a
/// 32-bit column is.
pub proof fn lemma_bkey_n32(pc: KCol, bc: KCol, date: bool, v: i64)
    requires kc_n32(pc), kc_n32(bc), kc_range(bc, v),
    ensures bkey_rel(pc, date, kc_val(bc, date, v), if v == i64::MIN { (i64::MIN + 1) as i64 } else { v }),
{
    let b: i64 = if v == i64::MIN { (i64::MIN + 1) as i64 } else { v };
    let bv = kc_val(bc, date, v);
    assert forall|x: i64| kc_range(pc, x) implies ((#[trigger] kc_val(pc, date, x) == bv && !(bv is Null)) == (x == b)) by {
        if v != i64::MIN {
            assert(bv == fam_val(date, v));
            if kc_val(pc, date, x) == bv {
                assert(x != i64::MIN);
                assert(kc_val(pc, date, x) == fam_val(date, x));
                if date {
                    assert(x as int - 10957 == v as int - 10957);
                } else {
                    assert(x as int == v as int);
                }
            }
        } else {
            assert(bv is Null);
        }
    }
}

/// The probe-space build keys of one key column: per candidate `cy[i]` of the build column `bc`, a key standing
/// for its value in the key space of probe column `pc` (`bkey_rel`).
pub fn bkey_col(pc: &KCol, bc: &KCol, Ghost(date): Ghost<bool>, cy: &Vec<u32>, workers: usize, dispatch: &mut Dispatch) -> (col: Vec<i64>)
    requires
        1 <= workers <= MAX_WORKERS,
        kc_compat(*pc, *bc),
        kc_dk(*pc) ==> !date,
        kc_dict(*pc),
        kc_dict(*bc),
        forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < kcol_len(*bc) && kc_range(*bc, kcol_at(*bc, cy@[i] as int)),
    ensures
        col@.len() == cy@.len(),
        forall|i: int| 0 <= i < cy@.len() ==> #[trigger] bkey_rel(*pc, date, kc_val(*bc, date, kcol_at(*bc, cy@[i] as int)), col@[i]),
{
    let m = cy.len();
    let mut col: Vec<i64> = Vec::with_capacity(m);
    if kc_is_int(pc) && kc_is_int(bc) {
        let mut i: usize = 0;
        while i < m
            invariant
                m == cy@.len(),
                kc_int(*pc), kc_int(*bc),
                forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < kcol_len(*bc),
                i <= m,
                col@.len() == i,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] col@[i2] == kcol_at(*bc, cy@[i2] as int),
            decreases m - i,
        {
            let id = cy[i];
            col.push(kcol_get(bc, id as usize));
            i = i + 1;
        }
        proof {
            assert forall|i: int| 0 <= i < cy@.len() implies #[trigger] bkey_rel(*pc, date, kc_val(*bc, date, kcol_at(*bc, cy@[i] as int)), col@[i]) by {
                lemma_bkey_int(*pc, *bc, date, kcol_at(*bc, cy@[i] as int));
            }
        }
    } else if !kc_is_dk(bc) {
        // 32-bit integers, one side nullable: a NULL build row gets a key no probe row holds.
        let mut i: usize = 0;
        while i < m
            invariant
                m == cy@.len(),
                kc_n32(*pc), kc_n32(*bc),
                forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < kcol_len(*bc) && kc_range(*bc, kcol_at(*bc, cy@[i] as int)),
                i <= m,
                col@.len() == i,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] bkey_rel(*pc, date, kc_val(*bc, date, kcol_at(*bc, cy@[i2] as int)), col@[i2]),
            decreases m - i,
        {
            let id = cy[i];
            let v = kcol_get(bc, id as usize);
            proof {
                assert(kc_range(*bc, kcol_at(*bc, cy@[i as int] as int)));
                lemma_bkey_n32(*pc, *bc, date, v);
            }
            col.push(if v == i64::MIN { i64::MIN + 1 } else { v });
            i = i + 1;
        }
    } else {
        let map = dk_map(pc, bc, workers, dispatch);
        let ml = map.len();
        let mut i: usize = 0;
        while i < m
            invariant
                m == cy@.len(),
                kc_dk(*pc), kc_dk(*bc), !date,
                ml == map@.len(),
                map@.len() == kc_count(*bc) + 1,
                forall|y: int| 0 <= y <= kc_count(*bc) ==> #[trigger] bkey_rel(*pc, false, kc_val(*bc, false, y as i64), map@[y]),
                forall|i: int| 0 <= i < cy@.len() ==> (#[trigger] cy@[i] as int) < kcol_len(*bc) && kc_range(*bc, kcol_at(*bc, cy@[i] as int)),
                i <= m,
                col@.len() == i,
                forall|i2: int| 0 <= i2 < i ==> #[trigger] bkey_rel(*pc, date, kc_val(*bc, date, kcol_at(*bc, cy@[i2] as int)), col@[i2]),
            decreases m - i,
        {
            let id = cy[i];
            let v = kcol_get(bc, id as usize);
            proof {
                assert(kc_range(*bc, kcol_at(*bc, cy@[i as int] as int)));
                assert(0 <= v <= kc_count(*bc));
                assert(bkey_rel(*pc, false, kc_val(*bc, false, (v as int) as i64), map@[v as int]));
                assert((v as int) as i64 == v);
            }
            col.push(map[v as usize]);
            i = i + 1;
        }
    }
    col
}

} // verus!
