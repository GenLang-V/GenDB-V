//! Key reads of `partitioned_hash_group_by` straight from the stored columns, callable on worker tasks (no allocation): the hash of a
//! tuple's key row (`hhash`: per key the value's hash, or a sorted-dictionary column's code, folded; a function of
//! the key row by `lemma_hhash_eq`, so equal key rows hash equally), the equality of two tuples' key rows (text
//! compared byte by byte, dictionary codes compared as codes, NULL of a nullable column equal to NULL), and the
//! stored integer of an exact column (`xval`: two rows hold the same value exactly when their integers are equal).
use vstd::prelude::*;
use crate::spec::value::*;
use vstd::slice::slice_subrange;
use crate::agent::values::sql_values::*;
use crate::agent::storage_access::base_tables::*;
use crate::agent::aggregation::general_group_by::{vhash, bytes_mix, fmix};
use crate::gendb_entry::source_check::date32_val;
use crate::flat_tables::{ColumnSlice, slice_value};
use crate::agent::support::hash_mixing::mix64;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};
use crate::agent::values::sql_values::has_tag;

verus! {

/// One GROUP BY key: column `col` (`len` rows) of input `k`.
pub struct HKey {
    pub k: usize,
    pub col: TCol,
    pub len: usize,
}

pub open spec fn hkey_wf(hk: HKey) -> bool {
    tcol_wf(hk.col, hk.len as int) && tcol_bok(hk.col)
}

/// The bytes of a text column are addressable; a nullable column holds no text (a dictionary column is read
/// through its codes on workers).
pub open spec fn tcol_bok(c: TCol) -> bool {
    match c {
        TCol::T64(_, b) => b@.len() <= usize::MAX,
        TCol::T32(_, b) => b@.len() <= usize::MAX,
        TCol::T64Z(_, b) => b@.len() <= usize::MAX,
        TCol::Dict { codes, offs, bytes } => bytes@.len() <= usize::MAX,
        TCol::Nul(s, _) => !(s is Text),
        _ => true,
    }
}

/// `tcol_bok`, learned on the calling thread.
pub fn tcol_bok_exec(c: &TCol) -> (r: bool)
    ensures r == tcol_bok(*c),
{
    match c {
        TCol::T64(_, b) => { let _bl = b.len(); true },
        TCol::T32(_, b) => { let _bl = b.len(); true },
        TCol::T64Z(_, b) => { let _bl = b.len(); true },
        TCol::Dict { codes, offs, bytes } => { let _bl = bytes.len(); true },
        TCol::Nul(s, _) => match s {
            ColumnSlice::Text(_, _) => false,
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn hval(hk: HKey, t: Seq<u32>) -> Val {
    tcol_value(hk.col, t[hk.k as int] as int)
}

pub open spec fn hkrow(keys: Seq<HKey>, t: Seq<u32>) -> Row {
    Seq::new(keys.len(), |p: int| hval(keys[p], t))
}

pub open spec fn hkeys_in(keys: Seq<HKey>, t: Seq<u32>) -> bool {
    forall|p: int| 0 <= p < keys.len() ==> (#[trigger] keys[p]).k < t.len() && (t[keys[p].k as int] as int) < keys[p].len
}

#[verifier::opaque]
pub open spec fn hkeys_wf(keys: Seq<HKey>) -> bool {
    forall|p: int| 0 <= p < keys.len() ==> hkey_wf(#[trigger] keys[p])
}

/// The hash word of row `i` of a column: a dictionary column's code (equal codes exactly for equal values,
/// `base_tables::lemma_dk_same`), else the value's hash.
pub open spec fn cword(c: TCol, i: int) -> u64 {
    match c {
        TCol::Dk { codes, offs, bytes } => codes_at(codes, i) as u64,
        _ => vhash(tcol_value(c, i)),
    }
}

pub open spec fn hword(hk: HKey, t: Seq<u32>) -> u64 {
    cword(hk.col, t[hk.k as int] as int)
}

pub open spec fn hfold(keys: Seq<HKey>, t: Seq<u32>, p: int) -> u64
    decreases p,
{
    if p <= 0 { 7 } else { mix64(hfold(keys, t, p - 1), hword(keys[p - 1], t)) }
}

pub open spec fn hhash(keys: Seq<HKey>, t: Seq<u32>) -> u64 {
    fmix(hfold(keys, t, keys.len() as int))
}

pub proof fn lemma_cword_eq(c: TCol, n: int, i: int, j: int)
    requires tcol_wf(c, n), 0 <= i < n, 0 <= j < n, tcol_value(c, i) == tcol_value(c, j),
    ensures cword(c, i) == cword(c, j),
{
    match c {
        TCol::Dk { codes, offs, bytes } => {
            lemma_dk_same(codes, offs@, bytes@, n, i, j);
        },
        _ => {},
    }
}

proof fn lemma_hfold_eq(keys: Seq<HKey>, t1: Seq<u32>, t2: Seq<u32>, p: int)
    requires 0 <= p <= keys.len(), forall|q: int| 0 <= q < p ==> hword(#[trigger] keys[q], t1) == hword(keys[q], t2),
    ensures hfold(keys, t1, p) == hfold(keys, t2, p),
    decreases p,
{
    if p > 0 {
        lemma_hfold_eq(keys, t1, t2, p - 1);
    }
}

pub proof fn lemma_hhash_eq(keys: Seq<HKey>, t1: Seq<u32>, t2: Seq<u32>)
    requires
        hkeys_wf(keys),
        hkeys_in(keys, t1),
        hkeys_in(keys, t2),
        hkrow(keys, t1) == hkrow(keys, t2),
    ensures hhash(keys, t1) == hhash(keys, t2),
{
    reveal(hkeys_wf);
    assert forall|q: int| 0 <= q < keys.len() implies hword(#[trigger] keys[q], t1) == hword(keys[q], t2) by {
        assert(hkey_wf(keys[q]));
        assert(hkrow(keys, t1)[q] == hval(keys[q], t1));
        assert(hkrow(keys, t2)[q] == hval(keys[q], t2));
        lemma_cword_eq(keys[q].col, keys[q].len as int, t1[keys[q].k as int] as int, t2[keys[q].k as int] as int);
    }
    lemma_hfold_eq(keys, t1, t2, keys.len() as int);
}

// =========================================================================================== bytes

pub fn bytes_hash(b: &[u8], a: usize, e: usize) -> (r: u64)
    requires a <= e <= b@.len(),
    ensures r == bytes_mix(b@.subrange(a as int, e as int)),
    no_unwind
{
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    let mut i: usize = a;
    proof {
        assert(b@.subrange(a as int, a as int).len() == 0);
    }
    while i < e
        invariant a <= i <= e, e <= b@.len(), h == bytes_mix(b@.subrange(a as int, i as int)),
        decreases e - i,
    {
        proof {
            let s = b@.subrange(a as int, i as int + 1);
            assert(s.drop_last() =~= b@.subrange(a as int, i as int));
            assert(s.last() == b@[i as int]);
        }
        h = (h ^ (b[i] as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
        i = i + 1;
    }
    h
}

pub fn bytes_eq(b1: &[u8], a1: usize, e1: usize, b2: &[u8], a2: usize, e2: usize) -> (r: bool)
    requires a1 <= e1 <= b1@.len(), a2 <= e2 <= b2@.len(),
    ensures r == (b1@.subrange(a1 as int, e1 as int) == b2@.subrange(a2 as int, e2 as int)),
    no_unwind
{
    if e1 - a1 != e2 - a2 {
        proof {
            assert(b1@.subrange(a1 as int, e1 as int).len() != b2@.subrange(a2 as int, e2 as int).len());
        }
        return false;
    }
    let len = e1 - a1;
    let mut i: usize = 0;
    while i < len
        invariant
            len == e1 - a1, len == e2 - a2, a1 <= e1, a2 <= e2, e1 <= b1@.len(), e2 <= b2@.len(), i <= len,
            forall|j: int| 0 <= j < i ==> #[trigger] b1@[a1 + j] == b2@[a2 + j],
        decreases len - i,
    {
        if b1[a1 + i] != b2[a2 + i] {
            proof {
                assert(b1@.subrange(a1 as int, e1 as int)[i as int] != b2@.subrange(a2 as int, e2 as int)[i as int]);
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        let s1 = b1@.subrange(a1 as int, e1 as int);
        let s2 = b2@.subrange(a2 as int, e2 as int);
        assert forall|j: int| 0 <= j < s1.len() implies s1[j] == s2[j] by {
            assert(s1[j] == b1@[a1 + j]);
            assert(s2[j] == b2@[a2 + j]);
        }
        assert(s1 =~= s2);
    }
    true
}

/// The byte range of row `i` of a text column (`None`: not a text column).
pub fn text_range(c: &TCol, i: usize, n: usize) -> (r: Option<(&'static [u8], usize, usize)>)
    requires tcol_wf(*c, n as int), tcol_bok(*c), i < n,
    ensures
        r matches Some((b, a, e)) ==> a <= e <= b@.len() && tcol_value(*c, i as int) == Val::Text(b@.subrange(a as int, e as int))
            && b@ == tbytes(*c) && tcol_text(*c),
        r is None ==> !(c is T64 || c is T32 || c is T64Z || c is Dict),
    no_unwind
{
    match c {
        TCol::T64(o, b) => {
            let o0 = o[0];
            let lo = o[i];
            let hi = o[i + 1];
            proof {
                assert(0 <= o@[0] <= o@[i as int]);
                assert(o@[i as int] <= o@[i as int + 1]);
                assert(o@[i as int + 1] <= o@[o@.len() - 1]);
                assert(b@.len() == o@[o@.len() - 1] - o@[0]);
            }
            Some((*b, (lo - o0) as usize, (hi - o0) as usize))
        },
        TCol::T32(o, b) => {
            proof {
                assert(o@[i as int] <= o@[i as int + 1] <= b@.len());
            }
            Some((*b, o[i] as usize, o[i + 1] as usize))
        },
        TCol::T64Z(o, b) => {
            proof {
                assert(0 <= o@[i as int] <= o@[i as int + 1] <= b@.len());
            }
            Some((*b, o[i] as usize, o[i + 1] as usize))
        },
        TCol::Dict { codes, offs, bytes } => {
            let d = codes[i] as usize;
            proof {
                assert((codes@[i as int] as int) < offs@.len() - 1);
                assert(offs@[d as int] <= offs@[d as int + 1] <= bytes@.len());
            }
            Some((*bytes, offs[d] as usize, offs[d + 1] as usize))
        },
        _ => None,
    }
}

pub fn cell_hash(c: &TCol, i: usize, n: usize) -> (r: u64)
    requires tcol_wf(*c, n as int), tcol_bok(*c), i < n,
    ensures r == cword(*c, i as int),
    no_unwind
{
    match c {
        TCol::I32(v) => (v[i] as i64) as u64,
        TCol::I64(v) => v[i] as u64,
        TCol::N32(v, s) => ((v[i] as i128) as u64) ^ (*s as u64).wrapping_mul(0x0100_0000_01b3u64),
        TCol::N64(v, s) => ((v[i] as i128) as u64) ^ (*s as u64).wrapping_mul(0x0100_0000_01b3u64),
        TCol::N128(v, s) => (v[i] as u64) ^ (*s as u64).wrapping_mul(0x0100_0000_01b3u64),
        TCol::Date(v) => {
            let x = v[i];
            proof {
                assert(date32_val(x) == Val::Date(x as int - 10957));
            }
            ((x as i64 - 10957) as u64) ^ 0x5bd1_e995u64
        },
        TCol::Dk { codes, offs, bytes } => {
            proof {
                lemma_dk_wf(*codes, offs@, bytes@, n as int);
            }
            codes_get(codes, i)
        },
        TCol::Nul(sl, valid) => {
            proof {
                lemma_nul_wf(*sl, valid@, n as int);
                lemma_nul_value(*sl, valid@, i as int);
            }
            if valid[i] == 0 {
                0x2545_f491_4f6c_dd1du64
            } else {
                match sl {
                    ColumnSlice::Int32(v) => (v[i] as i64) as u64,
                    ColumnSlice::Int64(v) => v[i] as u64,
                    ColumnSlice::Numeric(v, s) => (v[i] as u64) ^ (*s as u64).wrapping_mul(0x0100_0000_01b3u64),
                    ColumnSlice::Date(v) => {
                        let x = v[i];
                        proof {
                            assert(date32_val(x) == Val::Date(x as int - 10957));
                        }
                        ((x as i64 - 10957) as u64) ^ 0x5bd1_e995u64
                    },
                    ColumnSlice::Text(_, _) => 0,
                }
            }
        },
        _ => {
            match text_range(c, i, n) {
                Some((b, a, e)) => bytes_hash(b, a, e),
                None => 0,
            }
        },
    }
}

pub fn cell_eq(c: &TCol, i: usize, j: usize, n: usize) -> (r: bool)
    requires tcol_wf(*c, n as int), tcol_bok(*c), i < n, j < n,
    ensures r == (tcol_value(*c, i as int) == tcol_value(*c, j as int)),
    no_unwind
{
    match c {
        TCol::I32(v) => v[i] == v[j],
        TCol::I64(v) => v[i] == v[j],
        TCol::N32(v, _) => v[i] == v[j],
        TCol::N64(v, _) => v[i] == v[j],
        TCol::N128(v, _) => v[i] == v[j],
        TCol::Date(v) => {
            proof {
                assert(date32_val(v@[i as int]) == Val::Date(v@[i as int] as int - 10957));
                assert(date32_val(v@[j as int]) == Val::Date(v@[j as int] as int - 10957));
            }
            v[i] == v[j]
        },
        TCol::Dict { codes, offs, bytes } => {
            if codes[i] == codes[j] {
                true
            } else {
                let d1 = codes[i] as usize;
                let d2 = codes[j] as usize;
                proof {
                    assert((codes@[i as int] as int) < offs@.len() - 1);
                    assert((codes@[j as int] as int) < offs@.len() - 1);
                    assert(offs@[d1 as int] <= offs@[d1 as int + 1] <= bytes@.len());
                    assert(offs@[d2 as int] <= offs@[d2 as int + 1] <= bytes@.len());
                }
                bytes_eq(bytes, offs[d1] as usize, offs[d1 + 1] as usize, bytes, offs[d2] as usize, offs[d2 + 1] as usize)
            }
        },
        TCol::Dk { codes, offs, bytes } => {
            proof {
                lemma_dk_wf(*codes, offs@, bytes@, n as int);
                lemma_dk_same(*codes, offs@, bytes@, n as int, i as int, j as int);
            }
            codes_get(codes, i) == codes_get(codes, j)
        },
        TCol::Nul(sl, valid) => {
            proof {
                lemma_nul_wf(*sl, valid@, n as int);
                lemma_nul_value(*sl, valid@, i as int);
                lemma_nul_value(*sl, valid@, j as int);
            }
            let a = valid[i];
            let b = valid[j];
            if a == 0 || b == 0 {
                proof {
                    assert(!(slice_value(*sl, i as int) is Null));
                    assert(!(slice_value(*sl, j as int) is Null));
                }
                a == b || (a == 0 && b == 0)
            } else {
                match sl {
                    ColumnSlice::Int32(v) => v[i] == v[j],
                    ColumnSlice::Int64(v) => v[i] == v[j],
                    ColumnSlice::Numeric(v, _) => v[i] == v[j],
                    ColumnSlice::Date(v) => {
                        proof {
                            assert(date32_val(v@[i as int]) == Val::Date(v@[i as int] as int - 10957));
                            assert(date32_val(v@[j as int]) == Val::Date(v@[j as int] as int - 10957));
                        }
                        v[i] == v[j]
                    },
                    ColumnSlice::Text(_, _) => false,
                }
            }
        },
        _ => {
            match (text_range(c, i, n), text_range(c, j, n)) {
                (Some((b1, a1, e1)), Some((b2, a2, e2))) => bytes_eq(b1, a1, e1, b2, a2, e2),
                _ => false,
            }
        },
    }
}

// =========================================================================================== exact columns

/// An exact column of at most 64 bits: integers, dates, numerics of one scale.
pub open spec fn xcol_ok(c: TCol) -> bool {
    c is I32 || c is I64 || c is N32 || c is N64 || c is Date
}

pub open spec fn xval(c: TCol, x: int) -> Val {
    match c {
        TCol::N32(_, s) => Val::Num { coeff: x, scale: s as nat },
        TCol::N64(_, s) => Val::Num { coeff: x, scale: s as nat },
        TCol::Date(_) => Val::Date(x - 10957),
        _ => Val::Int(x),
    }
}

pub proof fn lemma_xval(c: TCol, x: int, y: int)
    requires xcol_ok(c),
    ensures
        xval(c, x) == xval(c, y) ==> x == y,
        !(xval(c, x) is Null),
        has_tag(xval(c, x), crate::agent::aggregation::dense::dense_group_by::tcol_tag(c)),
{
}

pub open spec fn xint(c: TCol, i: int) -> int {
    match c {
        TCol::I32(v) => v@[i] as int,
        TCol::I64(v) => v@[i] as int,
        TCol::N32(v, _) => v@[i] as int,
        TCol::N64(v, _) => v@[i] as int,
        TCol::Date(v) => v@[i] as int,
        _ => 0,
    }
}

pub fn cell_int(c: &TCol, i: usize, n: usize) -> (r: Option<i64>)
    requires tcol_wf(*c, n as int), i < n,
    ensures
        r matches Some(x) ==> xcol_ok(*c) && tcol_value(*c, i as int) == xval(*c, x as int) && x as int == xint(*c, i as int),
        xcol_ok(*c) ==> r is Some,
    no_unwind
{
    match c {
        TCol::I32(v) => Some(v[i] as i64),
        TCol::I64(v) => Some(v[i]),
        TCol::N32(v, _) => Some(v[i] as i64),
        TCol::N64(v, _) => Some(v[i]),
        TCol::Date(v) => {
            proof {
                assert(date32_val(v@[i as int]) == Val::Date(v@[i as int] as int - 10957));
            }
            Some(v[i] as i64)
        },
        _ => None,
    }
}

// =========================================================================================== tuples

/// The key-row hash of tuple `q` (`None`: an id outside its column).
pub fn key_hash(keys: &Vec<HKey>, ids: &Vec<Vec<u32>>, q: usize, Ghost(n): Ghost<int>) -> (r: Option<u64>)
    requires
        hkeys_wf(keys@),
        ids_len_ok(ids@, n),
        q < n,
    ensures
        r matches Some(h) ==> hkeys_in(keys@, ids_tuple(ids@, q as int)) && h == hhash(keys@, ids_tuple(ids@, q as int)),
    no_unwind
{
    proof { reveal(hkeys_wf); }
    let ghost t = ids_tuple(ids@, q as int);
    let nk = keys.len();
    let mut h: u64 = 7;
    let mut p: usize = 0;
    while p < nk
        invariant
            hkeys_wf(keys@),
            ids_len_ok(ids@, n),
            q < n,
            t == ids_tuple(ids@, q as int),
            nk == keys@.len(),
            p <= nk,
            h == hfold(keys@, t, p as int),
            forall|p2: int| 0 <= p2 < p ==> (#[trigger] keys@[p2]).k < t.len() && (t[keys@[p2].k as int] as int) < keys@[p2].len,
        decreases nk - p,
    {
        let hk = &keys[p];
        if hk.k >= ids.len() {
            return None;
        }
        let l = &ids[hk.k];
        proof {
            assert(l@.len() == n);
        }
        let id = l[q] as usize;
        if id >= hk.len {
            return None;
        }
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(keys@[p as int]));
            assert(t[hk.k as int] == l@[q as int]);
        }
        let vh = cell_hash(&hk.col, id, hk.len);
        h = (h ^ vh).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
        p = p + 1;
    }
    let a = h ^ (h >> 33u64);
    let b = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let c = b ^ (b >> 33u64);
    let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    Some(d ^ (d >> 33u64))
}

// =========================================================================================== key words

pub open spec fn tcol_text(c: TCol) -> bool {
    c is T64 || c is T32 || c is T64Z || c is Dict
}

pub open spec fn tbytes(c: TCol) -> Seq<u8> {
    match c {
        TCol::T64(_, b) => b@,
        TCol::T32(_, b) => b@,
        TCol::T64Z(_, b) => b@,
        TCol::Dict { codes, offs, bytes } => bytes@,
        _ => Seq::empty(),
    }
}

/// Two words standing for row `i` of a column, written on a worker task and read on the calling thread without
/// touching the column again (except a wide numeric, kept as its row): the stored integer, or the byte range of a
/// text value inside the column's bytes.
pub open spec fn kenc(c: TCol, i: int, w0: i64, w1: i64) -> bool {
    match c {
        TCol::I32(v) => w0 as int == v@[i] as int,
        TCol::I64(v) => w0 == v@[i],
        TCol::N32(v, _) => w0 as int == v@[i] as int,
        TCol::N64(v, _) => w0 == v@[i],
        TCol::N128(_, _) => w0 as int == i,
        TCol::Date(v) => w0 as int == v@[i] as int,
        TCol::Dk { codes, offs, bytes } => w0 as int == codes_at(codes, i),
        TCol::Nul(_, _) => w0 as int == i,
        _ => 0 <= w0 <= w1 <= tbytes(c).len() && tcol_value(c, i) == Val::Text(tbytes(c).subrange(w0 as int, w1 as int)),
    }
}

/// The words of row `i` of a column (`None`: offsets or rows beyond `i64`).
pub fn kenc_exec(c: &TCol, i: usize, n: usize) -> (r: Option<(i64, i64)>)
    requires tcol_wf(*c, n as int), tcol_bok(*c), i < n,
    ensures r matches Some((w0, w1)) ==> kenc(*c, i as int, w0, w1),
    no_unwind
{
    match c {
        TCol::I32(v) => Some((v[i] as i64, 0)),
        TCol::I64(v) => Some((v[i], 0)),
        TCol::N32(v, _) => Some((v[i] as i64, 0)),
        TCol::N64(v, _) => Some((v[i], 0)),
        TCol::N128(_, _) => if (i as u64) <= 0x7fff_ffff_ffff_ffffu64 { Some((i as i64, 0)) } else { None },
        TCol::Date(v) => Some((v[i] as i64, 0)),
        TCol::Dk { codes, offs, bytes } => {
            proof {
                lemma_dk_wf(*codes, offs@, bytes@, n as int);
            }
            let k = codes_get(codes, i);
            if k <= 0x7fff_ffff_ffff_ffffu64 { Some((k as i64, 0)) } else { None }
        },
        TCol::Nul(_, _) => if (i as u64) <= 0x7fff_ffff_ffff_ffffu64 { Some((i as i64, 0)) } else { None },
        _ => match text_range(c, i, n) {
            Some((_b, a, e)) => if (e as u64) <= 0x7fff_ffff_ffff_ffffu64 { Some((a as i64, e as i64)) } else { None },
            None => None,
        },
    }
}

/// The value of row `i` from its words (`None`: a date outside the representation).
pub fn kdec(c: &TCol, w0: i64, w1: i64, Ghost(i): Ghost<int>, Ghost(n): Ghost<int>) -> (r: Option<SVal<'static>>)
    requires tcol_wf(*c, n), 0 <= i < n, kenc(*c, i, w0, w1),
    ensures r matches Some(v) ==> v@ == tcol_value(*c, i) && sval_ok(v),
{
    match c {
        TCol::I32(_) => Some(SVal::Int(w0)),
        TCol::I64(_) => Some(SVal::Int(w0)),
        TCol::N32(_, s) => Some(SVal::Num(w0 as i128, *s)),
        TCol::N64(_, s) => Some(SVal::Num(w0 as i128, *s)),
        TCol::N128(v, s) => Some(SVal::Num(v[w0 as usize], *s)),
        TCol::Date(_) => if w0 >= -0x8000_0000i64 + 10957 && w0 <= 0x7fff_ffffi64 + 10957 {
            Some(SVal::Date((w0 - 10957) as i32))
        } else {
            None
        },
        TCol::T64(_, b) => {
            let _bl = b.len();
            Some(SVal::Text(slice_subrange(b, w0 as usize, w1 as usize)))
        },
        TCol::T32(_, b) => {
            let _bl = b.len();
            Some(SVal::Text(slice_subrange(b, w0 as usize, w1 as usize)))
        },
        TCol::T64Z(_, b) => {
            let _bl = b.len();
            Some(SVal::Text(slice_subrange(b, w0 as usize, w1 as usize)))
        },
        TCol::Dict { codes, offs, bytes } => {
            let _bl = bytes.len();
            Some(SVal::Text(slice_subrange(bytes, w0 as usize, w1 as usize)))
        },
        TCol::Dk { codes, offs, bytes } => {
            proof {
                lemma_dk_wf(*codes, offs@, bytes@, n);
                lemma_dk_value(*codes, offs@, bytes@, i);
            }
            let ne = offs.len() - 1;
            let k = w0 as usize;
            if k == ne {
                Some(SVal::Null)
            } else {
                let _bl = bytes.len();
                let lo = offs[k];
                let hi = offs[k + 1];
                Some(SVal::Text(slice_subrange(bytes, lo as usize, hi as usize)))
            }
        },
        TCol::Nul(sl, valid) => {
            proof {
                lemma_nul_wf(*sl, valid@, n);
                lemma_nul_value(*sl, valid@, i);
            }
            let r = w0 as usize;
            if valid[r] == 0 {
                Some(SVal::Null)
            } else {
                match sl {
                    ColumnSlice::Int32(v) => Some(SVal::Int(v[r] as i64)),
                    ColumnSlice::Int64(v) => Some(SVal::Int(v[r])),
                    ColumnSlice::Numeric(v, s) => Some(SVal::Num(v[r], *s)),
                    ColumnSlice::Date(v) => {
                        let x = v[r] as i64;
                        if x >= -0x8000_0000i64 + 10957 && x <= 0x7fff_ffffi64 + 10957 {
                            Some(SVal::Date((x - 10957) as i32))
                        } else {
                            None
                        }
                    },
                    ColumnSlice::Text(_, _) => None,
                }
            }
        },
        _ => None,
    }
}

} // verus!
