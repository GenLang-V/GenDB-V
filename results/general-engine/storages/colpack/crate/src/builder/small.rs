//! Small sorted text dictionaries of at most 256 entries (ported from the admitted `narrowpack` builder): pass 1 collects the distinct values of a source text column in
//! strictly increasing bytewise order (inserting each new value at its place; more than 256 distinct values: no
//! dictionary), the entries are laid out as U32 offsets and bytes (no dictionary when they do not fit U32), and pass 2
//! gives every row the code of its value (it is always found: pass 1 put it there).
use vstd::prelude::*;
use crate::spec::text::lex_cmp;
use crate::bridge::equality::lemma_lex_cmp_zero;
use crate::bridge::order::{lemma_lex_cmp_antisym, lemma_lex_cmp_trans};
use super::own::iface::{sdict_wf, sdict_sorted, entry32_at, text32_wf};
use super::plain::{src_row, src_text, src_text_ok};

verus! {

/// The largest dictionary.
pub const DICT_MAX: usize = 256;

/// `lex_cmp` of two byte slices: `-1`, `0` or `1` by the first differing byte, a proper prefix first.
pub fn lex_bytes(a: &[u8], b: &[u8]) -> (r: i8)
    ensures r as int == lex_cmp(a@, b@),
{
    let mut i: usize = 0;
    assert(a@.subrange(0, a@.len() as int) =~= a@);
    assert(b@.subrange(0, b@.len() as int) =~= b@);
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            lex_cmp(a@.subrange(i as int, a@.len() as int), b@.subrange(i as int, b@.len() as int)) == lex_cmp(a@, b@),
        decreases a@.len() - i,
    {
        let ghost sa = a@.subrange(i as int, a@.len() as int);
        let ghost sb = b@.subrange(i as int, b@.len() as int);
        if a[i] < b[i] {
            return -1;
        } else if a[i] > b[i] {
            return 1;
        }
        assert(sa.drop_first() =~= a@.subrange(i + 1, a@.len() as int));
        assert(sb.drop_first() =~= b@.subrange(i + 1, b@.len() as int));
        i = i + 1;
    }
    if i < a.len() { 1 } else if i < b.len() { -1 } else { 0 }
}

/// The entries are strictly increasing bytewise.
pub open spec fn dsorted(d: Seq<Vec<u8>>) -> bool {
    forall|a: int, b: int| 0 <= a < b < d.len() ==> lex_cmp(#[trigger] d[a]@, #[trigger] d[b]@) < 0
}

/// Some entry is `v`.
pub open spec fn dict_has(d: Seq<Vec<u8>>, v: Seq<u8>) -> bool {
    exists|x: int| 0 <= x < d.len() && #[trigger] d[x]@ == v
}

/// Strict bytewise order is transitive.
proof fn lemma_lt_trans(x: Seq<u8>, y: Seq<u8>, z: Seq<u8>)
    requires
        lex_cmp(x, y) < 0,
        lex_cmp(y, z) < 0,
    ensures
        lex_cmp(x, z) < 0,
{
    lemma_lex_cmp_trans(x, y, z);
    lemma_lex_cmp_zero(x, z);
    if lex_cmp(x, z) == 0 {
        lemma_lex_cmp_antisym(y, z);
    }
}

/// Inserting `e` at its place keeps the entries strictly increasing.
proof fn lemma_insert_sorted(d: Seq<Vec<u8>>, j: int, e: Vec<u8>)
    requires
        dsorted(d),
        0 <= j <= d.len(),
        forall|x: int| 0 <= x < j ==> lex_cmp(#[trigger] d[x]@, e@) < 0,
        j < d.len() ==> lex_cmp(e@, d[j]@) < 0,
    ensures
        dsorted(d.insert(j, e)),
{
    let s = d.insert(j, e);
    assert forall|a: int, b: int| 0 <= a < b < s.len() implies lex_cmp(#[trigger] s[a]@, #[trigger] s[b]@) < 0 by {
        if b < j {
            assert(s[a] == d[a] && s[b] == d[b]);
        } else if b == j {
            assert(s[a] == d[a] && s[b] == e);
        } else if a < j {
            assert(s[a] == d[a] && s[b] == d[b - 1]);
        } else if a == j {
            assert(s[a] == e && s[b] == d[b - 1]);
            if b - 1 > j {
                assert(lex_cmp(d[j]@, d[b - 1]@) < 0);
                lemma_lt_trans(e@, d[j]@, d[b - 1]@);
            }
        } else {
            assert(s[a] == d[a - 1] && s[b] == d[b - 1]);
        }
    }
}

/// Inserting an entry keeps every value the dictionary had.
proof fn lemma_insert_has(d: Seq<Vec<u8>>, j: int, e: Vec<u8>, v: Seq<u8>)
    requires
        dict_has(d, v),
        0 <= j <= d.len(),
    ensures
        dict_has(d.insert(j, e), v),
{
    let x = choose|x: int| 0 <= x < d.len() && #[trigger] d[x]@ == v;
    let s = d.insert(j, e);
    if x < j {
        assert(s[x] == d[x]);
        assert(s[x]@ == v);
    } else {
        assert(s[x + 1] == d[x]);
        assert(s[x + 1]@ == v);
    }
}

/// A value the sorted dictionary has is found where an ordered scan stops.
proof fn lemma_scan_finds(d: Seq<Vec<u8>>, v: Seq<u8>, j: int)
    requires
        dsorted(d),
        dict_has(d, v),
        0 <= j <= d.len(),
        forall|x: int| 0 <= x < j ==> lex_cmp(#[trigger] d[x]@, v) < 0,
        j < d.len() ==> lex_cmp(v, d[j]@) < 0,
    ensures
        false,
{
    let x = choose|x: int| 0 <= x < d.len() && #[trigger] d[x]@ == v;
    lemma_lex_cmp_zero(v, v);
    if x < j {
        assert(lex_cmp(d[x]@, v) < 0);
    } else if x == j {
        assert(lex_cmp(v, d[j]@) < 0);
    } else {
        assert(lex_cmp(d[j]@, d[x]@) < 0);
        lemma_lex_cmp_antisym(v, d[j]@);
    }
}

/// The ordered scan for `v`: `(j, true)` when entry `j` is `v`; `(j, false)` when every entry before `j` is below `v`
/// and entry `j` (if any) above it, so `v` belongs at `j`.
fn dict_position(d: &Vec<Vec<u8>>, v: &[u8]) -> (r: (usize, bool))
    ensures
        r.0 <= d@.len(),
        r.1 ==> r.0 < d@.len() && d@[r.0 as int]@ == v@,
        !r.1 ==> forall|x: int| 0 <= x < r.0 ==> lex_cmp(#[trigger] d@[x]@, v@) < 0,
        !r.1 && r.0 < d@.len() ==> lex_cmp(v@, d@[r.0 as int]@) < 0,
{
    let mut j: usize = 0;
    while j < d.len()
        invariant
            j <= d@.len(),
            forall|x: int| 0 <= x < j ==> lex_cmp(#[trigger] d@[x]@, v@) < 0,
        decreases d@.len() - j,
    {
        let c = lex_bytes(d[j].as_slice(), v);
        if c == 0 {
            proof {
                lemma_lex_cmp_zero(d@[j as int]@, v@);
            }
            return (j, true);
        }
        if c > 0 {
            proof {
                lemma_lex_cmp_antisym(d@[j as int]@, v@);
            }
            return (j, false);
        }
        j += 1;
    }
    (j, false)
}

/// Pass 1: the distinct values of the column, strictly increasing; `None` when there are more than `DICT_MAX`.
fn dict_collect(o: &[i64], b: &[u8]) -> (r: Option<Vec<Vec<u8>>>)
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
    ensures
        r matches Some(d) ==> {
            &&& d@.len() <= DICT_MAX
            &&& dsorted(d@)
            &&& forall|i: int| 0 <= i < o@.len() - 1 ==> dict_has(d@, #[trigger] src_text(o@, b@, i))
        },
{
    let n = o.len() - 1;
    let mut d: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == o@.len() - 1,
            src_text_ok(o@, b@, n as int),
            i <= n,
            d@.len() <= DICT_MAX,
            dsorted(d@),
            forall|q: int| 0 <= q < i ==> dict_has(d@, #[trigger] src_text(o@, b@, q)),
        decreases n - i,
    {
        let v = src_row(o, b, i);
        let (j, found) = dict_position(&d, v);
        if !found {
            if d.len() >= DICT_MAX {
                return None;
            }
            let e = vstd::slice::slice_to_vec(v);
            let ghost before = d@;
            d.insert(j, e);
            proof {
                lemma_insert_sorted(before, j as int, e);
                assert forall|q: int| 0 <= q < i implies dict_has(d@, #[trigger] src_text(o@, b@, q)) by {
                    lemma_insert_has(before, j as int, e, src_text(o@, b@, q));
                }
                assert(d@[j as int]@ == src_text(o@, b@, i as int));
            }
        }
        proof {
            assert(d@[j as int]@ == src_text(o@, b@, i as int));
            assert(dict_has(d@, src_text(o@, b@, i as int)));
        }
        i += 1;
    }
    Some(d)
}

/// The entries as U32 offsets (from 0) and bytes; `None` when the bytes do not fit U32 offsets.
fn dict_flatten(d: &Vec<Vec<u8>>) -> (r: Option<(Vec<u32>, Vec<u8>)>)
    ensures
        r matches Some((offs, bytes)) ==> {
            &&& offs@.len() == d@.len() + 1
            &&& text32_wf(offs@, bytes@, d@.len() as int)
            &&& forall|x: int| 0 <= x < d@.len() ==> #[trigger] entry32_at(offs@, bytes@, x) == d@[x]@
        },
{
    let mut offs: Vec<u32> = Vec::new();
    offs.push(0);
    let mut bytes: Vec<u8> = Vec::new();
    let mut x: usize = 0;
    while x < d.len()
        invariant
            x <= d@.len(),
            offs@.len() == x + 1,
            offs@[x as int] == bytes@.len(),
            bytes@.len() <= u32::MAX,
            forall|y: int| 0 <= y < x ==> #[trigger] offs@[y] <= offs@[y + 1] <= bytes@.len(),
            forall|y: int| 0 <= y < x ==> #[trigger] entry32_at(offs@, bytes@, y) == d@[y]@,
        decreases d@.len() - x,
    {
        let e = d[x].as_slice();
        let len = e.len();
        if len > (u32::MAX as usize) - bytes.len() {
            return None;
        }
        let ghost (ob, oo) = (bytes@, offs@);
        let mut k: usize = 0;
        while k < len
            invariant
                len == e@.len(),
                k <= len,
                bytes@ == ob + e@.subrange(0, k as int),
            decreases len - k,
        {
            bytes.push(e[k]);
            k += 1;
            assert(bytes@ =~= ob + e@.subrange(0, k as int));
        }
        assert(e@.subrange(0, len as int) =~= e@);
        offs.push(bytes.len() as u32);
        proof {
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] offs@[y] <= offs@[y + 1] <= bytes@.len() by {
                if y < x {
                    assert(offs@[y] == oo[y] && offs@[y + 1] == oo[y + 1]);
                }
            }
            assert forall|y: int| 0 <= y < x + 1 implies #[trigger] entry32_at(offs@, bytes@, y) == d@[y]@ by {
                if y < x {
                    assert(offs@[y] == oo[y] && offs@[y + 1] == oo[y + 1]);
                    assert(oo[y + 1] <= ob.len());
                    assert(bytes@.subrange(oo[y] as int, oo[y + 1] as int) =~= ob.subrange(oo[y] as int, oo[y + 1] as int));
                    assert(entry32_at(oo, ob, y) == d@[y]@);
                } else {
                    assert(offs@[y] == ob.len() && offs@[y + 1] == bytes@.len());
                    assert(bytes@.subrange(ob.len() as int, bytes@.len() as int) =~= e@);
                }
            }
        }
        x += 1;
    }
    Some((offs, bytes))
}

/// Pass 2: the code of every row's value in the dictionary.
fn dict_codes(o: &[i64], b: &[u8], d: &Vec<Vec<u8>>) -> (codes: Vec<u8>)
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
        d@.len() <= DICT_MAX,
        dsorted(d@),
        forall|i: int| 0 <= i < o@.len() - 1 ==> dict_has(d@, #[trigger] src_text(o@, b@, i)),
    ensures
        codes@.len() == o@.len() - 1,
        forall|i: int| 0 <= i < o@.len() - 1 ==> (#[trigger] codes@[i] as int) < d@.len() && d@[codes@[i] as int]@ == src_text(o@, b@, i),
{
    let n = o.len() - 1;
    let mut codes: Vec<u8> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == o@.len() - 1,
            src_text_ok(o@, b@, n as int),
            d@.len() <= DICT_MAX,
            dsorted(d@),
            forall|q: int| 0 <= q < n ==> dict_has(d@, #[trigger] src_text(o@, b@, q)),
            i <= n,
            codes@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] codes@[q] as int) < d@.len() && d@[codes@[q] as int]@ == src_text(o@, b@, q),
        decreases n - i,
    {
        let v = src_row(o, b, i);
        let (j, found) = dict_position(d, v);
        if !found {
            proof {
                assert(dict_has(d@, src_text(o@, b@, i as int)));
                lemma_scan_finds(d@, v@, j as int);
            }
        }
        codes.push(j as u8);
        i += 1;
    }
    codes
}

/// A sorted dictionary encoding of a source text column, when it has at most `DICT_MAX` distinct values whose
/// bytes fit U32 offsets: row `i` is entry `codes[i]`.
pub fn dict_encode(o: &[i64], b: &[u8]) -> (r: Option<(Vec<u8>, Vec<u32>, Vec<u8>)>)
    requires
        o@.len() >= 1,
        src_text_ok(o@, b@, o@.len() - 1),
    ensures
        r matches Some((codes, offs, bytes)) ==> {
            &&& sdict_wf(codes@, offs@, bytes@, o@.len() - 1)
            &&& forall|i: int| 0 <= i < o@.len() - 1 ==> #[trigger] entry32_at(offs@, bytes@, codes@[i] as int) == src_text(o@, b@, i)
        },
{
    let d = match dict_collect(o, b) {
        Some(d) => d,
        None => return None,
    };
    let (offs, bytes) = match dict_flatten(&d) {
        Some(p) => p,
        None => return None,
    };
    let codes = dict_codes(o, b, &d);
    proof {
        let n = o@.len() - 1;
        assert forall|a: int, c: int| 0 <= a < c < offs@.len() - 1
            implies lex_cmp(#[trigger] entry32_at(offs@, bytes@, a), #[trigger] entry32_at(offs@, bytes@, c)) < 0 by {
            assert(lex_cmp(d@[a]@, d@[c]@) < 0);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] entry32_at(offs@, bytes@, codes@[i] as int) == src_text(o@, b@, i) by {
            assert((codes@[i] as int) < d@.len());
        }
        assert forall|i: int| 0 <= i < n implies (#[trigger] codes@[i] as int) < offs@.len() - 1 by {
        }
    }
    Some((codes, offs, bytes))
}

} // verus!
