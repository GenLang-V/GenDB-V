//! GROUP BY, aggregation without GROUP BY and DISTINCT over a tuple list: hash grouping on the key values, with
//! the aggregates accumulated per group, proved bag-equal to SQLSpec's `group_rows` / `agg_row` / `distinct_rows`.
//!
//! Grouping is structural (`sval_same`) on key tuples whose positions are exact: a run-time check that every non-NULL
//! value of one key position has one type tag (variant and numeric scale), under which SQL "not distinct" is
//! structural equality (`bridge::equality::lemma_val_not_distinct_structural`). The groups are kept in an
//! open-addressing hash table of tuples (`KeySet`), in first-occurrence order; the per-group accumulators live in
//! flat vectors indexed by `group * aggregates + aggregate` (`Accs`). The result in tuple-list order is SQLSpec's
//! operator over the list's rows; the bag congruences of `engine_link::congruence` carry it to the canonical order.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::spec::eval::*;
use crate::exec::ast::*;
use crate::spec::int::*;
use crate::spec::numeric::*;
use crate::spec::scalar::*;
use crate::spec::relation::*;
use crate::spec::equality::*;
use crate::spec::aggs::minmax::*;
use crate::spec::aggs::avg::*;
use crate::exec::value::*;
use crate::engine_link::order_free::*;
use crate::bridge::collect::lemma_collect_all;
use crate::engine_link::ops::*;
use crate::exec::relational::domain::{agg_value_results, agg_args_results, group_input_results, lemma_group_input_results};
use crate::engine_link::congruence::*;
use crate::agent::values::sql_values::*;
use crate::agent::relations::inputs_and_tuples::*;
use crate::agent::expressions::row_evaluation::*;
use crate::agent::support::hash_mixing::mix64;

verus! {

// =========================================================================================== tuple hashing

pub open spec fn bytes_mix(b: Seq<u8>) -> u64
    decreases b.len(),
{
    if b.len() == 0 { 0xcbf2_9ce4_8422_2325u64 } else { mix64(bytes_mix(b.drop_last()), b.last() as u64) }
}

/// The hash of one value (a function of the value, so structurally equal values hash equally).
pub open spec fn vhash(v: Val) -> u64 {
    match v {
        Val::Null => 0x2545_f491_4f6c_dd1du64,
        Val::Bool(b) => if b { 2 } else { 3 },
        Val::Int(x) => x as u64,
        Val::Num { coeff, scale } => (coeff as u64) ^ (scale as u64).wrapping_mul(0x0100_0000_01b3u64),
        Val::Date(d) => (d as u64) ^ 0x5bd1_e995u64,
        Val::Ts(t) => (t as u64) ^ 0x27d4_eb2fu64,
        Val::Text(b) => bytes_mix(b),
    }
}

pub open spec fn fold_hash(vs: Seq<Val>) -> u64
    decreases vs.len(),
{
    if vs.len() == 0 { 7 } else { mix64(fold_hash(vs.drop_last()), vhash(vs.last())) }
}

/// The final avalanche of a hash (MurmurHash3's `fmix64`), so that the low bits used for slots depend on every bit.
pub open spec fn fmix(h: u64) -> u64 {
    let a = h ^ (h >> 33u64);
    let b = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let c = b ^ (b >> 33u64);
    let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    d ^ (d >> 33u64)
}

pub open spec fn tuple_hash(vs: Seq<Val>) -> u64 {
    fmix(fold_hash(vs))
}

fn vhash_exec<'a>(v: SVal<'a>) -> (r: u64)
    ensures r == vhash(v@),
{
    match v {
        SVal::Null => 0x2545_f491_4f6c_dd1du64,
        SVal::Bool(b) => if b { 2 } else { 3 },
        SVal::Int(x) => x as u64,
        SVal::Num(c, sc) => (c as u64) ^ (sc as u64).wrapping_mul(0x0100_0000_01b3u64),
        SVal::Date(d) => (d as u64) ^ 0x5bd1_e995u64,
        SVal::Ts(t) => (t as u64) ^ 0x27d4_eb2fu64,
        SVal::Text(b) => {
            let n = b.len();
            let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
            let mut i: usize = 0;
            while i < n
                invariant
                    n == b@.len(),
                    i <= n,
                    h == bytes_mix(b@.subrange(0, i as int)),
                decreases n - i,
            {
                proof {
                    let s = b@.subrange(0, i as int + 1);
                    assert(s.drop_last() =~= b@.subrange(0, i as int));
                    assert(s.last() == b@[i as int]);
                }
                h = (h ^ (b[i] as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
                i = i + 1;
            }
            proof {
                assert(b@.subrange(0, n as int) =~= b@);
            }
            h
        },
    }
}

pub fn tuple_hash_exec<'a>(key: &Vec<SVal<'a>>) -> (r: u64)
    ensures r == tuple_hash(svals_view(key@)),
{
    let ghost vs = svals_view(key@);
    let mut h: u64 = 7;
    let mut i: usize = 0;
    while i < key.len()
        invariant
            i <= key@.len(),
            vs == svals_view(key@),
            h == fold_hash(vs.subrange(0, i as int)),
        decreases key@.len() - i,
    {
        proof {
            let s = vs.subrange(0, i as int + 1);
            assert(s.drop_last() =~= vs.subrange(0, i as int));
            assert(s.last() == key@[i as int]@);
        }
        h = (h ^ vhash_exec(key[i])).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
        i = i + 1;
    }
    proof {
        assert(vs.subrange(0, i as int) =~= vs);
    }
    let a = h ^ (h >> 33u64);
    let b = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
    let c = b ^ (b >> 33u64);
    let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
    d ^ (d >> 33u64)
}

// =========================================================================================== type tags

pub open spec fn vals_tagged(vs: Seq<Val>, t: (u8, u32)) -> bool {
    forall|i: int| 0 <= i < vs.len() ==> has_tag(#[trigger] vs[i], t)
}

pub fn tag_of<'a>(v: SVal<'a>) -> (r: (u8, u32))
    ensures tag_view(r) == vtag(v@),
{
    match v {
        SVal::Null => (0, 0),
        SVal::Bool(_) => (1, 0),
        SVal::Int(_) => (2, 0),
        SVal::Num(_, s) => (3, s),
        SVal::Date(_) => (4, 0),
        SVal::Ts(_) => (5, 0),
        SVal::Text(_) => (6, 0),
    }
}

/// The running tag of a column after value `v`: unchanged by NULL, set by the first non-NULL value, `None` when `v`
/// has another tag.
pub fn tag_step<'a>(t: (u8, u32), v: SVal<'a>) -> (r: Option<(u8, u32)>)
    ensures
        r matches Some(t2) ==> {
            &&& t2 == t || t.0 == 0
            &&& has_tag(v@, t2)
            &&& (v@ is Null ==> t2 == t)
        },
{
    let vt = tag_of(v);
    if vt.0 == 0 {
        Some(t)
    } else if t.0 == 0 {
        Some(vt)
    } else if t.0 == vt.0 && t.1 == vt.1 {
        Some(t)
    } else {
        None
    }
}

pub proof fn lemma_unset_tag_nulls(vs: Seq<Val>, t: (u8, u32))
    requires vals_tagged(vs, t), t.0 == 0,
    ensures forall|i: int| 0 <= i < vs.len() ==> #[trigger] vs[i] is Null,
{
    assert forall|i: int| 0 <= i < vs.len() implies #[trigger] vs[i] is Null by {
        assert(has_tag(vs[i], t));
    }
}

pub proof fn lemma_retag(vs: Seq<Val>, t: (u8, u32), t2: (u8, u32))
    requires vals_tagged(vs, t), t2 == t || t.0 == 0,
    ensures vals_tagged(vs, t2),
{
    if t.0 == 0 {
        lemma_unset_tag_nulls(vs, t);
    }
}

pub proof fn lemma_tag_same_type(a: Val, b: Val, t: (u8, u32))
    requires has_tag(a, t), has_tag(b, t),
    ensures crate::bridge::equality::same_exact_type(a, b),
{
}

/// On values with one tag, SQL "not distinct" is structural equality.
pub proof fn lemma_tag_not_distinct(a: Val, b: Val, t: (u8, u32))
    requires has_tag(a, t), has_tag(b, t),
    ensures crate::spec::equality::val_not_distinct(a, b) == (a == b),
{
    lemma_tag_same_type(a, b, t);
    crate::bridge::equality::lemma_val_not_distinct_structural(a, b);
}

// =========================================================================================== probe sequences

pub open spec fn next_slot(s: int, cap: int) -> int {
    if s + 1 >= cap { 0 } else { s + 1 }
}

pub open spec fn probe(home: int, t: nat, cap: int) -> int
    decreases t,
{
    if t == 0 { home } else { next_slot(probe(home, (t - 1) as nat, cap), cap) }
}

pub open spec fn home_of(h: u64, cap: int) -> int {
    (h & ((cap - 1) as u64)) as int
}

pub proof fn lemma_probe_range(home: int, t: nat, cap: int)
    requires 0 <= home < cap,
    ensures 0 <= probe(home, t, cap) < cap,
    decreases t,
{
    if t > 0 {
        lemma_probe_range(home, (t - 1) as nat, cap);
    }
}

pub proof fn lemma_home_range(h: u64, cap: int)
    requires 1 <= cap <= 0x1_0000_0000,
    ensures 0 <= home_of(h, cap) < cap,
{
    let m = (cap - 1) as u64;
    assert(h & m <= m) by (bit_vector);
}

pub proof fn lemma_grid(g: int, p: int, w: int, n: int)
    requires 0 <= g < n, 0 <= p < w,
    ensures 0 <= g * w, g * w + p < n * w, g * w + w <= n * w,
{
    assert(g * w + w <= n * w) by (nonlinear_arith) requires 0 <= g < n, 0 <= w;
    assert(0 <= g * w) by (nonlinear_arith) requires 0 <= g, 0 <= w;
}

pub proof fn lemma_grid_inj(g1: int, p1: int, g2: int, p2: int, w: int)
    requires 0 <= g1, 0 <= g2, 0 <= p1 < w, 0 <= p2 < w, g1 * w + p1 == g2 * w + p2,
    ensures g1 == g2, p1 == p2,
{
    if g1 < g2 {
        assert(g1 * w + w <= g2 * w) by (nonlinear_arith) requires g1 < g2, 0 <= w;
    } else if g2 < g1 {
        assert(g2 * w + w <= g1 * w) by (nonlinear_arith) requires g2 < g1, 0 <= w;
    }
}

pub proof fn lemma_grid_succ(n: int, w: int)
    ensures (n + 1) * w == n * w + w,
{
    assert((n + 1) * w == n * w + w) by (nonlinear_arith);
}

// =========================================================================================== hash set of tuples

/// The id marking an empty slot.
pub const EMPTY_SLOT: u32 = 0xffff_ffff;
/// Largest number of slots of a tuple set.
pub const MAX_SLOTS: usize = 0x4000_0000;

/// A set of distinct tuples of `width` values, numbered in insertion order: tuple `g` is `vals[g * width ..
/// (g + 1) * width]`, with its hash `hashes[g]`; `slots` is an open-addressing table (linear probing) of tuple ids.
pub struct KeySet<'a> {
    pub width: usize,
    pub len: usize,
    pub vals: Vec<SVal<'a>>,
    pub hashes: Vec<u64>,
    pub slots: Vec<u32>,
    /// The probe distance of every tuple from its home slot.
    pub dist: Ghost<Seq<nat>>,
}

pub open spec fn ks_key<'a>(s: &KeySet<'a>, g: int) -> Seq<Val> {
    Seq::new(s.width as nat, |p: int| s.vals@[g * s.width + p]@)
}

pub open spec fn ks_keys<'a>(s: &KeySet<'a>) -> Seq<Seq<Val>> {
    Seq::new(s.len as nat, |g: int| ks_key(s, g))
}

pub open spec fn ks_home<'a>(s: &KeySet<'a>, g: int) -> int {
    home_of(s.hashes@[g], s.slots@.len() as int)
}

#[verifier::opaque]
pub open spec fn ks_wf<'a>(s: &KeySet<'a>) -> bool {
    let cap = s.slots@.len() as int;
    &&& s.vals@.len() == s.len * s.width
    &&& s.hashes@.len() == s.len
    &&& s.dist@.len() == s.len
    &&& 2 <= cap <= MAX_SLOTS
    &&& 2 * s.len < cap
    &&& svals_ok(s.vals@)
    &&& forall|g: int| 0 <= g < s.len ==> #[trigger] s.hashes@[g] == tuple_hash(ks_key(s, g))
    &&& forall|g1: int, g2: int| 0 <= g1 < s.len && 0 <= g2 < s.len && g1 != g2 ==>
            #[trigger] ks_key(s, g1) != #[trigger] ks_key(s, g2)
    &&& forall|i: int| 0 <= i < cap ==> #[trigger] s.slots@[i] == EMPTY_SLOT || (s.slots@[i] as int) < s.len
    &&& forall|g: int| 0 <= g < s.len ==>
            (#[trigger] s.dist@[g]) < cap && s.slots@[probe(ks_home(s, g), s.dist@[g], cap)] as int == g
    &&& forall|g: int, t: nat| 0 <= g < s.len && t < s.dist@[g] ==>
            s.slots@[#[trigger] probe(ks_home(s, g), t, cap)] != EMPTY_SLOT
}

pub proof fn lemma_ks_facts<'a>(s: &KeySet<'a>)
    requires ks_wf(s),
    ensures
        s.vals@.len() == s.len * s.width,
        s.hashes@.len() == s.len,
        2 <= s.slots@.len() <= MAX_SLOTS,
        2 * s.len < s.slots@.len(),
        svals_ok(s.vals@),
        forall|g: int| 0 <= g < s.len ==> #[trigger] s.hashes@[g] == tuple_hash(ks_key(s, g)),
{
    reveal(ks_wf);
}

pub fn ks_new<'a>(width: usize) -> (s: KeySet<'a>)
    ensures ks_wf(&s), s.width == width, s.len == 0,
{
    reveal(ks_wf);
    let mut slots: Vec<u32> = Vec::with_capacity(16);
    let mut i: usize = 0;
    while i < 16
        invariant i <= 16, slots@.len() == i, forall|k: int| 0 <= k < i ==> slots@[k] == EMPTY_SLOT,
        decreases 16 - i,
    {
        slots.push(EMPTY_SLOT);
        i = i + 1;
    }
    let s = KeySet { width, len: 0, vals: Vec::new(), hashes: Vec::new(), slots, dist: Ghost(Seq::empty()) };
    proof {
        assert(0 * width == 0) by (nonlinear_arith);
    }
    s
}

pub fn ks_val<'a>(s: &KeySet<'a>, g: usize, p: usize) -> (r: SVal<'a>)
    requires ks_wf(s), g < s.len, p < s.width,
    ensures r@ == ks_keys(s)[g as int][p as int], sval_ok(r),
{
    reveal(ks_wf);
    let nv = s.vals.len();
    proof {
        lemma_grid(g as int, p as int, s.width as int, s.len as int);
    }
    s.vals[g * s.width + p]
}

fn tuple_eq_at<'a>(vals: &Vec<SVal<'a>>, base: usize, key: &Vec<SVal<'a>>) -> (r: bool)
    requires base + key@.len() <= vals@.len(),
    ensures r == (Seq::new(key@.len(), |p: int| vals@[base + p]@) == svals_view(key@)),
{
    let n = key.len();
    let nv = vals.len();
    let ghost a = Seq::new(key@.len(), |p: int| vals@[base + p]@);
    let ghost b = svals_view(key@);
    let mut p: usize = 0;
    while p < n
        invariant
            n == key@.len(),
            nv == vals@.len(),
            base + n <= vals@.len(),
            p <= n,
            a == Seq::new(key@.len(), |p: int| vals@[base + p]@),
            b == svals_view(key@),
            forall|q: int| 0 <= q < p ==> a[q] == b[q],
        decreases n - p,
    {
        if !sval_same(vals[base + p], key[p]) {
            proof {
                assert(a[p as int] != b[p as int]);
            }
            return false;
        }
        p = p + 1;
    }
    proof {
        assert(a =~= b);
    }
    true
}

fn find_empty(slots: &Vec<u32>, home: usize) -> (r: Option<(usize, usize)>)
    requires home < slots@.len(),
    ensures
        r matches Some((pos, t)) ==> {
            &&& t < slots@.len()
            &&& pos as int == probe(home as int, t as nat, slots@.len() as int)
            &&& slots@[pos as int] == EMPTY_SLOT
            &&& forall|u: nat| u < t ==> slots@[#[trigger] probe(home as int, u, slots@.len() as int)] != EMPTY_SLOT
        },
{
    let cap = slots.len();
    let mut pos = home;
    let mut t: usize = 0;
    while t < cap
        invariant
            cap == slots@.len(),
            home < cap,
            t <= cap,
            pos < cap,
            pos as int == probe(home as int, t as nat, cap as int),
            forall|u: nat| u < t ==> slots@[#[trigger] probe(home as int, u, cap as int)] != EMPTY_SLOT,
        decreases cap - t,
    {
        if slots[pos] == EMPTY_SLOT {
            return Some((pos, t));
        }
        proof {
            assert(probe(home as int, (t + 1) as nat, cap as int) == next_slot(pos as int, cap as int));
        }
        pos = if pos + 1 >= cap { 0 } else { pos + 1 };
        t = t + 1;
    }
    None
}

/// Rebuild the slot table at twice the size (the tuples and their ids unchanged).
fn ks_grow<'a>(s: &mut KeySet<'a>) -> (ok: bool)
    requires ks_wf(old(s)),
    ensures
        ok ==> ks_wf(final(s)) && ks_keys(final(s)) == ks_keys(old(s)) && final(s).width == old(s).width
            && final(s).len == old(s).len && 2 * (final(s).len + 1) < final(s).slots@.len(),
{
    reveal(ks_wf);
    let cap = s.slots.len();
    if cap > MAX_SLOTS / 2 {
        return false;
    }
    let ncap = cap * 2;
    let mut ns: Vec<u32> = Vec::with_capacity(ncap);
    let mut i: usize = 0;
    while i < ncap
        invariant i <= ncap, ns@.len() == i, forall|k: int| 0 <= k < i ==> ns@[k] == EMPTY_SLOT,
        decreases ncap - i,
    {
        ns.push(EMPTY_SLOT);
        i = i + 1;
    }
    let ghost mut nd: Seq<nat> = Seq::empty();
    let mask = (ncap - 1) as u64;
    let n = s.len;
    let mut g: usize = 0;
    while g < n
        invariant
            ks_wf(s),
            n == s.len,
            ncap == 2 * s.slots@.len(),
            ncap <= MAX_SLOTS,
            mask == (ncap - 1) as u64,
            g <= n,
            ns@.len() == ncap,
            nd.len() == g,
            forall|k: int| 0 <= k < ncap ==> #[trigger] ns@[k] == EMPTY_SLOT || (ns@[k] as int) < g,
            forall|x: int| 0 <= x < g ==>
                (#[trigger] nd[x]) < ncap && ns@[probe(home_of(s.hashes@[x], ncap as int), nd[x], ncap as int)] as int == x,
            forall|x: int, t: nat| 0 <= x < g && t < nd[x] ==>
                ns@[#[trigger] probe(home_of(s.hashes@[x], ncap as int), t, ncap as int)] != EMPTY_SLOT,
        decreases n - g,
    {
        proof {
            lemma_ks_facts(s);
        }
        let h = s.hashes[g];
        let home = (h & mask) as usize;
        proof {
            lemma_home_range(h, ncap as int);
        }
        match find_empty(&ns, home) {
            None => {
                return false;
            },
            Some((pos, t)) => {
                let ghost before = ns@;
                proof {
                    lemma_probe_range(home as int, t as nat, ncap as int);
                }
                ns[pos] = g as u32;
                proof {
                    nd = nd.push(t as nat);
                    assert forall|x: int| 0 <= x < g + 1 implies
                        (#[trigger] nd[x]) < ncap && ns@[probe(home_of(s.hashes@[x], ncap as int), nd[x], ncap as int)] as int == x by {
                        if x < g {
                            let px = probe(home_of(s.hashes@[x], ncap as int), nd[x], ncap as int);
                            assert(before[px] as int == x);
                            assert(px != pos);
                        }
                    }
                    assert forall|x: int, u: nat| 0 <= x < g + 1 && u < nd[x] implies
                        ns@[#[trigger] probe(home_of(s.hashes@[x], ncap as int), u, ncap as int)] != EMPTY_SLOT by {
                        let px = probe(home_of(s.hashes@[x], ncap as int), u, ncap as int);
                        if x < g {
                            assert(before[px] != EMPTY_SLOT);
                        } else {
                            assert(before[px] != EMPTY_SLOT);
                        }
                    }
                    assert forall|k: int| 0 <= k < ncap implies #[trigger] ns@[k] == EMPTY_SLOT || (ns@[k] as int) < g + 1 by {
                        if k != pos {
                            assert(before[k] == ns@[k]);
                        }
                    }
                }
                g = g + 1;
            },
        }
    }
    s.slots = ns;
    s.dist = Ghost(nd);
    proof {
        assert(ks_keys(s) =~= ks_keys(old(s)));
        assert forall|x: int| 0 <= x < s.len implies (#[trigger] s.dist@[x]) < ncap
            && s.slots@[probe(ks_home(s, x), s.dist@[x], ncap as int)] as int == x by {}
        assert forall|x: int, t: nat| 0 <= x < s.len && t < s.dist@[x] implies
            s.slots@[#[trigger] probe(ks_home(s, x), t, ncap as int)] != EMPTY_SLOT by {}
        assert forall|x: int| 0 <= x < s.len implies #[trigger] s.hashes@[x] == tuple_hash(ks_key(s, x)) by {
            assert(ks_key(s, x) == ks_key(old(s), x));
        }
        assert forall|g1: int, g2: int| 0 <= g1 < s.len && 0 <= g2 < s.len && g1 != g2 implies
            #[trigger] ks_key(s, g1) != #[trigger] ks_key(s, g2) by {
            assert(ks_key(s, g1) == ks_key(old(s), g1));
            assert(ks_key(s, g2) == ks_key(old(s), g2));
        }
    }
    true
}

/// Insert a new tuple at the empty slot `pos`, `t` steps along its probe sequence.
fn ks_insert_at<'a>(s: &mut KeySet<'a>, key: &Vec<SVal<'a>>, h: u64, pos: usize, t: usize)
    requires
        ks_wf(old(s)),
        key@.len() == old(s).width,
        svals_ok(key@),
        h == tuple_hash(svals_view(key@)),
        !ks_keys(old(s)).contains(svals_view(key@)),
        2 * (old(s).len + 1) < old(s).slots@.len(),
        t < old(s).slots@.len(),
        pos as int == probe(home_of(h, old(s).slots@.len() as int), t as nat, old(s).slots@.len() as int),
        pos < old(s).slots@.len(),
        old(s).slots@[pos as int] == EMPTY_SLOT,
        forall|u: nat| u < t ==>
            old(s).slots@[#[trigger] probe(home_of(h, old(s).slots@.len() as int), u, old(s).slots@.len() as int)] != EMPTY_SLOT,
    ensures
        ks_wf(final(s)),
        final(s).width == old(s).width,
        final(s).len == old(s).len + 1,
        ks_keys(final(s)) == ks_keys(old(s)).push(svals_view(key@)),
{
    reveal(ks_wf);
    let ghost s0 = *s;
    let ghost kv = svals_view(key@);
    let ghost cap = s.slots@.len() as int;
    let n = s.len;
    let w = s.width;
    s.slots[pos] = n as u32;
    s.hashes.push(h);
    let mut p: usize = 0;
    proof {
        lemma_grid_succ(n as int, w as int);
    }
    while p < w
        invariant
            w == key@.len(),
            p <= w,
            s.vals@.len() == n * w + p,
            forall|i: int| 0 <= i < n * w ==> #[trigger] s.vals@[i] == s0.vals@[i],
            forall|q: int| 0 <= q < p ==> s.vals@[n * w + q] == key@[q],
            svals_ok(s.vals@),
            svals_ok(key@),
        decreases w - p,
    {
        s.vals.push(key[p]);
        p = p + 1;
    }
    s.len = n + 1;
    s.dist = Ghost(s.dist@.push(t as nat));
    proof {
        assert forall|g: int| 0 <= g < n implies #[trigger] ks_key(s, g) == ks_key(&s0, g) by {
            assert forall|q: int| 0 <= q < w implies #[trigger] ks_key(s, g)[q] == ks_key(&s0, g)[q] by {
                lemma_grid(g, q, w as int, n as int);
            }
            assert(ks_key(s, g) =~= ks_key(&s0, g));
        }
        assert(ks_key(s, n as int) =~= kv);
        assert(ks_keys(s) =~= ks_keys(&s0).push(kv));
        assert forall|g: int| 0 <= g < s.len implies #[trigger] s.hashes@[g] == tuple_hash(ks_key(s, g)) by {}
        assert forall|g1: int, g2: int| 0 <= g1 < s.len && 0 <= g2 < s.len && g1 != g2 implies
            #[trigger] ks_key(s, g1) != #[trigger] ks_key(s, g2) by {
            if g1 == n {
                assert(ks_keys(&s0)[g2] == ks_key(&s0, g2));
            } else if g2 == n {
                assert(ks_keys(&s0)[g1] == ks_key(&s0, g1));
            }
        }
        assert forall|i: int| 0 <= i < cap implies #[trigger] s.slots@[i] == EMPTY_SLOT || (s.slots@[i] as int) < s.len by {
            if i != pos {
                assert(s.slots@[i] == s0.slots@[i]);
            }
        }
        assert forall|g: int| 0 <= g < s.len implies
            (#[trigger] s.dist@[g]) < cap && s.slots@[probe(ks_home(s, g), s.dist@[g], cap)] as int == g by {
            if g < n {
                let pg = probe(ks_home(&s0, g), s0.dist@[g], cap);
                assert(s0.slots@[pg] as int == g);
                assert(pg != pos);
                assert(ks_home(s, g) == ks_home(&s0, g));
            }
        }
        assert forall|g: int, u: nat| 0 <= g < s.len && u < s.dist@[g] implies
            s.slots@[#[trigger] probe(ks_home(s, g), u, cap)] != EMPTY_SLOT by {
            if g < n {
                assert(ks_home(s, g) == ks_home(&s0, g));
                let pg = probe(ks_home(&s0, g), u, cap);
                assert(s0.slots@[pg] != EMPTY_SLOT);
            } else {
                let pg = probe(home_of(h, cap), u, cap);
                assert(s0.slots@[pg] != EMPTY_SLOT);
            }
        }
    }
}

/// A probe that reached an empty slot past tuples other than `kv` shows `kv` absent.
proof fn lemma_probe_absent<'a>(s: &KeySet<'a>, kv: Seq<Val>, h: u64, home: int, t: nat)
    requires
        ks_wf(s),
        h == tuple_hash(kv),
        home == home_of(h, s.slots@.len() as int),
        s.slots@[probe(home, t, s.slots@.len() as int)] == EMPTY_SLOT,
        forall|u: nat| u < t ==> {
            let q = #[trigger] probe(home, u, s.slots@.len() as int);
            s.slots@[q] != EMPTY_SLOT && ks_key(s, s.slots@[q] as int) != kv
        },
    ensures !ks_keys(s).contains(kv),
{
    reveal(ks_wf);
    let cap = s.slots@.len() as int;
    if ks_keys(s).contains(kv) {
        let g = choose|g: int| 0 <= g < ks_keys(s).len() && ks_keys(s)[g] == kv;
        assert(ks_key(s, g) == kv);
        assert(s.hashes@[g] == h);
        assert(ks_home(s, g) == home);
        let d = s.dist@[g];
        if d < t {
            let q = probe(home, d, cap);
            assert(s.slots@[q] as int == g);
        } else if d == t {
            assert(s.slots@[probe(home, t, cap)] as int == g);
        } else {
            assert(s.slots@[probe(ks_home(s, g), t, cap)] != EMPTY_SLOT);
        }
    }
}

proof fn lemma_slot_id<'a>(s: &KeySet<'a>, pos: int)
    requires ks_wf(s), 0 <= pos < s.slots@.len(), s.slots@[pos] != EMPTY_SLOT,
    ensures
        (s.slots@[pos] as int) < s.len,
        (s.slots@[pos] as int) * s.width + s.width <= s.vals@.len(),
        0 <= (s.slots@[pos] as int) * s.width,
{
    reveal(ks_wf);
    let g = s.slots@[pos] as int;
    assert(g < s.len);
    let w = s.width as int;
    assert(g * w + w <= s.len * w) by (nonlinear_arith) requires 0 <= g < s.len, 0 <= w;
    assert(0 <= g * w) by (nonlinear_arith) requires 0 <= g, 0 <= w;
}

proof fn lemma_probe_continue<'a>(s: &KeySet<'a>, kv: Seq<Val>, home: int, t: nat)
    requires
        ks_wf(s),
        0 <= home < s.slots@.len(),
        s.slots@[probe(home, t, s.slots@.len() as int)] != EMPTY_SLOT,
        ks_key(s, s.slots@[probe(home, t, s.slots@.len() as int)] as int) != kv,
        forall|u: nat| u < t ==> {
            let q = #[trigger] probe(home, u, s.slots@.len() as int);
            s.slots@[q] != EMPTY_SLOT && ks_key(s, s.slots@[q] as int) != kv
        },
    ensures
        probe(home, (t + 1) as nat, s.slots@.len() as int) == next_slot(probe(home, t, s.slots@.len() as int), s.slots@.len() as int),
        forall|u: nat| u < t + 1 ==> {
            let q = #[trigger] probe(home, u, s.slots@.len() as int);
            s.slots@[q] != EMPTY_SLOT && ks_key(s, s.slots@[q] as int) != kv
        },
{
}

/// The outcome of probing for a tuple: its id, or the empty slot (and its distance) where it would go.
pub enum Probe {
    Found(usize),
    Empty(usize, usize),
}

fn ks_probe<'a>(s: &KeySet<'a>, key: &Vec<SVal<'a>>, h: u64) -> (r: Option<Probe>)
    requires
        ks_wf(s),
        key@.len() == s.width,
        h == tuple_hash(svals_view(key@)),
    ensures
        r matches Some(Probe::Found(g)) ==> g < s.len && ks_keys(s)[g as int] == svals_view(key@),
        r matches Some(Probe::Empty(pos, t)) ==> {
            let cap = s.slots@.len() as int;
            &&& !ks_keys(s).contains(svals_view(key@))
            &&& t < cap && pos < cap
            &&& pos as int == probe(home_of(h, cap), t as nat, cap)
            &&& s.slots@[pos as int] == EMPTY_SLOT
            &&& forall|u: nat| u < t ==> s.slots@[#[trigger] probe(home_of(h, cap), u, cap)] != EMPTY_SLOT
        },
{
    let ghost kv = svals_view(key@);
    proof {
        lemma_ks_facts(s);
    }
    let cap = s.slots.len();
    let nv = s.vals.len();
    let mask = (cap - 1) as u64;
    proof {
        lemma_home_range(h, cap as int);
    }
    let home = (h & mask) as usize;
    let w = s.width;
    let mut pos = home;
    let mut t: usize = 0;
    while t < cap
        invariant
            ks_wf(s),
            s.width == w,
            w == key@.len(),
            kv == svals_view(key@),
            h == tuple_hash(kv),
            cap == s.slots@.len(),
            nv == s.vals@.len(),
            home as int == home_of(h, cap as int),
            home < cap,
            t <= cap,
            pos < cap,
            pos as int == probe(home as int, t as nat, cap as int),
            forall|u: nat| u < t ==> {
                let q = #[trigger] probe(home as int, u, cap as int);
                s.slots@[q] != EMPTY_SLOT && ks_key(s, s.slots@[q] as int) != kv
            },
        decreases cap - t,
    {
        let e = s.slots[pos];
        if e == EMPTY_SLOT {
            proof {
                lemma_probe_absent(s, kv, h, home as int, t as nat);
            }
            return Some(Probe::Empty(pos, t));
        }
        let g = e as usize;
        proof {
            lemma_slot_id(s, pos as int);
            lemma_ks_facts(s);
        }
        let hg = s.hashes[g];
        if hg == h {
            if tuple_eq_at(&s.vals, g * w, key) {
                proof {
                    assert(Seq::new(key@.len(), |p: int| s.vals@[g * w + p]@) =~= ks_key(s, g as int));
                }
                return Some(Probe::Found(g));
            }
            proof {
                assert(Seq::new(key@.len(), |p: int| s.vals@[g * w + p]@) =~= ks_key(s, g as int));
            }
        } else {
            proof {
                assert(s.hashes@[g as int] == tuple_hash(ks_key(s, g as int)));
            }
        }
        proof {
            lemma_probe_continue(s, kv, home as int, t as nat);
        }
        pos = if pos + 1 >= cap { 0 } else { pos + 1 };
        t = t + 1;
    }
    None
}

/// The id of `key` in the set, inserting it as a new tuple when absent (`fresh`); `None` when the table is full.
pub fn ks_find_or_insert<'a>(s: &mut KeySet<'a>, key: &Vec<SVal<'a>>, h: u64) -> (r: Option<(usize, bool)>)
    requires
        ks_wf(old(s)),
        key@.len() == old(s).width,
        svals_ok(key@),
        h == tuple_hash(svals_view(key@)),
    ensures
        r matches Some((g, fresh)) ==> {
            &&& ks_wf(final(s))
            &&& final(s).width == old(s).width
            &&& fresh == !ks_keys(old(s)).contains(svals_view(key@))
            &&& ks_keys(final(s)) == if fresh { ks_keys(old(s)).push(svals_view(key@)) } else { ks_keys(old(s)) }
            &&& g < final(s).len
            &&& ks_keys(final(s))[g as int] == svals_view(key@)
        },
{
    let ghost kv = svals_view(key@);
    proof {
        lemma_ks_facts(s);
    }
    if 2 * (s.len + 1) >= s.slots.len() {
        if !ks_grow(s) {
            return None;
        }
    }
    match ks_probe(s, key, h) {
        None => None,
        Some(Probe::Found(g)) => Some((g, false)),
        Some(Probe::Empty(pos, t)) => {
            let n = s.len;
            ks_insert_at(s, key, h, pos, t);
            proof {
                assert(ks_keys(s)[n as int] == kv);
            }
            Some((n, true))
        },
    }
}

// =========================================================================================== sequence helpers

pub proof fn lemma_push_split<A>(vs: Seq<A>, v: A)
    ensures vs.push(v).drop_last() == vs, vs.push(v).last() == v, vs.push(v).len() == vs.len() + 1,
{
    assert(vs.push(v).drop_last() =~= vs);
}

pub proof fn lemma_contains_push<A>(s: Seq<A>, x: A, y: A)
    ensures s.push(y).contains(x) <==> (s.contains(x) || x == y),
{
    let t = s.push(y);
    if s.contains(x) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
        assert(t[i] == x);
    }
    if x == y {
        assert(t[s.len() as int] == x);
    }
    if t.contains(x) {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == x;
        if i < s.len() {
            assert(s[i] == x);
        }
    }
}

pub proof fn lemma_column_push(rows: Seq<Row>, a: Row, j: int)
    ensures column(rows.push(a), j) == column(rows, j).push(a[j]),
{
    assert(column(rows.push(a), j) =~= column(rows, j).push(a[j]));
}

// =========================================================================================== tagged values

pub proof fn lemma_tagged_push(vs: Seq<Val>, t: (u8, u32), t2: (u8, u32), v: Val)
    requires vals_tagged(vs, t), t2 == t || t.0 == 0, has_tag(v, t2),
    ensures vals_tagged(vs.push(v), t2),
{
    lemma_retag(vs, t, t2);
    assert forall|i: int| 0 <= i < vs.push(v).len() implies has_tag(#[trigger] vs.push(v)[i], t2) by {
        if i < vs.len() {
            assert(vs.push(v)[i] == vs[i]);
        }
    }
}

pub proof fn lemma_tagged_exact(vs: Seq<Val>, t: (u8, u32))
    requires vals_tagged(vs, t),
    ensures vals_exact(vs),
{
    assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && val_not_distinct(#[trigger] vs[i], #[trigger] vs[j])
        implies vs[i] == vs[j] by {
        lemma_tag_not_distinct(vs[i], vs[j], t);
    }
}

pub proof fn lemma_tagged_ordered(vs: Seq<Val>, t: (u8, u32))
    requires vals_tagged(vs, t), t.0 != 1,
    ensures vals_ordered(vs),
{
    assert forall|i: int| 0 <= i < vs.len() implies !(#[trigger] vs[i] is Bool) by {
        assert(has_tag(vs[i], t));
    }
    assert forall|i: int, j: int| 0 <= i < vs.len() && 0 <= j < vs.len() && !(vs[i] is Null) && !(vs[j] is Null)
        implies crate::bridge::typing::val_family(#[trigger] vs[i]) == crate::bridge::typing::val_family(#[trigger] vs[j]) by {
        assert(has_tag(vs[i], t) && has_tag(vs[j], t));
    }
}

pub proof fn lemma_has_vnd_contains(d: Seq<Val>, v: Val, t: (u8, u32))
    requires vals_tagged(d, t), has_tag(v, t),
    ensures has_val_not_distinct(d, v) <==> d.contains(v),
    decreases d.len(),
{
    if d.len() > 0 {
        let di = d.drop_last();
        assert forall|i: int| 0 <= i < di.len() implies has_tag(#[trigger] di[i], t) by {
            assert(di[i] == d[i]);
        }
        lemma_has_vnd_contains(di, v, t);
        assert(has_tag(d[d.len() - 1], t));
        lemma_tag_not_distinct(d.last(), v, t);
        if di.contains(v) {
            let i = choose|i: int| 0 <= i < di.len() && di[i] == v;
            assert(d[i] == v);
        }
        if d.contains(v) && d.last() != v {
            let i = choose|i: int| 0 <= i < d.len() && d[i] == v;
            assert(di[i] == v);
        }
    }
}

pub proof fn lemma_dvals_step(vs: Seq<Val>, v: Val, t: (u8, u32))
    requires vals_tagged(vs.push(v), t), !(v is Null),
    ensures distinct_vals(vs.push(v)) == if vs.contains(v) { distinct_vals(vs) } else { distinct_vals(vs).push(v) },
{
    lemma_push_split(vs, v);
    assert forall|i: int| 0 <= i < vs.len() implies has_tag(#[trigger] vs[i], t) by {
        assert(vs.push(v)[i] == vs[i]);
    }
    assert(has_tag(vs.push(v)[vs.len() as int], t));
    lemma_tagged_exact(vs, t);
    lemma_distinct_vals_exact(vs);
    let d = distinct_vals(vs);
    assert forall|i: int| 0 <= i < d.len() implies has_tag(#[trigger] d[i], t) by {
        assert(d.contains(d[i]));
        let k = choose|k: int| 0 <= k < vs.len() && vs[k] == d[i];
    }
    lemma_has_vnd_contains(d, v, t);
}

pub proof fn lemma_dvals_count(vs: Seq<Val>)
    ensures count_non_null(distinct_vals(vs)) == distinct_vals(vs).len(),
    decreases vs.len(),
{
    if vs.len() > 0 {
        let d = distinct_vals(vs.drop_last());
        lemma_dvals_count(vs.drop_last());
        if !(vs.last() is Null || has_val_not_distinct(d, vs.last())) {
            lemma_push_split(d, vs.last());
        }
    }
}

// =========================================================================================== aggregate accumulators

/// The aggregates accumulated here: every aggregate except DISTINCT aggregates other than COUNT(DISTINCT e).
pub open spec fn agg_supported(a: Agg) -> bool {
    match a {
        Agg::DistinctAgg(inner) => match *inner {
            Agg::Count(_) => true,
            _ => false,
        },
        _ => true,
    }
}

pub fn agg_supported_exec(a: &EAgg) -> (r: bool)
    ensures r == agg_supported(view_agg(*a)),
{
    proof {
        reveal_with_fuel(view_agg, 2);
    }
    match a {
        EAgg::DistinctAgg(inner) => match &**inner {
            EAgg::Count(_) => true,
            _ => false,
        },
        _ => true,
    }
}

/// The SUM / AVG accumulator over `vs`: the non-NULL count and the exact sum (numerics: `num_sum`, the coefficient
/// `s` at the largest scale `sc`).
pub open spec fn sum_rel(kind: NumKind, c: int, s: int, sc: int, vs: Seq<Val>) -> bool {
    &&& all_of_kind(kind, vs)
    &&& c == count_non_null(vs)
    &&& match kind {
        NumKind::Numeric => num_sum(vs) == (s, sc as nat),
        _ => s == int_sum(vs),
    }
}

/// The aggregates whose order-freedom needs exact argument values (one tag): MIN, MAX and DISTINCT aggregates.
pub open spec fn needs_exact(a: Agg) -> bool {
    a is Min || a is Max || a is DistinctAgg
}

/// The accumulator `(c, s, x, sc)` of aggregate `a` over the argument values `vs`.
pub open spec fn cell_rel(a: Agg, c: int, s: int, x: Val, sc: int, vs: Seq<Val>) -> bool {
    match a {
        Agg::CountStar => c == vs.len(),
        Agg::Count(_) => c == count_non_null(vs),
        Agg::Sum { kind, arg } => sum_rel(kind, c, s, sc, vs),
        Agg::Avg { kind, arg } => sum_rel(kind, c, s, sc, vs),
        Agg::Min(_) => extremum(false, vs) == Ok::<Val, SqlError>(x),
        Agg::Max(_) => extremum(true, vs) == Ok::<Val, SqlError>(x),
        Agg::DistinctAgg(_) => c == distinct_vals(vs).len(),
    }
}

/// One accumulator cell: its relation to the values, the values' tag, and the representation facts.
pub open spec fn cell_ok<'a>(a: Agg, c: i64, s: i128, x: SVal<'a>, t: (u8, u32), sc: u32, vs: Seq<Val>) -> bool {
    &&& cell_rel(a, c as int, s as int, x@, sc as int, vs)
    &&& (needs_exact(a) ==> vals_tagged(vs, t))
    &&& sval_ok(x)
    &&& c >= 0
    &&& (a is Min || a is Max) ==> t.0 != 1
}

/// The key of value `v` of COUNT(DISTINCT) aggregate `j` in group `g`.
pub open spec fn dkey(j: int, g: int, v: Val) -> Seq<Val> {
    seq![Val::Int(j), Val::Int(g), v]
}

pub open spec fn dcell_ok(dkeys: Seq<Seq<Val>>, j: int, g: int, vs: Seq<Val>) -> bool {
    forall|v: Val| #![trigger dkeys.contains(dkey(j, g, v))] #![trigger vs.contains(v)]
        dkeys.contains(dkey(j, g, v)) <==> (vs.contains(v) && !(v is Null))
}

pub open spec fn dkeys_ranged(dkeys: Seq<Seq<Val>>, ng: int) -> bool {
    forall|t: int| 0 <= t < dkeys.len() ==> {
        let k = #[trigger] dkeys[t];
        &&& k.len() == 3
        &&& k[1] is Int
        &&& 0 <= k[1]->Int_0 < ng
    }
}

/// Per-group accumulators of `na` aggregates: cell `g * na + j` of `cnt` (count), `sum` and `scl` (exact sum and its
/// scale), `ext` (extremum) is aggregate `j` of group `g`; `tags[j]` is the type tag of aggregate `j`'s argument values
/// (MIN, MAX, DISTINCT); `dset` holds the COUNT(DISTINCT) values.
pub struct Accs<'a> {
    pub na: usize,
    pub ng: usize,
    pub cnt: Vec<i64>,
    pub sum: Vec<i128>,
    pub scl: Vec<u32>,
    pub ext: Vec<SVal<'a>>,
    pub tags: Vec<(u8, u32)>,
    pub dset: KeySet<'a>,
    /// Scratch key of `dset`.
    pub dk: Vec<SVal<'a>>,
}

pub open spec fn acc_cell<'a>(acc: &Accs<'a>, aggs: Seq<Agg>, g: int, j: int, vs: Seq<Val>) -> bool {
    let i = g * acc.na + j;
    &&& cell_ok(aggs[j], acc.cnt@[i], acc.sum@[i], acc.ext@[i], acc.tags@[j], acc.scl@[i], vs)
    &&& (aggs[j] is DistinctAgg ==> dcell_ok(ks_keys(&acc.dset), j, g, vs))
}

/// The accumulators of aggregates `aggs`, cell `(g, j)` over the values `colf(g, j)`.
pub open spec fn accs_inv<'a>(acc: &Accs<'a>, aggs: Seq<Agg>, colf: spec_fn(int, int) -> Seq<Val>) -> bool {
    &&& acc.na == aggs.len()
    &&& acc.cnt@.len() == acc.ng * acc.na
    &&& acc.sum@.len() == acc.ng * acc.na
    &&& acc.scl@.len() == acc.ng * acc.na
    &&& acc.ext@.len() == acc.ng * acc.na
    &&& acc.tags@.len() == acc.na
    &&& acc.dk@.len() == 3
    &&& acc.ng < 0x4000_0000
    &&& acc.na < 0x1_0000
    &&& forall|j: int| 0 <= j < acc.na ==> agg_supported(#[trigger] aggs[j])
    &&& forall|j: int| 0 <= j < acc.na ==> ((aggs[j] is Min || aggs[j] is Max) ==> (#[trigger] acc.tags@[j]).0 != 1)
    &&& ks_wf(&acc.dset)
    &&& acc.dset.width == 3
    &&& dkeys_ranged(ks_keys(&acc.dset), acc.ng as int)
    &&& forall|g: int, j: int| 0 <= g < acc.ng && 0 <= j < acc.na ==> #[trigger] acc_cell(acc, aggs, g, j, colf(g, j))
}

pub open spec fn upd(f: spec_fn(int, int) -> Seq<Val>, g: int, j: int, vs: Seq<Val>) -> spec_fn(int, int) -> Seq<Val> {
    |g2: int, j2: int| if g2 == g && j2 == j { vs } else { f(g2, j2) }
}

pub open spec fn row_upd(f: spec_fn(int, int) -> Seq<Val>, g: int, a: Row) -> spec_fn(int, int) -> Seq<Val> {
    |g2: int, j2: int| if g2 == g { f(g2, j2).push(a[j2]) } else { f(g2, j2) }
}

pub open spec fn grp_upd(f: spec_fn(int, int) -> Seq<Val>, ng: int) -> spec_fn(int, int) -> Seq<Val> {
    |g2: int, j2: int| if g2 == ng { Seq::<Val>::empty() } else { f(g2, j2) }
}

pub proof fn lemma_accs_ext<'a>(acc: &Accs<'a>, aggs: Seq<Agg>, f1: spec_fn(int, int) -> Seq<Val>, f2: spec_fn(int, int) -> Seq<Val>)
    requires
        accs_inv(acc, aggs, f1),
        forall|g: int, j: int| 0 <= g < acc.ng && 0 <= j < acc.na ==> #[trigger] f1(g, j) == f2(g, j),
    ensures accs_inv(acc, aggs, f2),
{
    assert forall|g: int, j: int| 0 <= g < acc.ng && 0 <= j < acc.na implies #[trigger] acc_cell(acc, aggs, g, j, f2(g, j)) by {
        assert(acc_cell(acc, aggs, g, j, f1(g, j)));
    }
}

/// A cell whose tag is set from unset (its values are then all NULL) stays well formed.
pub proof fn lemma_cell_retag<'a>(a: Agg, c: i64, s: i128, x: SVal<'a>, t: (u8, u32), t2: (u8, u32), sc: u32, vs: Seq<Val>)
    requires cell_ok(a, c, s, x, t, sc, vs), t2 == t || t.0 == 0, (a is Min || a is Max) ==> t2.0 != 1,
    ensures cell_ok(a, c, s, x, t2, sc, vs),
{
    if needs_exact(a) {
        lemma_retag(vs, t, t2);
    }
}

pub proof fn lemma_dcell_frame(keys: Seq<Seq<Val>>, nkeys: Seq<Seq<Val>>, j: int, g: int, v: Val, j2: int, g2: int, vs: Seq<Val>)
    requires
        dcell_ok(keys, j2, g2, vs),
        nkeys == keys || nkeys == keys.push(dkey(j, g, v)),
        j2 != j || g2 != g,
    ensures dcell_ok(nkeys, j2, g2, vs),
{
    assert forall|w: Val| #![trigger nkeys.contains(dkey(j2, g2, w))] #![trigger vs.contains(w)]
        nkeys.contains(dkey(j2, g2, w)) <==> (vs.contains(w) && !(w is Null)) by {
        if nkeys != keys {
            lemma_contains_push(keys, dkey(j2, g2, w), dkey(j, g, v));
            if dkey(j2, g2, w) == dkey(j, g, v) {
                assert(dkey(j2, g2, w)[0] == Val::Int(j2));
                assert(dkey(j, g, v)[0] == Val::Int(j));
                assert(dkey(j2, g2, w)[1] == Val::Int(g2));
                assert(dkey(j, g, v)[1] == Val::Int(g));
            }
        }
        assert(keys.contains(dkey(j2, g2, w)) <==> (vs.contains(w) && !(w is Null)));
    }
}

pub proof fn lemma_cell_frame<'a>(a0: &Accs<'a>, a1: &Accs<'a>, aggs: Seq<Agg>, colf: spec_fn(int, int) -> Seq<Val>,
    g: int, j: int, vs2: Seq<Val>, v: Val)
    requires
        accs_inv(a0, aggs, colf),
        0 <= g < a0.ng,
        0 <= j < a0.na,
        a1.na == a0.na,
        a1.ng == a0.ng,
        a1.cnt@ == a0.cnt@.update(g * a0.na + j, a1.cnt@[g * a0.na + j]),
        a1.sum@ == a0.sum@.update(g * a0.na + j, a1.sum@[g * a0.na + j]),
        a1.scl@ == a0.scl@.update(g * a0.na + j, a1.scl@[g * a0.na + j]),
        a1.ext@ == a0.ext@.update(g * a0.na + j, a1.ext@[g * a0.na + j]),
        a1.tags@ == a0.tags@.update(j, a1.tags@[j]),
        a1.tags@[j] == a0.tags@[j] || a0.tags@[j].0 == 0,
        (aggs[j] is Min || aggs[j] is Max) ==> a1.tags@[j].0 != 1,
        a1.dk@.len() == 3,
        ks_wf(&a1.dset),
        a1.dset.width == 3,
        ks_keys(&a1.dset) == ks_keys(&a0.dset) || ks_keys(&a1.dset) == ks_keys(&a0.dset).push(dkey(j, g, v)),
        acc_cell(a1, aggs, g, j, vs2),
    ensures accs_inv(a1, aggs, upd(colf, g, j, vs2)),
{
    let na = a0.na as int;
    let (k0, k1) = (ks_keys(&a0.dset), ks_keys(&a1.dset));
    lemma_grid(g, j, na, a0.ng as int);
    assert forall|j2: int| 0 <= j2 < a1.na && (aggs[j2] is Min || aggs[j2] is Max) implies (#[trigger] a1.tags@[j2]).0 != 1 by {
        if j2 != j {
            assert(a1.tags@[j2] == a0.tags@[j2]);
        }
    }
    assert forall|t: int| 0 <= t < k1.len() implies {
        let k = #[trigger] k1[t];
        &&& k.len() == 3
        &&& k[1] is Int
        &&& 0 <= k[1]->Int_0 < a1.ng
    } by {
        if t < k0.len() {
            assert(k1[t] == k0[t]);
        } else {
            assert(k1[t] == dkey(j, g, v));
        }
    }
    let f2 = upd(colf, g, j, vs2);
    assert forall|g2: int, j2: int| 0 <= g2 < a1.ng && 0 <= j2 < a1.na implies #[trigger] acc_cell(a1, aggs, g2, j2, f2(g2, j2)) by {
        if g2 != g || j2 != j {
            assert(acc_cell(a0, aggs, g2, j2, colf(g2, j2)));
            assert(f2(g2, j2) == colf(g2, j2));
            let i2 = g2 * na + j2;
            lemma_grid(g2, j2, na, a0.ng as int);
            if i2 == g * na + j {
                lemma_grid_inj(g2, j2, g, j, na);
            }
            assert(a1.cnt@[i2] == a0.cnt@[i2]);
            assert(a1.sum@[i2] == a0.sum@[i2]);
            assert(a1.scl@[i2] == a0.scl@[i2]);
            assert(a1.ext@[i2] == a0.ext@[i2]);
            if j2 == j {
                lemma_cell_retag(aggs[j], a0.cnt@[i2], a0.sum@[i2], a0.ext@[i2], a0.tags@[j], a1.tags@[j], a0.scl@[i2], colf(g2, j2));
            } else {
                assert(a1.tags@[j2] == a0.tags@[j2]);
            }
            if aggs[j2] is DistinctAgg {
                lemma_dcell_frame(k0, k1, j, g, v, j2, g2, colf(g2, j2));
            }
        }
    }
}

// ------------------------------------------------------------------------------------------- per-kind steps

pub fn add_i128(a: i128, b: i128) -> (r: Option<i128>)
    ensures r matches Some(x) ==> x as int == a + b,
    no_unwind
{
    if b >= 0 {
        if a > 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffi128 - b { None } else { Some(a + b) }
    } else {
        if a < -0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffffi128 - 1 - b { None } else { Some(a + b) }
    }
}

pub fn inc_i64(c: i64) -> (r: Option<i64>)
    ensures r matches Some(x) ==> x as int == c + 1,
    no_unwind
{
    if c == 0x7fff_ffff_ffff_ffff { None } else { Some(c + 1) }
}

pub fn scale_up(c: i128, k: u32) -> (r: Option<i128>)
    ensures r matches Some(x) ==> x as int == c * pow10(k as nat),
    no_unwind
{
    if c == 0 {
        proof {
            assert(0 * pow10(k as nat) == 0) by (nonlinear_arith);
        }
        return Some(0);
    }
    let mut x: i128 = c;
    let mut i: u32 = 0;
    proof {
        assert(pow10(0) == 1);
    }
    while i < k
        invariant i <= k, x as int == c * pow10(i as nat),
        decreases k - i,
    {
        if x > 0x0ccc_cccc_cccc_cccc_cccc_cccc_cccc_cccci128 || x < -0x0ccc_cccc_cccc_cccc_cccc_cccc_cccc_cccci128 {
            return None;
        }
        proof {
            let p = pow10(i as nat);
            assert(pow10((i + 1) as nat) == 10 * p);
            assert(x * 10 == c * (10 * p)) by (nonlinear_arith) requires x == c * p;
        }
        x = x * 10;
        i = i + 1;
    }
    Some(x)
}

pub fn num_add_step(s: i128, sc: u32, c: i128, cs: u32) -> (r: Option<(i128, u32)>)
    ensures r matches Some((s2, sc2)) ==> s2 as int == num_add_coeff(s as int, sc as nat, c as int, cs as nat)
        && sc2 as nat == max_nat(sc as nat, cs as nat),
    no_unwind
{
    proof {
        assert(pow10(0) == 1);
    }
    if sc == cs {
        let s2 = add_i128(s, c)?;
        Some((s2, sc))
    } else if sc < cs {
        let s1 = scale_up(s, cs - sc)?;
        let s2 = add_i128(s1, c)?;
        Some((s2, cs))
    } else {
        let c1 = scale_up(c, sc - cs)?;
        let s2 = add_i128(s, c1)?;
        Some((s2, sc))
    }
}

/// The SUM / AVG step on value `v`: count, sum and scale, `None` on a value outside the kind or an `i128` overflow.
pub fn sum_step<'a>(kind: NumKind, c: i64, s: i128, sc: u32, v: SVal<'a>) -> (r: Option<(i64, i128, u32)>)
    ensures
        r matches Some((c2, s2, sc2)) ==> match v@ {
            Val::Null => c2 == c && s2 == s && sc2 == sc,
            Val::Int(x) => !(kind is Numeric) && c2 as int == c + 1 && s2 as int == s + x && sc2 == sc,
            Val::Num { coeff, scale } => kind is Numeric && c2 as int == c + 1
                && s2 as int == num_add_coeff(s as int, sc as nat, coeff, scale) && sc2 as nat == max_nat(sc as nat, scale),
            _ => false,
        },
{
    match v {
        SVal::Null => Some((c, s, sc)),
        SVal::Int(x) => match kind {
            NumKind::Numeric => None,
            _ => {
                let c2 = inc_i64(c)?;
                let s2 = add_i128(s, x as i128)?;
                Some((c2, s2, sc))
            },
        },
        SVal::Num(coef, cs) => match kind {
            NumKind::Numeric => {
                let c2 = inc_i64(c)?;
                let (s2, sc2) = num_add_step(s, sc, coef, cs)?;
                Some((c2, s2, sc2))
            },
            _ => None,
        },
        _ => None,
    }
}

pub fn ext_step<'a>(max: bool, x: SVal<'a>, v: SVal<'a>) -> (r: Option<SVal<'a>>)
    ensures r matches Some(y) ==> extremum_step(max, x@, v@) == Ok::<Val, SqlError>(y@) && (y == x || y == v),
{
    match v {
        SVal::Null => Some(x),
        SVal::Bool(_) => None,
        _ => match x {
            SVal::Null => Some(v),
            _ => match compare_sval(v, x) {
                Some(c) => if (max && c > 0) || (!max && c < 0) { Some(v) } else { Some(x) },
                None => None,
            },
        },
    }
}

pub proof fn lemma_sum_step(kind: NumKind, c: int, s: int, sc: int, vs: Seq<Val>, v: Val, c2: int, s2: int, sc2: int)
    requires
        sum_rel(kind, c, s, sc, vs),
        sc >= 0,
        match v {
            Val::Null => c2 == c && s2 == s && sc2 == sc,
            Val::Int(x) => !(kind is Numeric) && c2 == c + 1 && s2 == s + x && sc2 == sc,
            Val::Num { coeff, scale } => kind is Numeric && c2 == c + 1
                && s2 == num_add_coeff(s, sc as nat, coeff, scale) && sc2 == max_nat(sc as nat, scale),
            _ => false,
        },
    ensures sum_rel(kind, c2, s2, sc2, vs.push(v)),
{
    lemma_push_split(vs, v);
}

pub proof fn lemma_dcell_null(keys: Seq<Seq<Val>>, j: int, g: int, vs: Seq<Val>, v: Val)
    requires dcell_ok(keys, j, g, vs), v is Null,
    ensures dcell_ok(keys, j, g, vs.push(v)),
{
    assert forall|w: Val| #![trigger keys.contains(dkey(j, g, w))] #![trigger vs.push(v).contains(w)]
        keys.contains(dkey(j, g, w)) <==> (vs.push(v).contains(w) && !(w is Null)) by {
        lemma_contains_push(vs, w, v);
        assert(keys.contains(dkey(j, g, w)) <==> (vs.contains(w) && !(w is Null)));
    }
}

pub proof fn lemma_dcell_step(keys: Seq<Seq<Val>>, nkeys: Seq<Seq<Val>>, j: int, g: int, vs: Seq<Val>, v: Val, fresh: bool)
    requires
        dcell_ok(keys, j, g, vs),
        !(v is Null),
        fresh == !keys.contains(dkey(j, g, v)),
        nkeys == if fresh { keys.push(dkey(j, g, v)) } else { keys },
    ensures
        dcell_ok(nkeys, j, g, vs.push(v)),
        fresh == !vs.contains(v),
{
    assert(keys.contains(dkey(j, g, v)) <==> (vs.contains(v) && !(v is Null)));
    assert forall|w: Val| #![trigger nkeys.contains(dkey(j, g, w))] #![trigger vs.push(v).contains(w)]
        nkeys.contains(dkey(j, g, w)) <==> (vs.push(v).contains(w) && !(w is Null)) by {
        lemma_contains_push(vs, w, v);
        lemma_contains_push(keys, dkey(j, g, w), dkey(j, g, v));
        if dkey(j, g, w) == dkey(j, g, v) {
            assert(dkey(j, g, w)[2] == w);
            assert(dkey(j, g, v)[2] == v);
        }
        assert(keys.contains(dkey(j, g, w)) <==> (vs.contains(w) && !(w is Null)));
    }
}

/// Accumulators for `aggs` with no group (`None` for an unsupported aggregate or too many aggregates).
pub fn accs_new<'a>(aggs: &Vec<EAgg>) -> (r: Option<Accs<'a>>)
    ensures
        r matches Some(acc) ==> acc.ng == 0 && acc.na == aggs@.len()
            && forall|f: spec_fn(int, int) -> Seq<Val>| #[trigger] accs_inv(&acc, view_aggs(aggs@), f),
{
    let na = aggs.len();
    if na >= 0x1_0000 {
        return None;
    }
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let mut tags: Vec<(u8, u32)> = Vec::new();
    let mut j: usize = 0;
    while j < na
        invariant
            na == aggs@.len(),
            j <= na,
            tags@.len() == j,
            forall|k: int| 0 <= k < j ==> (#[trigger] tags@[k]).0 == 0,
            forall|k: int| 0 <= k < j ==> agg_supported(#[trigger] view_aggs(aggs@)[k]),
        decreases na - j,
    {
        if !agg_supported_exec(&aggs[j]) {
            return None;
        }
        tags.push((0u8, 0u32));
        j = j + 1;
    }
    let mut dk: Vec<SVal<'a>> = Vec::new();
    dk.push(SVal::Null);
    dk.push(SVal::Null);
    dk.push(SVal::Null);
    let acc = Accs { na, ng: 0, cnt: Vec::new(), sum: Vec::new(), scl: Vec::new(), ext: Vec::new(), tags, dset: ks_new(3), dk };
    proof {
        assert(0 * na == 0) by (nonlinear_arith);
        assert(ks_keys(&acc.dset) =~= Seq::<Seq<Val>>::empty());
    }
    Some(acc)
}

/// A new empty group `ng` (`false` when there are too many groups).
pub fn accs_add_group<'a>(acc: &mut Accs<'a>, Ghost(aggs): Ghost<Seq<Agg>>, Ghost(colf): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (ok: bool)
    requires accs_inv(old(acc), aggs, colf),
    ensures
        ok ==> final(acc).ng == old(acc).ng + 1 && final(acc).na == old(acc).na
            && accs_inv(final(acc), aggs, grp_upd(colf, old(acc).ng as int)),
{
    let ghost a0 = *acc;
    let na = acc.na;
    let ng = acc.ng;
    if ng + 1 >= 0x4000_0000 {
        return false;
    }
    let mut j: usize = 0;
    proof {
        lemma_grid_succ(ng as int, na as int);
    }
    while j < na
        invariant
            na == acc.na,
            ng == acc.ng,
            j <= na,
            acc.cnt@.len() == ng * na + j,
            acc.sum@.len() == ng * na + j,
            acc.scl@.len() == ng * na + j,
            acc.ext@.len() == ng * na + j,
            forall|i: int| 0 <= i < ng * na ==> #[trigger] acc.cnt@[i] == a0.cnt@[i],
            forall|i: int| 0 <= i < ng * na ==> #[trigger] acc.sum@[i] == a0.sum@[i],
            forall|i: int| 0 <= i < ng * na ==> #[trigger] acc.scl@[i] == a0.scl@[i],
            forall|i: int| 0 <= i < ng * na ==> #[trigger] acc.ext@[i] == a0.ext@[i],
            forall|q: int| 0 <= q < j ==> #[trigger] acc.cnt@[ng * na + q] == 0,
            forall|q: int| 0 <= q < j ==> #[trigger] acc.sum@[ng * na + q] == 0,
            forall|q: int| 0 <= q < j ==> #[trigger] acc.scl@[ng * na + q] == 0,
            forall|q: int| 0 <= q < j ==> #[trigger] acc.ext@[ng * na + q] == SVal::<'a>::Null,
            acc.tags == a0.tags,
            acc.dset == a0.dset,
            acc.dk == a0.dk,
        decreases na - j,
    {
        acc.cnt.push(0);
        acc.sum.push(0);
        acc.scl.push(0);
        acc.ext.push(SVal::Null);
        j = j + 1;
    }
    acc.ng = ng + 1;
    proof {
        let f2 = grp_upd(colf, ng as int);
        let keys = ks_keys(&acc.dset);
        assert forall|g: int, k: int| 0 <= g < acc.ng && 0 <= k < na implies #[trigger] acc_cell(acc, aggs, g, k, f2(g, k)) by {
            lemma_grid(g, k, na as int, ng as int + 1);
            if g < ng {
                assert(acc_cell(&a0, aggs, g, k, colf(g, k)));
                lemma_grid(g, k, na as int, ng as int);
                assert(acc.cnt@[g * na + k] == a0.cnt@[g * na + k]);
                assert(acc.sum@[g * na + k] == a0.sum@[g * na + k]);
                assert(acc.scl@[g * na + k] == a0.scl@[g * na + k]);
                assert(acc.ext@[g * na + k] == a0.ext@[g * na + k]);
            } else {
                let e = Seq::<Val>::empty();
                assert(f2(g, k) == e);
                assert(acc.cnt@[ng * na + k] == 0);
                assert(acc.sum@[ng * na + k] == 0);
                assert(acc.scl@[ng * na + k] == 0);
                assert(acc.ext@[ng * na + k] == SVal::<'a>::Null);
                assert(num_sum(e) == (0int, 0nat));
                assert(distinct_vals(e).len() == 0);
                assert(extremum(false, e) == Ok::<Val, SqlError>(Val::Null));
                assert(extremum(true, e) == Ok::<Val, SqlError>(Val::Null));
                assert(acc.tags@[k] == a0.tags@[k]);
                if aggs[k] is DistinctAgg {
                    assert forall|w: Val| #![trigger keys.contains(dkey(k, g, w))] #![trigger e.contains(w)]
                        keys.contains(dkey(k, g, w)) <==> (e.contains(w) && !(w is Null)) by {
                        if keys.contains(dkey(k, g, w)) {
                            let t = choose|t: int| 0 <= t < keys.len() && keys[t] == dkey(k, g, w);
                            assert(dkey(k, g, w)[1] == Val::Int(g));
                        }
                    }
                }
            }
        }
    }
    true
}

/// Add value `v` to cell `(g, j)` (`false`: a value of another tag or kind, an overflow, or a full table).
fn cell_update<'a>(acc: &mut Accs<'a>, aggs: &Vec<EAgg>, g: usize, j: usize, v: SVal<'a>,
    Ghost(colf): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (ok: bool)
    requires
        accs_inv(old(acc), view_aggs(aggs@), colf),
        g < old(acc).ng,
        j < old(acc).na,
        sval_ok(v),
    ensures
        ok ==> final(acc).ng == old(acc).ng && final(acc).na == old(acc).na
            && accs_inv(final(acc), view_aggs(aggs@), upd(colf, g as int, j as int, colf(g as int, j as int).push(v@))),
{
    let ghost av = view_aggs(aggs@);
    let ghost vs = colf(g as int, j as int);
    let ghost a0 = *acc;
    let na = acc.na;
    proof {
        lemma_view_aggs_index(aggs@);
        lemma_grid(g as int, j as int, na as int, acc.ng as int);
        assert(acc_cell(acc, av, g as int, j as int, vs));
    }
    let ncells = acc.cnt.len();
    let i = g * na + j;
    let c = acc.cnt[i];
    let s = acc.sum[i];
    let sc = acc.scl[i];
    let x = acc.ext[i];
    let t = acc.tags[j];
    let exact = match &aggs[j] {
        EAgg::Min(_) => true,
        EAgg::Max(_) => true,
        EAgg::DistinctAgg(_) => true,
        _ => false,
    };
    let t2 = if exact {
        match tag_step(t, v) {
            Some(t2) => t2,
            None => {
                return false;
            },
        }
    } else {
        t
    };
    proof {
        assert(exact == needs_exact(av[j as int]));
        if exact {
            lemma_tagged_push(vs, t, t2, v@);
        }
        lemma_push_split(vs, v@);
    }
    let mut sc2 = sc;
    let (c2, s2, x2): (i64, i128, SVal<'a>) = match &aggs[j] {
        EAgg::CountStar => {
            match inc_i64(c) {
                Some(c2) => (c2, s, x),
                None => {
                    return false;
                },
            }
        },
        EAgg::Count(_) => {
            match v {
                SVal::Null => (c, s, x),
                _ => match inc_i64(c) {
                    Some(c2) => (c2, s, x),
                    None => {
                        return false;
                    },
                },
            }
        },
        EAgg::Sum { kind, arg } => {
            match sum_step(*kind, c, s, sc, v) {
                Some((c2, s2, sc3)) => {
                    proof {
                        lemma_sum_step(*kind, c as int, s as int, sc as int, vs, v@, c2 as int, s2 as int, sc3 as int);
                    }
                    sc2 = sc3;
                    (c2, s2, x)
                },
                None => {
                    return false;
                },
            }
        },
        EAgg::Avg { kind, arg } => {
            match sum_step(*kind, c, s, sc, v) {
                Some((c2, s2, sc3)) => {
                    proof {
                        lemma_sum_step(*kind, c as int, s as int, sc as int, vs, v@, c2 as int, s2 as int, sc3 as int);
                    }
                    sc2 = sc3;
                    (c2, s2, x)
                },
                None => {
                    return false;
                },
            }
        },
        EAgg::Min(_) => {
            if t2.0 == 1 {
                return false;
            }
            match ext_step(false, x, v) {
                Some(y) => (c, s, y),
                None => {
                    return false;
                },
            }
        },
        EAgg::Max(_) => {
            if t2.0 == 1 {
                return false;
            }
            match ext_step(true, x, v) {
                Some(y) => (c, s, y),
                None => {
                    return false;
                },
            }
        },
        EAgg::DistinctAgg(_) => {
            match v {
                SVal::Null => {
                    proof {
                        lemma_dcell_null(ks_keys(&acc.dset), j as int, g as int, vs, v@);
                    }
                    (c, s, x)
                },
                _ => {
                    let ghost keys0 = ks_keys(&acc.dset);
                    acc.dk[0] = SVal::Int(j as i64);
                    acc.dk[1] = SVal::Int(g as i64);
                    acc.dk[2] = v;
                    proof {
                        assert(svals_view(acc.dk@) =~= dkey(j as int, g as int, v@));
                        assert forall|q: int| 0 <= q < acc.dk@.len() implies sval_ok(#[trigger] acc.dk@[q]) by {}
                    }
                    let h = tuple_hash_exec(&acc.dk);
                    match ks_find_or_insert(&mut acc.dset, &acc.dk, h) {
                        None => {
                            return false;
                        },
                        Some((_, fresh)) => {
                            proof {
                                lemma_dcell_step(keys0, ks_keys(&acc.dset), j as int, g as int, vs, v@, fresh);
                                lemma_dvals_step(vs, v@, t2);
                            }
                            if fresh {
                                match inc_i64(c) {
                                    Some(c2) => (c2, s, x),
                                    None => {
                                        return false;
                                    },
                                }
                            } else {
                                (c, s, x)
                            }
                        },
                    }
                },
            }
        },
    };
    acc.cnt[i] = c2;
    acc.sum[i] = s2;
    acc.scl[i] = sc2;
    acc.ext[i] = x2;
    acc.tags[j] = t2;
    proof {
        let vs2 = vs.push(v@);
        assert(cell_ok(av[j as int], c2, s2, x2, t2, sc2, vs2));
        assert(acc_cell(acc, av, g as int, j as int, vs2));
        lemma_cell_frame(&a0, acc, av, colf, g as int, j as int, vs2, v@);
    }
    true
}

pub fn accs_update<'a>(acc: &mut Accs<'a>, aggs: &Vec<EAgg>, g: usize, argv: &Vec<SVal<'a>>,
    Ghost(colf): Ghost<spec_fn(int, int) -> Seq<Val>>) -> (ok: bool)
    requires
        accs_inv(old(acc), view_aggs(aggs@), colf),
        g < old(acc).ng,
        argv@.len() == old(acc).na,
        svals_ok(argv@),
    ensures
        ok ==> final(acc).ng == old(acc).ng && final(acc).na == old(acc).na
            && accs_inv(final(acc), view_aggs(aggs@), row_upd(colf, g as int, svals_view(argv@))),
{
    let na = acc.na;
    let ghost av = view_aggs(aggs@);
    let ghost a = svals_view(argv@);
    let ghost gi = g as int;
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na,
            na == acc.na,
            acc.ng == old(acc).ng,
            g < acc.ng,
            gi == g as int,
            argv@.len() == na,
            svals_ok(argv@),
            a == svals_view(argv@),
            av == view_aggs(aggs@),
            accs_inv(acc, av, |g2: int, j2: int| if g2 == gi && j2 < j { colf(g2, j2).push(a[j2]) } else { colf(g2, j2) }),
        decreases na - j,
    {
        let ghost ji = j as int;
        let ghost mid = |g2: int, j2: int| if g2 == gi && j2 < ji { colf(g2, j2).push(a[j2]) } else { colf(g2, j2) };
        let v = argv[j];
        if !cell_update(acc, aggs, g, j, v, Ghost(mid)) {
            return false;
        }
        proof {
            let nxt = |g2: int, j2: int| if g2 == gi && j2 < ji + 1 { colf(g2, j2).push(a[j2]) } else { colf(g2, j2) };
            assert(v@ == a[ji]);
            lemma_accs_ext(acc, av, upd(mid, gi, ji, mid(gi, ji).push(v@)), nxt);
        }
        j = j + 1;
    }
    proof {
        let fin = |g2: int, j2: int| if g2 == gi && j2 < na { colf(g2, j2).push(a[j2]) } else { colf(g2, j2) };
        lemma_accs_ext(acc, av, fin, row_upd(colf, gi, a));
    }
    true
}

/// The value of aggregate `j` of group `g` (`None` outside the representation or the value domain).
pub fn cell_final<'a>(acc: &Accs<'a>, aggs: &Vec<EAgg>, g: usize, j: usize, Ghost(colf): Ghost<spec_fn(int, int) -> Seq<Val>>)
    -> (r: Option<SVal<'a>>)
    requires
        accs_inv(acc, view_aggs(aggs@), colf),
        g < acc.ng,
        j < acc.na,
    ensures
        r matches Some(v) ==> agg_value(view_aggs(aggs@)[j as int], colf(g as int, j as int)) == Ok::<Val, SqlError>(v@)
            && sval_ok(v),
{
    let ghost av = view_aggs(aggs@);
    let ghost vs = colf(g as int, j as int);
    let na = acc.na;
    proof {
        lemma_view_aggs_index(aggs@);
        lemma_grid(g as int, j as int, na as int, acc.ng as int);
        assert(acc_cell(acc, av, g as int, j as int, vs));
    }
    let ncells = acc.cnt.len();
    let i = g * na + j;
    let c = acc.cnt[i];
    let s = acc.sum[i];
    let sc = acc.scl[i];
    match &aggs[j] {
        EAgg::CountStar => Some(SVal::Int(c)),
        EAgg::Count(_) => Some(SVal::Int(c)),
        EAgg::Sum { kind, arg } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            match kind {
                NumKind::Int4 => {
                    if s >= -0x8000_0000_0000_0000i128 && s <= 0x7fff_ffff_ffff_ffffi128 {
                        Some(SVal::Int(s as i64))
                    } else {
                        None
                    }
                },
                NumKind::Int8 => {
                    proof {
                        lemma_num_in_range_small(s as int, 0);
                    }
                    Some(SVal::Num(s, 0))
                },
                NumKind::Numeric => {
                    proof {
                        lemma_num_in_range_small(s as int, sc as nat);
                    }
                    Some(SVal::Num(s, sc))
                },
            }
        },
        EAgg::Avg { kind, arg } => {
            if c == 0 {
                return Some(SVal::Null);
            }
            let ds: u32 = match kind {
                NumKind::Numeric => sc,
                _ => 0,
            };
            proof {
                lemma_num_in_range_small(s as int, ds as nat);
                assert((c as i128) as int == c as int);
            }
            match crate::exec::fns::div::num_div_exec(s, ds, c as i128, 0) {
                Ok(Ok(ev)) => match scalar_from_eval(&ev) {
                    Some(sv) => if is_ts(sv) { None } else { Some(sv) },
                    None => None,
                },
                _ => None,
            }
        },
        EAgg::Min(_) => Some(acc.ext[i]),
        EAgg::Max(_) => Some(acc.ext[i]),
        EAgg::DistinctAgg(_) => {
            proof {
                lemma_dvals_count(vs);
                reveal_with_fuel(view_agg, 2);
                reveal_with_fuel(agg_value, 2);
            }
            Some(SVal::Int(c))
        },
    }
}

/// Every aggregate of a group is order-free over its values (H2): tagged values are exact, MIN/MAX values ordered.
pub proof fn lemma_accs_order_free<'a>(acc: &Accs<'a>, aggs: Seq<Agg>, colf: spec_fn(int, int) -> Seq<Val>, g: int)
    requires accs_inv(acc, aggs, colf), 0 <= g < acc.ng,
    ensures forall|j: int| 0 <= j < acc.na ==> #[trigger] agg_order_free(aggs[j], colf(g, j)),
{
    assert forall|j: int| 0 <= j < acc.na implies #[trigger] agg_order_free(aggs[j], colf(g, j)) by {
        assert(acc_cell(acc, aggs, g, j, colf(g, j)));
        let t = acc.tags@[j];
        if needs_exact(aggs[j]) {
            lemma_tagged_exact(colf(g, j), t);
        }
        if aggs[j] is Min || aggs[j] is Max {
            lemma_tagged_ordered(colf(g, j), t);
        }
        assert(agg_supported(aggs[j]));
        reveal_with_fuel(agg_order_free, 2);
    }
}

// =========================================================================================== row evaluation

fn fill_tuple<'a>(rs: &RowSet, r: usize, tup: &mut Vec<u32>, Ghost(db): Ghost<Database>, Ghost(inputs): Ghost<Seq<Input<'a>>>)
    requires
        r < rs.n,
        rowset_wf(db, inputs, rs),
        old(tup)@.len() == rs.ids@.len(),
    ensures
        final(tup)@ == src_tuple(rs, r as int),
        tuple_ok(db, inputs, final(tup)@),
{
    let m = rs.ids.len();
    let mut k: usize = 0;
    while k < m
        invariant
            m == rs.ids@.len(),
            r < rs.n,
            rowset_wf(db, inputs, rs),
            k <= m,
            tup@.len() == m,
            forall|q: int| 0 <= q < k ==> #[trigger] tup@[q] == rs.ids@[q]@[r as int],
        decreases m - k,
    {
        assert(rs.ids@[k as int]@.len() == rs.n);
        tup[k] = rs.ids[k][r];
        k = k + 1;
    }
    proof {
        assert(tup@ =~= src_tuple(rs, r as int));
        assert(tuple_ok(db, inputs, src_tuple(rs, r as int)));
    }
}

/// The argument value of one aggregate (`spec::eval::agg_arg`; NULL for COUNT(*)).
fn ev_agg_arg<'a, 'b>(a: &'a EAgg, env: &Env<'a, 'b>, tup: &Vec<u32>, Ghost(db): Ghost<Database>) -> (r: Option<SVal<'a>>)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
    ensures
        r matches Some(v) ==> agg_arg(db, env_row(db, env, tup@), view_agg(*a)) == Ok::<Val, SqlError>(v@) && sval_ok(v),
    decreases a,
{
    match a {
        EAgg::CountStar => Some(SVal::Null),
        EAgg::Count(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Sum { kind, arg } => ev_expr(arg, env, tup, Ghost(db)),
        EAgg::Min(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Max(e) => ev_expr(e, env, tup, Ghost(db)),
        EAgg::Avg { kind, arg } => ev_expr(arg, env, tup, Ghost(db)),
        EAgg::DistinctAgg(inner) => ev_agg_arg(&**inner, env, tup, Ghost(db)),
    }
}

/// The keys of a GROUP BY: expressions of the statement, or column positions of the environment rows (the grouping
/// keys of a decorrelated subquery).
pub enum GKeys<'a, 'r> {
    Exprs(&'a Vec<EExpr>),
    Cols(&'r Vec<usize>),
}

pub open spec fn gkeys_view<'a, 'r>(k: GKeys<'a, 'r>) -> Seq<Expr> {
    match k {
        GKeys::Exprs(v) => view_exprs(v@),
        GKeys::Cols(c) => crate::agent::aggregation::group_by_key_columns::key_cols(c@),
    }
}

pub open spec fn gkeys_len<'a, 'r>(k: GKeys<'a, 'r>) -> nat {
    match k {
        GKeys::Exprs(v) => v@.len(),
        GKeys::Cols(c) => c@.len(),
    }
}

fn gkeys_len_exec<'a, 'r>(k: &GKeys<'a, 'r>) -> (n: usize)
    ensures n == gkeys_len(*k), n == gkeys_view(*k).len(),
{
    proof { lemma_gkeys_index(*k); }
    match k {
        GKeys::Exprs(v) => v.len(),
        GKeys::Cols(c) => c.len(),
    }
}

pub proof fn lemma_gkeys_index<'a, 'r>(k: GKeys<'a, 'r>)
    ensures
        gkeys_view(k).len() == gkeys_len(k),
        k matches GKeys::Exprs(v) ==> forall|p: int| 0 <= p < v@.len() ==> #[trigger] gkeys_view(k)[p] == view_expr(v@[p]),
        k matches GKeys::Cols(c) ==> forall|p: int| 0 <= p < c@.len() ==> #[trigger] gkeys_view(k)[p] == Expr::Col(c@[p] as nat),
{
    match k {
        GKeys::Exprs(v) => { lemma_view_exprs_index(v@); },
        GKeys::Cols(c) => {},
    }
}

/// The key values of a tuple into `keyv`, with every key position's running tag.
fn ev_keys<'a, 'b, 'r>(keys: &GKeys<'a, 'r>, env: &Env<'a, 'b>, tup: &Vec<u32>, keyv: &mut Vec<SVal<'a>>,
    tags: &mut Vec<(u8, u32)>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        old(keyv)@.len() == gkeys_len(*keys),
        old(tags)@.len() == gkeys_len(*keys),
    ensures
        final(keyv)@.len() == gkeys_len(*keys),
        final(tags)@.len() == gkeys_len(*keys),
        ok ==> eval_exprs(db, env_row(db, env, tup@), gkeys_view(*keys)) == Ok::<Row, SqlError>(svals_view(final(keyv)@)),
        ok ==> svals_ok(final(keyv)@),
        ok ==> forall|p: int| 0 <= p < gkeys_len(*keys) ==> has_tag(#[trigger] final(keyv)@[p]@, final(tags)@[p])
            && (final(tags)@[p] == old(tags)@[p] || old(tags)@[p].0 == 0),
{
    let ghost row = env_row(db, env, tup@);
    let ghost t0 = tags@;
    let ghost kv = gkeys_view(*keys);
    let n = gkeys_len_exec(keys);
    let mut p: usize = 0;
    proof {
        lemma_gkeys_index(*keys);
        lemma_expr_results_index(db, row, kv);
    }
    while p < n
        invariant
            n == gkeys_len(*keys),
            n == kv.len(),
            kv == gkeys_view(*keys),
            p <= n,
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            row == env_row(db, env, tup@),
            keyv@.len() == n,
            tags@.len() == n,
            t0.len() == n,
            forall|q: int| 0 <= q < p ==> eval_expr(db, row, kv[q]) == Ok::<Val, SqlError>((#[trigger] keyv@[q])@)
                && sval_ok(keyv@[q]),
            forall|q: int| 0 <= q < p ==> has_tag(#[trigger] keyv@[q]@, tags@[q]) && (tags@[q] == t0[q] || t0[q].0 == 0),
            forall|q: int| p <= q < n ==> #[trigger] tags@[q] == t0[q],
        decreases n - p,
    {
        proof { lemma_gkeys_index(*keys); }
        let vo = match keys {
            GKeys::Exprs(v) => ev_expr(&v[p], env, tup, Ghost(db)),
            GKeys::Cols(c) => {
                let o = read_col(env, tup, c[p], Ghost(db));
                proof {
                    if let Some(x) = o {
                        assert(kv[p as int] == Expr::Col(c@[p as int] as nat));
                    }
                }
                o
            },
        };
        let v = match vo {
            Some(v) => v,
            None => {
                return false;
            },
        };
        let t2 = match tag_step(tags[p], v) {
            Some(t2) => t2,
            None => {
                return false;
            },
        };
        keyv[p] = v;
        tags[p] = t2;
        p = p + 1;
    }
    proof {
        let rs = expr_results(db, row, kv);
        assert forall|q: int| 0 <= q < rs.len() implies #[trigger] rs[q] == Ok::<Val, SqlError>(svals_view(keyv@)[q]) by {
            assert(keyv@[q]@ == svals_view(keyv@)[q]);
        }
        lemma_collect_all(rs, svals_view(keyv@));
    }
    true
}

fn ev_args<'a, 'b>(aggs: &'a Vec<EAgg>, env: &Env<'a, 'b>, tup: &Vec<u32>, argv: &mut Vec<SVal<'a>>, Ghost(db): Ghost<Database>)
    -> (ok: bool)
    requires
        env_ok(env, db),
        tuple_ok(db, env.inputs@, tup@),
        old(argv)@.len() == aggs@.len(),
    ensures
        final(argv)@.len() == aggs@.len(),
        ok ==> agg_args(db, env_row(db, env, tup@), view_aggs(aggs@)) == Ok::<Row, SqlError>(svals_view(final(argv)@)),
        ok ==> svals_ok(final(argv)@),
{
    let ghost row = env_row(db, env, tup@);
    let n = aggs.len();
    let mut j: usize = 0;
    proof {
        lemma_view_aggs_index(aggs@);
        lemma_agg_arg_results_index(db, row, view_aggs(aggs@));
    }
    while j < n
        invariant
            n == aggs@.len(),
            j <= n,
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            row == env_row(db, env, tup@),
            argv@.len() == n,
            forall|q: int| 0 <= q < j ==> agg_arg(db, row, view_agg(aggs@[q])) == Ok::<Val, SqlError>((#[trigger] argv@[q])@)
                && sval_ok(argv@[q]),
        decreases n - j,
    {
        let v = match ev_agg_arg(&aggs[j], env, tup, Ghost(db)) {
            Some(v) => v,
            None => {
                return false;
            },
        };
        argv[j] = v;
        j = j + 1;
    }
    proof {
        let rs = agg_arg_results(db, row, view_aggs(aggs@));
        assert forall|q: int| 0 <= q < rs.len() implies #[trigger] rs[q] == Ok::<Val, SqlError>(svals_view(argv@)[q]) by {
            assert(argv@[q]@ == svals_view(argv@)[q]);
        }
        lemma_collect_all(rs, svals_view(argv@));
    }
    true
}

fn null_vals<'a>(n: usize) -> (r: Vec<SVal<'a>>)
    ensures r@.len() == n, svals_ok(r@),
{
    let mut v: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@.len() == i, svals_ok(v@),
        decreases n - i,
    {
        v.push(SVal::Null);
        i = i + 1;
    }
    v
}

fn unset_tags(n: usize) -> (r: Vec<(u8, u32)>)
    ensures r@.len() == n, forall|i: int| 0 <= i < n ==> (#[trigger] r@[i]).0 == 0,
{
    let mut v: Vec<(u8, u32)> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@.len() == i, forall|k: int| 0 <= k < i ==> (#[trigger] v@[k]).0 == 0,
        decreases n - i,
    {
        v.push((0u8, 0u32));
        i = i + 1;
    }
    v
}

fn zero_ids(n: usize) -> (r: Vec<u32>)
    ensures r@.len() == n,
{
    let mut v: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant i <= n, v@.len() == i,
        decreases n - i,
    {
        v.push(0);
        i = i + 1;
    }
    v
}

pub proof fn lemma_env_row_src<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, r: int)
    requires 0 <= r < rs.n,
    ensures env_row(db, env, src_tuple(rs, r)) == svals_view(env.ctx@) + src_rows(db, env.inputs@, rs)[r],
{
}

// =========================================================================================== aggregation without GROUP BY

/// The argument rows of the list's rows (meaningful where `agg_args` succeeds).
pub open spec fn args_of(db: Database, ctx: Row, rows: Seq<Row>, aggs: Seq<Agg>) -> Seq<Row> {
    rows.map_values(|r: Row| agg_args(db, ctx + r, aggs)->Ok_0)
}

pub open spec fn one_col(args: Seq<Row>, r: int) -> spec_fn(int, int) -> Seq<Val> {
    |g: int, j: int| column(args.take(r), j)
}

fn aggregate_rows<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, aggs: &'a Vec<EAgg>, acc: &mut Accs<'a>, Ghost(db): Ghost<Database>)
    -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        old(acc).ng == 1,
        old(acc).na == aggs@.len(),
        accs_inv(old(acc), view_aggs(aggs@), one_col(args_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), view_aggs(aggs@)), 0)),
    ensures
        ok ==> {
            let c = svals_view(env.ctx@);
            let rows = src_rows(db, env.inputs@, rs);
            let av = view_aggs(aggs@);
            &&& final(acc).ng == 1
            &&& accs_inv(final(acc), av, one_col(args_of(db, c, rows, av), rs.n as int))
            &&& forall|q: int| 0 <= q < rs.n ==> #[trigger] agg_args(db, c + rows[q], av) is Ok
        },
{
    hide(agg_args);
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost av = view_aggs(aggs@);
    let ghost args = args_of(db, c, rows, av);
    let na = aggs.len();
    let mut argv = null_vals(na);
    let mut tup = zero_ids(rs.ids.len());
    let n = rs.n;
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            r <= n,
            c == svals_view(env.ctx@),
            rows == src_rows(db, env.inputs@, rs),
            av == view_aggs(aggs@),
            args == args_of(db, c, rows, av),
            na == aggs@.len(),
            argv@.len() == na,
            tup@.len() == rs.ids@.len(),
            acc.ng == 1,
            acc.na == na,
            accs_inv(acc, av, one_col(args, r as int)),
            forall|q: int| 0 <= q < r ==> #[trigger] agg_args(db, c + rows[q], av) is Ok,
        decreases n - r,
    {
        if !aggregate_one_row(env, rs, aggs, acc, r, &mut tup, &mut argv, Ghost(db)) {
            return false;
        }
        r = r + 1;
    }
    true
}

#[verifier::spinoff_prover]
fn aggregate_one_row<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, aggs: &'a Vec<EAgg>, acc: &mut Accs<'a>, r: usize,
    tup: &mut Vec<u32>, argv: &mut Vec<SVal<'a>>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        r < rs.n,
        old(tup)@.len() == rs.ids@.len(),
        old(argv)@.len() == aggs@.len(),
        old(acc).ng == 1,
        old(acc).na == aggs@.len(),
        accs_inv(old(acc), view_aggs(aggs@), one_col(args_of(db, svals_view(env.ctx@), src_rows(db, env.inputs@, rs), view_aggs(aggs@)), r as int)),
    ensures
        final(tup)@.len() == rs.ids@.len(),
        final(argv)@.len() == aggs@.len(),
        ok ==> {
            let c = svals_view(env.ctx@);
            let rows = src_rows(db, env.inputs@, rs);
            let av = view_aggs(aggs@);
            &&& final(acc).ng == 1
            &&& final(acc).na == aggs@.len()
            &&& accs_inv(final(acc), av, one_col(args_of(db, c, rows, av), r as int + 1))
            &&& agg_args(db, c + rows[r as int], av) is Ok
        },
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost av = view_aggs(aggs@);
    let ghost args = args_of(db, c, rows, av);
    fill_tuple(rs, r, tup, Ghost(db), Ghost(env.inputs@));
    if !ev_args(aggs, env, tup, argv, Ghost(db)) {
        return false;
    }
    proof {
        lemma_env_row_src(db, env, rs, r as int);
    }
    if !accs_update(acc, aggs, 0, argv, Ghost(one_col(args, r as int))) {
        return false;
    }
    proof {
        let a = svals_view(argv@);
        assert(args[r as int] == a);
        lemma_one_col_step(acc, av, args, r as int, a);
    }
    true
}

proof fn lemma_one_col_step<'a>(acc: &Accs<'a>, av: Seq<Agg>, args: Seq<Row>, r: int, a: Row)
    requires
        0 <= r < args.len(),
        args[r] == a,
        acc.ng == 1,
        accs_inv(acc, av, row_upd(one_col(args, r), 0, a)),
    ensures accs_inv(acc, av, one_col(args, r + 1)),
{
    assert forall|g: int, j: int| 0 <= g < acc.ng && 0 <= j < acc.na implies
        #[trigger] row_upd(one_col(args, r), 0, a)(g, j) == one_col(args, r + 1)(g, j) by {
        assert(args.take(r + 1) =~= args.take(r).push(a));
        lemma_column_push(args.take(r), a, j);
    }
    lemma_accs_ext(acc, av, row_upd(one_col(args, r), 0, a), one_col(args, r + 1));
}

pub proof fn lemma_aggregate_link(db: Database, c: Row, rows: Seq<Row>, input: Query, av: Seq<Agg>, args: Seq<Row>, row: Row)
    requires
        bag_ok(db, c, input, rows),
        args == args_of(db, c, rows, av),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] agg_args(db, c + rows[q], av) is Ok,
        aggs_order_free(av, args),
        row.len() == av.len(),
        forall|q: int| 0 <= q < av.len() ==> agg_value(av[q], column(args, q)) == Ok::<Val, SqlError>(#[trigger] row[q]),
    ensures
        eval_query(db, c, Query::Aggregate { aggs: av, input: Box::new(input) }) == Ok::<Relation, SqlError>(seq![row]),
{
    let vr = agg_value_results(av, args);
    assert forall|q: int| 0 <= q < vr.len() implies #[trigger] vr[q] == Ok::<Val, SqlError>(row[q]) by {}
    lemma_collect_all(vr, row);
    assert(agg_row(av, args) == collect(vr)) by {
        crate::bridge::collect::lemma_collect_pointwise::<Val>();
    }
    let ar = agg_args_results(db, c, rows, av);
    assert forall|q: int| 0 <= q < ar.len() implies #[trigger] ar[q] == Ok::<Row, SqlError>(args[q]) by {
        assert(agg_args(db, c + rows[q], av) is Ok);
    }
    lemma_collect_all(ar, args);
    assert(aggregate_op(db, c, rows, av) == Ok::<Relation, SqlError>(seq![row]));
    let canon = eval_query(db, c, input)->Ok_0;
    assert forall|q: int| 0 <= q < ar.len() implies #[trigger] ar[q] is Ok || ar[q] == Err::<Row, SqlError>(SqlError::TypeError) by {}
    lemma_aggregate_bag(db, c, rows, canon, av, SqlError::TypeError);
    lemma_eval_op(db, c, Query::Aggregate { aggs: av, input: Box::new(input) });
}

#[verifier::spinoff_prover]
pub proof fn lemma_aggregate_out<'a>(db: Database, c: Row, rows: Seq<Row>, input: Query, av: Seq<Agg>, args: Seq<Row>,
    fin: spec_fn(int, int) -> Seq<Val>, m: &MRel<'a>)
    requires
        bag_ok(db, c, input, rows),
        args == args_of(db, c, rows, av),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] agg_args(db, c + rows[q], av) is Ok,
        forall|q: int| 0 <= q < av.len() ==> #[trigger] agg_order_free(av[q], fin(0, q)),
        forall|q: int| 0 <= q < av.len() ==> #[trigger] fin(0, q) == column(args, q),
        m.width == av.len(),
        m.len == 1,
        m.cols@.len() == av.len(),
        forall|q: int| 0 <= q < av.len() ==> (#[trigger] m.cols@[q])@.len() == 1
            && agg_value(av[q], column(args, q)) == Ok::<Val, SqlError>(m.cols@[q]@[0]@) && sval_ok(m.cols@[q]@[0]),
    ensures
        mrel_wf(m),
        bag_ok(db, c, Query::Aggregate { aggs: av, input: Box::new(input) }, mrel_rows(m)),
{
    let row = mrel_row(m, 0);
    assert forall|q: int| 0 <= q < av.len() implies #[trigger] agg_order_free(av[q], column(args, q)) by {
        assert(fin(0, q) == column(args, q));
    }
    assert forall|q: int| 0 <= q < av.len() implies agg_value(av[q], column(args, q)) == Ok::<Val, SqlError>(#[trigger] row[q]) by {
        assert(row[q] == m.cols@[q]@[0]@);
    }
    lemma_aggregate_link(db, c, rows, input, av, args, row);
    assert(mrel_rows(m) =~= seq![row]);
}

/// Aggregation without GROUP BY (`aggs`, exactly one row) over the rows of the tuple list.
pub fn eval_aggregate<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, aggs: &'a Vec<EAgg>,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::Aggregate { aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost av = view_aggs(aggs@);
    let ghost args = args_of(db, c, rows, av);
    let na = aggs.len();
    proof {
        lemma_view_aggs_index(aggs@);
    }
    let mut acc = accs_new(aggs)?;
    proof {
        assert(accs_inv(&acc, av, one_col(args, 0)));
    }
    if !accs_add_group(&mut acc, Ghost(av), Ghost(one_col(args, 0))) {
        return None;
    }
    proof {
        assert forall|g: int, j: int| 0 <= g < acc.ng && 0 <= j < acc.na implies
            #[trigger] grp_upd(one_col(args, 0), 0)(g, j) == one_col(args, 0)(g, j) by {
            assert(column(args.take(0), j) =~= Seq::<Val>::empty());
        }
        lemma_accs_ext(&acc, av, grp_upd(one_col(args, 0), 0), one_col(args, 0));
    }
    if !aggregate_rows(env, rs, aggs, &mut acc, Ghost(db)) {
        return None;
    }
    let ghost fin = one_col(args, rs.n as int);
    proof {
        assert(rows.len() == rs.n);
        assert(args.take(rs.n as int) =~= args);
    }
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut j: usize = 0;
    while j < na
        invariant
            j <= na,
            na == aggs@.len(),
            av.len() == na,
            acc.ng == 1,
            acc.na == na,
            accs_inv(&acc, av, fin),
            av == view_aggs(aggs@),
            fin == one_col(args, rs.n as int),
            args.take(rs.n as int) == args,
            cols@.len() == j,
            forall|q: int| 0 <= q < j ==> (#[trigger] cols@[q])@.len() == 1
                && agg_value(av[q], column(args, q)) == Ok::<Val, SqlError>(cols@[q]@[0]@) && sval_ok(cols@[q]@[0]),
        decreases na - j,
    {
        let v = cell_final(&acc, aggs, 0, j, Ghost(fin))?;
        let mut col: Vec<SVal<'a>> = Vec::new();
        col.push(v);
        cols.push(col);
        j = j + 1;
    }
    let m = MRel { width: na, len: 1, cols };
    proof {
        lemma_accs_order_free(&acc, av, fin, 0);
        lemma_aggregate_out(db, c, rows, input, av, args, fin, &m);
    }
    Some(m)
}

// =========================================================================================== GROUP BY: the groups

pub open spec fn rows_tagged(ks: Seq<Row>, r: int, tags: Seq<(u8, u32)>) -> bool {
    &&& forall|q: int| 0 <= q < r ==> (#[trigger] ks[q]).len() == tags.len()
    &&& forall|q: int, p: int| 0 <= q < r && 0 <= p < tags.len() ==> has_tag(#[trigger] ks[q][p], tags[p])
}

pub proof fn lemma_rows_tagged_exact(ks: Seq<Row>, r: int, tags: Seq<(u8, u32)>)
    requires rows_tagged(ks, r, tags), 0 <= r <= ks.len(),
    ensures
        forall|a: Row, b: Row| ks.take(r).contains(a) && ks.take(r).contains(b) ==> (#[trigger] row_not_distinct(a, b) <==> a == b),
        rows_exact(ks.take(r)),
{
    let pool = ks.take(r);
    assert forall|a: Row, b: Row| pool.contains(a) && pool.contains(b) implies (#[trigger] row_not_distinct(a, b) <==> a == b) by {
        let i = choose|i: int| 0 <= i < pool.len() && pool[i] == a;
        let j = choose|j: int| 0 <= j < pool.len() && pool[j] == b;
        assert(ks[i] == a && ks[j] == b);
        assert forall|p: int| 0 <= p < a.len() implies val_not_distinct(#[trigger] a[p], b[p]) == (a[p] == b[p]) by {
            assert(has_tag(ks[i][p], tags[p]) && has_tag(ks[j][p], tags[p]));
            lemma_tag_not_distinct(a[p], b[p], tags[p]);
        }
        if row_not_distinct(a, b) {
            assert(a =~= b);
        }
        if a == b {
            crate::bridge::equality::lemma_row_not_distinct_refl(a);
        }
    }
    assert forall|i: int, j: int| 0 <= i < pool.len() && 0 <= j < pool.len() && row_not_distinct(#[trigger] pool[i], #[trigger] pool[j])
        implies pool[i] == pool[j] by {
        assert(pool.contains(pool[i]) && pool.contains(pool[j]));
    }
}

pub proof fn lemma_rows_tagged_step(ks: Seq<Row>, r: int, t0: Seq<(u8, u32)>, t1: Seq<(u8, u32)>)
    requires
        rows_tagged(ks, r, t0),
        0 <= r < ks.len(),
        t1.len() == t0.len(),
        ks[r].len() == t1.len(),
        forall|p: int| 0 <= p < t1.len() ==> has_tag(#[trigger] ks[r][p], t1[p]) && (t1[p] == t0[p] || t0[p].0 == 0),
    ensures rows_tagged(ks, r + 1, t1),
{
    assert forall|q: int, p: int| 0 <= q < r + 1 && 0 <= p < t1.len() implies has_tag(#[trigger] ks[q][p], t1[p]) by {
        if q < r {
            assert(has_tag(ks[q][p], t0[p]));
            assert(has_tag(ks[r][p], t1[p]));
        }
    }
}

/// The members' columns of every group (group `g` has key `keys[g]`) over the first `r` rows.
pub open spec fn gcol_of(ks: Seq<Row>, args: Seq<Row>, keys: Seq<Row>, r: int) -> spec_fn(int, int) -> Seq<Val> {
    |g: int, j: int| column(group_members(ks.take(r), args.take(r), keys[g]), j)
}

pub proof fn lemma_members_step(ks: Seq<Row>, args: Seq<Row>, r: int, k: Row)
    requires 0 <= r < ks.len(), ks.len() == args.len(),
    ensures
        group_members(ks.take(r + 1), args.take(r + 1), k) == if row_not_distinct(ks[r], k) {
            group_members(ks.take(r), args.take(r), k).push(args[r])
        } else {
            group_members(ks.take(r), args.take(r), k)
        },
{
    assert(ks.take(r + 1).drop_last() =~= ks.take(r));
    assert(args.take(r + 1).drop_last() =~= args.take(r));
    assert(ks.take(r + 1).last() == ks[r]);
    assert(args.take(r + 1).last() == args[r]);
}

pub proof fn lemma_members_none(ks: Seq<Row>, args: Seq<Row>, r: int, k: Row)
    requires
        0 <= r <= ks.len(),
        ks.len() == args.len(),
        forall|q: int| 0 <= q < r ==> !row_not_distinct(#[trigger] ks[q], k),
    ensures group_members(ks.take(r), args.take(r), k) == Seq::<Row>::empty(),
    decreases r,
{
    if r > 0 {
        lemma_members_none(ks, args, r - 1, k);
        lemma_members_step(ks, args, r - 1, k);
    } else {
        assert(ks.take(0).len() == 0);
    }
}

pub proof fn lemma_group_step(ks: Seq<Row>, args: Seq<Row>, r: int, tags: Seq<(u8, u32)>, d: Seq<Row>, d2: Seq<Row>,
    fresh: bool, g: int)
    requires
        0 <= r < ks.len(),
        ks.len() == args.len(),
        rows_tagged(ks, r + 1, tags),
        d == distinct_rows(ks.take(r)),
        fresh == !d.contains(ks[r]),
        d2 == if fresh { d.push(ks[r]) } else { d },
        0 <= g < d2.len(),
        d2[g] == ks[r],
    ensures
        d2 == distinct_rows(ks.take(r + 1)),
        forall|g2: int, j: int| 0 <= g2 < d2.len() ==> #[trigger] gcol_of(ks, args, d2, r + 1)(g2, j) == row_upd(
            if fresh { grp_upd(gcol_of(ks, args, d, r), d.len() as int) } else { gcol_of(ks, args, d, r) }, g, args[r])(g2, j),
{
    let pool = ks.take(r + 1);
    let prev = ks.take(r);
    let x = ks[r];
    lemma_rows_tagged_exact(ks, r + 1, tags);
    assert(pool.drop_last() =~= prev);
    assert(pool.last() == x);
    assert(pool[r] == x);
    crate::bridge::equality::lemma_distinct_rows_sub(prev);
    assert forall|i: int| 0 <= i < d.len() implies pool.contains(#[trigger] d[i]) by {
        assert(prev.contains(d[i]));
        let q = choose|q: int| 0 <= q < prev.len() && prev[q] == d[i];
        assert(pool[q] == d[i]);
    }
    crate::link::query::lemma_has_nd_contains(d, x, pool);
    assert(d2 == distinct_rows(pool));
    lemma_distinct_rows_exact(pool);
    crate::bridge::equality::lemma_distinct_rows_sub(pool);
    let f = gcol_of(ks, args, d, r);
    let f0 = if fresh { grp_upd(f, d.len() as int) } else { f };
    assert forall|g2: int, j: int| 0 <= g2 < d2.len() implies #[trigger] gcol_of(ks, args, d2, r + 1)(g2, j) == row_upd(f0, g, args[r])(g2, j) by {
        let k = d2[g2];
        assert(pool.contains(k));
        assert(pool.contains(x));
        lemma_members_step(ks, args, r, k);
        assert(row_not_distinct(x, k) <==> x == k);
        assert((x == k) <==> g2 == g) by {
            if x == k && g2 != g {
                assert(d2[g2] == d2[g]);
            }
        }
        if g2 < d.len() {
            assert(d2[g2] == d[g2]);
            if g2 == g {
                lemma_column_push(group_members(prev, args.take(r), k), args[r], j);
            }
        } else {
            assert(fresh);
            assert(g2 == d.len());
            assert(k == x);
            assert(g == g2);
            lemma_rows_tagged_exact(ks, r, tags);
            lemma_distinct_rows_exact(prev);
            assert forall|q: int| 0 <= q < r implies !row_not_distinct(#[trigger] ks[q], x) by {
                assert(pool[q] == ks[q]);
                assert(pool.contains(ks[q]));
                if row_not_distinct(ks[q], x) {
                    assert(prev[q] == ks[q]);
                    assert(prev.contains(x));
                }
            }
            lemma_members_none(ks, args, r, x);
            lemma_column_push(Seq::<Row>::empty(), args[r], j);
            assert(column(Seq::<Row>::empty(), j) =~= Seq::<Val>::empty());
        }
    }
}

// =========================================================================================== GROUP BY: evaluation

/// The key rows of the list's rows (meaningful where the group input succeeds).
pub open spec fn keys_of(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>) -> Seq<Row> {
    rows.map_values(group_key(db, c, kv, av))
}

/// The argument rows of the list's rows (meaningful where the group input succeeds).
pub open spec fn gargs_of(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>) -> Seq<Row> {
    rows.map_values(group_args(db, c, kv, av))
}

/// The state of a GROUP BY after the first `r` rows of the list.
#[verifier::opaque]
pub open spec fn group_state<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>,
    set: &KeySet<'a>, acc: &Accs<'a>, tags: Seq<(u8, u32)>, r: int) -> bool {
    let c = svals_view(env.ctx@);
    let rows = src_rows(db, env.inputs@, rs);
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    &&& ks_wf(set)
    &&& set.width == kv.len()
    &&& ks_keys(set) == distinct_rows(ks.take(r))
    &&& acc.ng == set.len
    &&& acc.na == av.len()
    &&& accs_inv(acc, av, gcol_of(ks, args, ks_keys(set), r))
    &&& tags.len() == kv.len()
    &&& rows_tagged(ks, r, tags)
    &&& forall|q: int| 0 <= q < r ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
}

pub proof fn lemma_group_state<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, kv: Seq<Expr>, av: Seq<Agg>,
    set: &KeySet<'a>, acc: &Accs<'a>, tags: Seq<(u8, u32)>, r: int)
    ensures
        group_state(db, env, rs, kv, av, set, acc, tags, r) <==> {
            let c = svals_view(env.ctx@);
            let rows = src_rows(db, env.inputs@, rs);
            let ks = keys_of(db, c, rows, kv, av);
            let args = gargs_of(db, c, rows, kv, av);
            &&& ks_wf(set)
            &&& set.width == kv.len()
            &&& ks_keys(set) == distinct_rows(ks.take(r))
            &&& acc.ng == set.len
            &&& acc.na == av.len()
            &&& accs_inv(acc, av, gcol_of(ks, args, ks_keys(set), r))
            &&& tags.len() == kv.len()
            &&& rows_tagged(ks, r, tags)
            &&& forall|q: int| 0 <= q < r ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok
        },
{
    reveal(group_state);
}

#[verifier::spinoff_prover]
fn group_one_row<'a, 'b, 'r>(env: &Env<'a, 'b>, rs: &RowSet, keys: &GKeys<'a, 'r>, aggs: &'a Vec<EAgg>,
    set: &mut KeySet<'a>, acc: &mut Accs<'a>, r: usize, tup: &mut Vec<u32>, keyv: &mut Vec<SVal<'a>>,
    argv: &mut Vec<SVal<'a>>, tags: &mut Vec<(u8, u32)>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        r < rs.n,
        old(tup)@.len() == rs.ids@.len(),
        old(keyv)@.len() == gkeys_len(*keys),
        old(argv)@.len() == aggs@.len(),
        group_state(db, env, rs, gkeys_view(*keys), view_aggs(aggs@), old(set), old(acc), old(tags)@, r as int),
    ensures
        final(tup)@.len() == rs.ids@.len(),
        final(keyv)@.len() == gkeys_len(*keys),
        final(argv)@.len() == aggs@.len(),
        ok ==> group_state(db, env, rs, gkeys_view(*keys), view_aggs(aggs@), final(set), final(acc), final(tags)@, r as int + 1),
{
    hide(accs_inv);
    hide(distinct_rows);
    hide(eval_exprs);
    hide(agg_args);
    hide(group_input);
    hide(rows_tagged);
    hide(gcol_of);
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost kv = gkeys_view(*keys);
    let ghost av = view_aggs(aggs@);
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    let ghost t0 = tags@;
    let ghost ri = r as int;
    proof {
        lemma_gkeys_index(*keys);
        lemma_view_aggs_index(aggs@);
        lemma_group_state(db, env, rs, kv, av, set, acc, tags@, ri);
    }
    fill_tuple(rs, r, tup, Ghost(db), Ghost(env.inputs@));
    if !ev_keys(keys, env, tup, keyv, tags, Ghost(db)) {
        return false;
    }
    if !ev_args(aggs, env, tup, argv, Ghost(db)) {
        return false;
    }
    let ghost kr = svals_view(keyv@);
    let ghost ar = svals_view(argv@);
    proof {
        lemma_env_row_src(db, env, rs, ri);
        assert forall|p: int| 0 <= p < tags@.len() implies has_tag(#[trigger] kr[p], tags@[p]) && (tags@[p] == t0[p] || t0[p].0 == 0) by {
            assert(kr[p] == keyv@[p]@);
        }
        lemma_row_inputs(db, c, rows, kv, av, ri, kr, ar, t0, tags@);
    }
    if !group_insert_row(set, acc, aggs, keyv, argv, Ghost(ks), Ghost(args), Ghost(ri), Ghost(tags@)) {
        return false;
    }
    proof {
        assert forall|q: int| 0 <= q < ri + 1 implies #[trigger] group_input(db, c + rows[q], kv, av) is Ok by {
            if q < ri {
                assert(group_input(db, c + rows[q], kv, av) is Ok);
            }
        }
        lemma_group_state(db, env, rs, kv, av, set, acc, tags@, ri + 1);
    }
    true
}

#[verifier::spinoff_prover]
fn group_insert_row<'a>(set: &mut KeySet<'a>, acc: &mut Accs<'a>, aggs: &Vec<EAgg>, keyv: &Vec<SVal<'a>>, argv: &Vec<SVal<'a>>,
    Ghost(ks): Ghost<Seq<Row>>, Ghost(args): Ghost<Seq<Row>>, Ghost(r): Ghost<int>, Ghost(tags): Ghost<Seq<(u8, u32)>>) -> (ok: bool)
    requires
        0 <= r < ks.len(),
        ks.len() == args.len(),
        ks_wf(old(set)),
        old(set).width == keyv@.len(),
        ks_keys(old(set)) == distinct_rows(ks.take(r)),
        old(acc).ng == old(set).len,
        old(acc).na == argv@.len(),
        accs_inv(old(acc), view_aggs(aggs@), gcol_of(ks, args, ks_keys(old(set)), r)),
        rows_tagged(ks, r + 1, tags),
        ks[r] == svals_view(keyv@),
        args[r] == svals_view(argv@),
        svals_ok(keyv@),
        svals_ok(argv@),
    ensures
        ok ==> {
            &&& ks_wf(final(set))
            &&& final(set).width == old(set).width
            &&& ks_keys(final(set)) == distinct_rows(ks.take(r + 1))
            &&& final(acc).ng == final(set).len
            &&& final(acc).na == old(acc).na
            &&& accs_inv(final(acc), view_aggs(aggs@), gcol_of(ks, args, ks_keys(final(set)), r + 1))
        },
{
    let ghost av = view_aggs(aggs@);
    let ghost kr = svals_view(keyv@);
    let h = tuple_hash_exec(keyv);
    let ghost d = ks_keys(set);
    let ghost f = gcol_of(ks, args, d, r);
    let (g, fresh) = match ks_find_or_insert(set, keyv, h) {
        Some(x) => x,
        None => {
            return false;
        },
    };
    let ghost d2 = ks_keys(set);
    proof {
        assert(d2.len() == set.len);
        assert(d.len() == acc.ng);
    }
    if fresh {
        if !accs_add_group(acc, Ghost(av), Ghost(f)) {
            return false;
        }
    }
    let ghost f0 = if fresh { grp_upd(f, d.len() as int) } else { f };
    proof {
        assert(acc.ng == d2.len());
    }
    if !accs_update(acc, aggs, g, argv, Ghost(f0)) {
        return false;
    }
    proof {
        lemma_group_step(ks, args, r, tags, d, d2, fresh, g as int);
        lemma_group_accs_step(acc, av, ks, args, r, d, d2, fresh, g as int, f0);
    }
    true
}

proof fn lemma_group_accs_step<'a>(acc: &Accs<'a>, av: Seq<Agg>, ks: Seq<Row>, args: Seq<Row>, r: int, d: Seq<Row>,
    d2: Seq<Row>, fresh: bool, g: int, f0: spec_fn(int, int) -> Seq<Val>)
    requires
        0 <= r < args.len(),
        acc.ng == d2.len(),
        f0 == if fresh { grp_upd(gcol_of(ks, args, d, r), d.len() as int) } else { gcol_of(ks, args, d, r) },
        accs_inv(acc, av, row_upd(f0, g, args[r])),
        forall|g2: int, j: int| 0 <= g2 < d2.len() ==> #[trigger] gcol_of(ks, args, d2, r + 1)(g2, j) == row_upd(
            if fresh { grp_upd(gcol_of(ks, args, d, r), d.len() as int) } else { gcol_of(ks, args, d, r) }, g, args[r])(g2, j),
    ensures accs_inv(acc, av, gcol_of(ks, args, d2, r + 1)),
{
    let f1 = gcol_of(ks, args, d2, r + 1);
    assert forall|g2: int, j: int| 0 <= g2 < acc.ng && 0 <= j < acc.na implies
        #[trigger] row_upd(f0, g, args[r])(g2, j) == f1(g2, j) by {
        assert(f1(g2, j) == row_upd(f0, g, args[r])(g2, j));
    }
    lemma_accs_ext(acc, av, row_upd(f0, g, args[r]), f1);
}

proof fn lemma_row_inputs(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, r: int, kr: Row, ar: Row,
    t0: Seq<(u8, u32)>, t1: Seq<(u8, u32)>)
    requires
        0 <= r < rows.len(),
        eval_exprs(db, c + rows[r], kv) == Ok::<Row, SqlError>(kr),
        agg_args(db, c + rows[r], av) == Ok::<Row, SqlError>(ar),
        rows_tagged(keys_of(db, c, rows, kv, av), r, t0),
        kr.len() == t1.len(),
        t1.len() == t0.len(),
        forall|p: int| 0 <= p < t1.len() ==> has_tag(#[trigger] kr[p], t1[p]) && (t1[p] == t0[p] || t0[p].0 == 0),
    ensures
        group_input(db, c + rows[r], kv, av) == Ok::<(Row, Row), SqlError>((kr, ar)),
        keys_of(db, c, rows, kv, av)[r] == kr,
        gargs_of(db, c, rows, kv, av)[r] == ar,
        rows_tagged(keys_of(db, c, rows, kv, av), r + 1, t1),
{
    let ks = keys_of(db, c, rows, kv, av);
    assert(ks[r] == kr);
    lemma_rows_tagged_step(ks, r, t0, t1);
}

fn group_all_rows<'a, 'b, 'r>(env: &Env<'a, 'b>, rs: &RowSet, keys: &GKeys<'a, 'r>, aggs: &'a Vec<EAgg>,
    set: &mut KeySet<'a>, acc: &mut Accs<'a>, tags: &mut Vec<(u8, u32)>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        group_state(db, env, rs, gkeys_view(*keys), view_aggs(aggs@), old(set), old(acc), old(tags)@, 0),
    ensures
        ok ==> group_state(db, env, rs, gkeys_view(*keys), view_aggs(aggs@), final(set), final(acc), final(tags)@, rs.n as int),
{
    let mut tup = zero_ids(rs.ids.len());
    let mut keyv = null_vals(gkeys_len_exec(keys));
    let mut argv = null_vals(aggs.len());
    let n = rs.n;
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            r <= n,
            tup@.len() == rs.ids@.len(),
            keyv@.len() == gkeys_len(*keys),
            argv@.len() == aggs@.len(),
            group_state(db, env, rs, gkeys_view(*keys), view_aggs(aggs@), set, acc, tags@, r as int),
        decreases n - r,
    {
        if !group_one_row(env, rs, keys, aggs, set, acc, r, &mut tup, &mut keyv, &mut argv, tags, Ghost(db)) {
            return false;
        }
        r = r + 1;
    }
    true
}

fn key_column<'a>(set: &KeySet<'a>, p: usize) -> (col: Vec<SVal<'a>>)
    requires ks_wf(set), p < set.width,
    ensures
        col@.len() == set.len,
        forall|g: int| 0 <= g < set.len ==> (#[trigger] col@[g])@ == ks_keys(set)[g][p as int] && sval_ok(col@[g]),
{
    let n = set.len;
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut g: usize = 0;
    while g < n
        invariant
            ks_wf(set),
            p < set.width,
            n == set.len,
            g <= n,
            col@.len() == g,
            forall|q: int| 0 <= q < g ==> (#[trigger] col@[q])@ == ks_keys(set)[q][p as int] && sval_ok(col@[q]),
        decreases n - g,
    {
        col.push(ks_val(set, g, p));
        g = g + 1;
    }
    col
}

fn agg_column<'a>(acc: &Accs<'a>, aggs: &Vec<EAgg>, j: usize, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>)
    -> (r: Option<Vec<SVal<'a>>>)
    requires accs_inv(acc, view_aggs(aggs@), f), j < acc.na,
    ensures
        r matches Some(col) ==> col@.len() == acc.ng && forall|g: int| 0 <= g < acc.ng ==>
            agg_value(view_aggs(aggs@)[j as int], f(g, j as int)) == Ok::<Val, SqlError>((#[trigger] col@[g])@) && sval_ok(col@[g]),
{
    let n = acc.ng;
    let mut col: Vec<SVal<'a>> = Vec::with_capacity(n);
    let mut g: usize = 0;
    while g < n
        invariant
            accs_inv(acc, view_aggs(aggs@), f),
            j < acc.na,
            n == acc.ng,
            g <= n,
            col@.len() == g,
            forall|q: int| 0 <= q < g ==>
                agg_value(view_aggs(aggs@)[j as int], f(q, j as int)) == Ok::<Val, SqlError>((#[trigger] col@[q])@) && sval_ok(col@[q]),
        decreases n - g,
    {
        let v = cell_final(acc, aggs, g, j, Ghost(f))?;
        col.push(v);
        g = g + 1;
    }
    Some(col)
}

/// The GROUP BY output relation: per group its key values, then its aggregate values.
pub open spec fn group_out_ok<'a>(m: &MRel<'a>, keys: Seq<Row>, w: int, av: Seq<Agg>, f: spec_fn(int, int) -> Seq<Val>) -> bool {
    &&& mrel_wf(m)
    &&& m.width == w + av.len()
    &&& m.len == keys.len()
    &&& forall|g: int, p: int| 0 <= g < m.len && 0 <= p < w ==> (#[trigger] m.cols@[p]@[g])@ == keys[g][p]
    &&& forall|g: int, j: int| 0 <= g < m.len && 0 <= j < av.len() ==>
            agg_value(av[j], f(g, j)) == Ok::<Val, SqlError>((#[trigger] m.cols@[w + j]@[g])@)
}

fn group_output<'a>(set: &KeySet<'a>, acc: &Accs<'a>, aggs: &Vec<EAgg>, Ghost(f): Ghost<spec_fn(int, int) -> Seq<Val>>)
    -> (r: Option<MRel<'a>>)
    requires
        ks_wf(set),
        accs_inv(acc, view_aggs(aggs@), f),
        acc.ng == set.len,
    ensures
        r matches Some(m) ==> group_out_ok(&m, ks_keys(set), set.width as int, view_aggs(aggs@), f),
{
    let ghost av = view_aggs(aggs@);
    let w = set.width;
    let na = acc.na;
    let n = set.len;
    proof {
        lemma_ks_facts(set);
    }
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut p: usize = 0;
    while p < w
        invariant
            ks_wf(set),
            w == set.width,
            n == set.len,
            p <= w,
            cols@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] cols@[q])@.len() == n,
            forall|q: int, g: int| 0 <= q < p && 0 <= g < n ==> (#[trigger] cols@[q]@[g])@ == ks_keys(set)[g][q] && sval_ok(cols@[q]@[g]),
        decreases w - p,
    {
        let col = key_column(set, p);
        cols.push(col);
        p = p + 1;
    }
    let mut j: usize = 0;
    while j < na
        invariant
            accs_inv(acc, av, f),
            av == view_aggs(aggs@),
            na == acc.na,
            acc.ng == n,
            j <= na,
            cols@.len() == w + j,
            forall|q: int| 0 <= q < w + j ==> (#[trigger] cols@[q])@.len() == n,
            forall|q: int, g: int| 0 <= q < w && 0 <= g < n ==> (#[trigger] cols@[q]@[g])@ == ks_keys(set)[g][q] && sval_ok(cols@[q]@[g]),
            forall|q: int, g: int| 0 <= q < j && 0 <= g < n ==>
                agg_value(av[q], f(g, q)) == Ok::<Val, SqlError>((#[trigger] cols@[w + q]@[g])@) && sval_ok(cols@[w + q]@[g]),
        decreases na - j,
    {
        let col = agg_column(acc, aggs, j, Ghost(f))?;
        let ghost before = cols@;
        cols.push(col);
        proof {
            assert forall|q: int, g: int| 0 <= q < w && 0 <= g < n implies (#[trigger] cols@[q]@[g])@ == ks_keys(set)[g][q] && sval_ok(cols@[q]@[g]) by {
                assert(cols@[q] == before[q]);
            }
            assert forall|q: int, g: int| 0 <= q < j + 1 && 0 <= g < n implies
                agg_value(av[q], f(g, q)) == Ok::<Val, SqlError>((#[trigger] cols@[w + q]@[g])@) && sval_ok(cols@[w + q]@[g]) by {
                if q < j {
                    assert(cols@[w + q] == before[w + q]);
                }
            }
        }
        j = j + 1;
    }
    let width = cols.len();
    let m = MRel { width, len: n, cols };
    proof {
        assert(av.len() == na);
        assert forall|q: int, g: int| 0 <= q < m.width && 0 <= g < m.len implies sval_ok(#[trigger] m.cols@[q]@[g]) by {
            if q >= w {
                let jj = q - w;
                assert(m.cols@[w + jj]@[g] == m.cols@[q]@[g]);
            }
        }
    }
    Some(m)
}

// =========================================================================================== GROUP BY: link

proof fn lemma_group_rows_out<'a>(av: Seq<Agg>, ks: Seq<Row>, args: Seq<Row>, d: Seq<Row>, w: int, f: spec_fn(int, int) -> Seq<Val>,
    m: &MRel<'a>)
    requires
        ks.len() == args.len(),
        d == distinct_rows(ks),
        f == gcol_of(ks, args, d, ks.len() as int),
        forall|g: int| 0 <= g < d.len() ==> (#[trigger] d[g]).len() == w,
        group_out_ok(m, d, w, av, f),
    ensures
        group_rows(av, ks, args) == Ok::<Seq<Row>, SqlError>(mrel_rows(m)),
        forall|g: int| 0 <= g < d.len() ==> #[trigger] agg_row(av, group_members(ks, args, d[g])) is Ok,
{
    assert(ks.take(ks.len() as int) =~= ks);
    assert(args.take(ks.len() as int) =~= args);
    let outs = Seq::new(d.len(), |g: int| match agg_row(av, group_members(ks, args, d[g])) {
        Ok(a) => Ok(d[g] + a),
        Err(e) => Err(e),
    });
    assert forall|g: int| 0 <= g < d.len() implies #[trigger] agg_row(av, group_members(ks, args, d[g]))
        == Ok::<Row, SqlError>(mrel_row(m, g).subrange(w, w + av.len())) by {
        let mg = group_members(ks, args, d[g]);
        let row = mrel_row(m, g).subrange(w, w + av.len());
        let vr = agg_value_results(av, mg);
        assert forall|j: int| 0 <= j < vr.len() implies #[trigger] vr[j] == Ok::<Val, SqlError>(row[j]) by {
            assert(f(g, j) == column(mg, j));
            assert(row[j] == m.cols@[w + j]@[g]@);
        }
        lemma_collect_all(vr, row);
        crate::bridge::collect::lemma_collect_pointwise::<Val>();
        assert(agg_row(av, mg) == collect(vr));
    }
    assert forall|g: int| 0 <= g < outs.len() implies #[trigger] outs[g] == Ok::<Row, SqlError>(mrel_rows(m)[g]) by {
        let row = mrel_row(m, g);
        assert(row =~= d[g] + row.subrange(w, w + av.len())) by {
            assert forall|p: int| 0 <= p < w implies row[p] == d[g][p] by {
                assert(row[p] == m.cols@[p]@[g]@);
            }
        }
    }
    lemma_collect_all(outs, mrel_rows(m));
}

/// The groups are order-free (H2) and their aggregate rows values: the hazard condition of the GROUP BY congruence.
proof fn lemma_groups_free(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>, d: Seq<Row>,
    f: spec_fn(int, int) -> Seq<Val>, tags: Seq<(u8, u32)>)
    requires
        rows_tagged(keys_of(db, c, rows, kv, av), rows.len() as int, tags),
        d == distinct_rows(keys_of(db, c, rows, kv, av)),
        f == gcol_of(keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), d, rows.len() as int),
        forall|g: int, j: int| 0 <= g < d.len() && 0 <= j < av.len() ==> #[trigger] agg_order_free(av[j], f(g, j)),
        forall|g: int| 0 <= g < d.len() ==> #[trigger] agg_row(av, group_members(keys_of(db, c, rows, kv, av),
            gargs_of(db, c, rows, kv, av), d[g])) is Ok,
    ensures groups_order_free(db, c, rows, kv, av, SqlError::TypeError),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    assert(ks.take(rows.len() as int) =~= ks);
    assert(args.take(rows.len() as int) =~= args);
    lemma_rows_tagged_exact(ks, rows.len() as int, tags);
    lemma_distinct_rows_exact(ks);
    assert forall|i: int| 0 <= i < rows.len() implies {
        let m = group_members(ks, args, #[trigger] ks[i]);
        aggs_order_free(av, m) && (agg_row(av, m) is Ok || agg_row(av, m) == Err::<Row, SqlError>(SqlError::TypeError))
    } by {
        assert(ks.contains(ks[i]));
        assert(d.contains(ks[i]));
        let g = choose|g: int| 0 <= g < d.len() && d[g] == ks[i];
        assert forall|j: int| 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], column(group_members(ks, args, ks[i]), j)) by {
            assert(agg_order_free(av[j], f(g, j)));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_group_value<'a>(db: Database, c: Row, rows: Seq<Row>, kv: Seq<Expr>, av: Seq<Agg>,
    d: Seq<Row>, f: spec_fn(int, int) -> Seq<Val>, tags: Seq<(u8, u32)>, m: &MRel<'a>)
    requires
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
        rows_tagged(keys_of(db, c, rows, kv, av), rows.len() as int, tags),
        tags.len() == kv.len(),
        d == distinct_rows(keys_of(db, c, rows, kv, av)),
        f == gcol_of(keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), d, rows.len() as int),
        forall|g: int, j: int| 0 <= g < d.len() && 0 <= j < av.len() ==> #[trigger] agg_order_free(av[j], f(g, j)),
        group_out_ok(m, d, kv.len() as int, av, f),
    ensures
        group_by_op(db, c, rows, kv, av) == Ok::<Relation, SqlError>(mrel_rows(m)),
        uniform(group_input_results(db, c, rows, kv, av), SqlError::TypeError),
        groups_order_free(db, c, rows, kv, av, SqlError::TypeError),
{
    let ks = keys_of(db, c, rows, kv, av);
    let args = gargs_of(db, c, rows, kv, av);
    crate::bridge::equality::lemma_distinct_rows_sub(ks);
    assert forall|g: int| 0 <= g < d.len() implies (#[trigger] d[g]).len() == kv.len() by {
        assert(ks.contains(d[g]));
        let q = choose|q: int| 0 <= q < ks.len() && ks[q] == d[g];
    }
    lemma_group_rows_out(av, ks, args, d, kv.len() as int, f, m);
    lemma_groups_free(db, c, rows, kv, av, d, f, tags);
    let gi = group_input_results(db, c, rows, kv, av);
    assert forall|i: int| 0 <= i < gi.len() implies #[trigger] gi[i] is Ok by {
        lemma_group_input_results(db, c, rows, kv, av, i);
        assert(group_input(db, c + rows[i], kv, av) is Ok);
    }
    crate::bridge::collect::lemma_collect_ok(gi);
    lemma_group_by_op_values(db, c, rows, kv, av);
}

#[verifier::spinoff_prover]
proof fn lemma_group_link<'a>(db: Database, c: Row, rows: Seq<Row>, input: Query, kv: Seq<Expr>, av: Seq<Agg>,
    d: Seq<Row>, f: spec_fn(int, int) -> Seq<Val>, tags: Seq<(u8, u32)>, m: &MRel<'a>)
    requires
        bag_ok(db, c, input, rows),
        forall|q: int| 0 <= q < rows.len() ==> #[trigger] group_input(db, c + rows[q], kv, av) is Ok,
        rows_tagged(keys_of(db, c, rows, kv, av), rows.len() as int, tags),
        tags.len() == kv.len(),
        d == distinct_rows(keys_of(db, c, rows, kv, av)),
        f == gcol_of(keys_of(db, c, rows, kv, av), gargs_of(db, c, rows, kv, av), d, rows.len() as int),
        forall|g: int, j: int| 0 <= g < d.len() && 0 <= j < av.len() ==> #[trigger] agg_order_free(av[j], f(g, j)),
        group_out_ok(m, d, kv.len() as int, av, f),
    ensures
        bag_ok(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) }, mrel_rows(m)),
{
    hide(group_rows);
    hide(group_input);
    hide(eval_exprs);
    hide(agg_args);
    hide(group_by_op);
    lemma_group_value(db, c, rows, kv, av, d, f, tags, m);
    let canon = eval_query(db, c, input)->Ok_0;
    lemma_group_by_bag(db, c, rows, canon, kv, av, SqlError::TypeError, SqlError::TypeError);
    lemma_eval_op(db, c, Query::GroupBy { keys: kv, aggs: av, input: Box::new(input) });
}

/// `GROUP BY keys` with `aggs` over the rows of the tuple list (keys: expressions or column positions).
pub fn eval_group_by_gen<'a, 'b, 'r>(env: &Env<'a, 'b>, rs: &RowSet, keys: &GKeys<'a, 'r>, aggs: &'a Vec<EAgg>,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == gkeys_len(*keys) + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: gkeys_view(*keys), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost kv = gkeys_view(*keys);
    let ghost av = view_aggs(aggs@);
    let ghost ks = keys_of(db, c, rows, kv, av);
    let ghost args = gargs_of(db, c, rows, kv, av);
    proof {
        lemma_gkeys_index(*keys);
        lemma_view_aggs_index(aggs@);
    }
    let mut acc = accs_new(aggs)?;
    let mut set = ks_new(gkeys_len_exec(keys));
    let mut tags = unset_tags(gkeys_len_exec(keys));
    proof {
        assert(ks.take(0) =~= Seq::<Row>::empty());
        assert(ks_keys(&set) =~= Seq::<Row>::empty());
        assert(accs_inv(&acc, av, gcol_of(ks, args, ks_keys(&set), 0)));
        lemma_ks_facts(&set);
        lemma_group_state(db, env, rs, kv, av, &set, &acc, tags@, 0);
    }
    if !group_all_rows(env, rs, keys, aggs, &mut set, &mut acc, &mut tags, Ghost(db)) {
        return None;
    }
    let ghost n = rs.n as int;
    proof {
        lemma_group_state(db, env, rs, kv, av, &set, &acc, tags@, n);
    }
    let ghost f = gcol_of(ks, args, ks_keys(&set), n);
    let m = group_output(&set, &acc, aggs, Ghost(f))?;
    proof {
        assert(rows.len() == n);
        assert(ks.take(n) =~= ks);
        let d = ks_keys(&set);
        assert forall|g: int, j: int| 0 <= g < d.len() && 0 <= j < av.len() implies #[trigger] agg_order_free(av[j], f(g, j)) by {
            lemma_accs_order_free(&acc, av, f, g);
        }
        lemma_group_link(db, c, rows, input, kv, av, d, f, tags@, &m);
    }
    Some(m)
}

pub fn eval_group_by<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, keys: &'a Vec<EExpr>, aggs: &'a Vec<EAgg>,
    Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m) && m.width == keys@.len() + aggs@.len()
            && bag_ok(db, svals_view(env.ctx@), Query::GroupBy { keys: view_exprs(keys@), aggs: view_aggs(aggs@), input: Box::new(input) }, mrel_rows(&m)),
{
    let gk = GKeys::Exprs(keys);
    eval_group_by_gen(env, rs, &gk, aggs, Ghost(db), Ghost(input))
}

// =========================================================================================== DISTINCT

pub proof fn lemma_src_row_len<'a, 'b>(db: Database, env: &Env<'a, 'b>, rs: &RowSet, r: int)
    requires env_ok(env, db), rowset_wf(db, env.inputs@, rs), 0 <= r < rs.n,
    ensures src_rows(db, env.inputs@, rs)[r].len() == env.posmap@.len(),
{
    assert(tuple_ok(db, env.inputs@, src_tuple(rs, r)));
    lemma_tuple_row_k(db, env.inputs@, src_tuple(rs, r), env.inputs@.len());
}

/// The values of row `r` of the list into `rowv`, with every column's running tag.
#[verifier::spinoff_prover]
fn distinct_eval_row<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, r: usize, tup: &mut Vec<u32>, rowv: &mut Vec<SVal<'a>>,
    tags: &mut Vec<(u8, u32)>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        r < rs.n,
        old(tup)@.len() == rs.ids@.len(),
        old(rowv)@.len() == env.posmap@.len(),
        old(tags)@.len() == env.posmap@.len(),
        env.ctx@.len() + env.posmap@.len() <= usize::MAX,
    ensures
        final(tup)@.len() == rs.ids@.len(),
        final(rowv)@.len() == env.posmap@.len(),
        final(tags)@.len() == env.posmap@.len(),
        ok ==> svals_view(final(rowv)@) == src_rows(db, env.inputs@, rs)[r as int] && svals_ok(final(rowv)@),
        ok ==> forall|p: int| 0 <= p < env.posmap@.len() ==> has_tag(#[trigger] final(rowv)@[p]@, final(tags)@[p])
            && (final(tags)@[p] == old(tags)@[p] || old(tags)@[p].0 == 0),
{
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost t0 = tags@;
    fill_tuple(rs, r, tup, Ghost(db), Ghost(env.inputs@));
    proof {
        lemma_src_row_len(db, env, rs, r as int);
        lemma_env_row_src(db, env, rs, r as int);
    }
    let nctx = env.ctx.len();
    let w = env.posmap.len();
    let mut p: usize = 0;
    while p < w
        invariant
            env_ok(env, db),
            tuple_ok(db, env.inputs@, tup@),
            tup@ == src_tuple(rs, r as int),
            rows == src_rows(db, env.inputs@, rs),
            r < rs.n,
            rows[r as int].len() == w,
            env_row(db, env, tup@) == svals_view(env.ctx@) + rows[r as int],
            nctx == env.ctx@.len(),
            w == env.posmap@.len(),
            nctx + w <= usize::MAX,
            p <= w,
            rowv@.len() == w,
            tags@.len() == w,
            t0.len() == w,
            forall|q: int| 0 <= q < p ==> (#[trigger] rowv@[q])@ == rows[r as int][q] && sval_ok(rowv@[q]),
            forall|q: int| 0 <= q < p ==> has_tag(#[trigger] rowv@[q]@, tags@[q]) && (tags@[q] == t0[q] || t0[q].0 == 0),
            forall|q: int| p <= q < w ==> #[trigger] tags@[q] == t0[q],
        decreases w - p,
    {
        let v = match read_col(env, tup, nctx + p, Ghost(db)) {
            Some(v) => v,
            None => {
                return false;
            },
        };
        proof {
            assert(env_row(db, env, tup@)[nctx + p] == rows[r as int][p as int]);
        }
        let t2 = match tag_step(tags[p], v) {
            Some(t2) => t2,
            None => {
                return false;
            },
        };
        rowv[p] = v;
        tags[p] = t2;
        p = p + 1;
    }
    proof {
        assert(svals_view(rowv@) =~= rows[r as int]);
    }
    true
}

pub open spec fn distinct_state<'a>(rows: Seq<Row>, set: &KeySet<'a>, tags: Seq<(u8, u32)>, w: int, r: int) -> bool {
    &&& ks_wf(set)
    &&& set.width == w
    &&& ks_keys(set) == distinct_rows(rows.take(r))
    &&& tags.len() == w
    &&& rows_tagged(rows, r, tags)
}

#[verifier::spinoff_prover]
fn distinct_one_row<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, set: &mut KeySet<'a>, r: usize, tup: &mut Vec<u32>,
    rowv: &mut Vec<SVal<'a>>, tags: &mut Vec<(u8, u32)>, Ghost(db): Ghost<Database>) -> (ok: bool)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        r < rs.n,
        old(tup)@.len() == rs.ids@.len(),
        old(rowv)@.len() == env.posmap@.len(),
        env.ctx@.len() + env.posmap@.len() <= usize::MAX,
        distinct_state(src_rows(db, env.inputs@, rs), old(set), old(tags)@, env.posmap@.len() as int, r as int),
    ensures
        final(tup)@.len() == rs.ids@.len(),
        final(rowv)@.len() == env.posmap@.len(),
        ok ==> distinct_state(src_rows(db, env.inputs@, rs), final(set), final(tags)@, env.posmap@.len() as int, r as int + 1),
{
    let ghost rows = src_rows(db, env.inputs@, rs);
    let ghost t0 = tags@;
    let ghost ri = r as int;
    if !distinct_eval_row(env, rs, r, tup, rowv, tags, Ghost(db)) {
        return false;
    }
    proof {
        lemma_src_row_len(db, env, rs, ri);
        assert forall|p: int| 0 <= p < tags@.len() implies has_tag(#[trigger] rows[ri][p], tags@[p]) && (tags@[p] == t0[p] || t0[p].0 == 0) by {
            assert(rows[ri][p] == rowv@[p]@);
        }
        lemma_rows_tagged_step(rows, ri, t0, tags@);
    }
    let h = tuple_hash_exec(rowv);
    let ghost d = ks_keys(set);
    let (g, fresh) = match ks_find_or_insert(set, rowv, h) {
        Some(x) => x,
        None => {
            return false;
        },
    };
    proof {
        lemma_group_step(rows, rows, ri, tags@, d, ks_keys(set), fresh, g as int);
    }
    true
}

/// `SELECT DISTINCT` over the rows of the tuple list (every column of the rows).
pub fn eval_distinct<'a, 'b>(env: &Env<'a, 'b>, rs: &RowSet, Ghost(db): Ghost<Database>, Ghost(input): Ghost<Query>) -> (r: Option<MRel<'a>>)
    requires
        env_ok(env, db),
        rowset_wf(db, env.inputs@, rs),
        bag_ok(db, svals_view(env.ctx@), input, src_rows(db, env.inputs@, rs)),
    ensures
        r matches Some(m) ==> mrel_wf(&m)
            && bag_ok(db, svals_view(env.ctx@), Query::Distinct(Box::new(input)), mrel_rows(&m)),
{
    let ghost c = svals_view(env.ctx@);
    let ghost rows = src_rows(db, env.inputs@, rs);
    let w = env.posmap.len();
    let nctx = env.ctx.len();
    if nctx.checked_add(w).is_none() {
        return None;
    }
    let mut set = ks_new(w);
    let mut tags = unset_tags(w);
    let mut tup = zero_ids(rs.ids.len());
    let mut rowv = null_vals(w);
    proof {
        assert(rows.take(0) =~= Seq::<Row>::empty());
        assert(ks_keys(&set) =~= Seq::<Row>::empty());
    }
    let n = rs.n;
    let mut r: usize = 0;
    while r < n
        invariant
            env_ok(env, db),
            rowset_wf(db, env.inputs@, rs),
            n == rs.n,
            r <= n,
            rows == src_rows(db, env.inputs@, rs),
            w == env.posmap@.len(),
            nctx == env.ctx@.len(),
            nctx + w <= usize::MAX,
            tup@.len() == rs.ids@.len(),
            rowv@.len() == w,
            distinct_state(rows, &set, tags@, w as int, r as int),
        decreases n - r,
    {
        if !distinct_one_row(env, rs, &mut set, r, &mut tup, &mut rowv, &mut tags, Ghost(db)) {
            return None;
        }
        r = r + 1;
    }
    proof {
        lemma_ks_facts(&set);
    }
    let ng = set.len;
    let mut cols: Vec<Vec<SVal<'a>>> = Vec::new();
    let mut p: usize = 0;
    while p < w
        invariant
            ks_wf(&set),
            w == set.width,
            ng == set.len,
            p <= w,
            cols@.len() == p,
            forall|q: int| 0 <= q < p ==> (#[trigger] cols@[q])@.len() == ng,
            forall|q: int, g: int| 0 <= q < p && 0 <= g < ng ==> (#[trigger] cols@[q]@[g])@ == ks_keys(&set)[g][q] && sval_ok(cols@[q]@[g]),
        decreases w - p,
    {
        let col = key_column(&set, p);
        cols.push(col);
        p = p + 1;
    }
    let m = MRel { width: w, len: ng, cols };
    proof {
        lemma_distinct_out(db, c, rows, input, &set, tags@, &m);
    }
    Some(m)
}

#[verifier::spinoff_prover]
proof fn lemma_distinct_out<'a>(db: Database, c: Row, rows: Seq<Row>, input: Query, set: &KeySet<'a>, tags: Seq<(u8, u32)>,
    m: &MRel<'a>)
    requires
        bag_ok(db, c, input, rows),
        distinct_state(rows, set, tags, set.width as int, rows.len() as int),
        m.width == set.width,
        m.len == set.len,
        m.cols@.len() == m.width,
        forall|q: int| 0 <= q < m.width ==> (#[trigger] m.cols@[q])@.len() == m.len,
        forall|q: int, g: int| 0 <= q < m.width && 0 <= g < m.len ==> (#[trigger] m.cols@[q]@[g])@ == ks_keys(set)[g][q]
            && sval_ok(m.cols@[q]@[g]),
    ensures
        mrel_wf(m),
        bag_ok(db, c, Query::Distinct(Box::new(input)), mrel_rows(m)),
{
    hide(distinct_rows);
    hide(eval_query);
    lemma_ks_facts(set);
    assert(rows.take(rows.len() as int) =~= rows);
    let d = ks_keys(set);
    lemma_rows_tagged_exact(rows, rows.len() as int, tags);
    lemma_distinct_rows_m(rows, set, tags, m);
    let canon = eval_query(db, c, input)->Ok_0;
    lemma_distinct_bag(rows, canon);
    lemma_eval_op(db, c, Query::Distinct(Box::new(input)));
    assert(distinct_rows(rows) == mrel_rows(m));
    assert(eval_query(db, c, Query::Distinct(Box::new(input))) == Ok::<Relation, SqlError>(distinct_rows(canon)));
}

#[verifier::spinoff_prover]
proof fn lemma_distinct_rows_m<'a>(rows: Seq<Row>, set: &KeySet<'a>, tags: Seq<(u8, u32)>, m: &MRel<'a>)
    requires
        distinct_state(rows, set, tags, set.width as int, rows.len() as int),
        m.width == set.width,
        m.len == set.len,
        forall|q: int, g: int| 0 <= q < m.width && 0 <= g < m.len ==> (#[trigger] m.cols@[q]@[g])@ == ks_keys(set)[g][q],
    ensures mrel_rows(m) == ks_keys(set),
{
    let d = ks_keys(set);
    assert(rows.take(rows.len() as int) =~= rows);
    crate::bridge::equality::lemma_distinct_rows_sub(rows);
    assert forall|g: int| 0 <= g < m.len implies #[trigger] mrel_rows(m)[g] == d[g] by {
        assert(rows.contains(d[g]));
        let q = choose|q: int| 0 <= q < rows.len() && rows[q] == d[g];
        assert(rows[q].len() == tags.len());
        assert(mrel_row(m, g) =~= d[g]);
    }
    assert(mrel_rows(m) =~= d);
}

} // verus!
