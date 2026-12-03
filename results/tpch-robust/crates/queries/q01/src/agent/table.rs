//! Group tables: `Groups` (slots with their keys) and `Table` (groups with two key indexes).
//!
//! `Groups` holds one `Acc` per group key, identified by a representative row (`rep`), and a copy of each key:
//! slot `s`'s returnflag bytes are `kb[keys[s].o..keys[s].m]`, its linestatus bytes `kb[keys[s].m..keys[s].e]`,
//! and `keys[s].h` is the key's hash (`groups_ok`). Comparing keys against this compact arena, and hashes first, keeps a lookup from
//! reading the representative rows, which lie anywhere in the stored columns.
//!
//! `Table` finds a key in O(1) expected time, whatever the number or length of the keys:
//! - a key of one byte each (`short_key`) through `idx`, a direct table of 65536 entries indexed by
//!   `256 * rf + ls` holding `slot + 1` (0 = absent) (`scan::idx_ok`);
//! - any other key through hash chains (`chains_ok`): `head[b]` is `slot + 1` of the first slot of bucket `b`
//!   (0 = empty), `next[s]` is `slot + 1` of the slot after `s` in its bucket (0 = last). The ghost `chains[b]`
//!   lists bucket `b` in chain order; every slot of a long key is in the chain of `bucket_of(hash, mask)`. The
//!   buckets grow fourfold when the slots outnumber them twice, so chains stay short on average.
//!
//! The index facts read only the representatives, the hashes and the arena (`lemma_index_update`): accumulating
//! into a slot keeps them.
use vstd::prelude::*;
use crate::spec::value::*;
use crate::link::query::*;
use crate::agent::columns::*;
use crate::agent::accum::*;
use crate::agent::scan::*;
use crate::agent::hash::*;

verus! {

/// Initial number of hash buckets (a power of two) minus one.
pub const MASK0: u64 = 15;
/// Largest bucket mask the table grows to.
pub const MASK_MAX: u64 = 0x0fff_ffff;

/// Where slot `s`'s key copy lies in the arena (`o..m` returnflag, `m..e` linestatus) and its hash `h`.
#[derive(Clone, Copy)]
pub struct KeyAt {
    pub o: usize,
    pub m: usize,
    pub e: usize,
    pub h: u64,
}

/// Slots with a copy of their keys.
pub struct Groups {
    pub slots: Vec<Acc>,
    pub keys: Vec<KeyAt>,
    pub kb: Vec<u8>,
}

/// Groups with a short-key index and hash chains.
pub struct Table {
    pub g: Groups,
    pub idx: Vec<usize>,
    pub head: Vec<usize>,
    pub next: Vec<usize>,
    pub mask: u64,
    pub chains: Ghost<Seq<Seq<usize>>>,
}

/// The key of a returnflag and a linestatus.
pub open spec fn mk_key(x: Seq<u8>, y: Seq<u8>) -> Row {
    seq![Val::Text(x), Val::Text(y)]
}

/// Slot `s`'s returnflag bytes in the arena.
pub open spec fn arena_rf(g: Groups, s: int) -> Seq<u8> {
    g.kb@.subrange(g.keys@[s].o as int, g.keys@[s].m as int)
}

/// Slot `s`'s linestatus bytes in the arena.
pub open spec fn arena_ls(g: Groups, s: int) -> Seq<u8> {
    g.kb@.subrange(g.keys@[s].m as int, g.keys@[s].e as int)
}

/// Slot `s`'s facts: a row as representative, and its key copy and hash.
pub open spec fn group_at(c: Cols, g: Groups, s: int) -> bool {
    &&& g.slots@[s].rep < c.n
    &&& g.keys@[s].o <= g.keys@[s].m <= g.keys@[s].e <= g.kb@.len()
    &&& arena_rf(g, s) == text_at(rf_view(c), g.slots@[s].rep as int)
    &&& arena_ls(g, s) == text_at(ls_view(c), g.slots@[s].rep as int)
    &&& g.keys@[s].h == row_hash(c, g.slots@[s].rep as int)
}

/// The groups' arena and hashes are their representatives' keys (instantiate with `group_at`).
pub open spec fn groups_ok(c: Cols, g: Groups) -> bool {
    &&& g.keys@.len() == g.slots@.len()
    &&& forall|s: int| 0 <= s < g.slots@.len() ==> #[trigger] group_at(c, g, s)
}

/// Bucket `ch` is encoded by `head_b` and `next` (each entry links to the next one, the last to 0).
pub open spec fn chain_enc(head_b: usize, next: Seq<usize>, ch: Seq<usize>, ng: int) -> bool {
    &&& head_b == (if ch.len() == 0 { 0 } else { (ch[0] + 1) as usize })
    &&& forall|k: int| 0 <= k < ch.len() ==> #[trigger] ch[k] < ng
    &&& forall|k: int| 0 <= k < ch.len() ==> #[trigger] next[ch[k] as int] == (if k + 1 < ch.len() { (ch[k + 1] + 1) as usize } else { 0usize })
}

/// The hash chains over the slots `[0, ng)`.
pub open spec fn chains_ok(c: Cols, slots: Seq<Acc>, ng: int, head: Seq<usize>, next: Seq<usize>, mask: u64, chains: Seq<Seq<usize>>) -> bool {
    &&& mask <= MASK_MAX
    &&& head.len() == mask + 1
    &&& chains.len() == mask + 1
    &&& next.len() == ng
    &&& ng <= usize::MAX
    &&& forall|b: int| 0 <= b <= mask ==> chain_enc(#[trigger] head[b], next, chains[b], ng)
    &&& forall|s: int| 0 <= s < ng && !short_key(c, (#[trigger] slots[s]).rep as int) ==>
            chains[bucket_of(row_hash(c, slots[s].rep as int), mask) as int].contains(s as usize)
}

/// The table's arena and indexes are consistent with its slots.
pub open spec fn index_ok(c: Cols, t: Table) -> bool {
    &&& groups_ok(c, t.g)
    &&& idx_ok(c, t.g.slots@, t.g.slots@.len() as int, t.idx@)
    &&& chains_ok(c, t.g.slots@, t.g.slots@.len() as int, t.head@, t.next@, t.mask, t.chains@)
}

/// A row's key from its texts.
pub proof fn lemma_key_of(c: Cols, r: int)
    ensures key_of(c, r) == mk_key(text_at(rf_view(c), r), text_at(ls_view(c), r)),
{
    lemma_crow(c, r);
    assert(key_of(c, r) =~= mk_key(text_at(rf_view(c), r), text_at(ls_view(c), r)));
}

/// Keys are equal exactly when both texts are.
pub proof fn lemma_mk_key_eq(x1: Seq<u8>, y1: Seq<u8>, x2: Seq<u8>, y2: Seq<u8>)
    ensures (mk_key(x1, y1) == mk_key(x2, y2)) == (x1 == x2 && y1 == y2),
{
    if mk_key(x1, y1) == mk_key(x2, y2) {
        assert(mk_key(x1, y1)[0] == mk_key(x2, y2)[0]);
        assert(mk_key(x1, y1)[1] == mk_key(x2, y2)[1]);
    }
}

/// The empty groups.
pub fn new_groups() -> (g: Groups)
    ensures g.slots@.len() == 0, g.kb@.len() == 0, forall|cc: Cols| #[trigger] groups_ok(cc, g),
{
    Groups { slots: Vec::new(), keys: Vec::new(), kb: Vec::new() }
}

/// The empty groups, with room for `ns` slots and `nb` key bytes (one allocation each).
pub fn groups_with_capacity(ns: usize, nb: usize) -> (g: Groups)
    ensures g.slots@.len() == 0, g.kb@.len() == 0, forall|cc: Cols| #[trigger] groups_ok(cc, g),
{
    Groups { slots: Vec::with_capacity(ns), keys: Vec::with_capacity(ns), kb: Vec::with_capacity(nb) }
}

/// Byte equality of `a[a0..a1)` and `b[b0..b1)`.
#[inline(always)]
pub fn bytes_eq(a: &[u8], a0: usize, a1: usize, b: &[u8], b0: usize, b1: usize) -> (r: bool)
    requires a0 <= a1 <= a@.len(), b0 <= b1 <= b@.len(),
    ensures r == (a@.subrange(a0 as int, a1 as int) == b@.subrange(b0 as int, b1 as int)),
{
    if a1 - a0 != b1 - b0 {
        proof {
            assert(a@.subrange(a0 as int, a1 as int).len() != b@.subrange(b0 as int, b1 as int).len());
        }
        return false;
    }
    let n = a1 - a0;
    let ghost sa = a@.subrange(a0 as int, a1 as int);
    let ghost sb = b@.subrange(b0 as int, b1 as int);
    let mut k: usize = 0;
    while k < n
        invariant
            a0 <= a1 <= a@.len(), b0 <= b1 <= b@.len(),
            n == a1 - a0, n == b1 - b0,
            sa == a@.subrange(a0 as int, a1 as int), sb == b@.subrange(b0 as int, b1 as int),
            k <= n,
            sa.subrange(0, k as int) == sb.subrange(0, k as int),
        decreases n - k,
    {
        let u = a[a0 + k];
        let v = b[b0 + k];
        proof {
            assert(sa[k as int] == u && sb[k as int] == v);
        }
        if u != v {
            return false;
        }
        proof {
            assert(sa.subrange(0, k + 1) =~= sa.subrange(0, k as int).push(u));
            assert(sb.subrange(0, k + 1) =~= sb.subrange(0, k as int).push(v));
        }
        k = k + 1;
    }
    proof {
        assert(sa.subrange(0, n as int) =~= sa);
        assert(sb.subrange(0, n as int) =~= sb);
    }
    true
}

/// Appends `x[x0..x1)` to `kb`.
pub fn append_bytes(kb: &mut Vec<u8>, x: &[u8], x0: usize, x1: usize)
    requires x0 <= x1 <= x@.len(),
    ensures final(kb)@ == old(kb)@ + x@.subrange(x0 as int, x1 as int),
{
    let mut k = x0;
    while k < x1
        invariant
            x0 <= k <= x1 <= x@.len(),
            kb@ == old(kb)@ + x@.subrange(x0 as int, k as int),
        decreases x1 - k,
    {
        kb.push(x[k]);
        k = k + 1;
        proof {
            assert(kb@ =~= old(kb)@ + x@.subrange(x0 as int, k as int));
        }
    }
}

/// Appends slot `a`, whose key is `(x[x0..x1), y[y0..y1))` with hash `h`, and the key's copy.
pub fn push_group(c: &Cols, g: &mut Groups, a: Acc, x: &[u8], x0: usize, x1: usize, y: &[u8], y0: usize, y1: usize, h: u64)
    requires
        groups_ok(*c, *old(g)),
        a.rep < c.n,
        x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
        x@.subrange(x0 as int, x1 as int) == text_at(rf_view(*c), a.rep as int),
        y@.subrange(y0 as int, y1 as int) == text_at(ls_view(*c), a.rep as int),
        h == row_hash(*c, a.rep as int),
    ensures
        final(g).slots@ == old(g).slots@.push(a),
        groups_ok(*c, *final(g)),
{
    let ghost g0 = *g;
    let ghost ng = g.slots@.len() as int;
    let o = g.kb.len();
    append_bytes(&mut g.kb, x, x0, x1);
    let m = g.kb.len();
    append_bytes(&mut g.kb, y, y0, y1);
    let e = g.kb.len();
    g.slots.push(a);
    g.keys.push(KeyAt { o, m, e, h });
    proof {
        let g1 = *g;
        assert forall|s: int| 0 <= s < ng + 1 implies #[trigger] group_at(*c, g1, s) by {
            if s < ng {
                assert(group_at(*c, g0, s));
                assert(g1.slots@[s] == g0.slots@[s] && g1.keys@[s] == g0.keys@[s]);
                assert(arena_rf(g1, s) =~= arena_rf(g0, s));
                assert(arena_ls(g1, s) =~= arena_ls(g0, s));
            } else {
                assert(arena_rf(g1, s) =~= x@.subrange(x0 as int, x1 as int));
                assert(arena_ls(g1, s) =~= y@.subrange(y0 as int, y1 as int));
            }
        }
    }
}

/// A copy of the groups `g` (one allocation per vector).
pub fn copy_groups(c: &Cols, g: &Groups) -> (out: Groups)
    requires groups_ok(*c, *g),
    ensures out.slots@ == g.slots@, groups_ok(*c, out),
{
    let n = g.slots.len();
    let mut out = groups_with_capacity(n, g.kb.len());
    let kb = g.kb.as_slice();
    let mut s: usize = 0;
    while s < n
        invariant
            groups_ok(*c, *g), n == g.slots@.len(), kb@ == g.kb@, s <= n,
            groups_ok(*c, out),
            out.slots@ == g.slots@.subrange(0, s as int),
        decreases n - s,
    {
        proof {
            assert(group_at(*c, *g, s as int));
        }
        let ka = g.keys[s];
        push_group(c, &mut out, g.slots[s], kb, ka.o, ka.m, kb, ka.m, ka.e, ka.h);
        proof {
            assert(out.slots@ =~= g.slots@.subrange(0, s + 1));
        }
        s = s + 1;
    }
    proof {
        assert(g.slots@.subrange(0, n as int) =~= g.slots@);
    }
    out
}

/// The index facts read only the representatives, the hashes and the arena.
pub proof fn lemma_index_update(c: Cols, t0: Table, t1: Table, s: int)
    requires
        index_ok(c, t0),
        0 <= s < t0.g.slots@.len(),
        t1.g.slots@ == t0.g.slots@.update(s, t1.g.slots@[s]),
        t1.g.slots@[s].rep == t0.g.slots@[s].rep,
        t1.g.keys@ == t0.g.keys@, t1.g.kb@ == t0.g.kb@,
        t1.idx@ == t0.idx@, t1.head@ == t0.head@, t1.next@ == t0.next@, t1.mask == t0.mask, t1.chains@ == t0.chains@,
    ensures index_ok(c, t1),
{
    let ng = t0.g.slots@.len() as int;
    let (s0, s1) = (t0.g.slots@, t1.g.slots@);
    assert forall|u: int| 0 <= u < ng implies (#[trigger] s1[u]).rep == s0[u].rep by {}
    assert forall|u: int| 0 <= u < ng implies #[trigger] group_at(c, t1.g, u) by {
        assert(group_at(c, t0.g, u));
        assert(s1[u].rep == s0[u].rep);
    }
    assert forall|code: int| 0 <= code < IDX_LEN && #[trigger] t1.idx@[code] != 0 implies
        t1.idx@[code] - 1 < ng && short_key(c, s1[t1.idx@[code] - 1].rep as int) && row_code(c, s1[t1.idx@[code] - 1].rep as int) == code by {
        assert(s1[t1.idx@[code] - 1].rep == s0[t1.idx@[code] - 1].rep);
    }
    assert forall|u: int| 0 <= u < ng && short_key(c, (#[trigger] s1[u]).rep as int) implies
        t1.idx@[row_code(c, s1[u].rep as int)] == u + 1 by {
        assert(s1[u].rep == s0[u].rep);
    }
    assert forall|u: int| 0 <= u < ng && !short_key(c, (#[trigger] s1[u]).rep as int) implies
        t1.chains@[bucket_of(row_hash(c, s1[u].rep as int), t1.mask) as int].contains(u as usize) by {
        assert(s1[u].rep == s0[u].rep);
    }
}

/// The empty table.
pub fn new_table() -> (t: Table)
    ensures t.g.slots@.len() == 0, forall|cc: Cols| #[trigger] index_ok(cc, t),
{
    let idx = vec![0usize; IDX_LEN];
    let head = vec![0usize; 16];
    let ghost chains = Seq::new(16, |b: int| Seq::<usize>::empty());
    let t = Table { g: new_groups(), idx, head, next: Vec::new(), mask: MASK0, chains: Ghost(chains) };
    proof {
        assert forall|code: int| 0 <= code < IDX_LEN implies #[trigger] idx@[code] == 0 by {
            assert(vstd::pervasive::cloned(0usize, idx@[code]));
        }
        assert forall|b: int| 0 <= b <= MASK0 implies #[trigger] head@[b] == 0 by {
            assert(vstd::pervasive::cloned(0usize, head@[b]));
        }
        assert forall|cc: Cols| #[trigger] index_ok(cc, t) by {
            assert forall|b: int| 0 <= b <= t.mask implies chain_enc(#[trigger] t.head@[b], t.next@, t.chains@[b], 0) by {
                assert(t.head@[b] == 0);
            }
        }
    }
    t
}

/// The slot of the one-byte key with index code `code`, if any.
#[inline(always)]
pub fn find_short(c: &Cols, t: &Table, x: &[u8], x0: usize, y: &[u8], y0: usize) -> (r: (Option<usize>, usize))
    requires
        cols_wf(*c),
        index_ok(*c, *t),
        x0 < x@.len(), y0 < y@.len(),
    ensures
        r.1 < IDX_LEN,
        r.1 == x@[x0 as int] as int * 256 + y@[y0 as int] as int,
        r.0 matches Some(s) ==> s < t.g.slots@.len()
            && slot_key(*c, t.g.slots@[s as int]) == mk_key(x@.subrange(x0 as int, x0 + 1), y@.subrange(y0 as int, y0 + 1)),
        r.0 is None ==> forall|s: int| 0 <= s < t.g.slots@.len() ==>
            slot_key(*c, #[trigger] t.g.slots@[s]) != mk_key(x@.subrange(x0 as int, x0 + 1), y@.subrange(y0 as int, y0 + 1)),
    no_unwind
{
    let ghost kx = x@.subrange(x0 as int, x0 + 1);
    let ghost ky = y@.subrange(y0 as int, y0 + 1);
    let ghost ng = t.g.slots@.len() as int;
    let a = x[x0];
    let b = y[y0];
    let code = (a as usize) * 256 + (b as usize);
    proof {
        assert(code < IDX_LEN) by (nonlinear_arith) requires code == a as int * 256 + b as int, 0 <= a < 256, 0 <= b < 256;
    }
    let s = t.idx[code];
    if s != 0 {
        proof {
            let r = t.g.slots@[s - 1].rep as int;
            let (rx, ry) = (text_at(rf_view(*c), r), text_at(ls_view(*c), r));
            assert(short_key(*c, r) && row_code(*c, r) == code);
            assert(rx[0] == a && ry[0] == b) by (nonlinear_arith)
                requires rx[0] as int * 256 + ry[0] as int == a as int * 256 + b as int,
                    0 <= rx[0] < 256, 0 <= ry[0] < 256, 0 <= a < 256, 0 <= b < 256;
            assert(rx =~= kx);
            assert(ry =~= ky);
            lemma_key_of(*c, r);
        }
        return (Some(s - 1), code);
    }
    proof {
        assert forall|u: int| 0 <= u < ng implies slot_key(*c, #[trigger] t.g.slots@[u]) != mk_key(kx, ky) by {
            let r = t.g.slots@[u].rep as int;
            lemma_key_of(*c, r);
            if slot_key(*c, t.g.slots@[u]) == mk_key(kx, ky) {
                lemma_mk_key_eq(text_at(rf_view(*c), r), text_at(ls_view(*c), r), kx, ky);
                assert(short_key(*c, r));
                assert(row_code(*c, r) == code);
            }
        }
    }
    (None, code)
}

/// The slot of the key `(x[x0..x1), y[y0..y1))` with hash `h`, a key that is not one byte each.
pub fn find_long(c: &Cols, t: &Table, x: &[u8], x0: usize, x1: usize, y: &[u8], y0: usize, y1: usize, h: u64) -> (r: Option<usize>)
    requires
        cols_wf(*c),
        index_ok(*c, *t),
        x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
        !(x1 - x0 == 1 && y1 - y0 == 1),
        h == key_hash(x@.subrange(x0 as int, x1 as int), y@.subrange(y0 as int, y1 as int)),
    ensures
        r matches Some(s) ==> s < t.g.slots@.len()
            && slot_key(*c, t.g.slots@[s as int]) == mk_key(x@.subrange(x0 as int, x1 as int), y@.subrange(y0 as int, y1 as int)),
        r is None ==> forall|s: int| 0 <= s < t.g.slots@.len() ==>
            slot_key(*c, #[trigger] t.g.slots@[s]) != mk_key(x@.subrange(x0 as int, x1 as int), y@.subrange(y0 as int, y1 as int)),
{
    let ghost kx = x@.subrange(x0 as int, x1 as int);
    let ghost ky = y@.subrange(y0 as int, y1 as int);
    let ghost key = mk_key(kx, ky);
    let ghost ng = t.g.slots@.len() as int;
    let ghost gs = t.g;
    let b = bucket(h, t.mask);
    let ghost ch = t.chains@[b as int];
    proof {
        assert(chain_enc(t.head@[b as int], t.next@, ch, ng));
        // Every slot of this key is in this bucket's chain.
        assert forall|u: int| 0 <= u < ng && slot_key(*c, #[trigger] gs.slots@[u]) == key implies ch.contains(u as usize) by {
            let r = gs.slots@[u].rep as int;
            lemma_key_of(*c, r);
            lemma_mk_key_eq(text_at(rf_view(*c), r), text_at(ls_view(*c), r), kx, ky);
            assert(!short_key(*c, r));
        }
    }
    let kb = t.g.kb.as_slice();
    let mut cur = t.head[b as usize];
    let ghost mut k: int = 0;
    proof {
        assert forall|m: int| 0 <= m < ch.len() implies #[trigger] group_at(*c, gs, ch[m] as int) by {
            assert(ch[m] < ng);
        }
        assert(ng <= usize::MAX);
    }
    while cur != 0
        invariant
            gs == t.g,
            ng == gs.slots@.len(),
            ng <= usize::MAX,
            gs.keys@.len() == ng,
            kb@ == gs.kb@,
            x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
            kx == x@.subrange(x0 as int, x1 as int), ky == y@.subrange(y0 as int, y1 as int),
            h == key_hash(kx, ky),
            t.next@.len() == ng,
            chain_enc(t.head@[b as int], t.next@, ch, ng),
            forall|m: int| 0 <= m < ch.len() ==> #[trigger] group_at(*c, gs, ch[m] as int),
            0 <= k <= ch.len(),
            cur == (if k < ch.len() { (ch[k] + 1) as usize } else { 0usize }),
            forall|m: int| 0 <= m < k ==> !(#[trigger] arena_rf(gs, ch[m] as int) == kx && arena_ls(gs, ch[m] as int) == ky),
        decreases ch.len() - k,
    {
        let s = cur - 1;
        proof {
            assert(k < ch.len());
            assert(ch[k] < ng);
            assert(s == ch[k] && s < ng);
            assert(group_at(*c, gs, ch[k] as int));
            assert(t.next@[ch[k] as int] == (if k + 1 < ch.len() { (ch[k + 1] + 1) as usize } else { 0usize }));
        }
        let ka = t.g.keys[s];
        if ka.h == h && bytes_eq(kb, ka.o, ka.m, x, x0, x1) && bytes_eq(kb, ka.m, ka.e, y, y0, y1) {
            proof {
                lemma_slot_key_arena(*c, gs, s as int);
            }
            return Some(s);
        }
        proof {
            let gk = ch[k] as int;
            assert(gk == s as int);
            if arena_rf(gs, gk) == kx && arena_ls(gs, gk) == ky {
                lemma_slot_key_arena(*c, gs, gk);
                assert(ka.h == h);
                assert(kb@.subrange(ka.o as int, ka.m as int) == kx);
                assert(kb@.subrange(ka.m as int, ka.e as int) == ky);
                assert(false);
            }
            assert forall|m: int| 0 <= m < k + 1 implies !(#[trigger] arena_rf(gs, ch[m] as int) == kx && arena_ls(gs, ch[m] as int) == ky) by {
                if m == k {
                    assert(ch[m] as int == gk);
                }
            }
        }
        cur = t.next[s];
        proof {
            k = k + 1;
        }
    }
    proof {
        assert forall|u: int| 0 <= u < ng implies slot_key(*c, #[trigger] gs.slots@[u]) != key by {
            if slot_key(*c, gs.slots@[u]) == key {
                assert(ch.contains(u as usize));
                let m = choose|m: int| 0 <= m < ch.len() && ch[m] == u as usize;
                assert(group_at(*c, gs, ch[m] as int));
                lemma_slot_key_arena(*c, gs, u);
                lemma_mk_key_eq(arena_rf(gs, u), arena_ls(gs, u), kx, ky);
                assert(arena_rf(gs, ch[m] as int) == kx && arena_ls(gs, ch[m] as int) == ky);
            }
        }
    }
    None
}

/// A slot's key is its key copy.
pub proof fn lemma_slot_key_arena(c: Cols, g: Groups, s: int)
    requires group_at(c, g, s),
    ensures
        slot_key(c, g.slots@[s]) == mk_key(arena_rf(g, s), arena_ls(g, s)),
        g.keys@[s].h == key_hash(arena_rf(g, s), arena_ls(g, s)),
{
    lemma_key_of(c, g.slots@[s].rep as int);
}

/// Appends slot `a` whose key `(x[x0..x1), y[y0..y1))` (hash `h`) is new, and enters it in the indexes (growing
/// the buckets when needed).
pub fn insert(c: &Cols, t: &mut Table, a: Acc, x: &[u8], x0: usize, x1: usize, y: &[u8], y0: usize, y1: usize, h: u64)
    requires
        cols_wf(*c),
        a.rep < c.n,
        index_ok(*c, *old(t)),
        old(t).g.slots@.len() < usize::MAX,
        x0 <= x1 <= x@.len(), y0 <= y1 <= y@.len(),
        x@.subrange(x0 as int, x1 as int) == text_at(rf_view(*c), a.rep as int),
        y@.subrange(y0 as int, y1 as int) == text_at(ls_view(*c), a.rep as int),
        h == row_hash(*c, a.rep as int),
        forall|s: int| 0 <= s < old(t).g.slots@.len() ==> slot_key(*c, #[trigger] old(t).g.slots@[s]) != slot_key(*c, a),
    ensures
        final(t).g.slots@ == old(t).g.slots@.push(a),
        index_ok(*c, *final(t)),
{
    let ghost s0 = t.g.slots@;
    let ng = t.g.slots.len();
    let r = a.rep;
    push_group(c, &mut t.g, a, x, x0, x1, y, y0, y1, h);
    if x1 - x0 == 1 && y1 - y0 == 1 {
        let code = (x[x0] as usize) * 256 + (y[y0] as usize);
        proof {
            assert(code < IDX_LEN) by (nonlinear_arith)
                requires code == x@[x0 as int] as int * 256 + y@[y0 as int] as int, 0 <= x@[x0 as int] < 256, 0 <= y@[y0 as int] < 256;
            assert(text_at(rf_view(*c), r as int)[0] == x@[x0 as int]);
            assert(text_at(ls_view(*c), r as int)[0] == y@[y0 as int]);
            assert(short_key(*c, r as int));
            assert(row_code(*c, r as int) == code);
        }
        let ghost idx0 = t.idx@;
        t.idx.set(code, ng + 1);
        t.next.push(0);
        proof {
            lemma_idx_push(*c, s0, idx0, a, t.idx@);
            lemma_chains_push(*c, s0, t.head@, t.next@, t.mask, t.chains@, a);
        }
        return;
    }
    proof {
        assert(!short_key(*c, r as int));
        lemma_idx_push(*c, s0, t.idx@, a, t.idx@);
    }
    let b = bucket(h, t.mask) as usize;
    let first = t.head[b];
    let ghost next0 = t.next@;
    let ghost head0 = t.head@;
    let ghost ch0 = t.chains@;
    t.next.push(first);
    t.head.set(b, ng + 1);
    t.chains = Ghost(ch0.update(b as int, seq![ng].add(ch0[b as int])));
    proof {
        lemma_chains_link(*c, s0, head0, next0, t.mask, ch0, a, b as int, t.head@, t.next@, t.chains@);
    }
    if t.mask < MASK_MAX / 4 && (ng + 1) as u64 > 2 * (t.mask + 1) {
        rehash(c, t, t.mask * 4 + 3);
    }
}

/// The index after pushing a new short-key slot (or, when its key is long, the unchanged index).
pub proof fn lemma_idx_push(c: Cols, s0: Seq<Acc>, idx0: Seq<usize>, a: Acc, idx1: Seq<usize>)
    requires
        idx_ok(c, s0, s0.len() as int, idx0),
        forall|s: int| 0 <= s < s0.len() ==> slot_key(c, #[trigger] s0[s]) != slot_key(c, a),
        s0.len() + 1 <= usize::MAX,
        if short_key(c, a.rep as int) {
            0 <= row_code(c, a.rep as int) < IDX_LEN && idx1 == idx0.update(row_code(c, a.rep as int), (s0.len() + 1) as usize)
        } else {
            idx1 == idx0
        },
    ensures idx_ok(c, s0.push(a), s0.len() + 1 as int, idx1),
{
    let ng = s0.len() as int;
    let s1 = s0.push(a);
    let r = a.rep as int;
    assert forall|code: int| 0 <= code < IDX_LEN && #[trigger] idx1[code] != 0 implies
        idx1[code] - 1 < ng + 1 && short_key(c, s1[idx1[code] - 1].rep as int) && row_code(c, s1[idx1[code] - 1].rep as int) == code by {
        if short_key(c, r) && code == row_code(c, r) {
            assert(idx1[code] == ng + 1);
            assert(s1[ng] == a);
        } else {
            assert(idx1[code] == idx0[code]);
            let u = idx0[code] - 1;
            assert(u < ng);
            assert(s1[u] == s0[u]);
        }
    }
    assert forall|s: int| 0 <= s < ng + 1 && short_key(c, (#[trigger] s1[s]).rep as int) implies idx1[row_code(c, s1[s].rep as int)] == s + 1 by {
        if s < ng {
            assert(s1[s] == s0[s]);
            let rt = s0[s].rep as int;
            if short_key(c, r) {
                if row_code(c, rt) == row_code(c, r) {
                    lemma_short_keys(c, rt, r);
                    assert(slot_key(c, s0[s]) == slot_key(c, a));
                }
            }
        } else {
            assert(s1[s] == a);
        }
    }
}

/// The chains after pushing a short-key slot (its `next` entry is 0 and no chain lists it).
pub proof fn lemma_chains_push(c: Cols, s0: Seq<Acc>, head: Seq<usize>, next1: Seq<usize>, mask: u64, chains: Seq<Seq<usize>>, a: Acc)
    requires
        chains_ok(c, s0, s0.len() as int, head, next1.drop_last(), mask, chains),
        next1.len() == s0.len() + 1,
        short_key(c, a.rep as int),
        s0.len() + 1 <= usize::MAX,
    ensures chains_ok(c, s0.push(a), s0.len() + 1 as int, head, next1, mask, chains),
{
    let ng = s0.len() as int;
    let s1 = s0.push(a);
    let next0 = next1.drop_last();
    assert forall|b: int| 0 <= b <= mask implies chain_enc(#[trigger] head[b], next1, chains[b], ng + 1) by {
        assert(chain_enc(head[b], next0, chains[b], ng));
        assert forall|k: int| 0 <= k < chains[b].len() implies next1[#[trigger] chains[b][k] as int]
            == (if k + 1 < chains[b].len() { (chains[b][k + 1] + 1) as usize } else { 0usize }) by {
            assert(chains[b][k] < ng);
            assert(next1[chains[b][k] as int] == next0[chains[b][k] as int]);
        }
    }
    assert forall|s: int| 0 <= s < ng + 1 && !short_key(c, (#[trigger] s1[s]).rep as int) implies
        chains[bucket_of(row_hash(c, s1[s].rep as int), mask) as int].contains(s as usize) by {
        assert(s < ng);
        assert(s1[s] == s0[s]);
    }
}

/// The chains after pushing a long-key slot at the front of bucket `b`, its own bucket.
pub proof fn lemma_chains_link(
    c: Cols,
    s0: Seq<Acc>,
    head0: Seq<usize>,
    next0: Seq<usize>,
    mask: u64,
    ch0: Seq<Seq<usize>>,
    a: Acc,
    b: int,
    head1: Seq<usize>,
    next1: Seq<usize>,
    ch1: Seq<Seq<usize>>,
)
    requires
        chains_ok(c, s0, s0.len() as int, head0, next0, mask, ch0),
        !short_key(c, a.rep as int),
        b == bucket_of(row_hash(c, a.rep as int), mask),
        0 <= b <= mask,
        s0.len() + 1 <= usize::MAX,
        next1 == next0.push(head0[b]),
        head1 == head0.update(b, (s0.len() + 1) as usize),
        ch1 == ch0.update(b, seq![s0.len() as usize].add(ch0[b])),
    ensures chains_ok(c, s0.push(a), s0.len() + 1 as int, head1, next1, mask, ch1),
{
    let ng = s0.len() as int;
    let s1 = s0.push(a);
    assert forall|bb: int| 0 <= bb <= mask implies chain_enc(#[trigger] head1[bb], next1, ch1[bb], ng + 1) by {
        assert(chain_enc(head0[bb], next0, ch0[bb], ng));
        if bb == b {
            let old_ch = ch0[b];
            let ch = ch1[b];
            assert(ch.len() == old_ch.len() + 1);
            assert(ch[0] == ng);
            assert forall|k: int| 0 <= k < ch.len() implies #[trigger] ch[k] < ng + 1 by {
                if k > 0 { assert(ch[k] == old_ch[k - 1]); }
            }
            assert forall|k: int| 0 <= k < ch.len() implies next1[#[trigger] ch[k] as int]
                == (if k + 1 < ch.len() { (ch[k + 1] + 1) as usize } else { 0usize }) by {
                if k == 0 {
                    assert(next1[ng] == head0[b]);
                    if old_ch.len() > 0 {
                        assert(ch[1] == old_ch[0]);
                    }
                } else {
                    assert(ch[k] == old_ch[k - 1]);
                    assert(old_ch[k - 1] < ng);
                    assert(next1[ch[k] as int] == next0[old_ch[k - 1] as int]);
                    if k + 1 < ch.len() {
                        assert(ch[k + 1] == old_ch[k]);
                    }
                }
            }
        } else {
            assert(ch1[bb] == ch0[bb]);
            assert forall|k: int| 0 <= k < ch1[bb].len() implies next1[#[trigger] ch1[bb][k] as int]
                == (if k + 1 < ch1[bb].len() { (ch1[bb][k + 1] + 1) as usize } else { 0usize }) by {
                assert(ch0[bb][k] < ng);
                assert(next1[ch0[bb][k] as int] == next0[ch0[bb][k] as int]);
            }
        }
    }
    assert forall|s: int| 0 <= s < ng + 1 && !short_key(c, (#[trigger] s1[s]).rep as int) implies
        ch1[bucket_of(row_hash(c, s1[s].rep as int), mask) as int].contains(s as usize) by {
        if s == ng {
            assert(s1[s] == a);
            assert(ch1[b][0] == ng);
        } else {
            assert(s1[s] == s0[s]);
            let bs = bucket_of(row_hash(c, s0[s].rep as int), mask) as int;
            assert(ch0[bs].contains(s as usize));
            let m = choose|m: int| 0 <= m < ch0[bs].len() && ch0[bs][m] == s as usize;
            if bs == b {
                assert(ch1[b][m + 1] == s as usize);
            } else {
                assert(ch1[bs] == ch0[bs]);
            }
        }
    }
}

/// Rebuilds the hash chains with `mask + 1` buckets from the stored hashes (the groups and `idx` stay).
fn rehash(c: &Cols, t: &mut Table, mask: u64)
    requires
        cols_wf(*c),
        index_ok(*c, *old(t)),
        mask <= MASK_MAX,
    ensures
        final(t).g.slots@ == old(t).g.slots@,
        index_ok(*c, *final(t)),
{
    let ng = t.g.slots.len();
    let mut head = vec![0usize; (mask + 1) as usize];
    let ghost mut chains = Seq::new((mask + 1) as nat, |b: int| Seq::<usize>::empty());
    proof {
        assert forall|b: int| 0 <= b <= mask implies #[trigger] head@[b] == 0 by {
            assert(vstd::pervasive::cloned(0usize, head@[b]));
        }
    }
    let ghost gs = t.g;
    let mut s: usize = 0;
    while s < ng
        invariant
            gs == t.g,
            groups_ok(*c, gs),
            t.g.slots@ == old(t).g.slots@,
            t.idx@ == old(t).idx@,
            idx_ok(*c, gs.slots@, ng as int, t.idx@),
            mask <= MASK_MAX,
            ng == gs.slots@.len(),
            ng <= usize::MAX,
            s <= ng,
            t.next@.len() == ng,
            head@.len() == mask + 1,
            chains.len() == mask + 1,
            forall|b: int| 0 <= b <= mask ==> chain_enc(#[trigger] head@[b], t.next@, chains[b], s as int),
            forall|u: int| 0 <= u < s && !short_key(*c, (#[trigger] gs.slots@[u]).rep as int) ==>
                chains[bucket_of(row_hash(*c, gs.slots@[u].rep as int), mask) as int].contains(u as usize),
        decreases ng - s,
    {
        let ghost next0 = t.next@;
        let ghost head0 = head@;
        let ghost ch0 = chains;
        let ghost r = gs.slots@[s as int].rep as int;
        proof {
            assert(group_at(*c, gs, s as int));
            assert(arena_rf(gs, s as int).len() == text_at(rf_view(*c), r).len());
            assert(arena_ls(gs, s as int).len() == text_at(ls_view(*c), r).len());
        }
        if t.g.keys[s].m - t.g.keys[s].o == 1 && t.g.keys[s].e - t.g.keys[s].m == 1 {
            proof {
                assert(short_key(*c, r));
            }
            t.next.set(s, 0);
            proof {
                lemma_rehash_keep(head0, next0, ch0, mask, s as int, t.next@);
            }
        } else {
            proof {
                assert(!short_key(*c, r));
            }
            let b = bucket(t.g.keys[s].h, mask) as usize;
            let first = head[b];
            t.next.set(s, first);
            head.set(b, s + 1);
            proof {
                chains = ch0.update(b as int, seq![s].add(ch0[b as int]));
                lemma_rehash_link(head0, next0, ch0, mask, s as int, b as int, head@, t.next@, chains);
                assert forall|u: int| 0 <= u < s + 1 && !short_key(*c, (#[trigger] gs.slots@[u]).rep as int) implies
                    chains[bucket_of(row_hash(*c, gs.slots@[u].rep as int), mask) as int].contains(u as usize) by {
                    let bu = bucket_of(row_hash(*c, gs.slots@[u].rep as int), mask) as int;
                    if u == s {
                        assert(chains[b as int][0] == s);
                    } else {
                        assert(ch0[bu].contains(u as usize));
                        let m = choose|m: int| 0 <= m < ch0[bu].len() && ch0[bu][m] == u as usize;
                        if bu == b {
                            assert(chains[b as int][m + 1] == u as usize);
                        } else {
                            assert(chains[bu] == ch0[bu]);
                        }
                    }
                }
            }
        }
        s = s + 1;
    }
    t.head = head;
    t.mask = mask;
    t.chains = Ghost(chains);
}

/// Rehash step for a short-key slot `s`: the chains over `[0, s)` stay valid over `[0, s + 1)`.
pub proof fn lemma_rehash_keep(head: Seq<usize>, next0: Seq<usize>, ch: Seq<Seq<usize>>, mask: u64, s: int, next1: Seq<usize>)
    requires
        head.len() == mask + 1, ch.len() == mask + 1,
        0 <= s < next0.len(),
        next1 == next0.update(s, 0usize),
        forall|b: int| 0 <= b <= mask ==> chain_enc(#[trigger] head[b], next0, ch[b], s),
    ensures forall|b: int| 0 <= b <= mask ==> chain_enc(#[trigger] head[b], next1, ch[b], s + 1),
{
    assert forall|b: int| 0 <= b <= mask implies chain_enc(#[trigger] head[b], next1, ch[b], s + 1) by {
        assert(chain_enc(head[b], next0, ch[b], s));
        assert forall|k: int| 0 <= k < ch[b].len() implies next1[#[trigger] ch[b][k] as int]
            == (if k + 1 < ch[b].len() { (ch[b][k + 1] + 1) as usize } else { 0usize }) by {
            assert(ch[b][k] < s);
        }
    }
}

/// Rehash step for a long-key slot `s` put at the front of bucket `b`.
pub proof fn lemma_rehash_link(
    head0: Seq<usize>,
    next0: Seq<usize>,
    ch0: Seq<Seq<usize>>,
    mask: u64,
    s: int,
    b: int,
    head1: Seq<usize>,
    next1: Seq<usize>,
    ch1: Seq<Seq<usize>>,
)
    requires
        head0.len() == mask + 1, ch0.len() == mask + 1,
        0 <= s < next0.len(),
        s + 1 <= usize::MAX,
        0 <= b <= mask,
        next1 == next0.update(s, head0[b]),
        head1 == head0.update(b, (s + 1) as usize),
        ch1 == ch0.update(b, seq![s as usize].add(ch0[b])),
        forall|bb: int| 0 <= bb <= mask ==> chain_enc(#[trigger] head0[bb], next0, ch0[bb], s),
    ensures forall|bb: int| 0 <= bb <= mask ==> chain_enc(#[trigger] head1[bb], next1, ch1[bb], s + 1),
{
    assert forall|bb: int| 0 <= bb <= mask implies chain_enc(#[trigger] head1[bb], next1, ch1[bb], s + 1) by {
        assert(chain_enc(head0[bb], next0, ch0[bb], s));
        if bb == b {
            let old_ch = ch0[b];
            let ch = ch1[b];
            assert(ch.len() == old_ch.len() + 1);
            assert forall|k: int| 0 <= k < ch.len() implies #[trigger] ch[k] < s + 1 by {
                if k > 0 { assert(ch[k] == old_ch[k - 1]); }
            }
            assert forall|k: int| 0 <= k < ch.len() implies next1[#[trigger] ch[k] as int]
                == (if k + 1 < ch.len() { (ch[k + 1] + 1) as usize } else { 0usize }) by {
                if k == 0 {
                    if old_ch.len() > 0 {
                        assert(ch[1] == old_ch[0]);
                    }
                } else {
                    assert(ch[k] == old_ch[k - 1]);
                    assert(old_ch[k - 1] < s);
                    if k + 1 < ch.len() {
                        assert(ch[k + 1] == old_ch[k]);
                    }
                }
            }
        } else {
            assert(ch1[bb] == ch0[bb]);
            assert forall|k: int| 0 <= k < ch1[bb].len() implies next1[#[trigger] ch1[bb][k] as int]
                == (if k + 1 < ch1[bb].len() { (ch1[bb][k + 1] + 1) as usize } else { 0usize }) by {
                assert(ch0[bb][k] < s);
            }
        }
    }
}

} // verus!
