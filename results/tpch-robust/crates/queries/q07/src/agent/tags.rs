//! Row tags: the nation tags (`lines::name_tag`) of the nations, and the tags that the rows of a keyed table take
//! from a parent through a foreign key column (suppliers and customers from nations, orders from customers).
//!
//! `nation_tags` compares every nation name with `$1` and `$2`; `nation_words` packs them 2 bits per row (32 rows
//! per word, `keymap::rtag`). `fk_tag_pass` runs one `FkTagTask` per range of 32-row words: row `r`'s tag is the
//! parent map's tag of `fks[r]` (`keymap::tm_get`), and the task also reports whether the keys are positional
//! (`key[r] == base + r`), their least and greatest value, and how many rows have a non-zero tag. `nat_tag_of` (a
//! search of the nation table) serves the general path.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::link::query::{text_at, text_wf, TextView};
use crate::agent::tables::*;
use crate::agent::normal_form::*;
use crate::agent::lines::*;
use crate::agent::common::bits::*;
use crate::agent::keymap::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, MAX_WORKERS};
use crate::gendb_entry::runtime::WorkerFailure;
use crate::gendb_entry::work::filled;
use crate::agent::plan::{split_at, lemma_split};

verus! {

/// The nation columns a tag lookup reads.
#[derive(Clone, Copy)]
pub struct NationCols {
    pub nkey: &'static [i64],
    pub offs: &'static [i64],
    pub bytes: &'static [u8],
    pub nn: usize,
}

pub open spec fn nation_cols_ok(c: NationCols, sv: StoresView) -> bool {
    &&& c.nkey@ == nk(sv)
    &&& c.offs@ == nname_col(sv).offsets
    &&& c.bytes@ == nname_col(sv).bytes
    &&& text_wf(nname_col(sv), n_n(sv))
    &&& c.nn as int == n_n(sv)
    &&& keys_unique(nk(sv))
}

/// Every nation's tag.
pub open spec fn ntags_ok(ntag: Seq<u8>, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& ntag.len() == n_n(sv)
    &&& forall|a: int| 0 <= a < n_n(sv) ==> #[trigger] ntag[a] as int == name_tag(sv, ps, a)
}

/// Nation row `a`'s name is `p`.
fn name_eq(c: &NationCols, a: usize, p: &[u8], Ghost(sv): Ghost<StoresView>) -> (r: bool)
    requires nation_cols_ok(*c, sv), a < c.nn,
    ensures r == (nname(sv, a as int) == p@),
{
    let ghost t = nname_col(sv);
    assert(0 <= t.offsets[a as int] <= t.offsets[a + 1] <= t.bytes.len());
    let x0 = c.offs[a];
    let y0 = c.offs[a + 1];
    assert(x0 == t.offsets[a as int] && y0 == t.offsets[a + 1]);
    assert(c.bytes@.len() == t.bytes.len());
    let nb = c.bytes.len();
    assert(y0 <= nb);
    let x = x0 as usize;
    let y = y0 as usize;
    assert(x as int == x0 as int && y as int == y0 as int && x <= y);
    let n = p.len();
    if y - x != n {
        assert(nname(sv, a as int).len() != p@.len());
        return false;
    }
    let mut k: usize = 0;
    while k < n
        invariant
            nation_cols_ok(*c, sv), a < c.nn, t == nname_col(sv),
            k <= n, n == p@.len(), x + n == y, y <= c.bytes@.len(), c.bytes@ == t.bytes,
            x == t.offsets[a as int], y == t.offsets[a + 1],
            nname(sv, a as int) == t.bytes.subrange(x as int, y as int),
            forall|q: int| 0 <= q < k ==> c.bytes@[x + q] == p@[q],
        decreases n - k,
    {
        if c.bytes[x + k] != p[k] {
            assert(nname(sv, a as int)[k as int] == t.bytes[x + k]);
            return false;
        }
        k = k + 1;
    }
    assert(nname(sv, a as int) =~= p@);
    true
}

/// Every nation's tag: 1 if its name is `$1`, plus 2 if it is `$2`.
pub fn nation_tags(c: &NationCols, p1: &[u8], p2: &[u8], Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (ntag: Vec<u8>)
    requires nation_cols_ok(*c, sv), p1@ == p1_of(ps), p2@ == p2_of(ps),
    ensures ntags_ok(ntag@, sv, ps),
{
    let mut ntag: Vec<u8> = Vec::new();
    let mut a: usize = 0;
    while a < c.nn
        invariant
            nation_cols_ok(*c, sv), p1@ == p1_of(ps), p2@ == p2_of(ps), a <= c.nn, ntag@.len() == a,
            forall|q: int| 0 <= q < a ==> #[trigger] ntag@[q] as int == name_tag(sv, ps, q),
        decreases c.nn - a,
    {
        let e1 = name_eq(c, a, p1, Ghost(sv));
        let e2 = name_eq(c, a, p2, Ghost(sv));
        let t: u8 = (if e1 { 1u8 } else { 0u8 }) + (if e2 { 2u8 } else { 0u8 });
        ntag.push(t);
        a = a + 1;
    }
    ntag
}

/// The tag of the nation with key `key` (0 when there is none).
pub fn nat_tag_of(c: &NationCols, ntag: &Vec<u8>, key: i64, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (t: u8)
    requires nation_cols_ok(*c, sv), ntags_ok(ntag@, sv, ps),
    ensures t as int == nat_tag(sv, ps, key), t <= 3,
    no_unwind
{
    proof { lemma_key_row(nk(sv), key); }
    if c.nn > 0 {
        let g = key as i128 - c.nkey[0] as i128;
        if g >= 0 && g < c.nn as i128 {
            let gu = g as usize;
            if c.nkey[gu] == key {
                proof { assert(has_key(nk(sv), key)); }
                return ntag[gu];
            }
        }
    }
    let mut a: usize = 0;
    while a < c.nn
        invariant nation_cols_ok(*c, sv), ntags_ok(ntag@, sv, ps), a <= c.nn,
            forall|q: int| 0 <= q < a ==> nk(sv)[q] != key,
        decreases c.nn - a,
    {
        if c.nkey[a] == key {
            proof { assert(has_key(nk(sv), key)); }
            return ntag[a];
        }
        a = a + 1;
    }
    0
}

// ------------------------------------------------------------------------------------------------ row tags

/// Key column `keys` is `base + r` at row `r`.
pub open spec fn positional(keys: Seq<i64>, base: int) -> bool {
    forall|r: int| 0 <= r < keys.len() ==> #[trigger] keys[r] as int == base + r
}

/// On a positional key column a key resolves exactly in `base .. base + len`, at row `key - base`.
pub proof fn lemma_positional(keys: Seq<i64>, base: int, k: i64)
    requires positional(keys, base),
    ensures
        has_key(keys, k) == (base <= k < base + keys.len()),
        has_key(keys, k) ==> key_row(keys, k) == k - base,
{
    if base <= k < base + keys.len() {
        let r = k - base;
        assert(keys[r] as int == base + r);
        assert(has_key(keys, k));
    }
    if has_key(keys, k) {
        lemma_key_row(keys, k);
        let j = key_row(keys, k);
        assert(keys[j] as int == base + j);
    }
}

/// The nations' tags as row-tag words.
pub fn nation_words(ntag: &Vec<u8>, nn: usize, Ghost(sv): Ghost<StoresView>, Ghost(ps): Ghost<Seq<Literal>>) -> (w: Vec<u64>)
    requires ntags_ok(ntag@, sv, ps), nn == n_n(sv), nn < usize::MAX / 2,
    ensures w@.len() == nn / 32 + 1, forall|a: int| 0 <= a < nn ==> #[trigger] rtag(w@, a) == name_tag(sv, ps, a),
{
    let mut w = filled(nn / 32 + 1, 0u64);
    proof {
        assert forall|b: int| 0 <= b < 32 * w@.len() implies #[trigger] field2(w@[b / 32], (b % 32) as u64) == 0 by {
            assert(w@[b / 32] == 0u64);
            lemma_field2_zero((b % 32) as u64);
        }
    }
    let mut a: usize = 0;
    while a < nn
        invariant
            ntags_ok(ntag@, sv, ps), nn == n_n(sv), nn < usize::MAX / 2, a <= nn, w@.len() == nn / 32 + 1,
            forall|b: int| 0 <= b < a ==> #[trigger] rtag(w@, b) == name_tag(sv, ps, b),
            forall|b: int| a <= b < 32 * w@.len() ==> #[trigger] field2(w@[b / 32], (b % 32) as u64) == 0,
        decreases nn - a,
    {
        let t = ntag[a] as u64;
        assert(t as int == name_tag(sv, ps, a as int));
        assert(t <= 3);
        let ghost w0 = w@;
        let i = a / 32;
        let f = (a % 32) as u64;
        assert(field2(w0[i as int], f) == 0) by { assert(field2(w@[(a as int) / 32], ((a as int) % 32) as u64) == 0); }
        w[i] = w[i] | (t << (2 * f));
        proof {
            assert forall|b: int| 0 <= b < 32 * w@.len() implies #[trigger] field2(w@[b / 32], (b % 32) as u64)
                == if b == a { t } else { field2(w0[b / 32], (b % 32) as u64) } by {
                if b / 32 == i as int {
                    lemma_field2_set(w0[i as int], t, f, (b % 32) as u64);
                    if b % 32 == f as int { assert(b == a); }
                } else {
                    assert(w@[b / 32] == w0[b / 32]);
                }
            }
            assert forall|b: int| 0 <= b < a + 1 implies #[trigger] rtag(w@, b) == name_tag(sv, ps, b) by {
                assert(b < 32 * w@.len());
                if b < a { assert(rtag(w0, b) == name_tag(sv, ps, b)); }
            }
        }
        a = a + 1;
    }
    w
}

/// Whether `keys[lo..hi]` is `base + r` at each row `r`, and the least and greatest key (`i64::MAX`, `i64::MIN` when
/// the range is empty).
pub fn key_stats(keys: &[i64], lo: usize, hi: usize, base: i64) -> (r: (bool, i64, i64))
    requires lo <= hi <= keys@.len(),
    ensures
        r.0 ==> forall|i: int| lo <= i < hi ==> #[trigger] keys@[i] as int == base + i,
        forall|i: int| lo <= i < hi ==> r.1 <= #[trigger] keys@[i] <= r.2,
    no_unwind
{
    let mut pos = true;
    let mut kmin = i64::MAX;
    let mut kmax = i64::MIN;
    let mut i = lo;
    while i < hi
        invariant
            lo <= i <= hi <= keys@.len(),
            pos ==> forall|j: int| lo <= j < i ==> #[trigger] keys@[j] as int == base + j,
            forall|j: int| lo <= j < i ==> kmin <= #[trigger] keys@[j] <= kmax,
        decreases hi - i,
    {
        let k = keys[i];
        if (k as i128) != (base as i128) + (i as i128) {
            pos = false;
        }
        if k < kmin { kmin = k; }
        if k > kmax { kmax = k; }
        i = i + 1;
    }
    (pos, kmin, kmax)
}

/// `n` zero words (a zeroed allocation: its pages are touched first by the task that fills them).
pub fn zero_words(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n,
{
    vec![0u64; n]
}

/// The tag columns of a keyed table: its keys, its foreign keys into the parent, and its row count.
#[derive(Clone, Copy)]
pub struct FkCols {
    pub keys: &'static [i64],
    pub fks: &'static [i64],
    pub n: usize,
    pub base: i64,
}

pub open spec fn fk_cols_ok(c: FkCols) -> bool {
    &&& c.keys@.len() == c.n && c.fks@.len() == c.n && c.n < usize::MAX / 2
}

/// Words `wl..wh` of the row tags (`out[w - wl]` is word `w`): row `r`'s tag is `g(fks[r])`.
pub open spec fn fk_range_ok(out: Seq<u64>, fks: Seq<i64>, g: spec_fn(i64) -> int, wl: int, wh: int) -> bool {
    &&& out.len() == wh - wl
    &&& forall|r: int| 32 * wl <= r < 32 * wh && r < fks.len() ==>
        #[trigger] field2(out[r / 32 - wl], (r % 32) as u64) as int == g(fks[r])
}

/// One task: words `wl..wh` of the row tags, the positional check, the key range and the tagged-row count.
pub struct FkTagTask {
    pub cols: FkCols,
    pub parent: Arc<TagMap>,
    pub wl: usize,
    pub wh: usize,
    pub out: Vec<u64>,
    pub g: Ghost<spec_fn(i64) -> int>,
}

/// A task's result: words, positional flag, least and greatest key, tagged rows.
pub type FkOut = (Vec<u64>, bool, i64, i64, usize);

pub open spec fn fk_out_ok(o: FkOut, c: FkCols, g: spec_fn(i64) -> int, wl: int, wh: int) -> bool {
    &&& fk_range_ok(o.0@, c.fks@, g, wl, wh)
    &&& o.1 ==> forall|r: int| 32 * wl <= r < 32 * wh && r < c.n ==> #[trigger] c.keys@[r] as int == c.base + r
    &&& forall|r: int| 32 * wl <= r < 32 * wh && r < c.n ==> o.2 <= #[trigger] c.keys@[r] <= o.3
}

impl WorkerTask for FkTagTask {
    type Output = FkOut;

    open spec fn pre(&self) -> bool {
        &&& fk_cols_ok(self.cols)
        &&& tm_ok(*self.parent, self.g@)
        &&& self.wl <= self.wh && 32 * self.wh <= usize::MAX
        &&& self.out@.len() == self.wh - self.wl
    }

    open spec fn post(&self, out: FkOut) -> bool {
        fk_out_ok(out, self.cols, self.g@, self.wl as int, self.wh as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.wl as u64, self.wh as u64)
    }

    fn run(self) -> (out: FkOut) {
        let parent: &TagMap = &*self.parent;
        fk_range(&self.cols, parent, self.wl, self.wh, self.out, Ghost(self.g@))
    }
}

/// The body of an `FkTagTask`.
fn fk_range(c: &FkCols, parent: &TagMap, wl: usize, wh: usize, out: Vec<u64>, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (r: FkOut)
    requires fk_cols_ok(*c), tm_ok(*parent, g), wl <= wh, 32 * wh <= usize::MAX, out@.len() == wh - wl,
    ensures fk_out_ok(r, *c, g, wl as int, wh as int),
    no_unwind
{
    let mut out = out;
    let mut cnt: usize = 0;
    let mut pos = true;
    let mut kmin = i64::MAX;
    let mut kmax = i64::MIN;
    let mut w = wl;
    while w < wh
        invariant
            fk_cols_ok(*c), tm_ok(*parent, g), wl <= w <= wh, 32 * wh <= usize::MAX, out@.len() == wh - wl, cnt <= 32 * w,
            forall|r: int| 32 * wl <= r < 32 * w && r < c.n ==> #[trigger] field2(out@[r / 32 - wl], (r % 32) as u64) as int == g(c.fks@[r]),
            pos ==> forall|r: int| 32 * wl <= r < 32 * w && r < c.n ==> #[trigger] c.keys@[r] as int == c.base + r,
            forall|r: int| 32 * wl <= r < 32 * w && r < c.n ==> kmin <= #[trigger] c.keys@[r] <= kmax,
        decreases wh - w,
    {
        let lo = 32 * w;
        let mut m: u64 = 0;
        let mut k: usize = 0;
        proof {
            assert forall|u: u64| u < 32 implies #[trigger] field2(0u64, u) == 0 by { lemma_field2_zero(u); }
        }
        while k < 32
            invariant
                fk_cols_ok(*c), tm_ok(*parent, g), lo == 32 * w, wl <= w < wh, k <= 32, 32 * w + 32 <= usize::MAX, cnt <= lo + k,
                forall|u: u64| u < k && lo + u < c.n ==> #[trigger] field2(m, u) as int == g(c.fks@[lo + u]),
                forall|u: u64| k <= u < 32 ==> #[trigger] field2(m, u) == 0,
                pos ==> forall|r: int| 32 * wl <= r < lo + k && r < c.n ==> #[trigger] c.keys@[r] as int == c.base + r,
                forall|r: int| 32 * wl <= r < lo + k && r < c.n ==> kmin <= #[trigger] c.keys@[r] <= kmax,
            decreases 32 - k,
        {
            let r = lo + k;
            let mut t: u64 = 0;
            if r < c.n {
                t = tm_get(parent, c.fks[r], Ghost(g));
                if t != 0 {
                    cnt = cnt + 1;
                }
                let key = c.keys[r];
                if (key as i128) != (c.base as i128) + (r as i128) {
                    pos = false;
                }
                if key < kmin { kmin = key; }
                if key > kmax { kmax = key; }
            }
            let ghost m0 = m;
            m = m | (t << (2 * (k as u64)));
            proof {
                assert forall|u: u64| u < 32 implies #[trigger] field2(m, u) == if u == k as u64 { t } else { field2(m0, u) } by {
                    lemma_field2_set(m0, t, k as u64, u);
                }
            }
            k = k + 1;
        }
        let ghost out0 = out@;
        out[w - wl] = m;
        proof {
            assert forall|r: int| 32 * wl <= r < 32 * (w + 1) && r < c.n implies #[trigger] field2(out@[r / 32 - wl], (r % 32) as u64) as int == g(c.fks@[r]) by {
                if r < 32 * w {
                    assert(out@[r / 32 - wl] == out0[r / 32 - wl]);
                } else {
                    assert(r / 32 == w);
                    let b = (r % 32) as u64;
                    assert(32 * w + b == r);
                }
            }
        }
        w = w + 1;
    }
    (out, pos, kmin, kmax, cnt)
}

/// The row tags of a keyed table taken from its parent's map through `fks`, in parallel over ranges of 32-row words;
/// whether its keys are positional from `cols.base`, their least and greatest value, and its tagged-row count.
pub fn fk_tag_pass(cols: FkCols, parent: Arc<TagMap>, workers: usize, dispatch: &mut Dispatch, Ghost(g): Ghost<spec_fn(i64) -> int>)
    -> (r: Result<FkOut, WorkerFailure>)
    requires fk_cols_ok(cols), tm_ok(*parent, g), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(o) ==> {
        &&& o.0@.len() == cols.n / 32 + 1
        &&& forall|i: int| 0 <= i < cols.n ==> #[trigger] rtag(o.0@, i) == g(cols.fks@[i])
        &&& o.1 ==> positional(cols.keys@, cols.base as int)
        &&& keys_within(cols.keys@, o.2, o.3)
    },
{
    let nw = cols.n / 32 + 1;
    let cap: usize = if workers > 32 { 32 } else { workers };
    let nt: usize = if nw / 4096 + 1 < cap { nw / 4096 + 1 } else { cap };
    let mut tasks: Vec<FkTagTask> = Vec::new();
    let mut k: usize = 0;
    while k < nt
        invariant
            fk_cols_ok(cols), tm_ok(*parent, g), nw == cols.n / 32 + 1, 1 <= nt <= MAX_WORKERS, k <= nt, tasks@.len() == k,
            forall|t: int| 0 <= t < k ==> (#[trigger] tasks@[t]).pre() && tasks@[t].cols == cols && tasks@[t].g@ == g
                && tasks@[t].wl == split_at(nw as int, nt as int, t) && tasks@[t].wh == split_at(nw as int, nt as int, t + 1),
        decreases nt - k,
    {
        proof { lemma_split(nw as int, nt as int, k as int); }
        let wl = k * (nw / nt) + if k < nw % nt { k } else { nw % nt };
        let wh = wl + nw / nt + if k < nw % nt { 1usize } else { 0usize };
        tasks.push(FkTagTask { cols, parent: parent.clone(), wl, wh, out: zero_words(wh - wl), g: Ghost(g) });
        k = k + 1;
    }
    let ghost tasks0 = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(e) => { return Err(e); },
    };
    let ghost outs0 = outs@;
    proof {
        assert forall|u: int| 0 <= u < nt implies fk_out_ok(#[trigger] outs0[u], cols, g,
            split_at(nw as int, nt as int, u), split_at(nw as int, nt as int, u + 1)) by {
            assert(tasks0[u].post(outs0[u]));
        }
    }
    let mut outs = outs;
    let mut words: Vec<u64> = Vec::with_capacity(nw);
    let mut pos = true;
    let mut kmin = i64::MAX;
    let mut kmax = i64::MIN;
    let mut cnt: usize = 0;
    let mut t: usize = 0;
    proof { lemma_split(nw as int, nt as int, 0); }
    while t < nt
        invariant
            1 <= nt, t <= nt, outs0.len() == nt, nw == cols.n / 32 + 1, fk_cols_ok(cols),
            outs@ == outs0.subrange(t as int, nt as int),
            words@.len() == split_at(nw as int, nt as int, t as int),
            forall|u: int| 0 <= u < nt ==> fk_out_ok(#[trigger] outs0[u], cols, g,
                split_at(nw as int, nt as int, u), split_at(nw as int, nt as int, u + 1)),
            forall|r: int| 0 <= r < 32 * split_at(nw as int, nt as int, t as int) && r < cols.n ==>
                #[trigger] field2(words@[r / 32], (r % 32) as u64) as int == g(cols.fks@[r]),
            pos ==> forall|r: int| 0 <= r < 32 * split_at(nw as int, nt as int, t as int) && r < cols.n ==>
                #[trigger] cols.keys@[r] as int == cols.base + r,
            forall|r: int| 0 <= r < 32 * split_at(nw as int, nt as int, t as int) && r < cols.n ==>
                kmin <= #[trigger] cols.keys@[r] <= kmax,
        decreases nt - t,
    {
        proof { lemma_split(nw as int, nt as int, t as int); }
        let ghost (wl, wh) = (split_at(nw as int, nt as int, t as int), split_at(nw as int, nt as int, t + 1));
        let (mut v, p, lo, hi, c) = outs.remove(0);
        assert((v@, p, lo, hi) == (outs0[t as int].0@, outs0[t as int].1, outs0[t as int].2, outs0[t as int].3));
        let ghost words0 = words@;
        let ghost v0 = v@;
        let ghost (kmin0, kmax0) = (kmin, kmax);
        words.append(&mut v);
        if lo < kmin { kmin = lo; }
        if hi > kmax { kmax = hi; }
        cnt = if c < usize::MAX - cnt { cnt + c } else { usize::MAX };
        proof {
            assert(words@ == words0 + v0);
            assert forall|r: int| 0 <= r < 32 * wh && r < cols.n implies #[trigger] field2(words@[r / 32], (r % 32) as u64) as int == g(cols.fks@[r]) by {
                if r < 32 * wl {
                    assert(words@[r / 32] == words0[r / 32]);
                } else {
                    assert(words@[r / 32] == v0[r / 32 - wl]);
                }
            }
            if pos && p {
                assert forall|r: int| 0 <= r < 32 * wh && r < cols.n implies #[trigger] cols.keys@[r] as int == cols.base + r by {
                    if r >= 32 * wl {
                        assert(cols.keys@[r] as int == cols.base + r);
                    }
                }
            }
            assert forall|r: int| 0 <= r < 32 * wh && r < cols.n implies kmin <= #[trigger] cols.keys@[r] <= kmax by {
                if r < 32 * wl {
                    assert(kmin0 <= cols.keys@[r] <= kmax0);
                } else {
                    assert(lo <= cols.keys@[r] <= hi);
                }
            }
        }
        pos = pos && p;
        t = t + 1;
        proof {
            assert(outs@ =~= outs0.subrange(t as int, nt as int));
        }
    }
    proof {
        assert forall|r: int| 0 <= r < cols.n implies #[trigger] rtag(words@, r) == g(cols.fks@[r]) by {
            assert(r < 32 * nw);
        }
        if pos {
            assert forall|r: int| 0 <= r < cols.keys@.len() implies #[trigger] cols.keys@[r] as int == cols.base + r by {
                assert(r < 32 * nw);
            }
        }
        assert forall|r: int| 0 <= r < cols.keys@.len() implies kmin <= #[trigger] cols.keys@[r] <= kmax by {
            assert(r < 32 * nw);
        }
    }
    Ok((words, pos, kmin, kmax, cnt))
}

/// The map of a keyed table from its row tags: the row tags themselves for positional keys, else a built map
/// (`None` when the build falls short; see `keymap::tm_build`).
pub fn table_map(keys: &'static [i64], words: Vec<u64>, n: usize, pos: bool, base: i64, kmin: i64, kmax: i64, workers: usize,
    dispatch: &mut Dispatch, Ghost(g): Ghost<spec_fn(i64) -> int>) -> (r: Result<Option<TagMap>, WorkerFailure>)
    requires
        keys@.len() == n, words@.len() == n / 32 + 1, n < usize::MAX / 2, keys_unique(keys@),
        pos ==> positional(keys@, base as int), keys_within(keys@, kmin, kmax),
        forall|k: i64| #[trigger] g(k) == ktag(keys@, words@, k), 1 <= workers <= MAX_WORKERS,
    ensures r matches Ok(Some(m)) ==> tm_ok(m, g),
{
    if n == 0 {
        proof {
            assert forall|k: i64| #[trigger] g(k) == 0 by {
                assert(!has_key(keys@, k));
            }
        }
        return Ok(Some(tm_empty(Ghost(g))));
    }
    if pos {
        proof {
            lemma_ktag_bounded(keys@, words@, g);
            assert(keys@[n - 1] as int == base + n - 1);
            assert(n as int <= 32 * words@.len());
        }
        return Ok(Some(tm_flat(words, base, n, Ghost(keys@), Ghost(g))));
    }
    tm_build(keys, Arc::new(words), n, kmin, kmax, workers, dispatch, Ghost(g))
}

} // verus!
