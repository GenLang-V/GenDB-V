//! The part pass: per part row, whether it passes the part conditions (`part_ok`: size among `$3..$10`, brand not
//! `$1`, type not matching `$2`) and its group code; no assumption on the order or the keys of the rows.
//!
//! Group codes: the brand and type of a part get their ids in two dictionaries built before the pass
//! (`common::text_dict`), the size its position `j` in the distinct sizes `szl`; the code is
//! `bid << 32 | tid << 3 | j` (`code_of`). The tests "brand is `$1`" and "type matches `$2`" are made once per
//! dictionary entry (`bskip`, `tskip`). A part of a listed size whose brand or type is not in the dictionaries is a
//! miss: its row goes to `misses`, and the caller classifies it after extending the dictionaries; the task also
//! files the row under the hash bucket of each missing value (`misses::split_row`), from which the caller collects
//! the new values.
//!
//! Output (one task per range `lo..hi` of part rows): the qualifying rows, as their key and code, in the region of
//! the key's partition (`common::key_index::plan_part`): `keys[q]`, `codes[q]`.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::model::*;
use crate::agent::cols::*;
use crate::agent::sem_sub::like_res;
use crate::agent::sem_row::*;
use crate::agent::common::text_dict::*;
use crate::agent::common::word_cache::WordCache;
use crate::agent::common::multi_dict::MultiDict;
use crate::agent::common::key_index::*;
use crate::agent::misses::{rows_in, split_row};

verus! {

/// The position of key `x` in `keys` (distinct keys: the only one).
pub open spec fn key_index(keys: Seq<Seq<u8>>, x: Seq<u8>) -> int {
    choose|i: int| 0 <= i < keys.len() && keys[i] == x
}

/// The position of size `s` in `szl`.
pub open spec fn size_index(szl: Seq<i64>, s: i64) -> int {
    choose|j: int| 0 <= j < szl.len() && szl[j] == s
}

/// The code of ids `bid`, `tid` and size position `j`.
pub open spec fn pack(bid: int, tid: int, j: int) -> u64 {
    ((bid as u64) << 32u64) | ((tid as u64) << 3u64) | (j as u64)
}

/// The group code of part row `a`.
pub open spec fn code_of(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, sv: StoresView, a: int) -> u64 {
    pack(key_index(kb, p_brand(sv, a)), key_index(kt, p_type(sv, a)), size_index(szl, p_sizes(sv)[a]))
}

/// The keys are distinct.
pub open spec fn distinct_keys(keys: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> keys[i] != keys[j]
}

/// The distinct sizes `szl` are exactly the values of `$3..$10`.
pub open spec fn sizes_ok(szl: Seq<i64>, ps: Seq<Literal>) -> bool {
    &&& 1 <= szl.len() <= 8
    &&& forall|i: int, j: int| 0 <= i < j < szl.len() ==> szl[i] != szl[j]
    &&& forall|s: int| size_match(ps, 8, s) <==> exists|j: int| 0 <= j < szl.len() && szl[j] == s
}

/// The dictionaries' per-entry tests.
pub open spec fn flags_ok(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, bskip: Seq<bool>, tskip: Seq<bool>, ps: Seq<Literal>) -> bool {
    &&& bskip.len() == kb.len() && tskip.len() == kt.len()
    &&& forall|i: int| 0 <= i < kb.len() ==> #[trigger] bskip[i] == (kb[i] == brand_lit(ps))
    &&& forall|i: int| 0 <= i < kt.len() ==> #[trigger] tskip[i] == (like_res(kt[i], pat_lit(ps)) == Ok::<Val, SqlError>(Val::Bool(true)))
}

/// Part row `a` has a listed size, but its brand or type is not a dictionary key.
pub open spec fn missed(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, sv: StoresView, ps: Seq<Literal>, a: int) -> bool {
    size_match(ps, 8, p_sizes(sv)[a] as int) && (!kb.contains(p_brand(sv, a)) || !kt.contains(p_type(sv, a)))
}

/// Bit `s` of the size mask.
pub open spec fn mask_bit(smask: u64, s: int) -> bool {
    (smask >> (s as u64)) & 1u64 == 1u64
}

/// The size mask and slots at size `s` (`0 <= s < 64`): the bit says whether `s` is listed, the slot where.
pub open spec fn mask_at(smask: u64, sslot: Seq<u8>, szl: Seq<i64>, s: int) -> bool {
    &&& mask_bit(smask, s) <==> exists|j: int| 0 <= j < szl.len() && szl[j] == s
    &&& mask_bit(smask, s) ==> sslot[s] < szl.len() && szl[sslot[s] as int] == s
}

/// The size mask and slots describe the listed sizes in `0..64`.
pub open spec fn mask_ok(smask: u64, sslot: Seq<u8>, szl: Seq<i64>) -> bool {
    &&& sslot.len() == 64
    &&& forall|s: int| 0 <= s < 64 ==> #[trigger] mask_at(smask, sslot, szl, s)
}

/// The bound of type ids (they take 29 bits of a code).
pub const TID_LIMIT: usize = 0x2000_0000;

/// The read-only inputs shared by the part tasks and the caller's classification of missed rows.
pub struct PartCtx {
    pub c: Cols,
    pub szl: Vec<i64>,
    pub smask: u64,
    pub sslot: Vec<u8>,
    pub bdict: Arc<MultiDict>,
    pub tdict: Arc<MultiDict>,
    pub bcache: Arc<WordCache>,
    pub tcache: Arc<WordCache>,
    pub bskip: Arc<Vec<bool>>,
    pub tskip: Arc<Vec<bool>>,
    pub plan: Plan,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The inputs are consistent.
pub open spec fn ctx_ok(t: PartCtx) -> bool {
    let (sv, ps) = (t.sv@, t.ps@);
    let (kb, kt) = (t.bdict.keys(), t.tdict.keys());
    &&& cols_ok(t.c, sv) && stores_wf(sv)
    &&& t.c.np < 0x1_0000_0000
    &&& t.bdict.wf() && t.tdict.wf() && t.tdict.n() < TID_LIMIT
    &&& t.bcache.wf(kb) && t.tcache.wf(kt)
    &&& sizes_ok(t.szl@, ps)
    &&& mask_ok(t.smask, t.sslot@, t.szl@)
    &&& flags_ok(kb, kt, t.bskip@, t.tskip@, ps)
    &&& plan_wf(t.plan)
    &&& forall|a: int| 0 <= a < t.c.np ==> 0 <= #[trigger] plan_part(t.plan, p_keys(sv)[a])
}

/// One range of part rows.
pub struct PartTask {
    pub lo: usize,
    pub hi: usize,
    pub nq: usize,
    pub ctx: Arc<PartCtx>,
}

/// Entries `(key, code)` by partition.
pub struct Regions {
    pub keys: Vec<Vec<i64>>,
    pub codes: Vec<Vec<u64>>,
}

/// A task's result.
pub struct PartOut {
    pub lo: usize,
    pub hi: usize,
    pub reg: Regions,
    pub misses: Vec<u32>,
}

/// A task's result and its missed rows by the hash bucket of the missing brand and of the missing type.
pub struct PartRes {
    pub out: PartOut,
    pub split: (Vec<Vec<u32>>, Vec<Vec<u32>>),
}

/// Row `a` qualifies and the dictionaries hold its brand and type.
pub open spec fn emits(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, sv: StoresView, ps: Seq<Literal>, a: int) -> bool {
    part_ok(sv, ps, a) && !missed(kb, kt, sv, ps, a)
}

/// The entry `(k, code)` in partition `q` is that of a row of `lo..hi` that emits.
pub open spec fn entry_ok(k: i64, code: u64, q: int, lo: int, hi: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& plan_part(plan, k) == q
    &&& exists|a: int| lo <= a < hi && #[trigger] p_keys(sv)[a] == k && emits(kb, kt, sv, ps, a)
        && code == code_of(kb, kt, szl, sv, a)
}

/// Region `q` holds the entry `(k, code)`.
pub open spec fn region_has(reg: Regions, q: int, k: i64, code: u64) -> bool {
    exists|i: int| 0 <= i < reg.keys@[q]@.len() && #[trigger] reg.keys@[q]@[i] == k && reg.codes@[q]@[i] == code
}

/// The regions have `n` partitions of matching lengths.
pub open spec fn regions_wf(reg: Regions, n: int) -> bool {
    &&& reg.keys@.len() == n && reg.codes@.len() == n
    &&& forall|q: int| 0 <= q < n ==> (#[trigger] reg.keys@[q])@.len() == reg.codes@[q]@.len()
}

/// Every entry of the regions is that of a row of `lo..hi` that emits.
pub open spec fn entries_valid(reg: Regions, lo: int, hi: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& regions_wf(reg, plan.count as int)
    &&& forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
        ==> entry_ok(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo, hi, kb, kt, szl, plan, sv, ps)
}

/// The regions hold the entry of row `a`.
pub open spec fn row_held(reg: Regions, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan, sv: StoresView, a: int) -> bool {
    region_has(reg, plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a], code_of(kb, kt, szl, sv, a))
}

/// The entries of the regions are exactly those of the rows of `lo..hi` that emit (as a set).
pub open spec fn regions_ok(reg: Regions, lo: int, hi: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& entries_valid(reg, lo, hi, kb, kt, szl, plan, sv, ps)
    &&& forall|a: int| lo <= a < hi && #[trigger] emits(kb, kt, sv, ps, a) ==> row_held(reg, kb, kt, szl, plan, sv, a)
}

/// Valid entries of `lo..h1` are valid entries of `lo..h2` for `h1 <= h2`.
pub proof fn lemma_valid_widen(reg: Regions, lo: int, h1: int, h2: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>)
    requires entries_valid(reg, lo, h1, kb, kt, szl, plan, sv, ps), h1 <= h2,
    ensures entries_valid(reg, lo, h2, kb, kt, szl, plan, sv, ps),
{
    assert forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
        implies entry_ok(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo, h2, kb, kt, szl, plan, sv, ps) by {
        assert(entry_ok(reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo, h1, kb, kt, szl, plan, sv, ps));
        let b = choose|b: int| lo <= b < h1 && #[trigger] p_keys(sv)[b] == reg.keys@[q]@[i] && emits(kb, kt, sv, ps, b)
            && reg.codes@[q]@[i] == code_of(kb, kt, szl, sv, b);
        assert(p_keys(sv)[b] == reg.keys@[q]@[i]);
    }
}

/// `misses` lists exactly the rows of `lo..hi` that miss a dictionary.
pub open spec fn misses_ok(misses: Seq<u32>, lo: int, hi: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, sv: StoresView,
    ps: Seq<Literal>) -> bool {
    &&& forall|i: int| 0 <= i < misses.len() ==> lo <= #[trigger] misses[i] < hi && missed(kb, kt, sv, ps, misses[i] as int)
    &&& forall|a: int| lo <= a < hi && #[trigger] missed(kb, kt, sv, ps, a) ==> misses.contains(a as u32)
}

/// Empty regions for `n` partitions.
pub fn new_regions(n: usize) -> (r: Regions)
    ensures regions_wf(r, n as int),
        forall|q: int| 0 <= q < n ==> (#[trigger] r.keys@[q])@.len() == 0 && r.codes@[q]@.len() == 0,
{
    let mut keys: Vec<Vec<i64>> = Vec::new();
    let mut codes: Vec<Vec<u64>> = Vec::new();
    let mut q: usize = 0;
    while q < n
        invariant q <= n, keys@.len() == q, codes@.len() == q,
            forall|x: int| 0 <= x < q ==> (#[trigger] keys@[x])@.len() == 0 && codes@[x]@.len() == 0,
        decreases n - q,
    {
        keys.push(Vec::new());
        codes.push(Vec::new());
        q = q + 1;
    }
    Regions { keys, codes }
}

/// Empty regions hold no entry, so they are the regions of an empty range.
pub proof fn lemma_regions_empty(reg: Regions, lo: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan,
    sv: StoresView, ps: Seq<Literal>)
    requires regions_wf(reg, plan.count as int),
        forall|q: int| 0 <= q < plan.count ==> (#[trigger] reg.keys@[q])@.len() == 0,
    ensures regions_ok(reg, lo, lo, kb, kt, szl, plan, sv, ps),
{
}

/// The position of `s` in the distinct sizes, or `szl.len()` when it is not listed.
pub fn size_pos(szl: &Vec<i64>, s: i64) -> (j: usize)
    requires szl@.len() <= 8,
    ensures
        j <= szl@.len(),
        j < szl@.len() ==> szl@[j as int] == s,
        j == szl@.len() ==> forall|k: int| 0 <= k < szl@.len() ==> szl@[k] != s,
    no_unwind
{
    let n = szl.len();
    let mut j: usize = n;
    let mut k: usize = 0;
    while k < n
        invariant
            n == szl@.len(), k <= n, j <= n,
            j < n ==> szl@[j as int] == s,
            j == n ==> forall|x: int| 0 <= x < k ==> szl@[x] != s,
        decreases n - k,
    {
        if szl[k] == s {
            j = k;
        }
        k = k + 1;
    }
    j
}

/// The position of a key among distinct keys is its `key_index`.
pub proof fn lemma_find_index(keys: Seq<Seq<u8>>, x: Seq<u8>, r: int)
    requires distinct_keys(keys), 0 <= r < keys.len(), keys[r] == x,
    ensures key_index(keys, x) == r, keys.contains(x),
{
    let i = key_index(keys, x);
    assert(0 <= i < keys.len() && keys[i] == x);
    if i != r {
        if i < r { assert(keys[i] != keys[r]); } else { assert(keys[r] != keys[i]); }
    }
}

/// The position of a listed size is its `size_index`.
pub proof fn lemma_size_index(szl: Seq<i64>, s: i64, j: int)
    requires 0 <= j < szl.len(), szl[j] == s, forall|i: int, k: int| 0 <= i < k < szl.len() ==> szl[i] != szl[k],
    ensures size_index(szl, s) == j,
{
    let i = size_index(szl, s);
    if i != j {
        if i < j { assert(szl[i] != szl[j]); } else { assert(szl[j] != szl[i]); }
    }
}

/// The distinct keys of a well-formed dictionary.
pub proof fn lemma_dict_keys(d: TextDict)
    requires d.wf(),
    ensures distinct_keys(d.keys()),
{
    d.lemma_keys_distinct();
}

/// Whether size `s` is listed (the mask for `0..64`, the list otherwise), and its position.
fn size_slot(t: &PartCtx, s: i64) -> (j: usize)
    requires ctx_ok(*t),
    ensures
        j <= t.szl@.len(),
        j < t.szl@.len() ==> t.szl@[j as int] == s && size_match(t.ps@, 8, s as int),
        j == t.szl@.len() ==> !size_match(t.ps@, 8, s as int),
    no_unwind
{
    let ghost ps = t.ps@;
    let nsz = t.szl.len();
    if 0 <= s && s < 64 {
        proof { assert(mask_at(t.smask, t.sslot@, t.szl@, s as int)); }
        if (t.smask >> (s as u64)) & 1u64 == 1u64 {
            let j = t.sslot[s as usize] as usize;
            proof { assert(t.szl@[j as int] == s as int); }
            j
        } else {
            proof {
                if size_match(ps, 8, s as int) {
                    let x = choose|x: int| 0 <= x < t.szl@.len() && t.szl@[x] == s as int;
                }
            }
            nsz
        }
    } else {
        let j = size_pos(&t.szl, s);
        proof {
            if j == nsz && size_match(ps, 8, s as int) {
                let x = choose|x: int| 0 <= x < t.szl@.len() && t.szl@[x] == s as int;
            }
        }
        j
    }
}

/// Packing a code and reading its parts back.
pub proof fn lemma_pack(bid: u64, tid: u64, j: u64)
    requires bid < 0x1_0000_0000, tid < 0x2000_0000, j < 8,
    ensures ({
        let code = (bid << 32u64) | (tid << 3u64) | j;
        &&& code >> 32u64 == bid
        &&& (code & 0xFFFF_FFFFu64) >> 3u64 == tid
        &&& code & 7u64 == j
    }),
{
    assert(({
        let code = (bid << 32u64) | (tid << 3u64) | j;
        &&& code >> 32u64 == bid
        &&& (code & 0xFFFF_FFFFu64) >> 3u64 == tid
        &&& code & 7u64 == j
    })) by (bit_vector) requires bid < 0x1_0000_0000, tid < 0x2000_0000, j < 8;
}

/// The class of a part row.
pub enum RowClass {
    Skip,
    Miss,
    Emit(u64),
}

/// Classify row `a` with the dictionaries (caches first).
pub fn classify(t: &PartCtx, a: usize) -> (r: RowClass)
    requires ctx_ok(*t), a < t.c.np,
    ensures ({
        let (sv, ps) = (t.sv@, t.ps@);
        let (kb, kt) = (t.bdict.keys(), t.tdict.keys());
        match r {
            RowClass::Skip => !part_ok(sv, ps, a as int) && !missed(kb, kt, sv, ps, a as int),
            RowClass::Miss => missed(kb, kt, sv, ps, a as int),
            RowClass::Emit(code) => emits(kb, kt, sv, ps, a as int) && code == code_of(kb, kt, t.szl@, sv, a as int),
        }
    }),
    no_unwind
{
    let ghost (sv, ps) = (t.sv@, t.ps@);
    let ghost (kb, kt) = (t.bdict.keys(), t.tdict.keys());
    let c = t.c;
    let s = c.p_size[a];
    let j = size_slot(t, s);
    if j >= t.szl.len() {
        return RowClass::Skip;
    }
    let (bx, by) = trange(&c.brand, a, Ghost(c.np as int));
    let mut bid = t.bcache.lookup(c.brand.bytes, bx, by, Ghost(kb));
    if bid == ABSENT {
        bid = t.bdict.find(c.brand.bytes, bx, by);
    }
    let (tx, ty) = trange(&c.ptype, a, Ghost(c.np as int));
    let mut tid = t.tcache.lookup(c.ptype.bytes, tx, ty, Ghost(kt));
    if tid == ABSENT {
        tid = t.tdict.find(c.ptype.bytes, tx, ty);
    }
    proof {
        assert(c.brand.bytes@.subrange(bx as int, by as int) == p_brand(sv, a as int));
        assert(c.ptype.bytes@.subrange(tx as int, ty as int) == p_type(sv, a as int));
    }
    if bid == ABSENT || tid == ABSENT {
        proof {
            if bid == ABSENT {
                assert(!kb.contains(p_brand(sv, a as int))) by {
                    if kb.contains(p_brand(sv, a as int)) {
                        let x = choose|x: int| 0 <= x < kb.len() && kb[x] == p_brand(sv, a as int);
                        assert(t.bdict.keys()[x] != p_brand(sv, a as int));
                    }
                }
            } else {
                assert(!kt.contains(p_type(sv, a as int))) by {
                    if kt.contains(p_type(sv, a as int)) {
                        let x = choose|x: int| 0 <= x < kt.len() && kt[x] == p_type(sv, a as int);
                        assert(t.tdict.keys()[x] != p_type(sv, a as int));
                    }
                }
            }
        }
        return RowClass::Miss;
    }
    proof {
        t.bdict.lemma_keys_distinct();
        t.tdict.lemma_keys_distinct();
        assert(kb[bid as int] == p_brand(sv, a as int));
        assert(kt[tid as int] == p_type(sv, a as int));
        lemma_find_index(kb, p_brand(sv, a as int), bid as int);
        lemma_find_index(kt, p_type(sv, a as int), tid as int);
        assert(!missed(kb, kt, sv, ps, a as int));
        lemma_size_index(t.szl@, s, j as int);
        assert(t.bskip@[bid as int] == (kb[bid as int] == brand_lit(ps)));
        assert(t.tskip@[tid as int] == (like_res(kt[tid as int], pat_lit(ps)) == Ok::<Val, SqlError>(Val::Bool(true))));
    }
    if t.bskip[bid as usize] || t.tskip[tid as usize] {
        return RowClass::Skip;
    }
    proof {
        assert(tid < TID_LIMIT);
    }
    let code = ((bid as u64) << 32u64) | ((tid as u64) << 3u64) | (j as u64);
    RowClass::Emit(code)
}

/// Append the entry of row `a` (which emits, with code `code`) to the region of its key's partition.
pub fn emit(t: &PartCtx, reg: &mut Regions, a: usize, code: u64, Ghost(lo): Ghost<int>, Ghost(hi): Ghost<int>)
    requires
        ctx_ok(*t), lo <= a < hi, a < t.c.np,
        emits(t.bdict.keys(), t.tdict.keys(), t.sv@, t.ps@, a as int),
        code == code_of(t.bdict.keys(), t.tdict.keys(), t.szl@, t.sv@, a as int),
        entries_valid(*old(reg), lo, hi, t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, t.ps@),
    ensures
        entries_valid(*final(reg), lo, hi, t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, t.ps@),
        row_held(*final(reg), t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, a as int),
        forall|q: int, k: i64, c: u64| #[trigger] region_has(*old(reg), q, k, c) && 0 <= q < t.plan.count
            ==> region_has(*final(reg), q, k, c),
{
    let ghost (sv, ps) = (t.sv@, t.ps@);
    let ghost (kb, kt, szl, plan) = (t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan);
    let k = t.c.p_key[a];
    let q = plan_part_exec(&t.plan, k);
    proof { assert(0 <= plan_part(plan, p_keys(sv)[a as int])); }
    let ghost r0 = *reg;
    reg.keys[q].push(k);
    reg.codes[q].push(code);
    proof {
        assert forall|x: int| 0 <= x < plan.count && x != q implies reg.keys@[x] == r0.keys@[x] && reg.codes@[x] == r0.codes@[x] by {}
        assert(reg.keys@[q as int]@ == r0.keys@[q as int]@.push(k));
        assert(reg.codes@[q as int]@ == r0.codes@[q as int]@.push(code));
        assert forall|x: int, i: int| 0 <= x < plan.count && 0 <= i < reg.keys@[x]@.len()
            implies entry_ok(#[trigger] reg.keys@[x]@[i], reg.codes@[x]@[i], x, lo, hi, kb, kt, szl, plan, sv, ps) by {
            if x == q as int && i == r0.keys@[x]@.len() {
                assert(p_keys(sv)[a as int] == k);
            } else {
                assert(reg.keys@[x]@[i] == r0.keys@[x]@[i] && reg.codes@[x]@[i] == r0.codes@[x]@[i]);
                assert(entry_ok(r0.keys@[x]@[i], r0.codes@[x]@[i], x, lo, hi, kb, kt, szl, plan, sv, ps));
            }
        }
        let i = r0.keys@[q as int]@.len() as int;
        assert(reg.keys@[q as int]@[i] == k && reg.codes@[q as int]@[i] == code);
        assert forall|x: int, k2: i64, c2: u64| #[trigger] region_has(r0, x, k2, c2) && 0 <= x < plan.count
            implies region_has(*reg, x, k2, c2) by {
            let i = choose|i: int| 0 <= i < r0.keys@[x]@.len() && #[trigger] r0.keys@[x]@[i] == k2 && r0.codes@[x]@[i] == c2;
            assert(reg.keys@[x]@[i] == k2 && reg.codes@[x]@[i] == c2);
        }
    }
}

/// Regions of `lo..a` after the entry of row `a` (which emits) went in: the regions of `lo..a + 1`.
proof fn lemma_emit_step(r0: Regions, r1: Regions, lo: int, a: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>)
    requires
        regions_ok(r0, lo, a, kb, kt, szl, plan, sv, ps),
        entries_valid(r1, lo, a + 1, kb, kt, szl, plan, sv, ps),
        row_held(r1, kb, kt, szl, plan, sv, a),
        forall|q: int, k: i64, c: u64| #[trigger] region_has(r0, q, k, c) && 0 <= q < plan.count ==> region_has(r1, q, k, c),
        plan_wf(plan), forall|b: int| lo <= b < a ==> 0 <= #[trigger] plan_part(plan, p_keys(sv)[b]),
    ensures regions_ok(r1, lo, a + 1, kb, kt, szl, plan, sv, ps),
{
    assert forall|b: int| lo <= b < a + 1 && #[trigger] emits(kb, kt, sv, ps, b) implies row_held(r1, kb, kt, szl, plan, sv, b) by {
        if b < a {
            assert(row_held(r0, kb, kt, szl, plan, sv, b));
            assert(plan_part(plan, p_keys(sv)[b]) < plan.count);
        }
    }
}

impl WorkerTask for PartTask {
    type Output = PartRes;

    open spec fn pre(&self) -> bool {
        &&& ctx_ok(*self.ctx)
        &&& self.lo <= self.hi <= self.ctx.c.np
        &&& 1 <= self.nq <= 1024
    }

    open spec fn post(&self, res: PartRes) -> bool {
        let t = *self.ctx;
        let out = res.out;
        &&& rows_in(res.split.0@, self.nq as int, t.c.np as int) && rows_in(res.split.1@, self.nq as int, t.c.np as int)
        &&& out.lo == self.lo && out.hi == self.hi
        &&& regions_ok(out.reg, self.lo as int, self.hi as int, t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan, t.sv@, t.ps@)
        &&& misses_ok(out.misses@, self.lo as int, self.hi as int, t.bdict.keys(), t.tdict.keys(), t.sv@, t.ps@)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (res: PartRes) {
        let PartTask { lo, hi, nq, ctx } = self;
        let t: &PartCtx = &*ctx;
        let ghost (sv, ps) = (t.sv@, t.ps@);
        let ghost (kb, kt, szl, plan) = (t.bdict.keys(), t.tdict.keys(), t.szl@, t.plan);
        let mut reg = new_regions(t.plan.count);
        proof { lemma_regions_empty(reg, lo as int, kb, kt, szl, plan, sv, ps); }
        let mut misses: Vec<u32> = Vec::new();
        // Candidates: the rows of a listed size, collected branch-free.
        let mut cand: Vec<u32> = vec![0u32; hi - lo];
        let mut nc: usize = 0;
        let mut a = lo;
        while a < hi
            invariant
                ctx_ok(*t), sv == t.sv@, ps == t.ps@, lo <= a <= hi, hi <= t.c.np, nc <= a - lo, cand@.len() == hi - lo,
                forall|k: int| 0 <= k < nc ==> lo <= #[trigger] cand@[k] < a,
                forall|i: int, j: int| 0 <= i < j < nc ==> cand@[i] < cand@[j],
                forall|x: int| lo <= x < a && #[trigger] size_match(ps, 8, p_sizes(sv)[x] as int)
                    ==> exists|k: int| 0 <= k < nc && cand@[k] == x,
            decreases hi - a,
        {
            let s = t.c.p_size[a];
            let j = size_slot(t, s);
            let pass = j < t.szl.len();
            let ghost c0 = cand@;
            cand.set(nc, a as u32);
            proof {
                assert forall|k: int| 0 <= k < nc implies cand@[k] == c0[k] by {}
                assert forall|x: int| lo <= x < a + 1 && #[trigger] size_match(ps, 8, p_sizes(sv)[x] as int)
                    implies exists|k: int| 0 <= k < nc + (if pass { 1int } else { 0int }) && cand@[k] == x by {
                    if x < a {
                        let k = choose|k: int| 0 <= k < nc && c0[k] == x;
                        assert(cand@[k] == x);
                    } else {
                        assert(cand@[nc as int] == x);
                    }
                }
            }
            nc = nc + if pass { 1 } else { 0 };
            a = a + 1;
        }
        let mut bb: Vec<Vec<u32>> = Vec::new();
        let mut tb: Vec<Vec<u32>> = Vec::new();
        let mut q: usize = 0;
        while q < nq
            invariant q <= nq, bb@.len() == q, tb@.len() == q,
                forall|x: int| 0 <= x < q ==> (#[trigger] bb@[x])@.len() == 0,
                forall|x: int| 0 <= x < q ==> (#[trigger] tb@[x])@.len() == 0,
            decreases nq - q,
        {
            bb.push(Vec::new());
            tb.push(Vec::new());
            q = q + 1;
        }
        proof {
            assert(rows_in(bb@, nq as int, t.c.np as int));
            assert(rows_in(tb@, nq as int, t.c.np as int));
        }
        let mut k: usize = 0;
        while k < nc
            invariant
                ctx_ok(*t), sv == t.sv@, ps == t.ps@, kb == t.bdict.keys(), kt == t.tdict.keys(), szl == t.szl@,
                plan == t.plan, lo <= hi, hi <= t.c.np, k <= nc, nc <= cand@.len(),
                forall|x: int| 0 <= x < nc ==> lo <= #[trigger] cand@[x] < hi,
                forall|i: int, j: int| 0 <= i < j < nc ==> cand@[i] < cand@[j],
                forall|x: int| lo <= x < hi && #[trigger] size_match(ps, 8, p_sizes(sv)[x] as int)
                    ==> exists|y: int| 0 <= y < nc && cand@[y] == x,
                regions_ok(reg, lo as int, if k == 0 { lo as int } else { cand@[k - 1] + 1 }, kb, kt, szl, plan, sv, ps),
                misses_ok(misses@, lo as int, if k == 0 { lo as int } else { cand@[k - 1] + 1 }, kb, kt, sv, ps),
                1 <= nq <= 1024, rows_in(bb@, nq as int, t.c.np as int), rows_in(tb@, nq as int, t.c.np as int),
            decreases nc - k,
        {
            let a = cand[k] as usize;
            let ghost done = if k == 0 { lo as int } else { cand@[k - 1] + 1 };
            proof {
                if k > 0 { assert(cand@[k - 1] < cand@[k as int]); }
                // Rows between the previous candidate and `a` have no listed size: they neither emit nor miss.
                assert forall|x: int| done <= x < a implies !size_match(ps, 8, p_sizes(sv)[x] as int) by {
                    if size_match(ps, 8, p_sizes(sv)[x] as int) {
                        let y = choose|y: int| 0 <= y < nc && cand@[y] == x;
                        if y < k { if k > 0 { assert(cand@[y] <= cand@[k - 1]); } }
                        else if y > k { assert(cand@[k as int] < cand@[y]); }
                    }
                }
                assert(regions_ok(reg, lo as int, a as int, kb, kt, szl, plan, sv, ps)) by {
                    assert forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
                        implies entry_ok(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo as int, a as int, kb, kt, szl, plan, sv, ps) by {
                        assert(entry_ok(reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo as int, done, kb, kt, szl, plan, sv, ps));
                        let b = choose|b: int| lo <= b < done && #[trigger] p_keys(sv)[b] == reg.keys@[q]@[i] && emits(kb, kt, sv, ps, b)
                            && reg.codes@[q]@[i] == code_of(kb, kt, szl, sv, b);
                        assert(p_keys(sv)[b] == reg.keys@[q]@[i]);
                    }
                }
                assert(misses_ok(misses@, lo as int, a as int, kb, kt, sv, ps));
            }
            match classify(t, a) {
                RowClass::Skip => {},
                RowClass::Miss => {
                    split_row(t, a as u32, nq, &mut bb, &mut tb);
                    let ghost m0 = misses@;
                    misses.push(a as u32);
                    proof {
                        assert forall|x: int| lo <= x < a + 1 && #[trigger] missed(kb, kt, sv, ps, x) implies misses@.contains(x as u32) by {
                            if x < a {
                                let i = choose|i: int| 0 <= i < m0.len() && m0[i] == x as u32;
                                assert(misses@[i] == x as u32);
                            } else {
                                assert(misses@[m0.len() as int] == x as u32);
                            }
                        }
                    }
                },
                RowClass::Emit(code) => {
                    let ghost r0 = reg;
                    proof { lemma_valid_widen(reg, lo as int, a as int, a + 1, kb, kt, szl, plan, sv, ps); }
                    emit(t, &mut reg, a, code, Ghost(lo as int), Ghost(a + 1));
                    proof {
                        assert forall|b: int| lo <= b < a implies 0 <= #[trigger] plan_part(plan, p_keys(sv)[b]) by {}
                        lemma_emit_step(r0, reg, lo as int, a as int, kb, kt, szl, plan, sv, ps);
                    }
                },
            }
            proof {
                if k + 1 == nc {
                    assert forall|x: int| a < x < hi implies !size_match(ps, 8, p_sizes(sv)[x] as int) by {
                        if size_match(ps, 8, p_sizes(sv)[x] as int) {
                            let y = choose|y: int| 0 <= y < nc && cand@[y] == x;
                            if y < k { assert(cand@[y] < cand@[k as int]); }
                        }
                    }
                }
            }
            k = k + 1;
        }
        proof {
            let done = if k == 0 { lo as int } else { cand@[k - 1] + 1 };
            assert forall|x: int| done <= x < hi implies !size_match(ps, 8, p_sizes(sv)[x] as int) by {
                if size_match(ps, 8, p_sizes(sv)[x] as int) {
                    let y = choose|y: int| 0 <= y < nc && cand@[y] == x;
                    if k > 0 { assert(cand@[y] <= cand@[k - 1]); }
                }
            }
            assert forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
                implies entry_ok(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, lo as int, hi as int, kb, kt, szl, plan, sv, ps) by {
                let b = choose|b: int| lo <= b < done && #[trigger] p_keys(sv)[b] == reg.keys@[q]@[i] && emits(kb, kt, sv, ps, b)
                    && reg.codes@[q]@[i] == code_of(kb, kt, szl, sv, b);
                assert(p_keys(sv)[b] == reg.keys@[q]@[i]);
            }
        }
        PartRes { out: PartOut { lo, hi, reg, misses }, split: (bb, tb) }
    }
}

} // verus!
