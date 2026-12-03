//! The join pass: one task per range of partsupp rows looks up each row's part key in the part index (the group id
//! of a qualifying part, or none: `pidx_ok`) and, for a qualifying part, the dense id of its supplier key
//! (`key - smin`, or the supplier row from the supplier index: `sid_of`); it appends the entry `gid << 32 | sid` to
//! the list of the group bucket `gid >> bshift` (`join_ok`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::WorkerTask;
use crate::agent::model::*;
use crate::agent::cols::*;
use crate::agent::sem_row::*;
use crate::agent::parts::{key_index, size_index};
use crate::agent::common::int_map::NONE;
use crate::agent::common::key_index::*;
use crate::agent::common::key_group::{ekey, evalue};
use crate::agent::gids::codes_inc;

verus! {

/// The full code of part row `a`: the positions of its brand, type and size among the keys, in mixed radix (with the
/// keys in text order, the positions are ranks: `gids`).
pub open spec fn gid_of(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, sv: StoresView, a: int) -> int {
    (key_index(kb, p_brand(sv, a)) * kt.len() + key_index(kt, p_type(sv, a))) * szl.len() + size_index(szl, p_sizes(sv)[a])
}

/// The part index maps exactly the keys of the qualifying part rows, each to its group id (below `cg`): the id `v`
/// whose full code `gt[v]` is the row's.
pub open spec fn pidx_ok(x: KeyIndex, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cg: int, sv: StoresView,
    ps: Seq<Literal>) -> bool {
    &&& x.wf()
    &&& forall|k: i64, v: u32| #[trigger] x.has(k, v) ==> v < cg && exists|a: int| 0 <= a < part_n(sv)
        && #[trigger] p_keys(sv)[a] == k && part_ok(sv, ps, a) && v < gt.len() && gt[v as int] as int == gid_of(kb, kt, szl, sv, a)
    &&& forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a) ==> x.has_key(p_keys(sv)[a])
}

/// Dense supplier ids: offsets from `smin` (`offset`) or rows from the index `sidx`.
pub struct SuppIds {
    pub offset: bool,
    pub smin: i64,
    pub sidx: KeyIndex,
}

/// `d` is the id of supplier key `k`.
pub open spec fn sid_of(si: SuppIds, k: i64, d: int) -> bool {
    if si.offset { d == k - si.smin } else { 0 <= d < 0x1_0000_0000 && si.sidx.has(k, d as u32) }
}

/// The ids of the supplier keys lie in `0..nbits` (`nbits <= 2^32`): every offset, or the index maps exactly the
/// supplier keys to their rows.
pub open spec fn sids_ok(si: SuppIds, sv: StoresView, nbits: int) -> bool {
    &&& nbits <= 0x1_0000_0000
    &&& si.offset ==> forall|b: int| 0 <= b < supp_n(sv) ==> 0 <= #[trigger] s_keys(sv)[b] - si.smin < nbits
    &&& !si.offset ==> si.sidx.wf() && supp_n(sv) <= nbits
        && (forall|k: i64, v: u32| #[trigger] si.sidx.has(k, v) ==> v < supp_n(sv) && s_keys(sv)[v as int] == k)
        && (forall|b: int| 0 <= b < supp_n(sv) ==> si.sidx.has_key(#[trigger] s_keys(sv)[b]))
}

/// Partsupp row `c` joins a qualifying part row of group id `g`.
pub open spec fn jq(kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, sv: StoresView, ps: Seq<Literal>, c: int, g: int) -> bool {
    exists|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == ps_pkeys(sv)[c] && part_ok(sv, ps, a)
        && 0 <= g < gt.len() && gt[g] as int == gid_of(kb, kt, szl, sv, a)
}

/// The bucket of a group id.
pub open spec fn bucket(g: int, bshift: int) -> int {
    (g as u64 >> (bshift as u64)) as int
}

/// The entry of group id `g` and supplier id `d`.
pub open spec fn jentry(g: int, d: int) -> u64 {
    ((g as u64) << 32u64) | (d as u64)
}

/// The inputs shared by the join tasks.
pub open spec fn join_in(c: Cols, x: KeyIndex, si: SuppIds, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cg: int,
    nbits: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& cols_ok(c, sv) && keys_ok(sv)
    &&& pidx_ok(x, kb, kt, szl, gt, cg, sv, ps) && sids_ok(si, sv, nbits)
    &&& codes_inc(gt) && cg == gt.len()
    &&& 1 <= cg <= 0x8000_0000 && 0 <= bshift < 32 && 1 <= nbk
    &&& forall|g: int| 0 <= g < cg ==> #[trigger] bucket(g, bshift) < nbk
}

/// Entry `e` of bucket `b` is that of a row of `lo..hi` that joins a qualifying part.
pub open spec fn entry_valid(e: u64, b: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, si: SuppIds, cg: int,
    bshift: int, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& 0 <= ekey(e, 0) < cg && bucket(ekey(e, 0), bshift) == b
    &&& exists|c: int| lo <= c < hi && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, ekey(e, 0)) && sid_of(si, ps_skeys(sv)[c], evalue(e) as int)
}

/// The lists hold the entry of row `c` in group `g`.
pub open spec fn row_done(out: Seq<Vec<u64>>, si: SuppIds, bshift: int, sv: StoresView, c: int, g: int) -> bool {
    exists|d: int| #[trigger] sid_of(si, ps_skeys(sv)[c], d) && out[bucket(g, bshift)]@.contains(jentry(g, d))
}

/// The lists `out` hold exactly the entries of the rows `lo..hi` (as sets): each entry is that of a row that joins
/// a qualifying part, in its group's bucket, and each such row has its entry.
pub open spec fn join_ok(out: Seq<Vec<u64>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, si: SuppIds, cg: int,
    bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, lo: int, hi: int) -> bool {
    &&& out.len() == nbk
    &&& forall|b: int, i: int| 0 <= b < nbk && 0 <= i < out[b]@.len()
        ==> entry_valid(#[trigger] out[b]@[i], b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, hi)
    &&& forall|c: int, g: int| lo <= c < hi && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g) ==> row_done(out, si, bshift, sv, c, g)
}

/// Unpacking an entry.
pub proof fn lemma_jentry(g: u64, d: u64)
    requires g < 0x1_0000_0000, d < 0x1_0000_0000,
    ensures ekey(jentry(g as int, d as int), 0) == g, evalue(jentry(g as int, d as int)) == d,
{
    assert((((g << 32u64) | d) >> 32u64) == g && (((g << 32u64) | d) & 0xFFFF_FFFFu64) == d) by (bit_vector)
        requires g < 0x1_0000_0000, d < 0x1_0000_0000;
}

/// The id of supplier key `k` (a key of some supplier row).
pub fn sid_exec(si: &SuppIds, k: i64, Ghost(sv): Ghost<StoresView>, Ghost(nbits): Ghost<int>) -> (d: u64)
    requires sids_ok(*si, sv, nbits), is_supplier(sv, k as int),
    ensures sid_of(*si, k, d as int), d < nbits,
    no_unwind
{
    let ghost b = choose|b: int| 0 <= b < supp_n(sv) && s_keys(sv)[b] == k as int;
    if si.offset {
        proof { assert(0 <= s_keys(sv)[b] - si.smin < nbits); }
        (k as i128 - si.smin as i128) as u64
    } else {
        proof { assert(si.sidx.has_key(s_keys(sv)[b])); }
        let v = si.sidx.lookup(k);
        proof { assert(si.sidx.has(k, v)); }
        v as u64
    }
}

/// One range of partsupp rows.
pub struct JoinTask {
    pub lo: usize,
    pub hi: usize,
    pub c: Cols,
    pub pidx: Arc<KeyIndex>,
    pub sids: Arc<SuppIds>,
    pub cg: usize,
    pub nbits: Ghost<int>,
    pub bshift: u32,
    pub nbk: usize,
    pub kb: Ghost<Seq<Seq<u8>>>,
    pub kt: Ghost<Seq<Seq<u8>>>,
    pub szl: Ghost<Seq<i64>>,
    pub gt: Ghost<Seq<u64>>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// One more row `x` (that joins group `g` with supplier id `d`, or nothing): the entries.
proof fn lemma_step_entries(o0: Seq<Vec<u64>>, o1: Seq<Vec<u64>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, si: SuppIds,
    cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int, g: int, d: int)
    requires
        join_ok(o0, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, lo, x), lo <= x,
        o1.len() == nbk,
        0 <= g < cg && 0 <= bucket(g, bshift) < nbk && jq(kb, kt, szl, gt, sv, ps, x, g) && sid_of(si, ps_skeys(sv)[x], d),
        ekey(jentry(g, d), 0) == g && evalue(jentry(g, d)) as int == d,
        o1[bucket(g, bshift)]@ == o0[bucket(g, bshift)]@.push(jentry(g, d)),
        forall|b: int| 0 <= b < nbk && b != bucket(g, bshift) ==> #[trigger] o1[b] == o0[b],
    ensures
        forall|b: int, i: int| 0 <= b < nbk && 0 <= i < o1[b]@.len()
            ==> entry_valid(#[trigger] o1[b]@[i], b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, x + 1),
{
    hide(jq);
    hide(sid_of);
    let bg = bucket(g, bshift);
    assert forall|b: int, i: int| 0 <= b < nbk && 0 <= i < o1[b]@.len()
        implies entry_valid(#[trigger] o1[b]@[i], b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, x + 1) by {
        if b == bg && i == o0[b]@.len() {
            let e = jentry(g, d);
            assert(o1[b]@[i] == e);
            assert(ekey(e, 0) == g);
            assert(jq(kb, kt, szl, gt, sv, ps, x, ekey(e, 0)));
            assert(sid_of(si, ps_skeys(sv)[x], evalue(e) as int));
            assert(lo <= x < x + 1);
        } else {
            if b == bg { assert(o1[b]@[i] == o0[b]@[i]); } else { assert(o1[b] == o0[b]); }
            let e = o0[b]@[i];
            assert(o1[b]@[i] == e);
            assert(entry_valid(e, b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, x));
            let c = choose|c: int| lo <= c < x && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, ekey(e, 0)) && sid_of(si, ps_skeys(sv)[c], evalue(e) as int);
            assert(lo <= c < x + 1);
        }
    }
}

/// One more row `x`: the rows.
proof fn lemma_step_rows(o0: Seq<Vec<u64>>, o1: Seq<Vec<u64>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, si: SuppIds,
    cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int, g: int, d: int)
    requires
        join_ok(o0, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, lo, x), lo <= x,
        o1.len() == nbk,
        0 <= g < cg && 0 <= bucket(g, bshift) < nbk && sid_of(si, ps_skeys(sv)[x], d),
        forall|g2: int| #[trigger] jq(kb, kt, szl, gt, sv, ps, x, g2) ==> g2 == g,
        forall|g2: int| 0 <= g2 < cg ==> #[trigger] bucket(g2, bshift) < nbk,
        o1[bucket(g, bshift)]@ == o0[bucket(g, bshift)]@.push(jentry(g, d)),
        forall|b: int| 0 <= b < nbk && b != bucket(g, bshift) ==> #[trigger] o1[b] == o0[b],
        forall|c: int, g2: int| lo <= c < x && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g2) ==> 0 <= g2 < cg,
    ensures
        forall|c: int, g2: int| lo <= c < x + 1 && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g2) ==> row_done(o1, si, bshift, sv, c, g2),
{
    hide(jq);
    hide(sid_of);
    let bg = bucket(g, bshift);
    assert forall|c: int, g2: int| lo <= c < x + 1 && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, g2)
        implies row_done(o1, si, bshift, sv, c, g2) by {
        if c == x {
            assert(g2 == g);
            assert(o1[bg]@[o0[bg]@.len() as int] == jentry(g, d));
        } else {
            assert(row_done(o0, si, bshift, sv, c, g2));
            let d2 = choose|d2: int| #[trigger] sid_of(si, ps_skeys(sv)[c], d2) && o0[bucket(g2, bshift)]@.contains(jentry(g2, d2));
            let bb = bucket(g2, bshift);
            assert(0 <= bb < nbk);
            let i = choose|i: int| 0 <= i < o0[bb]@.len() && o0[bb]@[i] == jentry(g2, d2);
            if bb == bg { assert(o1[bb]@[i] == o0[bb]@[i]); } else { assert(o1[bb] == o0[bb]); }
            assert(o1[bb]@[i] == jentry(g2, d2));
        }
    }
}

/// A row with no qualifying part leaves the lists as they are.
proof fn lemma_step_none(o0: Seq<Vec<u64>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, si: SuppIds,
    cg: int, bshift: int, nbk: int, sv: StoresView, ps: Seq<Literal>, lo: int, x: int)
    requires
        join_ok(o0, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, lo, x), lo <= x,
        forall|g2: int| !#[trigger] jq(kb, kt, szl, gt, sv, ps, x, g2),
    ensures join_ok(o0, kb, kt, szl, gt, si, cg, bshift, nbk, sv, ps, lo, x + 1),
{
    hide(jq);
    hide(sid_of);
    assert forall|b: int, i: int| 0 <= b < nbk && 0 <= i < o0[b]@.len()
        implies entry_valid(#[trigger] o0[b]@[i], b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, x + 1) by {
        let e = o0[b]@[i];
        assert(entry_valid(e, b, kb, kt, szl, gt, si, cg, bshift, sv, ps, lo, x));
        let c = choose|c: int| lo <= c < x && #[trigger] jq(kb, kt, szl, gt, sv, ps, c, ekey(e, 0)) && sid_of(si, ps_skeys(sv)[c], evalue(e) as int);
    }
}

/// Every group id of a joined row is below `cg`.
proof fn lemma_jq_bound(x: KeyIndex, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, cg: int, sv: StoresView, ps: Seq<Literal>,
    c: int, g: int)
    requires cg == gt.len(), jq(kb, kt, szl, gt, sv, ps, c, g),
    ensures 0 <= g < cg,
{
}

/// Distinct ids have distinct full codes.
pub proof fn lemma_gt_inj(gt: Seq<u64>, g1: int, g2: int)
    requires codes_inc(gt), 0 <= g1 < gt.len(), 0 <= g2 < gt.len(), gt[g1] == gt[g2],
    ensures g1 == g2,
{
    if g1 < g2 { assert(gt[g1] < gt[g2]); }
    if g2 < g1 { assert(gt[g2] < gt[g1]); }
}

impl WorkerTask for JoinTask {
    type Output = Vec<Vec<u64>>;

    open spec fn pre(&self) -> bool {
        &&& self.lo <= self.hi <= self.c.nq
        &&& join_in(self.c, *self.pidx, *self.sids, self.kb@, self.kt@, self.szl@, self.gt@, self.cg as int, self.nbits@,
            self.bshift as int, self.nbk as int, self.sv@, self.ps@)
    }

    open spec fn post(&self, out: Vec<Vec<u64>>) -> bool {
        join_ok(out@, self.kb@, self.kt@, self.szl@, self.gt@, *self.sids, self.cg as int, self.bshift as int, self.nbk as int,
            self.sv@, self.ps@, self.lo as int, self.hi as int)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: Vec<Vec<u64>>) {
        let JoinTask { lo, hi, c, pidx, sids, cg, nbits, bshift, nbk, kb, kt, szl, gt, sv, ps } = self;
        let ghost (kb, kt, szl, gt, sv, ps, nbits) = (kb@, kt@, szl@, gt@, sv@, ps@, nbits@);
        let mut out: Vec<Vec<u64>> = Vec::new();
        let mut b: usize = 0;
        while b < nbk
            invariant b <= nbk, out@.len() == b, forall|x: int| 0 <= x < b ==> (#[trigger] out@[x])@.len() == 0,
            decreases nbk - b,
        {
            out.push(Vec::new());
            b = b + 1;
        }
        let pi: &KeyIndex = &*pidx;
        let si: &SuppIds = &*sids;
        proof {
            assert(join_ok(out@, kb, kt, szl, gt, *si, cg as int, bshift as int, nbk as int, sv, ps, lo as int, lo as int));
        }
        // The previous row's key and lookup: rows of one part often lie together.
        let mut lastk: i64 = 0;
        let mut lastg: u32 = NONE;
        let mut have = false;
        let mut x = lo;
        while x < hi
            invariant
                lo <= x <= hi, hi <= c.nq,
                join_in(c, *pi, *si, kb, kt, szl, gt, cg as int, nbits, bshift as int, nbk as int, sv, ps),
                join_ok(out@, kb, kt, szl, gt, *si, cg as int, bshift as int, nbk as int, sv, ps, lo as int, x as int),
                have ==> (lastg == NONE ==> !pi.has_key(lastk)) && (lastg != NONE ==> pi.has(lastk, lastg)),
            decreases hi - x,
        {
            let k = c.ps_pk[x];
            let g = if have && k == lastk { lastg } else { pi.lookup(k) };
            lastk = k;
            lastg = g;
            have = true;
            let ghost o0 = out@;
            if g != NONE {
                let ghost a = choose|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == k && part_ok(sv, ps, a)
                    && g < gt.len() && gt[g as int] as int == gid_of(kb, kt, szl, sv, a);
                proof {
                    assert(is_supplier(sv, ps_skeys(sv)[x as int] as int));
                }
                let sk = c.ps_sk[x];
                let d = sid_exec(si, sk, Ghost(sv), Ghost(nbits));
                let bk = ((g as u64) >> (bshift as u64)) as usize;
                proof {
                    assert(g < cg);
                    assert(bucket(g as int, bshift as int) < nbk);
                    lemma_jentry(g as u64, d);
                    assert(jq(kb, kt, szl, gt, sv, ps, x as int, g as int));
                    assert forall|g2: int| #[trigger] jq(kb, kt, szl, gt, sv, ps, x as int, g2) implies g2 == g by {
                        let a2 = choose|a2: int| 0 <= a2 < part_n(sv) && #[trigger] p_keys(sv)[a2] == ps_pkeys(sv)[x as int]
                            && part_ok(sv, ps, a2) && 0 <= g2 < gt.len() && gt[g2] as int == gid_of(kb, kt, szl, sv, a2);
                        if a2 != a { assert(p_keys(sv)[a2] != p_keys(sv)[a]); }
                        lemma_gt_inj(gt, g2, g as int);
                    }
                }
                out[bk].push(((g as u64) << 32u64) | d);
                proof {
                    assert forall|bb: int| 0 <= bb < nbk && bb != bk implies #[trigger] out@[bb] == o0[bb] by {}
                    lemma_step_entries(o0, out@, kb, kt, szl, gt, *si, cg as int, bshift as int, nbk as int, sv, ps, lo as int,
                        x as int, g as int, d as int);
                    assert forall|c2: int, g2: int| lo <= c2 < x && #[trigger] jq(kb, kt, szl, gt, sv, ps, c2, g2) implies 0 <= g2 < cg by {
                        lemma_jq_bound(*pi, kb, kt, szl, gt, cg as int, sv, ps, c2, g2);
                    }
                    lemma_step_rows(o0, out@, kb, kt, szl, gt, *si, cg as int, bshift as int, nbk as int, sv, ps, lo as int,
                        x as int, g as int, d as int);
                }
            } else {
                proof {
                    assert forall|g2: int| !#[trigger] jq(kb, kt, szl, gt, sv, ps, x as int, g2) by {
                        if jq(kb, kt, szl, gt, sv, ps, x as int, g2) {
                            let a2 = choose|a2: int| 0 <= a2 < part_n(sv) && #[trigger] p_keys(sv)[a2] == ps_pkeys(sv)[x as int]
                                && part_ok(sv, ps, a2) && 0 <= g2 < gt.len() && gt[g2] as int == gid_of(kb, kt, szl, sv, a2);
                            assert(pi.has_key(p_keys(sv)[a2]));
                        }
                    }
                    lemma_step_none(o0, kb, kt, szl, gt, *si, cg as int, bshift as int, nbk as int, sv, ps, lo as int, x as int);
                }
            }
            x = x + 1;
        }
        out
    }
}

} // verus!
