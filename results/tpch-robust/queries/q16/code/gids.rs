//! Group ids in the output order.
//!
//! The dictionaries are put in text order (`text_order`: `bord[p]` is the brand id of rank `p`, `rb[i]` the rank of
//! brand id `i`; the same for types) and the sizes are ascending (`size_list`), so a qualifying part row has the full
//! code `(brand rank * nt + type rank) * ns + size position` (`join::gid_of` over the ordered keys), and full codes
//! compare as the group keys do (`output::lemma_radix_order`). Group id `g` stands for the full code `gt[g]`
//! (`gt` increasing): with at most `GID_LIMIT` full codes the identity (dense); otherwise the sorted distinct full
//! codes of the qualifying parts (compact), so that the ids are as many as the groups, whatever the number of brands
//! and types.
//!
//! The entry regions of the part pass (key, dictionary code) become (key, group id): `FullTask`, one per producer,
//! computes the full codes (and, compact, the producer's sorted distinct ones); `merge_runs_par` and `dedup_asc` give the
//! table; `CompactTask`, one per producer, replaces each full code by its position in the table.
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::ast::Literal;
use crate::gendb_entry::stores::StoresView;
use crate::gendb_entry::parallel::{Dispatch, fork_join, WorkerTask};
use crate::agent::model::*;
use crate::agent::sem_row::*;
use crate::agent::parts::*;
use crate::agent::join::gid_of;
use crate::agent::general::{GID_LIMIT, srcs_ok};
use crate::agent::common::key_index::*;
use crate::agent::common::ranks::*;
use crate::agent::common::sort_u64::{asc, sort_u64};
use crate::agent::common::merge_runs::{runs_of, merge_runs_par};
use crate::agent::common::split::covers;
use crate::bridge::equality::lemma_lex_cmp_zero;

verus! {

// ------------------------------------------------------------------------------------------------ ordered keys

/// The keys in the order `ord`.
pub open spec fn in_order(keys: Seq<Seq<u8>>, ord: Seq<usize>) -> Seq<Seq<u8>> {
    Seq::new(ord.len(), |p: int| keys[ord[p] as int])
}

/// Strictly increasing texts, integers and codes.
pub open spec fn texts_inc(keys: Seq<Seq<u8>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < keys.len() ==> text_lt(keys[i], keys[j])
}

pub open spec fn ints_inc(vs: Seq<i64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < vs.len() ==> vs[i] < vs[j]
}

pub open spec fn codes_inc(gt: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < gt.len() ==> gt[i] < gt[j]
}

/// The identity table of `n` codes.
pub open spec fn iota(n: int) -> Seq<u64> {
    Seq::new(n as nat, |i: int| i as u64)
}

/// `r` maps each key of `keys` to its position in `sk` (distinct keys).
pub open spec fn rank_map(keys: Seq<Seq<u8>>, sk: Seq<Seq<u8>>, r: Seq<usize>) -> bool {
    &&& r.len() == keys.len() && sk.len() == keys.len() && distinct_keys(sk)
    &&& forall|i: int| 0 <= i < keys.len() ==> #[trigger] r[i] < sk.len() && sk[r[i] as int] == keys[i]
}

/// The keys in text order: increasing, the same keys, and the rank of a key is its position.
pub proof fn lemma_in_order(keys: Seq<Seq<u8>>, ord: Seq<usize>, r: Seq<usize>)
    requires distinct_texts(keys), ord_ok(keys, ord, r),
    ensures ({
        let s = in_order(keys, ord);
        &&& texts_inc(s) && distinct_texts(s) && rank_map(keys, s, r)
        &&& forall|x: Seq<u8>| s.contains(x) <==> keys.contains(x)
    }),
{
    let s = in_order(keys, ord);
    assert forall|i: int, j: int| 0 <= i < j < s.len() implies text_lt(s[i], s[j]) by {
        assert(text_lt(keys[ord[i] as int], keys[ord[j] as int]));
    }
    assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies s[i] != s[j] by {
        if i < j {
            assert(text_lt(s[i], s[j]));
            lemma_lex_cmp_zero(s[i], s[j]);
        } else {
            assert(text_lt(s[j], s[i]));
            lemma_lex_cmp_zero(s[j], s[i]);
        }
    }
    assert(distinct_keys(s));
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] r[i] < s.len() && s[r[i] as int] == keys[i] by {}
    assert forall|x: Seq<u8>| s.contains(x) <==> keys.contains(x) by {
        if s.contains(x) {
            let p = choose|p: int| 0 <= p < s.len() && s[p] == x;
            assert(keys[ord[p] as int] == x);
        }
        if keys.contains(x) {
            let i = choose|i: int| 0 <= i < keys.len() && keys[i] == x;
            assert(s[r[i] as int] == x);
        }
    }
}

/// The position of a key in the ordered keys is its rank.
pub proof fn lemma_rank_index(keys: Seq<Seq<u8>>, sk: Seq<Seq<u8>>, r: Seq<usize>, i: int)
    requires rank_map(keys, sk, r), 0 <= i < keys.len(),
    ensures key_index(sk, keys[i]) == r[i],
{
    assert(sk[r[i] as int] == keys[i]);
    let j = key_index(sk, keys[i]);
    assert(0 <= j < sk.len() && sk[j] == keys[i]);
    if j < r[i] { assert(sk[j] != sk[r[i] as int]); }
    if j > r[i] { assert(sk[r[i] as int] != sk[j]); }
}

// ------------------------------------------------------------------------------------------------ entries

/// Entry `(k, x)` of partition `q`: the key of a qualifying part row of full code `x`.
pub open spec fn full_entry(k: i64, x: u64, q: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, plan: Plan,
    sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& plan_part(plan, k) == q
    &&& exists|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == k && part_ok(sv, ps, a)
        && x as int == gid_of(kb, kt, szl, sv, a)
}

/// Entry `(k, v)` of partition `q`: the key of a qualifying part row whose full code is `gt[v]`.
pub open spec fn gid_entry(k: i64, v: u64, q: int, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>,
    plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& plan_part(plan, k) == q
    &&& v < gt.len()
    &&& exists|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == k && part_ok(sv, ps, a)
        && gt[v as int] as int == gid_of(kb, kt, szl, sv, a)
}

/// Partition `q` of the regions holds key `k`.
pub open spec fn key_in(reg: Regions, q: int, k: i64) -> bool {
    exists|i: int| 0 <= i < reg.keys@[q]@.len() && #[trigger] reg.keys@[q]@[i] == k
}

/// The sources of the part index: every entry is (key, group id) of a qualifying part row, and every qualifying part
/// row has its key in some source.
pub open spec fn vsrcs_ok(srcs: Seq<Regions>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, gt: Seq<u64>, plan: Plan,
    sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& forall|w: int| 0 <= w < srcs.len() ==> regions_wf(#[trigger] srcs[w], plan.count as int)
    &&& forall|w: int, q: int, i: int| 0 <= w < srcs.len() && 0 <= q < plan.count && 0 <= i < srcs[w].keys@[q]@.len()
        ==> gid_entry(#[trigger] srcs[w].keys@[q]@[i], srcs[w].codes@[q]@[i], q, kb, kt, szl, gt, plan, sv, ps)
    &&& forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
        ==> exists|w: int| 0 <= w < srcs.len() && #[trigger] key_in(srcs[w], plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a])
}

/// The facts of the ordered dictionaries that the full codes need.
pub open spec fn order_in(kb0: Seq<Seq<u8>>, kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    rb: Seq<usize>, rt: Seq<usize>, p: int) -> bool {
    &&& rank_map(kb0, kb, rb) && rank_map(kt0, kt, rt)
    &&& kb0.len() < 0x1_0000_0000 && kt0.len() < TID_LIMIT && 1 <= szl.len() <= 8
    &&& p == kb0.len() * kt0.len() * szl.len() && p <= u64::MAX
}

/// The full code of a part row that emits, from its dictionary code.
pub proof fn lemma_full(kb0: Seq<Seq<u8>>, kt0: Seq<Seq<u8>>, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    rb: Seq<usize>, rt: Seq<usize>, p: int, sv: StoresView, ps: Seq<Literal>, a: int, code: u64)
    requires
        order_in(kb0, kt0, kb, kt, szl, rb, rt, p), sizes_ok(szl, ps), emits(kb0, kt0, sv, ps, a),
        code == code_of(kb0, kt0, szl, sv, a),
    ensures ({
        let (bid, tid, j) = ((code >> 32u64) as int, ((code & 0xFFFF_FFFFu64) >> 3u64) as int, (code & 7u64) as int);
        &&& 0 <= bid < kb0.len() && 0 <= tid < kt0.len() && 0 <= j < szl.len()
        &&& gid_of(kb, kt, szl, sv, a) == (rb[bid] * kt.len() + rt[tid]) * szl.len() + j
        &&& 0 <= gid_of(kb, kt, szl, sv, a) < p
    }),
{
    let (br, ty, sz) = (p_brand(sv, a), p_type(sv, a), p_sizes(sv)[a]);
    assert(kb0.contains(br) && kt0.contains(ty));
    let bi = key_index(kb0, br);
    let ti = key_index(kt0, ty);
    let si = size_index(szl, sz);
    assert(0 <= bi < kb0.len() && kb0[bi] == br);
    assert(0 <= ti < kt0.len() && kt0[ti] == ty);
    assert(exists|j: int| 0 <= j < szl.len() && szl[j] == sz as int);
    assert(0 <= si < szl.len());
    crate::agent::parts::lemma_pack(bi as u64, ti as u64, si as u64);
    lemma_rank_index(kb0, kb, rb, bi);
    lemma_rank_index(kt0, kt, rt, ti);
    let (x, y, nb, nt, ns) = (rb[bi] as int, rt[ti] as int, kb0.len() as int, kt0.len() as int, szl.len() as int);
    assert(x < nb && y < nt);
    crate::agent::output::lemma_compose(x, y, si, nb, nt, ns);
}

// ------------------------------------------------------------------------------------------------ full codes

/// The result of a `FullTask`: the regions with full codes, and (compact) their sorted distinct codes.
pub struct FullOut {
    pub reg: Regions,
    pub ds: Vec<u64>,
}

/// The full codes of one producer's regions.
pub struct FullTask {
    pub reg: Regions,
    pub rb: Arc<Vec<usize>>,
    pub rt: Arc<Vec<usize>>,
    pub nt: usize,
    pub ns: usize,
    pub p: u64,
    pub distinct: bool,
    pub kb0: Ghost<Seq<Seq<u8>>>,
    pub kt0: Ghost<Seq<Seq<u8>>>,
    pub kb: Ghost<Seq<Seq<u8>>>,
    pub kt: Ghost<Seq<Seq<u8>>>,
    pub szl: Ghost<Seq<i64>>,
    pub plan: Ghost<Plan>,
    pub sv: Ghost<StoresView>,
    pub ps: Ghost<Seq<Literal>>,
}

/// The regions hold full codes below `p`.
pub open spec fn full_ok(reg: Regions, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>, p: int, plan: Plan,
    sv: StoresView, ps: Seq<Literal>) -> bool {
    &&& regions_wf(reg, plan.count as int)
    &&& forall|q: int, i: int| 0 <= q < plan.count && 0 <= i < reg.keys@[q]@.len()
        ==> full_entry(#[trigger] reg.keys@[q]@[i], reg.codes@[q]@[i], q, kb, kt, szl, plan, sv, ps)
            && (reg.codes@[q]@[i] as int) < p
}

impl WorkerTask for FullTask {
    type Output = FullOut;

    open spec fn pre(&self) -> bool {
        &&& entries_valid(self.reg, 0, part_n(self.sv@) as int, self.kb0@, self.kt0@, self.szl@, self.plan@, self.sv@, self.ps@)
        &&& order_in(self.kb0@, self.kt0@, self.kb@, self.kt@, self.szl@, self.rb@, self.rt@, self.p as int)
        &&& sizes_ok(self.szl@, self.ps@) && self.nt == self.kt0@.len() && self.ns == self.szl@.len()
    }

    open spec fn post(&self, out: FullOut) -> bool {
        &&& out.reg.keys@ == self.reg.keys@
        &&& full_ok(out.reg, self.kb@, self.kt@, self.szl@, self.p as int, self.plan@, self.sv@, self.ps@)
        &&& self.distinct ==> codes_inc(out.ds@) && forall|k: int| 0 <= k < out.ds@.len() ==> (#[trigger] out.ds@[k] as int) < self.p
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: FullOut) {
        let FullTask { reg, rb, rt, nt, ns, p, distinct, kb0, kt0, kb, kt, szl, plan, sv, ps } = self;
        let ghost (kb0, kt0, kb, kt, szl, plan, sv, ps) = (kb0@, kt0@, kb@, kt@, szl@, plan@, sv@, ps@);
        let ghost r0 = reg;
        let Regions { keys, codes } = reg;
        let rb: &Vec<usize> = &*rb;
        let rt: &Vec<usize> = &*rt;
        let nq = codes.len();
        let mut out: Vec<Vec<u64>> = Vec::new();
        let mut all: Vec<u64> = Vec::new();
        let mut q: usize = 0;
        while q < nq
            invariant
                nq == plan.count, q <= nq, out@.len() == q, keys@ == r0.keys@, codes@ == r0.codes@,
                entries_valid(r0, 0, part_n(sv) as int, kb0, kt0, szl, plan, sv, ps),
                order_in(kb0, kt0, kb, kt, szl, rb@, rt@, p as int), sizes_ok(szl, ps), nt == kt0.len(), ns == szl.len(),
                forall|q2: int| 0 <= q2 < q ==> (#[trigger] out@[q2])@.len() == codes@[q2]@.len(),
                forall|q2: int, i: int| 0 <= q2 < q && 0 <= i < out@[q2]@.len()
                    ==> full_entry(#[trigger] keys@[q2]@[i], out@[q2]@[i], q2, kb, kt, szl, plan, sv, ps)
                        && (out@[q2]@[i] as int) < p,
                forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k] as int) < p,
            decreases nq - q,
        {
            let cs = &codes[q];
            let m = cs.len();
            let mut oc: Vec<u64> = Vec::with_capacity(m);
            let mut i: usize = 0;
            while i < m
                invariant
                    q < nq, nq == plan.count, m == cs@.len(), cs == codes@[q as int], i <= m, oc@.len() == i,
                    keys@ == r0.keys@, codes@ == r0.codes@,
                    entries_valid(r0, 0, part_n(sv) as int, kb0, kt0, szl, plan, sv, ps),
                    order_in(kb0, kt0, kb, kt, szl, rb@, rt@, p as int), sizes_ok(szl, ps), nt == kt0.len(), ns == szl.len(),
                    forall|i2: int| 0 <= i2 < i ==> full_entry(#[trigger] keys@[q as int]@[i2], oc@[i2], q as int, kb, kt, szl, plan, sv, ps)
                        && (oc@[i2] as int) < p,
                    forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k] as int) < p,
                decreases m - i,
            {
                let code = cs[i];
                let ghost k = keys@[q as int]@[i as int];
                proof {
                    assert(regions_wf(r0, plan.count as int));
                    assert(entry_ok(r0.keys@[q as int]@[i as int], r0.codes@[q as int]@[i as int], q as int, 0, part_n(sv) as int,
                        kb0, kt0, szl, plan, sv, ps));
                }
                let ghost a = choose|a: int| 0 <= a < part_n(sv) && #[trigger] p_keys(sv)[a] == k && emits(kb0, kt0, sv, ps, a)
                    && code == code_of(kb0, kt0, szl, sv, a);
                proof { lemma_full(kb0, kt0, kb, kt, szl, rb@, rt@, p as int, sv, ps, a, code); }
                let bid = (code >> 32u64) as usize;
                let tid = ((code & 0xFFFF_FFFFu64) >> 3u64) as usize;
                let j = code & 7u64;
                let x = rb[bid];
                let y = rt[tid];
                proof {
                    let (nb, nti, nsi) = (kb0.len() as int, nt as int, ns as int);
                    assert(x < nb && y < nti);
                    assert(x * nti + y < nb * nti) by (nonlinear_arith) requires 0 <= x < nb, 0 <= y < nti;
                    assert((x * nti + y) * nsi + j < nb * nti * nsi) by (nonlinear_arith)
                        requires 0 <= x * nti + y < nb * nti, 0 <= j < nsi;
                    assert(0 <= x * nti) by (nonlinear_arith) requires 0 <= x, 0 <= nti;
                    assert(x * nti + y <= (x * nti + y) * nsi) by (nonlinear_arith) requires 0 <= x * nti + y, nsi >= 1;
                    assert(x * nti <= x * nti + y);
                }
                let f = (x as u64 * nt as u64 + y as u64) * ns as u64 + j;
                proof {
                    assert(f as int == gid_of(kb, kt, szl, sv, a));
                    assert(full_entry(k, f, q as int, kb, kt, szl, plan, sv, ps));
                }
                oc.push(f);
                if distinct {
                    all.push(f);
                }
                proof {
                    assert forall|i2: int| 0 <= i2 < i + 1 implies full_entry(#[trigger] keys@[q as int]@[i2], oc@[i2], q as int,
                        kb, kt, szl, plan, sv, ps) && (oc@[i2] as int) < p by {}
                }
                i = i + 1;
            }
            out.push(oc);
            proof {
                assert forall|q2: int, i2: int| 0 <= q2 < q + 1 && 0 <= i2 < out@[q2]@.len()
                    implies full_entry(#[trigger] keys@[q2]@[i2], out@[q2]@[i2], q2, kb, kt, szl, plan, sv, ps)
                        && (out@[q2]@[i2] as int) < p by {}
            }
            q = q + 1;
        }
        let reg = Regions { keys, codes: out };
        proof {
            assert(regions_wf(r0, plan.count as int));
            assert forall|q2: int| 0 <= q2 < plan.count implies (#[trigger] reg.keys@[q2])@.len() == reg.codes@[q2]@.len() by {}
        }
        let ds = if distinct {
            let ghost av = all@;
            let s = sort_u64(all);
            proof {
                assert forall|k: int| 0 <= k < s@.len() implies (#[trigger] s@[k] as int) < p by {
                    s@.to_multiset_ensures();
                    av.to_multiset_ensures();
                    assert(s@.contains(s@[k]));
                    assert(av.to_multiset().count(s@[k]) > 0);
                    assert(av.contains(s@[k]));
                    let z = choose|z: int| 0 <= z < av.len() && av[z] == s@[k];
                }
            }
            let d = dedup_asc(&s, Ghost(p as int));
            d
        } else {
            Vec::new()
        };
        FullOut { reg, ds }
    }
}

/// The distinct values of an ascending list, increasing; each below `p` when the list's are.
pub fn dedup_asc(s: &Vec<u64>, Ghost(p): Ghost<int>) -> (d: Vec<u64>)
    requires asc(s@),
    ensures
        codes_inc(d@), d@.len() <= s@.len(),
        (forall|k: int| 0 <= k < s@.len() ==> (#[trigger] s@[k] as int) < p) ==> forall|k: int| 0 <= k < d@.len() ==> (#[trigger] d@[k] as int) < p,
        forall|k: int| 0 <= k < s@.len() ==> #[trigger] d@.contains(s@[k]),
{
    let n = s.len();
    let mut d: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == s@.len(), i <= n, asc(s@), codes_inc(d@), d@.len() <= i,
            i > 0 ==> d@.len() >= 1 && d@.last() == s@[i - 1],
            (forall|k: int| 0 <= k < s@.len() ==> (#[trigger] s@[k] as int) < p) ==> forall|k: int| 0 <= k < d@.len() ==> (#[trigger] d@[k] as int) < p,
            forall|k: int| 0 <= k < i ==> #[trigger] d@.contains(s@[k]),
        decreases n - i,
    {
        let v = s[i];
        let ghost d0 = d@;
        if i == 0 || d[d.len() - 1] != v {
            d.push(v);
            proof {
                if i > 0 { assert(s@[i - 1] <= v); }
                assert forall|x: int, y: int| 0 <= x < y < d@.len() implies d@[x] < d@[y] by {
                    if y == d@.len() - 1 && x < y { if i > 0 { assert(d0[x] <= d0.last()); if x < d0.len() - 1 { assert(d0[x] < d0[d0.len() - 1]); } } }
                    else { assert(d@[x] == d0[x] && d@[y] == d0[y]); }
                }
                assert forall|k: int| 0 <= k < i + 1 implies #[trigger] d@.contains(s@[k]) by {
                    if k < i {
                        assert(d0.contains(s@[k]));
                        let z = choose|z: int| 0 <= z < d0.len() && d0[z] == s@[k];
                        assert(d@[z] == s@[k]);
                    } else {
                        assert(d@[d@.len() - 1] == v);
                    }
                }
                if forall|k: int| 0 <= k < s@.len() ==> (#[trigger] s@[k] as int) < p {
                    assert forall|k: int| 0 <= k < d@.len() implies (#[trigger] d@[k] as int) < p by {
                        if k < d0.len() { assert(d@[k] == d0[k]); } else { assert(d@[k] == s@[i as int]); }
                    }
                }
            }
        } else {
            proof {
                assert forall|k: int| 0 <= k < i + 1 implies #[trigger] d@.contains(s@[k]) by {
                    if k == i { assert(d@[d@.len() - 1] == s@[k]); }
                }
            }
        }
        i = i + 1;
    }
    d
}

// ------------------------------------------------------------------------------------------------ compact ids

/// The position of `x` in the increasing table `g`, if it is there.
pub fn find_pos(g: &Vec<u64>, x: u64) -> (r: Option<u64>)
    ensures r matches Some(v) ==> v < g@.len() && g@[v as int] == x,
{
    let mut lo: usize = 0;
    let mut hi: usize = g.len();
    while lo < hi
        invariant lo <= hi <= g@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if g[mid] < x { lo = mid + 1; } else { hi = mid; }
    }
    if lo < g.len() && g[lo] == x { Some(lo as u64) } else { None }
}

/// The result of a `CompactTask`: the regions with group ids, and whether every full code was in the table.
pub struct CompactOut {
    pub reg: Regions,
    pub ok: bool,
}

/// One producer's full codes, replaced by their positions in the table `g`.
pub struct CompactTask {
    pub reg: Regions,
    pub g: Arc<Vec<u64>>,
    pub plan: Ghost<Plan>,
}

impl WorkerTask for CompactTask {
    type Output = CompactOut;

    open spec fn pre(&self) -> bool {
        regions_wf(self.reg, self.plan@.count as int)
    }

    open spec fn post(&self, out: CompactOut) -> bool {
        &&& out.reg.keys@ == self.reg.keys@
        &&& out.ok ==> regions_wf(out.reg, self.plan@.count as int)
            && forall|q: int, i: int| 0 <= q < self.plan@.count && 0 <= i < self.reg.keys@[q]@.len()
                ==> (#[trigger] out.reg.codes@[q]@[i]) < self.g@.len() && self.g@[out.reg.codes@[q]@[i] as int] == self.reg.codes@[q]@[i]
    }

    fn declared_rows(&self) -> (u64, u64) {
        (0, 0)
    }

    fn run(self) -> (out: CompactOut) {
        let CompactTask { reg, g, plan } = self;
        let ghost r0 = reg;
        let ghost nqi = plan@.count as int;
        let Regions { keys, codes } = reg;
        let g: &Vec<u64> = &*g;
        let nq = codes.len();
        let mut out: Vec<Vec<u64>> = Vec::new();
        let mut ok = true;
        let mut q: usize = 0;
        while q < nq && ok
            invariant
                regions_wf(r0, nqi), nq == nqi, q <= nq, keys@ == r0.keys@, codes@ == r0.codes@,
                ok ==> out@.len() == q,
                ok ==> forall|q2: int| 0 <= q2 < q ==> (#[trigger] out@[q2])@.len() == codes@[q2]@.len(),
                ok ==> forall|q2: int, i: int| 0 <= q2 < q && 0 <= i < out@[q2]@.len()
                    ==> (#[trigger] out@[q2]@[i]) < g@.len() && g@[out@[q2]@[i] as int] == codes@[q2]@[i],
            decreases nq - q,
        {
            let cs = &codes[q];
            let m = cs.len();
            let mut oc: Vec<u64> = Vec::with_capacity(m);
            let mut i: usize = 0;
            while i < m && ok
                invariant
                    m == cs@.len(), i <= m, ok ==> oc@.len() == i,
                    ok ==> forall|i2: int| 0 <= i2 < i ==> (#[trigger] oc@[i2]) < g@.len() && g@[oc@[i2] as int] == cs@[i2],
                decreases m - i,
            {
                match find_pos(g, cs[i]) {
                    Some(v) => { oc.push(v); },
                    None => { ok = false; },
                }
                i = i + 1;
            }
            out.push(oc);
            q = q + 1;
        }
        if !ok {
            return CompactOut { reg: Regions { keys, codes: Vec::new() }, ok: false };
        }
        CompactOut { reg: Regions { keys, codes: out }, ok: true }
    }
}

// ------------------------------------------------------------------------------------------------ the stage

/// Appending a run `d` to the values `full`: the earlier runs keep their ranges.
proof fn lemma_append_run(full: Seq<u64>, d: Seq<u64>, runs: Seq<Vec<u64>>, rg: Seq<(usize, usize)>, p: int)
    requires
        runs.len() == rg.len(),
        forall|x: int| 0 <= x < runs.len() ==> 0 <= (#[trigger] rg[x]).0 <= rg[x].1 <= full.len()
            && runs[x]@ == full.subrange(rg[x].0 as int, rg[x].1 as int),
        forall|k: int| 0 <= k < full.len() ==> (#[trigger] full[k] as int) < p,
        forall|k: int| 0 <= k < d.len() ==> (#[trigger] d[k] as int) < p,
    ensures ({
        let f2 = full + d;
        &&& forall|x: int| 0 <= x < runs.len() ==> (#[trigger] runs[x])@ == f2.subrange(rg[x].0 as int, rg[x].1 as int)
        &&& f2.subrange(full.len() as int, f2.len() as int) == d
        &&& forall|k: int| 0 <= k < f2.len() ==> (#[trigger] f2[k] as int) < p
    }),
{
    let f2 = full + d;
    assert forall|x: int| 0 <= x < runs.len() implies (#[trigger] runs[x])@ == f2.subrange(rg[x].0 as int, rg[x].1 as int) by {
        assert(full.subrange(rg[x].0 as int, rg[x].1 as int) =~= f2.subrange(rg[x].0 as int, rg[x].1 as int));
    }
    assert(f2.subrange(full.len() as int, f2.len() as int) =~= d);
    assert forall|k: int| 0 <= k < f2.len() implies (#[trigger] f2[k] as int) < p by {
        if k >= full.len() { assert(f2[k] == d[k - full.len()]); } else { assert(f2[k] == full[k]); }
    }
}

/// The full codes of the group ids: `iota(p)` (dense) or the table (compact).
pub open spec fn gt_of(tab: Seq<u64>, dense: bool, p: int) -> Seq<u64> {
    if dense { iota(p) } else { tab }
}

/// The table and the sources with group ids.
pub open spec fn gids_ok(s2: Seq<Regions>, tab: Seq<u64>, dense: bool, kb: Seq<Seq<u8>>, kt: Seq<Seq<u8>>, szl: Seq<i64>,
    p: int, plan: Plan, sv: StoresView, ps: Seq<Literal>) -> bool {
    let gt = gt_of(tab, dense, p);
    &&& vsrcs_ok(s2, kb, kt, szl, gt, plan, sv, ps)
    &&& codes_inc(gt) && 1 <= gt.len() <= GID_LIMIT
    &&& forall|g: int| 0 <= g < gt.len() ==> (#[trigger] gt[g] as int) < p
}

/// The sources with group ids (see the module comment); `None` when the table would pass `GID_LIMIT`.
pub fn group_ids(srcs: Vec<Regions>, rb: &Arc<Vec<usize>>, rt: &Arc<Vec<usize>>, nt: usize, ns: usize, p: u64, dense: bool,
    dispatch: &mut Dispatch, Ghost(kb0): Ghost<Seq<Seq<u8>>>, Ghost(kt0): Ghost<Seq<Seq<u8>>>, Ghost(kb): Ghost<Seq<Seq<u8>>>,
    Ghost(kt): Ghost<Seq<Seq<u8>>>, Ghost(szl): Ghost<Seq<i64>>, Ghost(plan): Ghost<Plan>, Ghost(sv): Ghost<StoresView>,
    Ghost(ps): Ghost<Seq<Literal>>) -> (r: Option<(Vec<Regions>, Arc<Vec<u64>>)>)
    requires
        srcs_ok(srcs@, kb0, kt0, szl, plan, sv, ps), plan_wf(plan),
        order_in(kb0, kt0, kb, kt, szl, rb@, rt@, p as int), sizes_ok(szl, ps), nt == kt0.len(), ns == szl.len(),
        1 <= p, dense ==> p <= GID_LIMIT,
    ensures r matches Some((s2, tab)) ==> gids_ok(s2@, tab@, dense, kb, kt, szl, p as int, plan, sv, ps),
{
    let ghost s0 = srcs@;
    let nw = srcs.len();
    // Full codes.
    let mut tasks: Vec<FullTask> = Vec::new();
    let mut srcs = srcs;
    let mut w: usize = 0;
    while w < nw
        invariant
            nw == s0.len(), w <= nw, srcs@ == s0.skip(w as int), tasks@.len() == w,
            srcs_ok(s0, kb0, kt0, szl, plan, sv, ps), order_in(kb0, kt0, kb, kt, szl, rb@, rt@, p as int), sizes_ok(szl, ps),
            nt == kt0.len(), ns == szl.len(),
            forall|j: int| 0 <= j < w ==> (#[trigger] tasks@[j]).reg == s0[j] && tasks@[j].pre() && tasks@[j].distinct == !dense
                && tasks@[j].kb@ == kb && tasks@[j].kt@ == kt && tasks@[j].szl@ == szl && tasks@[j].plan@ == plan
                && tasks@[j].sv@ == sv && tasks@[j].ps@ == ps && tasks@[j].p == p,
        decreases nw - w,
    {
        let reg = srcs.remove(0);
        proof {
            assert(reg == s0[w as int]);
            assert(s0.skip(w as int).remove(0) =~= s0.skip(w + 1));
            assert(entries_valid(s0[w as int], 0, part_n(sv) as int, kb0, kt0, szl, plan, sv, ps));
        }
        tasks.push(FullTask { reg, rb: rb.clone(), rt: rt.clone(), nt, ns, p, distinct: !dense, kb0: Ghost(kb0), kt0: Ghost(kt0),
            kb: Ghost(kb), kt: Ghost(kt), szl: Ghost(szl), plan: Ghost(plan), sv: Ghost(sv), ps: Ghost(ps) });
        w = w + 1;
    }
    let ghost tv = tasks@;
    let fouts = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost fv = fouts@;
    proof {
        assert forall|j: int| 0 <= j < nw implies #[trigger] tv[j].post(fv[j]) by {}
    }
    // Every qualifying part row has its key in some source.
    proof {
        assert forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
            implies exists|j: int| 0 <= j < nw && #[trigger] key_in(fv[j].reg, plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a]) by {
            let j = choose|j: int| 0 <= j < s0.len() && row_held(#[trigger] s0[j], kb0, kt0, szl, plan, sv, a);
            let k = p_keys(sv)[a];
            let q = plan_part(plan, k);
            let i = choose|i: int| 0 <= i < s0[j].keys@[q]@.len() && #[trigger] s0[j].keys@[q]@[i] == k
                && s0[j].codes@[q]@[i] == code_of(kb0, kt0, szl, sv, a);
            assert(tv[j].post(fv[j]));
            assert(fv[j].reg.keys@ == s0[j].keys@);
            assert(fv[j].reg.keys@[q]@[i] == k);
            assert(key_in(fv[j].reg, q, k));
        }
    }
    if dense {
        // The full codes are the group ids.
        let mut s2: Vec<Regions> = Vec::new();
        let mut fouts = fouts;
        let mut j: usize = 0;
        while j < nw
            invariant
                j <= nw, nw == fv.len(), fouts@ == fv.skip(j as int), s2@.len() == j,
                forall|x: int| 0 <= x < j ==> #[trigger] s2@[x] == fv[x].reg,
            decreases nw - j,
        {
            let o = fouts.remove(0);
            proof { assert(o == fv[j as int]); assert(fv.skip(j as int).remove(0) =~= fv.skip(j + 1)); }
            s2.push(o.reg);
            j = j + 1;
        }
        proof {
            let gt = iota(p as int);
            assert forall|x: int| 0 <= x < s2@.len() implies regions_wf(#[trigger] s2@[x], plan.count as int) by {
                assert(tv[x].post(fv[x]));
            }
            assert forall|x: int, q: int, i: int| 0 <= x < s2@.len() && 0 <= q < plan.count && 0 <= i < s2@[x].keys@[q]@.len()
                implies gid_entry(#[trigger] s2@[x].keys@[q]@[i], s2@[x].codes@[q]@[i], q, kb, kt, szl, gt, plan, sv, ps) by {
                assert(tv[x].post(fv[x]));
                assert(full_ok(fv[x].reg, kb, kt, szl, p as int, plan, sv, ps));
                assert(full_entry(s2@[x].keys@[q]@[i], s2@[x].codes@[q]@[i], q, kb, kt, szl, plan, sv, ps));
                assert(gt[s2@[x].codes@[q]@[i] as int] == s2@[x].codes@[q]@[i]);
            }
            assert forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
                implies exists|x: int| 0 <= x < s2@.len() && #[trigger] key_in(s2@[x], plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a]) by {
                let x = choose|x: int| 0 <= x < nw && #[trigger] key_in(fv[x].reg, plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a]);
                assert(s2@[x] == fv[x].reg);
            }
            assert(codes_inc(gt));
            assert forall|g: int| 0 <= g < gt.len() implies (#[trigger] gt[g] as int) < p by {}
        }
        return Some((s2, Arc::new(Vec::new())));
    }
    // Compact: the table of the distinct full codes, from the producers' sorted distinct codes.
    let mut fouts = fouts;
    let mut regs: Vec<Regions> = Vec::new();
    let mut runs: Vec<Vec<u64>> = Vec::new();
    let mut rg: Vec<(usize, usize)> = Vec::new();
    let ghost mut full: Seq<u64> = Seq::empty();
    let mut n: usize = 0;
    let mut j: usize = 0;
    while j < nw
        invariant
            j <= nw, nw == fv.len(), fouts@ == fv.skip(j as int), regs@.len() == j, !dense,
            forall|x: int| 0 <= x < j ==> #[trigger] regs@[x] == fv[x].reg,
            forall|x: int| 0 <= x < nw ==> #[trigger] tv[x].post(fv[x]) && tv[x].p == p && tv[x].distinct,
            runs@.len() == rg@.len(), full.len() == n,
            rg@.len() == 0 ==> n == 0,
            rg@.len() > 0 ==> rg@[0].0 == 0 && rg@[rg@.len() - 1].1 == n,
            forall|x: int| 0 <= x < rg@.len() ==> (#[trigger] rg@[x]).0 < rg@[x].1 <= n,
            forall|x: int| 0 <= x < rg@.len() - 1 ==> (#[trigger] rg@[x]).1 == rg@[x + 1].0,
            forall|x: int| 0 <= x < runs@.len() ==> asc((#[trigger] runs@[x])@) && runs@[x]@.len() == rg@[x].1 - rg@[x].0
                && runs@[x]@ == full.subrange(rg@[x].0 as int, rg@[x].1 as int),
            forall|k: int| 0 <= k < full.len() ==> (#[trigger] full[k] as int) < p,
        decreases nw - j,
    {
        let o = fouts.remove(0);
        proof { assert(o == fv[j as int]); assert(fv.skip(j as int).remove(0) =~= fv.skip(j + 1)); }
        let FullOut { reg, ds } = o;
        regs.push(reg);
        let l = ds.len();
        if l > 0 && n < usize::MAX - l {
            let ghost (f0, rg0, runs0) = (full, rg@, runs@);
            proof {
                assert(tv[j as int].post(fv[j as int]));
                lemma_append_run(f0, ds@, runs0, rg0, p as int);
                full = f0 + ds@;
            }
            rg.push((n, n + l));
            runs.push(ds);
            proof {
                assert forall|x: int| 0 <= x < rg@.len() implies (#[trigger] rg@[x]).0 < rg@[x].1 <= n + l by {
                    if x < rg0.len() { assert(rg@[x] == rg0[x]); }
                }
                assert forall|x: int| 0 <= x < rg@.len() - 1 implies (#[trigger] rg@[x]).1 == rg@[x + 1].0 by {
                    if x < rg0.len() - 1 { assert(rg@[x] == rg0[x] && rg@[x + 1] == rg0[x + 1]); }
                    else { assert(rg@[x] == rg0[rg0.len() - 1]); }
                }
                assert forall|x: int| 0 <= x < runs@.len() implies asc((#[trigger] runs@[x])@) && runs@[x]@.len() == rg@[x].1 - rg@[x].0
                    && runs@[x]@ == full.subrange(rg@[x].0 as int, rg@[x].1 as int) by {
                    if x < runs0.len() {
                        assert(runs@[x] == runs0[x] && rg@[x] == rg0[x]);
                    } else {
                        assert forall|y: int, z: int| 0 <= y < z < runs@[x]@.len() implies runs@[x]@[y] <= runs@[x]@[z] by {}
                    }
                }
                if rg0.len() > 0 { assert(rg@[0] == rg0[0]); }
            }
            n = n + l;
        }
        j = j + 1;
    }
    let tab = if n == 0 {
        // No qualifying part: one id that no entry has.
        let mut t: Vec<u64> = Vec::new();
        t.push(0);
        t
    } else {
        proof {
            assert(covers(rg@, n as int));
            assert forall|k: int| 0 <= k < runs@.len() implies asc((#[trigger] runs@[k])@) && runs@[k]@.len() == rg@[k].1 - rg@[k].0
                && runs@[k]@.to_multiset() == full.subrange(rg@[k].0 as int, rg@[k].1 as int).to_multiset() by {}
            assert(runs_of(full, runs@, rg@, n as int));
        }
        let merged = merge_runs_par(runs, rg, Ghost(full), Ghost(n as int), dispatch);
        proof {
            assert forall|k: int| 0 <= k < merged@.len() implies (#[trigger] merged@[k] as int) < p by {
                merged@.to_multiset_ensures();
                full.to_multiset_ensures();
                assert(merged@.contains(merged@[k]));
                assert(full.to_multiset().count(merged@[k]) > 0);
                assert(full.contains(merged@[k]));
                let z = choose|z: int| 0 <= z < full.len() && full[z] == merged@[k];
            }
        }
        dedup_asc(&merged, Ghost(p as int))
    };
    if tab.len() > GID_LIMIT || tab.len() == 0 {
        return None;
    }
    let ghost tab0 = tab@;
    proof {
        assert(codes_inc(tab0));
        assert forall|g: int| 0 <= g < tab0.len() implies (#[trigger] tab0[g] as int) < p by {}
    }
    // Group ids: positions in the table.
    let tab = Arc::new(tab);
    let ghost rv = regs@;
    let mut ctasks: Vec<CompactTask> = Vec::new();
    let mut regs = regs;
    let mut j: usize = 0;
    while j < nw
        invariant
            j <= nw, nw == fv.len(), rv.len() == nw, regs@ == rv.skip(j as int), ctasks@.len() == j,
            forall|x: int| 0 <= x < nw ==> #[trigger] rv[x] == fv[x].reg,
            forall|x: int| 0 <= x < nw ==> #[trigger] tv[x].post(fv[x]) && tv[x].plan@ == plan,
            forall|x: int| 0 <= x < j ==> (#[trigger] ctasks@[x]).reg == fv[x].reg && ctasks@[x].g == tab && ctasks@[x].plan@ == plan
                && ctasks@[x].pre(),
        decreases nw - j,
    {
        let reg = regs.remove(0);
        proof {
            assert(reg == rv[j as int]);
            assert(rv.skip(j as int).remove(0) =~= rv.skip(j + 1));
            assert(tv[j as int].post(fv[j as int]));
            assert(regions_wf(fv[j as int].reg, plan.count as int));
        }
        ctasks.push(CompactTask { reg, g: tab.clone(), plan: Ghost(plan) });
        j = j + 1;
    }
    let ghost ctv = ctasks@;
    let couts = match fork_join(dispatch, ctasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let ghost cv = couts@;
    let mut couts = couts;
    let mut s2: Vec<Regions> = Vec::new();
    let mut j: usize = 0;
    while j < nw
        invariant
            j <= nw, nw == cv.len(), couts@ == cv.skip(j as int), s2@.len() == j,
            forall|x: int| 0 <= x < j ==> #[trigger] s2@[x] == cv[x].reg && cv[x].ok,
        decreases nw - j,
    {
        let o = couts.remove(0);
        proof { assert(o == cv[j as int]); assert(cv.skip(j as int).remove(0) =~= cv.skip(j + 1)); }
        if !o.ok {
            return None;
        }
        s2.push(o.reg);
        j = j + 1;
    }
    proof {
        let gt = tab@;
        assert forall|x: int| 0 <= x < s2@.len() implies regions_wf(#[trigger] s2@[x], plan.count as int) by {
            assert(ctv[x].post(cv[x]));
        }
        assert forall|x: int, q: int, i: int| 0 <= x < s2@.len() && 0 <= q < plan.count && 0 <= i < s2@[x].keys@[q]@.len()
            implies gid_entry(#[trigger] s2@[x].keys@[q]@[i], s2@[x].codes@[q]@[i], q, kb, kt, szl, gt, plan, sv, ps) by {
            assert(ctv[x].post(cv[x]));
            assert(tv[x].post(fv[x]));
            assert(full_ok(fv[x].reg, kb, kt, szl, p as int, plan, sv, ps));
            assert(cv[x].reg.keys@ == fv[x].reg.keys@);
            assert(full_entry(fv[x].reg.keys@[q]@[i], fv[x].reg.codes@[q]@[i], q, kb, kt, szl, plan, sv, ps));
        }
        assert forall|a: int| 0 <= a < part_n(sv) && #[trigger] part_ok(sv, ps, a)
            implies exists|x: int| 0 <= x < s2@.len() && #[trigger] key_in(s2@[x], plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a]) by {
            let x = choose|x: int| 0 <= x < nw && #[trigger] key_in(fv[x].reg, plan_part(plan, p_keys(sv)[a]), p_keys(sv)[a]);
            assert(ctv[x].post(cv[x]));
            assert(s2@[x].keys@ == fv[x].reg.keys@);
            let q = plan_part(plan, p_keys(sv)[a]);
            let i = choose|i: int| 0 <= i < fv[x].reg.keys@[q]@.len() && #[trigger] fv[x].reg.keys@[q]@[i] == p_keys(sv)[a];
            assert(s2@[x].keys@[q]@[i] == p_keys(sv)[a]);
            assert(key_in(s2@[x], q, p_keys(sv)[a]));
        }
    }
    Some((s2, tab))
}

/// A copy of a vector of `u64`.
pub fn copy_u64(v: &Vec<u64>) -> (r: Vec<u64>)
    ensures r@ == v@,
{
    let mut r: Vec<u64> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ == v@.subrange(0, i as int),
        decreases v@.len() - i,
    {
        r.push(v[i]);
        proof { assert(v@.subrange(0, i + 1) =~= v@.subrange(0, i as int).push(v@[i as int])); }
        i = i + 1;
    }
    proof { assert(v@.subrange(0, v@.len() as int) =~= v@); }
    r
}

} // verus!
