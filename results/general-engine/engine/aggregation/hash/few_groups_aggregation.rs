//! The few-groups path of `partitioned_hash_group_by` without a distinct argument: pass 1 groups each chunk of the tuple list into its
//! own open-addressing table (`hash_table_partition_pass`'s table and group steps, over every partition at once: no per-tuple entries
//! are written and no key column is read twice from memory), and pass 2 merges, one task per partition, the chunk
//! tables' groups of that partition (key words compared, counts added, accumulators merged by `dense_group_by::amerge`), giving
//! each partition's groups as `hash_table_partition_pass` gives them. A chunk with more groups than its table holds (`FCAP`) fails the
//! path, and the general passes follow.
//!
//! Meaning: a chunk's groups are `hash_table_partition_pass::st_ok` with no partition (`p < 0`) over members of the chunk
//! (`fchunk_ok`); a merged group's members are the concatenation of its chunk groups' members, chunk after chunk, so a
//! partition's merged state is `st_ok` of that partition and `hash_table_partition_pass::lemma_st_part` gives the scan order and runs
//! that `hash_group_by_driver::hg_append` appends. A merged accumulator is that of the concatenated values (`lemma_cellv_cat`: the
//! accumulation of the concatenation is the merge of the two accumulations, `lemma_afold_cat`).
use vstd::prelude::*;
use std::sync::Arc;
use crate::spec::value::*;
use crate::spec::ast::*;
use crate::exec::ast::*;
use crate::gendb_entry::parallel::{fork_join, Dispatch, WorkerTask, MAX_WORKERS};
use crate::agent::expressions::block_evaluation::padded;
use crate::agent::storage_access::base_tables::*;
use crate::agent::expressions::compiled_expressions::{NTy, nval, nx_spec};
use crate::agent::values::sql_values::*;
use crate::agent::aggregation::dense::dense_group_by::{cellv, agg_shape, argval, astep, amerge, amerge_exec, lemma_cellv_step, lemma_cellv_empty};
use crate::agent::aggregation::hash::stored_key_hashing::*;
use crate::agent::aggregation::hash::partitioned_hash_group_by::{
    HPlan, hplan_wf, args_ok, targ, tgood, chunk_args, hpart, HCH
};
use crate::agent::aggregation::hash::sorted_partition_pass::{
    ax, HBuf, kw_ok, kslot, lemma_kenc_same, text_eq_w, lemma_kslot_lt, part_ok, HPart
};
use crate::agent::aggregation::hash::hash_table_partition_pass::{
    mvals, st_ok, HXTRA, hbuf3_ok, ent_ok, probe, p3_new, p3_join, tab_ok, mem_ok, g3_ok, home, lemma_cells_disj,
    lemma_g3_frame, lemma_fl_push, lemma_st_part, gsts, hbuf3_new
};
use crate::agent::aggregation::general_group_by::fmix;
use crate::agent::aggregation::hash::hash_group_by_driver::{HAsm, asm_ok, asm_kc, hg_append, asm_pi, asm_gst, asm_keys, asm_vals};
use crate::agent::aggregation::dense::range_partitioning::cat_src;
use crate::agent::support::zeroed_buffers::zv_u32;
use crate::agent::support::hash_mixing::mix64;
use crate::agent::relations::tuple_lists::{ids_tuple, ids_len_ok};

verus! {

/// Groups a chunk's table holds at most: the table and the groups' cells stay in a core's cache; a chunk with more
/// groups leaves the path (a cost rule only).
pub const FCAP: usize = 0x6000;

// =========================================================================================== merged accumulators

/// The accumulation of `op` over the integers `xs` in order (`dense_group_by::astep` from the first).
pub open spec fn afold(op: u8, xs: Seq<int>) -> int
    decreases xs.len(),
{
    if xs.len() == 0 { 0 } else { astep(op, xs.len() == 1, afold(op, xs.drop_last()), xs.last()) }
}

pub open spec fn avs(op: u8, ty: NTy, xs: Seq<int>) -> Seq<Val> {
    Seq::new(xs.len(), |r: int| argval(op, ty, xs[r]))
}

proof fn lemma_cellv_fold(a: Agg, ty: NTy, op: u8, xs: Seq<int>)
    requires agg_shape(a, ty, op),
    ensures cellv(a, ty, xs.len() as int, xs.len() as int, afold(op, xs), avs(op, ty, xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_cellv_empty(a, ty, op);
        assert(avs(op, ty, xs) =~= Seq::<Val>::empty());
    } else {
        let ys = xs.drop_last();
        lemma_cellv_fold(a, ty, op, ys);
        lemma_cellv_step(a, ty, op, ys.len() as int, ys.len() as int, afold(op, ys), avs(op, ty, ys), xs.last());
        assert(avs(op, ty, ys).push(argval(op, ty, xs.last())) =~= avs(op, ty, xs));
    }
}

proof fn lemma_cellv_uniq(a: Agg, ty: NTy, op: u8, c: int, s1: int, s2: int, vs: Seq<Val>)
    requires agg_shape(a, ty, op), 1 <= op <= 3, cellv(a, ty, c, c, s1, vs), cellv(a, ty, c, c, s2, vs),
    ensures s1 == s2,
{
    match a {
        Agg::Min(_) => {
            if c != 0 {
                assert(nval(ty, s1) == nval(ty, s2));
            }
        },
        Agg::Max(_) => {
            if c != 0 {
                assert(nval(ty, s1) == nval(ty, s2));
            }
        },
        _ => {},
    }
}

proof fn lemma_afold_cat(op: u8, xs1: Seq<int>, xs2: Seq<int>)
    ensures afold(op, xs1 + xs2) == amerge(op, xs1.len() as int, afold(op, xs1), xs2.len() as int, afold(op, xs2)),
    decreases xs2.len(),
{
    if xs2.len() == 0 {
        assert(xs1 + xs2 =~= xs1);
    } else {
        let ys = xs2.drop_last();
        lemma_afold_cat(op, xs1, ys);
        assert((xs1 + xs2).drop_last() =~= xs1 + ys);
        assert((xs1 + xs2).last() == xs2.last());
        assert(xs2.drop_last() == ys);
        if ys.len() == 0 {
            assert(afold(op, ys) == 0);
        }
    }
}

pub proof fn lemma_cellv_cat(a: Agg, ty: NTy, op: u8, xs1: Seq<int>, s1: int, xs2: Seq<int>, s2: int)
    requires
        agg_shape(a, ty, op),
        cellv(a, ty, xs1.len() as int, xs1.len() as int, s1, avs(op, ty, xs1)),
        cellv(a, ty, xs2.len() as int, xs2.len() as int, s2, avs(op, ty, xs2)),
    ensures
        cellv(a, ty, xs1.len() + xs2.len() as int, xs1.len() + xs2.len() as int, amerge(op, xs1.len() as int, s1, xs2.len() as int, s2),
            avs(op, ty, xs1 + xs2)),
{
    lemma_cellv_fold(a, ty, op, xs1);
    lemma_cellv_fold(a, ty, op, xs2);
    lemma_cellv_fold(a, ty, op, xs1 + xs2);
    lemma_afold_cat(op, xs1, xs2);
    assert((xs1 + xs2).len() == xs1.len() + xs2.len());
    if 1 <= op <= 3 {
        lemma_cellv_uniq(a, ty, op, xs1.len() as int, s1, afold(op, xs1), avs(op, ty, xs1));
        lemma_cellv_uniq(a, ty, op, xs2.len() as int, s2, afold(op, xs2), avs(op, ty, xs2));
    }
}

pub open spec fn axs(pl: HPlan, iv: Seq<Vec<u32>>, ms: Seq<int>, j: int) -> Seq<int> {
    Seq::new(ms.len(), |r: int| ax(pl, j, ids_tuple(iv, ms[r])))
}

proof fn lemma_mvals_axs(pl: HPlan, iv: Seq<Vec<u32>>, ms: Seq<int>, j: int)
    requires pl.ops@[j] != 5,
    ensures mvals(pl, iv, ms, j) == avs(pl.ops@[j], pl.tys@[j], axs(pl, iv, ms, j)),
{
    assert(mvals(pl, iv, ms, j) =~= avs(pl.ops@[j], pl.tys@[j], axs(pl, iv, ms, j)));
}

proof fn lemma_axs_cat(pl: HPlan, iv: Seq<Vec<u32>>, ms1: Seq<int>, ms2: Seq<int>, j: int)
    ensures axs(pl, iv, ms1 + ms2, j) == axs(pl, iv, ms1, j) + axs(pl, iv, ms2, j),
{
    assert(axs(pl, iv, ms1 + ms2, j) =~= axs(pl, iv, ms1, j) + axs(pl, iv, ms2, j));
}

// =========================================================================================== pass 1: chunk tables

#[verifier::opaque]
pub open spec fn mem_ge(mem: Seq<Seq<int>>, lo: int) -> bool {
    forall|g: int, r: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() ==> lo <= #[trigger] mem[g][r]
}

/// The groups of one chunk `lo .. hi` of the list (`ng` of them in `buf`, a table of `cap` groups and `tsz` slots;
/// `pc[p]` the groups of partition `p`, and `ord[goff[p] .. goff[p + 1]]` their indices in increasing order, hints
/// the merge checks; the members and slots as ghosts).
pub struct FChunk {
    pub lo: usize,
    pub hi: usize,
    pub ng: usize,
    pub cap: usize,
    pub tsz: usize,
    pub buf: HBuf,
    pub pc: Vec<usize>,
    pub ord: Vec<u32>,
    pub goff: Vec<usize>,
    pub ok: bool,
    pub mem: Ghost<Seq<Seq<int>>>,
    pub pos: Ghost<Seq<int>>,
    pub bnd: Ghost<int>,
}

/// A chunk's groups: `hash_table_partition_pass`'s state over no partition, the members tuples of the chunk.
pub open spec fn fchunk_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, c: FChunk) -> bool {
    &&& c.lo <= c.bnd@ <= c.hi <= n
    &&& st_ok(pl, iv, n, -1, sh, c.cap as int, c.tsz as int, c.mem@, c.pos@, c.bnd@, c.ng as int, c.buf)
    &&& mem_ge(c.mem@, c.lo as int)
}

pub open spec fn fchs_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, chs: Seq<FChunk>) -> bool {
    &&& forall|t: int| 0 <= t < chs.len() ==> (#[trigger] chs[t]).ok && fchunk_ok(pl, iv, n, sh, chs[t])
    &&& forall|t1: int, t2: int| 0 <= t1 < t2 < chs.len() ==> (#[trigger] chs[t1]).hi <= (#[trigger] chs[t2]).lo
}

/// Tuples per sub-chunk whose arguments pass 1 evaluates at a time (a table that fills up fails early).
pub const FSUB: usize = 0x2000;

/// Tuples whose hashes `few_hashes` computes at a time (their key codes stay in a core's cache for the key checks).
pub const FHB: usize = 0x200;

pub open spec fn hrow_ok(pl: HPlan, iv: Seq<Vec<u32>>, q: int, h: u64) -> bool {
    let t = ids_tuple(iv, q);
    &&& t.len() == pl.nin
    &&& forall|k: int| 0 <= k < pl.nin ==> (t[k] as int) < #[trigger] pl.lens@[k]
    &&& hkeys_in(pl.keys@, t)
    &&& h == hhash(pl.keys@, t)
}

pub open spec fn hfold_ok(pl: HPlan, iv: Seq<Vec<u32>>, q: int, p: int, h: u64) -> bool {
    let t = ids_tuple(iv, q);
    &&& h == hfold(pl.keys@, t, p)
    &&& forall|p2: int| 0 <= p2 < p ==> (#[trigger] pl.keys@[p2]).k < t.len() && (t[pl.keys@[p2].k as int] as int) < pl.keys@[p2].len
}

/// The hashes of tuples `b .. e` into `hs[0 .. e - b]`, key by key over the tuples, a dictionary key's codes read in a
/// loop over its code slice (`false`: an id outside its input or column).
#[verifier::spinoff_prover]
pub fn few_hashes(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, e: usize, hs: &mut Vec<u64>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        b <= e <= n,
        e - b <= old(hs)@.len(),
    ensures
        final(hs)@.len() == old(hs)@.len(),
        ok ==> forall|l: int| 0 <= l < e - b ==> #[trigger] hrow_ok(*pl, ids@, b + l, final(hs)@[l]),
    no_unwind
{
    let ghost iv = ids@;
    let len = e - b;
    let nin = ids.len();
    let _hl = hs.len();
    // every id a row of its input
    let mut k: usize = 0;
    while k < nin
        invariant
            hplan_wf(*pl), iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), nin == pl.nin, b <= e <= n, k <= nin,
            forall|k2: int, q2: int| 0 <= k2 < k && b <= q2 < e ==> (#[trigger] iv[k2]@[q2] as int) < pl.lens@[k2],
        decreases nin - k,
    {
        let lk = &ids[k];
        let lim = pl.lens[k];
        proof {
            assert(lk@.len() == n);
        }
        let mut q = b;
        while q < e
            invariant
                iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), k < nin, b <= q <= e, e <= n, lk@ == iv[k as int]@,
                lk@.len() == n, lim == pl.lens@[k as int],
                forall|k2: int, q2: int| 0 <= k2 < k && b <= q2 < e ==> (#[trigger] iv[k2]@[q2] as int) < pl.lens@[k2],
                forall|q2: int| b <= q2 < q ==> (#[trigger] iv[k as int]@[q2] as int) < lim,
            decreases e - q,
        {
            if lk[q] as usize >= lim {
                return false;
            }
            q = q + 1;
        }
        proof {
            assert forall|k2: int, q2: int| 0 <= k2 < k + 1 && b <= q2 < e implies (#[trigger] iv[k2]@[q2] as int) < pl.lens@[k2] by {
                if k2 == k {
                    assert((iv[k as int]@[q2] as int) < lim);
                }
            }
        }
        k = k + 1;
    }
    let mut l: usize = 0;
    while l < len
        invariant
            l <= len, len == e - b, len <= hs@.len(), hs@.len() == old(hs)@.len(),
            forall|l2: int| 0 <= l2 < l ==> #[trigger] hfold_ok(*pl, iv, b + l2, 0, hs@[l2]),
        decreases len - l,
    {
        hs[l] = 7u64;
        proof {
            assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hfold_ok(*pl, iv, b + l2, 0, hs@[l2]) by {
                if l2 < l {
                }
            }
        }
        l = l + 1;
    }
    proof {
        reveal(hkeys_wf);
    }
    let nk = pl.keys.len();
    let mut p: usize = 0;
    while p < nk
        invariant
            hplan_wf(*pl), iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), nin == pl.nin, b <= e <= n,
            len == e - b, len <= hs@.len(), hs@.len() == old(hs)@.len(), nk == pl.keys@.len(), p <= nk,
            forall|k2: int, q2: int| 0 <= k2 < nin && b <= q2 < e ==> (#[trigger] iv[k2]@[q2] as int) < pl.lens@[k2],
            forall|l2: int| 0 <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, p as int, hs@[l2]),
        decreases nk - p,
    {
        let hk = &pl.keys[p];
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(pl.keys@[p as int]));
            assert(hk.k < pl.nin);
        }
        let lk = &ids[hk.k];
        proof {
            assert(lk@.len() == n);
        }
        let hlen = hk.len;
        let ghost hs0 = hs@;
        let mut l: usize = 0;
        match &hk.col {
            TCol::Dk { codes: Codes::U32(v), offs, bytes } => {
                let cv: &'static [u32] = *v;
                proof {
                    assert(tcol_wf(hk.col, hlen as int));
                    lemma_dk_wf(Codes::U32(cv), offs@, bytes@, hlen as int);
                }
                while l < len
                    invariant
                        iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), b <= e <= n, len == e - b, len <= hs@.len(),
                        hs@.len() == hs0.len(), hs@.len() == old(hs)@.len(), l <= len, lk@ == iv[hk.k as int]@, lk@.len() == n, hlen == hk.len,
                        hk == pl.keys@[p as int], hk.k < nin, cv@.len() == hlen,
                        hk.col == (TCol::Dk { codes: Codes::U32(cv), offs: *offs, bytes: *bytes }),
                        forall|l2: int| 0 <= l2 < l ==> #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]),
                        forall|l2: int| l <= l2 < len ==> hs@[l2] == hs0[l2],
                        forall|l2: int| 0 <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, p as int, hs0[l2]),
                    decreases len - l,
                {
                    let id = lk[b + l] as usize;
                    if id >= hlen {
                        return false;
                    }
                    let h = (hs[l] ^ (cv[id] as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
                    proof {
                        let t = ids_tuple(iv, b + l);
                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                        assert(t[hk.k as int] == lk@[b + l]);
                        assert(hword(pl.keys@[p as int], t) == cv@[id as int] as u64);
                        assert(hfold(pl.keys@, t, p + 1) == mix64(hfold(pl.keys@, t, p as int), hword(pl.keys@[p as int], t)));
                    }
                    hs[l] = h;
                    proof {
                        assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]) by {
                            if l2 < l {
                            } else {
                                let t = ids_tuple(iv, b + l);
                                assert forall|p2: int| 0 <= p2 < p + 1 implies (#[trigger] pl.keys@[p2]).k < t.len()
                                    && (t[pl.keys@[p2].k as int] as int) < pl.keys@[p2].len by {
                                    if p2 < p {
                                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                                    }
                                }
                            }
                        }
                    }
                    l = l + 1;
                }
            },
            TCol::Dk { codes: Codes::U8(v), offs, bytes } => {
                let cv: &'static [u8] = *v;
                proof {
                    assert(tcol_wf(hk.col, hlen as int));
                    lemma_dk_wf(Codes::U8(cv), offs@, bytes@, hlen as int);
                }
                while l < len
                    invariant
                        iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), b <= e <= n, len == e - b, len <= hs@.len(),
                        hs@.len() == hs0.len(), hs@.len() == old(hs)@.len(), l <= len, lk@ == iv[hk.k as int]@, lk@.len() == n, hlen == hk.len,
                        hk == pl.keys@[p as int], hk.k < nin, cv@.len() == hlen,
                        hk.col == (TCol::Dk { codes: Codes::U8(cv), offs: *offs, bytes: *bytes }),
                        forall|l2: int| 0 <= l2 < l ==> #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]),
                        forall|l2: int| l <= l2 < len ==> hs@[l2] == hs0[l2],
                        forall|l2: int| 0 <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, p as int, hs0[l2]),
                    decreases len - l,
                {
                    let id = lk[b + l] as usize;
                    if id >= hlen {
                        return false;
                    }
                    let h = (hs[l] ^ (cv[id] as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
                    proof {
                        let t = ids_tuple(iv, b + l);
                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                        assert(t[hk.k as int] == lk@[b + l]);
                        assert(hword(pl.keys@[p as int], t) == cv@[id as int] as u64);
                        assert(hfold(pl.keys@, t, p + 1) == mix64(hfold(pl.keys@, t, p as int), hword(pl.keys@[p as int], t)));
                    }
                    hs[l] = h;
                    proof {
                        assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]) by {
                            if l2 < l {
                            } else {
                                let t = ids_tuple(iv, b + l);
                                assert forall|p2: int| 0 <= p2 < p + 1 implies (#[trigger] pl.keys@[p2]).k < t.len()
                                    && (t[pl.keys@[p2].k as int] as int) < pl.keys@[p2].len by {
                                    if p2 < p {
                                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                                    }
                                }
                            }
                        }
                    }
                    l = l + 1;
                }
            },
            TCol::Dk { codes: Codes::U16(v), offs, bytes } => {
                let cv: &'static [u16] = *v;
                proof {
                    assert(tcol_wf(hk.col, hlen as int));
                    lemma_dk_wf(Codes::U16(cv), offs@, bytes@, hlen as int);
                }
                while l < len
                    invariant
                        iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), b <= e <= n, len == e - b, len <= hs@.len(),
                        hs@.len() == hs0.len(), hs@.len() == old(hs)@.len(), l <= len, lk@ == iv[hk.k as int]@, lk@.len() == n, hlen == hk.len,
                        hk == pl.keys@[p as int], hk.k < nin, cv@.len() == hlen,
                        hk.col == (TCol::Dk { codes: Codes::U16(cv), offs: *offs, bytes: *bytes }),
                        forall|l2: int| 0 <= l2 < l ==> #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]),
                        forall|l2: int| l <= l2 < len ==> hs@[l2] == hs0[l2],
                        forall|l2: int| 0 <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, p as int, hs0[l2]),
                    decreases len - l,
                {
                    let id = lk[b + l] as usize;
                    if id >= hlen {
                        return false;
                    }
                    let h = (hs[l] ^ (cv[id] as u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
                    proof {
                        let t = ids_tuple(iv, b + l);
                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                        assert(t[hk.k as int] == lk@[b + l]);
                        assert(hword(pl.keys@[p as int], t) == cv@[id as int] as u64);
                        assert(hfold(pl.keys@, t, p + 1) == mix64(hfold(pl.keys@, t, p as int), hword(pl.keys@[p as int], t)));
                    }
                    hs[l] = h;
                    proof {
                        assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]) by {
                            if l2 < l {
                            } else {
                                let t = ids_tuple(iv, b + l);
                                assert forall|p2: int| 0 <= p2 < p + 1 implies (#[trigger] pl.keys@[p2]).k < t.len()
                                    && (t[pl.keys@[p2].k as int] as int) < pl.keys@[p2].len by {
                                    if p2 < p {
                                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                                    }
                                }
                            }
                        }
                    }
                    l = l + 1;
                }
            },
            _ => {
                while l < len
                    invariant
                        iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), b <= e <= n, len == e - b, len <= hs@.len(),
                        hs@.len() == hs0.len(), hs@.len() == old(hs)@.len(), l <= len, lk@ == iv[hk.k as int]@, lk@.len() == n, hlen == hk.len,
                        hk == pl.keys@[p as int], hk.k < nin, hkey_wf(*hk),
                        forall|l2: int| 0 <= l2 < l ==> #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]),
                        forall|l2: int| l <= l2 < len ==> hs@[l2] == hs0[l2],
                        forall|l2: int| 0 <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, p as int, hs0[l2]),
                    decreases len - l,
                {
                    let id = lk[b + l] as usize;
                    if id >= hlen {
                        return false;
                    }
                    let vh = cell_hash(&hk.col, id, hlen);
                    let h = (hs[l] ^ vh).wrapping_mul(0x9e37_79b9_7f4a_7c15u64);
                    proof {
                        let t = ids_tuple(iv, b + l);
                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                        assert(t[hk.k as int] == lk@[b + l]);
                        assert(hword(pl.keys@[p as int], t) == vh);
                        assert(hfold(pl.keys@, t, p + 1) == mix64(hfold(pl.keys@, t, p as int), hword(pl.keys@[p as int], t)));
                    }
                    hs[l] = h;
                    proof {
                        assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hfold_ok(*pl, iv, b + l2, p + 1, hs@[l2]) by {
                            if l2 < l {
                            } else {
                                let t = ids_tuple(iv, b + l);
                                assert forall|p2: int| 0 <= p2 < p + 1 implies (#[trigger] pl.keys@[p2]).k < t.len()
                                    && (t[pl.keys@[p2].k as int] as int) < pl.keys@[p2].len by {
                                    if p2 < p {
                                        assert(hfold_ok(*pl, iv, b + l, p as int, hs0[l as int]));
                                    }
                                }
                            }
                        }
                    }
                    l = l + 1;
                }
            },
        }
        p = p + 1;
    }
    let mut l: usize = 0;
    while l < len
        invariant
            hplan_wf(*pl), iv == ids@, ids_len_ok(iv, n as int), nin == iv.len(), nin == pl.nin, b <= e <= n,
            len == e - b, len <= hs@.len(), hs@.len() == old(hs)@.len(), nk == pl.keys@.len(), l <= len,
            forall|k2: int, q2: int| 0 <= k2 < nin && b <= q2 < e ==> (#[trigger] iv[k2]@[q2] as int) < pl.lens@[k2],
            forall|l2: int| 0 <= l2 < l ==> #[trigger] hrow_ok(*pl, iv, b + l2, hs@[l2]),
            forall|l2: int| l <= l2 < len ==> #[trigger] hfold_ok(*pl, iv, b + l2, nk as int, hs@[l2]),
        decreases len - l,
    {
        let h = hs[l];
        let a = h ^ (h >> 33u64);
        let c1 = a.wrapping_mul(0xff51_afd7_ed55_8ccdu64);
        let c = c1 ^ (c1 >> 33u64);
        let d = c.wrapping_mul(0xc4ce_b9fe_1a85_ec53u64);
        let f = d ^ (d >> 33u64);
        proof {
            let t = ids_tuple(iv, b + l);
            assert(hfold_ok(*pl, iv, b + l, nk as int, hs@[l as int]));
            assert(f == fmix(h));
            assert forall|k2: int| 0 <= k2 < pl.nin implies (t[k2] as int) < #[trigger] pl.lens@[k2] by {
                assert((iv[k2]@[b + l] as int) < pl.lens@[k2]);
            }
            assert(hkeys_in(pl.keys@, t));
        }
        hs[l] = f;
        proof {
            assert forall|l2: int| 0 <= l2 < l + 1 implies #[trigger] hrow_ok(*pl, iv, b + l2, hs@[l2]) by {
                if l2 < l {
                }
            }
        }
        l = l + 1;
    }
    true
}

/// The tuples `b .. e` (evaluated arguments `av`) added to the chunk's table (`false`: a tuple the grouping cannot
/// read, a full table, a probe beyond the table, or a hash collision).
#[verifier::spinoff_prover]
fn few_range(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, b: usize, e: usize, sh: u32, cap: usize, tsz: usize,
    av: &Vec<i64>, hs: &mut Vec<u64>, buf: &mut HBuf, ng0: usize, Ghost(lo): Ghost<int>, Ghost(mem0): Ghost<Seq<Seq<int>>>,
    Ghost(pos0): Ghost<Seq<int>>) -> (r: (usize, bool, Ghost<Seq<Seq<int>>>, Ghost<Seq<int>>))
    requires
        hplan_wf(*pl),
        !pl.hasx,
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        lo <= b <= e <= n,
        n < 0x1_0000_0000,
        cap < 0x1000_0000,
        1 <= tsz,
        tsz + HXTRA <= usize::MAX,
        av@.len() == pl.ev@.len() * (e - b),
        args_ok(*pl, ids@, b as int, (e - b) as int, av@),
        st_ok(*pl, ids@, n as int, -1, sh, cap as int, tsz as int, mem0, pos0, b as int, ng0 as int, *old(buf)),
        hbuf3_ok(*old(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        mem_ge(mem0, lo),
        old(hs)@.len() == FHB,
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        final(hs)@.len() == FHB,
        r.1 ==> st_ok(*pl, ids@, n as int, -1, sh, cap as int, tsz as int, r.2@, r.3@, e as int, r.0 as int, *final(buf))
            && mem_ge(r.2@, lo),
    no_unwind
{
    let ghost iv = ids@;
    let len = e - b;
    let ghost mut mem: Seq<Seq<int>> = mem0;
    let ghost mut pos: Seq<int> = pos0;
    let ghost mut bnd: int = b as int;
    let mut ng: usize = ng0;
    let mut q: usize = b;
    let mut qb: usize = b;
    let mut qe: usize = b;
    while q < e
        invariant
            b <= qb <= q <= qe <= e,
            qe - qb <= FHB,
            hs@.len() == FHB,
            forall|l2: int| 0 <= l2 < qe - qb ==> #[trigger] hrow_ok(*pl, iv, qb + l2, hs@[l2]),
            hplan_wf(*pl),
            !pl.hasx,
            ids@ == iv,
            ids_len_ok(iv, n as int),
            ids@.len() == pl.nin,
            b <= q <= e,
            e <= n,
            n < 0x1_0000_0000,
            len == e - b,
            cap < 0x1000_0000,
            1 <= tsz,
            tsz + HXTRA <= usize::MAX,
            av@.len() == pl.ev@.len() * len,
            args_ok(*pl, iv, b as int, len as int, av@),
            st_ok(*pl, iv, n as int, -1, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf),
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            bnd == q,
            mem_ge(mem, lo),
            lo <= b,
        decreases e - q,
    {
        if q == qe {
            let ne = if e - q > FHB { q + FHB } else { e };
            if !few_hashes(pl, ids, n, q, ne, hs) {
                return (0, false, Ghost(mem), Ghost(pos));
            }
            qb = q;
            qe = ne;
        }
        let h = hs[q - qb];
        let l = q - b;
        let ghost t = ids_tuple(iv, q as int);
        proof {
            assert(hrow_ok(*pl, iv, qb + (q - qb), hs@[(q - qb) as int]));
            assert(qb + (q - qb) == q);
            assert(b + l == q);
            assert forall|a: int| 0 <= a < pl.ev@.len() implies #[trigger] av@[a * len + l] as int == targ(*pl, a, t) by {
                assert(nx_spec(pl.exprs@[pl.ev@[a] as int], ids_tuple(iv, b + l)) == Some(av@[a * len + l] as int));
            }
            assert forall|x: int| 0 <= x < pl.ev@.len() implies #[trigger] nx_spec(pl.exprs@[pl.ev@[x] as int], t) is Some by {
                assert(nx_spec(pl.exprs@[pl.ev@[x] as int], ids_tuple(iv, b + l)) == Some(av@[x * len + l] as int));
            }
            reveal(tgood);
            assert(tgood(*pl, t));
            assert(ent_ok(*pl, iv, n as int, -1, sh, q as int, h, av@, len as int, l as int));
            reveal(st_ok);
        }
        let (s, v, okp) = probe(&buf.ka, &buf.eh, h, tsz, Ghost(ng as int), Ghost(pos));
        if !okp {
            return (0, false, Ghost(mem), Ghost(pos));
        }
        if v == 0 {
            if ng >= cap {
                return (0, false, Ghost(mem), Ghost(pos));
            }
            if !p3_new(pl, ids, av, len, l, q as u32, h, s, ng, cap, tsz, buf, Ghost(n as int), Ghost(-1int), Ghost(sh),
                Ghost(mem), Ghost(pos), Ghost(bnd)) {
                return (0, false, Ghost(mem), Ghost(pos));
            }
            proof {
                let m2 = mem.push(seq![q as int]);
                reveal(mem_ge);
                assert forall|g: int, r: int| 0 <= g < m2.len() && 0 <= r < m2[g].len() implies lo <= #[trigger] m2[g][r] by {
                    if g < mem.len() {
                        assert(m2[g] == mem[g]);
                    }
                }
                mem = m2;
                pos = pos.push(s as int);
            }
            ng = ng + 1;
        } else {
            let g = (v - 1) as usize;
            if !p3_join(pl, ids, av, len, l, q as u32, h, g, ng, cap, tsz, buf, Ghost(n as int), Ghost(-1int), Ghost(sh),
                Ghost(mem), Ghost(pos), Ghost(bnd)) {
                return (0, false, Ghost(mem), Ghost(pos));
            }
            proof {
                let m2 = mem.update(g as int, mem[g as int].push(q as int));
                reveal(mem_ge);
                assert forall|g2: int, r: int| 0 <= g2 < m2.len() && 0 <= r < m2[g2].len() implies lo <= #[trigger] m2[g2][r] by {
                    if g2 != g || r < mem[g as int].len() {
                        assert(m2[g2][r] == mem[g2][r]);
                    }
                }
                mem = m2;
            }
        }
        proof {
            bnd = q + 1;
        }
        q = q + 1;
    }
    (ng, true, Ghost(mem), Ghost(pos))
}

/// The tuples `lo .. hi` grouped into the chunk's table, their arguments evaluated sub-chunk by sub-chunk (`av` for
/// the `FSUB`-long ones, `av2` for the last shorter one; `false`: as `few_range`).
#[verifier::spinoff_prover]
fn few_chunk(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize, lo: usize, hi: usize, sh: u32, cap: usize, tsz: usize,
    stk: &mut Vec<i64>, av: &mut Vec<i64>, av2: &mut Vec<i64>, hs: &mut Vec<u64>, buf: &mut HBuf)
    -> (r: (usize, bool, Ghost<Seq<Seq<int>>>, Ghost<Seq<int>>, Ghost<int>))
    requires
        hplan_wf(*pl),
        !pl.hasx,
        ids_len_ok(ids@, n as int),
        ids@.len() == pl.nin,
        lo <= hi <= n,
        n < 0x1_0000_0000,
        cap < 0x1000_0000,
        1 <= tsz,
        tsz + HXTRA <= usize::MAX,
        old(stk)@.len() == pl.span,
        old(av)@.len() == pl.ev@.len() * FSUB,
        old(av2)@.len() == pl.ev@.len() * ((hi - lo) % (FSUB as int)),
        old(hs)@.len() == FHB,
        hbuf3_ok(*old(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        r.1 ==> lo <= r.4@ <= hi
            && st_ok(*pl, ids@, n as int, -1, sh, cap as int, tsz as int, r.2@, r.3@, r.4@, r.0 as int, *final(buf))
            && mem_ge(r.2@, lo as int),
    no_unwind
{
    let ghost iv = ids@;
    let slen = tsz + HXTRA;
    let _kal = buf.ka.len();
    let mut z: usize = 0;
    while z < slen
        invariant
            z <= slen, slen == tsz + HXTRA, buf.ka@.len() == slen,
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            forall|s: int| 0 <= s < z ==> #[trigger] buf.ka@[s] == 0,
        decreases slen - z,
    {
        buf.ka[z] = 0;
        z = z + 1;
    }
    let ghost mut mem: Seq<Seq<int>> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    proof {
        reveal(st_ok);
        reveal(tab_ok);
        reveal(mem_ok);
        reveal(mem_ge);
        assert(st_ok(*pl, iv, n as int, -1, sh, cap as int, tsz as int, mem, pos, lo as int, 0, *buf));
    }
    let mut ng: usize = 0;
    let mut b: usize = lo;
    while hi - b >= FSUB
        invariant
            hplan_wf(*pl),
            !pl.hasx,
            ids@ == iv,
            ids_len_ok(iv, n as int),
            ids@.len() == pl.nin,
            lo <= b <= hi,
            hi <= n,
            n < 0x1_0000_0000,
            cap < 0x1000_0000,
            1 <= tsz,
            tsz + HXTRA <= usize::MAX,
            stk@.len() == pl.span,
            av@.len() == pl.ev@.len() * FSUB,
            (b - lo) % (FSUB as int) == 0,
            st_ok(*pl, iv, n as int, -1, sh, cap as int, tsz as int, mem, pos, b as int, ng as int, *buf),
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            mem_ge(mem, lo as int),
            hs@.len() == FHB,
        decreases hi - b,
    {
        let e = b + FSUB;
        if !chunk_args(pl, ids, n, b, e, stk, av) {
            return (0usize, false, Ghost(Seq::<Seq<int>>::empty()), Ghost(Seq::<int>::empty()), Ghost(0int));
        }
        let r = few_range(pl, ids, n, b, e, sh, cap, tsz, av, hs, buf, ng, Ghost(lo as int), Ghost(mem), Ghost(pos));
        if !r.1 {
            return (0usize, false, Ghost(Seq::<Seq<int>>::empty()), Ghost(Seq::<int>::empty()), Ghost(0int));
        }
        proof {
            mem = r.2@;
            pos = r.3@;
            assert((e - lo) % (FSUB as int) == 0) by {
                vstd::arithmetic::div_mod::lemma_mod_adds((b - lo) as int, FSUB as int, FSUB as int);
                vstd::arithmetic::div_mod::lemma_mod_self_0(FSUB as int);
            }
        }
        ng = r.0;
        b = e;
        // few groups only: a chunk with more groups than half its tuples so far (and one sub-chunk) leaves the path
        if ng > (b - lo) / 2 + FSUB {
            return (0usize, false, Ghost(Seq::<Seq<int>>::empty()), Ghost(Seq::<int>::empty()), Ghost(0int));
        }
    }
    proof {
        assert((hi - lo) % (FSUB as int) == (hi - b) as int) by {
            vstd::arithmetic::div_mod::lemma_mod_adds((b - lo) as int, (hi - b) as int, FSUB as int);
            vstd::arithmetic::div_mod::lemma_small_mod((hi - b) as nat, FSUB as nat);
        }
    }
    if b < hi {
        if !chunk_args(pl, ids, n, b, hi, stk, av2) {
            return (0usize, false, Ghost(Seq::<Seq<int>>::empty()), Ghost(Seq::<int>::empty()), Ghost(0int));
        }
        let r = few_range(pl, ids, n, b, hi, sh, cap, tsz, av2, hs, buf, ng, Ghost(lo as int), Ghost(mem), Ghost(pos));
        if !r.1 {
            return (0usize, false, Ghost(Seq::<Seq<int>>::empty()), Ghost(Seq::<int>::empty()), Ghost(0int));
        }
        proof {
            mem = r.2@;
            pos = r.3@;
        }
        ng = r.0;
    }
    (ng, true, Ghost(mem), Ghost(pos), Ghost(hi as int))
}

/// One pass-1 task: the chunk `lo .. hi` grouped into its own table.
pub struct FTask1 {
    pub plan: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub n: usize,
    pub lo: usize,
    pub hi: usize,
    pub np: usize,
    pub sh: u32,
    pub cap: usize,
    pub tsz: usize,
    pub stk: Vec<i64>,
    pub av: Vec<i64>,
    pub av2: Vec<i64>,
    pub hs: Vec<u64>,
    pub buf: HBuf,
    pub pc: Vec<usize>,
    pub ord: Vec<u32>,
    pub goff: Vec<usize>,
    pub cur: Vec<usize>,
}

impl WorkerTask for FTask1 {
    type Output = FChunk;

    open spec fn pre(&self) -> bool {
        &&& hplan_wf(*self.plan)
        &&& !self.plan.hasx
        &&& ids_len_ok((*self.ids)@, self.n as int)
        &&& (*self.ids)@.len() == self.plan.nin
        &&& self.lo <= self.hi <= self.n
        &&& self.n < 0x1_0000_0000
        &&& self.cap < 0x1000_0000
        &&& 1 <= self.tsz
        &&& self.tsz + HXTRA <= usize::MAX
        &&& self.sh < 64
        &&& self.stk@.len() == self.plan.span
        &&& self.av@.len() == self.plan.ev@.len() * FSUB
        &&& self.av2@.len() == self.plan.ev@.len() * ((self.hi - self.lo) % (FSUB as int))
        &&& self.hs@.len() == FHB
        &&& hbuf3_ok(self.buf, self.cap as int, self.tsz as int, self.plan.na as int, self.plan.keys@.len() as int)
        &&& self.pc@.len() == self.np
        &&& self.ord@.len() == self.cap
        &&& self.goff@.len() == self.np + 1
        &&& self.cur@.len() == self.np
    }

    open spec fn post(&self, out: FChunk) -> bool {
        &&& out.lo == self.lo
        &&& out.hi == self.hi
        &&& out.pc@.len() == self.np
        &&& out.ok ==> fchunk_ok(*self.plan, (*self.ids)@, self.n as int, self.sh, out)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.lo as u64, self.hi as u64)
    }

    fn run(self) -> (out: FChunk) {
        let FTask1 { plan, ids, n, lo, hi, np, sh, cap, tsz, stk, av, av2, hs, buf, pc, ord, goff, cur } = self;
        let mut ord = ord;
        let mut goff = goff;
        let mut cur = cur;
        let mut stk = stk;
        let mut av = av;
        let mut av2 = av2;
        let mut buf = buf;
        let mut pc = pc;
        let mut hs = hs;
        let pr: &HPlan = &*plan;
        let ir: &Vec<Vec<u32>> = &*ids;
        let (ng, ok, mem, pos, bnd) = few_chunk(pr, ir, n, lo, hi, sh, cap, tsz, &mut stk, &mut av, &mut av2, &mut hs, &mut buf);
        if ok {
            proof {
                reveal(st_ok);
            }
            let _ehl = buf.eh.len();
            let mut g: usize = 0;
            while g < ng
                invariant g <= ng, ng <= buf.eh@.len(), pc@.len() == np, sh < 64,
                decreases ng - g,
            {
                let x = buf.eh[g] >> sh;
                if x < np as u64 {
                    let pp = x as usize;
                    if pc[pp] < usize::MAX {
                        pc[pp] = pc[pp] + 1;
                    }
                }
                g = g + 1;
            }
            // the groups of each partition in increasing order: ord[goff[p] .. goff[p + 1]]
            let ordl = ord.len();
            goff[0] = 0;
            let mut p: usize = 0;
            while p < np
                invariant p <= np, pc@.len() == np, goff@.len() == np + 1, cur@.len() == np, ordl == ord@.len(),
                    forall|x: int| 0 <= x <= p ==> #[trigger] goff@[x] <= ordl,
                decreases np - p,
            {
                let a = goff[p];
                let c = pc[p];
                let z = if c <= ordl - a { a + c } else { ordl };
                goff[p + 1] = z;
                cur[p] = a;
                p = p + 1;
            }
            let mut g2: usize = 0;
            while g2 < ng
                invariant g2 <= ng, ng <= buf.eh@.len(), ng <= cap, cap < 0x1000_0000, goff@.len() == np + 1,
                    cur@.len() == np, ordl == ord@.len(), sh < 64,
                decreases ng - g2,
            {
                let x = buf.eh[g2] >> sh;
                if x < np as u64 {
                    let pp = x as usize;
                    let c = cur[pp];
                    if c < goff[pp + 1] && c < ordl {
                        ord[c] = g2 as u32;
                        cur[pp] = c + 1;
                    }
                }
                g2 = g2 + 1;
            }
        }
        FChunk { lo, hi, ng, cap, tsz, buf, pc, ord, goff, ok, mem, pos, bnd }
    }
}

// =========================================================================================== pass 2: merge

/// The key rows of the representatives of group `ga` (words `kwa`, representatives `rqa`) and of group `gb`
/// (`kwb`, `rqb`) are equal (`false`: not shown equal).
#[verifier::spinoff_prover]
fn kw_same(pl: &HPlan, kwa: &Vec<i64>, ga: usize, kwb: &Vec<i64>, gb: usize, Ghost(iv): Ghost<Seq<Vec<u32>>>,
    Ghost(rqa): Ghost<Seq<u32>>, Ghost(rqb): Ghost<Seq<u32>>) -> (r: bool)
    requires
        hplan_wf(*pl),
        ga < rqa.len(),
        gb < rqb.len(),
        forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, iv, rqa, kwa@, ga as int, kp),
        forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, iv, rqb, kwb@, gb as int, kp),
        tgood(*pl, ids_tuple(iv, rqa[ga as int] as int)),
        tgood(*pl, ids_tuple(iv, rqb[gb as int] as int)),
    ensures
        r ==> hkrow(pl.keys@, ids_tuple(iv, rqa[ga as int] as int)) == hkrow(pl.keys@, ids_tuple(iv, rqb[gb as int] as int)),
    no_unwind
{
    let ghost t1 = ids_tuple(iv, rqb[gb as int] as int);
    let ghost t2 = ids_tuple(iv, rqa[ga as int] as int);
    let nk = pl.keys.len();
    if nk == 0 {
        proof {
            assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
        }
        return true;
    }
    let _kal = kwa.len();
    let _kbl = kwb.len();
    proof {
        reveal(tgood);
        reveal(hkeys_wf);
        assert(kw_ok(*pl, iv, rqa, kwa@, ga as int, 0));
        assert(kw_ok(*pl, iv, rqb, kwb@, gb as int, 0));
    }
    let mut sa: usize = 2 * (ga * nk);
    let mut sb: usize = 2 * (gb * nk);
    let mut kp: usize = 0;
    while kp < nk
        invariant
            hplan_wf(*pl),
            nk == pl.keys@.len(),
            kp <= nk,
            kwa@.len() <= usize::MAX,
            kwb@.len() <= usize::MAX,
            ga < rqa.len(),
            gb < rqb.len(),
            sa == kslot(ga as int, kp as int, nk as int),
            sb == kslot(gb as int, kp as int, nk as int),
            forall|k2: int| 0 <= k2 < nk ==> #[trigger] kw_ok(*pl, iv, rqa, kwa@, ga as int, k2),
            forall|k2: int| 0 <= k2 < nk ==> #[trigger] kw_ok(*pl, iv, rqb, kwb@, gb as int, k2),
            hkeys_in(pl.keys@, t1),
            hkeys_in(pl.keys@, t2),
            t1 == ids_tuple(iv, rqb[gb as int] as int),
            t2 == ids_tuple(iv, rqa[ga as int] as int),
            forall|k2: int| 0 <= k2 < kp ==> hval(#[trigger] pl.keys@[k2], t1) == hval(pl.keys@[k2], t2),
        decreases nk - kp,
    {
        let hk = &pl.keys[kp];
        proof {
            reveal(hkeys_wf);
            assert(hkey_wf(pl.keys@[kp as int]));
            assert(kw_ok(*pl, iv, rqa, kwa@, ga as int, kp as int));
            assert(kw_ok(*pl, iv, rqb, kwb@, gb as int, kp as int));
        }
        let ghost x1 = t1[hk.k as int] as int;
        let ghost x2 = t2[hk.k as int] as int;
        let w0 = kwb[sb];
        let w1 = kwb[sb + 1];
        let a1 = kwa[sa];
        let e1 = kwa[sa + 1];
        if a1 == w0 && e1 == w1 {
            proof {
                lemma_kenc_same(hk.col, hk.len as int, x1, x2, w0, w1);
            }
        } else {
            match &hk.col {
                TCol::N128(v, _) => {
                    if v[w0 as usize] != v[a1 as usize] {
                        return false;
                    }
                },
                TCol::I32(_) => { return false; },
                TCol::I64(_) => { return false; },
                TCol::N32(_, _) => { return false; },
                TCol::N64(_, _) => { return false; },
                TCol::Date(_) => { return false; },
                TCol::Dk { .. } => { return false; },
                TCol::Nul(_, _) => {
                    if !cell_eq(&hk.col, w0 as usize, a1 as usize, hk.len) {
                        return false;
                    }
                },
                _ => {
                    if !text_eq_w(&hk.col, w0, w1, a1, e1) {
                        return false;
                    }
                },
            }
        }
        proof {
            assert(hval(pl.keys@[kp as int], t1) == hval(pl.keys@[kp as int], t2));
        }
        sa = sa + 2;
        sb = sb + 2;
        kp = kp + 1;
    }
    proof {
        assert(hkrow(pl.keys@, t1) =~= hkrow(pl.keys@, t2));
    }
    true
}

/// The facts of chunk group `lg` (table `lb` of `lcap` groups) that the merge reads.
pub open spec fn lgrp_ok(pl: HPlan, iv: Seq<Vec<u32>>, n: int, sh: u32, lb: HBuf, lcap: int, ltsz: int, lg: int,
    lms: Seq<int>) -> bool {
    &&& hbuf3_ok(lb, lcap, ltsz, pl.na as int, pl.keys@.len() as int)
    &&& 0 <= lg < lcap
    &&& g3_ok(pl, iv, n, -1, sh, lms, lb.rq@[lg] as int, lb.gc@[lg] as int, lb.gd@[lg] as int, lb.ga@, lg * pl.na, lb.eh@[lg])
    &&& forall|kp: int| 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(pl, iv, lb.rq@, lb.kw@, lg, kp)
}

pub open spec fn lms_new(mem: Seq<Seq<int>>, lms: Seq<int>, bnd: int) -> bool {
    &&& forall|r: int| 0 <= r < lms.len() ==> #[trigger] lms[r] < bnd
    &&& forall|r1: int, r2: int| 0 <= r1 < lms.len() && 0 <= r2 < lms.len() && r1 != r2 ==> #[trigger] lms[r1] != #[trigger] lms[r2]
    &&& forall|g: int, r: int, r2: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() && 0 <= r2 < lms.len() ==>
            #[trigger] mem[g][r] != #[trigger] lms[r2]
}

fn copy_i128(dst: &mut Vec<i128>, d0: usize, src: &Vec<i128>, s0: usize, len: usize)
    requires d0 + len <= old(dst)@.len(), s0 + len <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|x: int| 0 <= x < len ==> #[trigger] final(dst)@[d0 + x] == src@[s0 + x],
        forall|x: int| 0 <= x < old(dst)@.len() && !(d0 <= x < d0 + len) ==> #[trigger] final(dst)@[x] == old(dst)@[x],
    no_unwind
{
    let _dl = dst.len();
    let _sl = src.len();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len, d0 + len <= dst@.len(), s0 + len <= src@.len(), dst@.len() == old(dst)@.len(),
            d0 + len <= usize::MAX, s0 + len <= usize::MAX,
            forall|x: int| 0 <= x < i ==> #[trigger] dst@[d0 + x] == src@[s0 + x],
            forall|x: int| 0 <= x < old(dst)@.len() && !(d0 <= x < d0 + i) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases len - i,
    {
        dst[d0 + i] = src[s0 + i];
        i = i + 1;
    }
}

fn copy_i64(dst: &mut Vec<i64>, d0: usize, src: &Vec<i64>, s0: usize, len: usize)
    requires d0 + len <= old(dst)@.len(), s0 + len <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|x: int| 0 <= x < len ==> #[trigger] final(dst)@[d0 + x] == src@[s0 + x],
        forall|x: int| 0 <= x < old(dst)@.len() && !(d0 <= x < d0 + len) ==> #[trigger] final(dst)@[x] == old(dst)@[x],
    no_unwind
{
    let _dl = dst.len();
    let _sl = src.len();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len, d0 + len <= dst@.len(), s0 + len <= src@.len(), dst@.len() == old(dst)@.len(),
            d0 + len <= usize::MAX, s0 + len <= usize::MAX,
            forall|x: int| 0 <= x < i ==> #[trigger] dst@[d0 + x] == src@[s0 + x],
            forall|x: int| 0 <= x < old(dst)@.len() && !(d0 <= x < d0 + i) ==> #[trigger] dst@[x] == old(dst)@[x],
        decreases len - i,
    {
        dst[d0 + i] = src[s0 + i];
        i = i + 1;
    }
}

/// Chunk group `lg` becomes the new group `ng` at the empty slot `s`.
#[verifier::spinoff_prover]
fn fm_new(pl: &HPlan, lb: &HBuf, lg: usize, Ghost(lcap): Ghost<int>, Ghost(ltsz): Ghost<int>, h: u64, s: usize, ng: usize,
    cap: usize, tsz: usize, buf: &mut HBuf, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>, Ghost(p): Ghost<int>,
    Ghost(sh): Ghost<u32>, Ghost(mem): Ghost<Seq<Seq<int>>>, Ghost(pos): Ghost<Seq<int>>, Ghost(bnd): Ghost<int>,
    Ghost(lms): Ghost<Seq<int>>)
    requires
        hplan_wf(*pl),
        p >= 0,
        st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *old(buf)),
        lgrp_ok(*pl, iv, n, sh, *lb, lcap, ltsz, lg as int, lms),
        lms_new(mem, lms, bnd),
        h == lb.eh@[lg as int],
        hpart(h, sh) == p,
        ng < cap,
        cap < 0x1000_0000,
        s < old(buf).ka@.len(),
        old(buf).ka@[s as int] == 0,
        home(h, tsz as int) <= s,
        forall|s2: int| home(h, tsz as int) <= s2 < s ==> #[trigger] old(buf).ka@[s2] != 0,
        forall|g: int| 0 <= g < ng ==> #[trigger] old(buf).eh@[g] != h,
    ensures
        st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem.push(lms), pos.push(s as int), bnd, ng + 1, *final(buf)),
    no_unwind
{
    let ghost b0 = *buf;
    let na = pl.na;
    let nk = pl.keys.len();
    proof {
        reveal(st_ok);
        assert(na * cap == cap * na) by (nonlinear_arith);
        assert(ng * na + na <= cap * na) by (nonlinear_arith) requires ng < cap, na >= 0;
        assert(lg * na + na <= lcap * na) by (nonlinear_arith) requires lg < lcap, na >= 0;
        assert(lcap * na == na * lcap) by (nonlinear_arith);
        assert((2 * nk) * cap == 2 * (cap * nk)) by (nonlinear_arith);
        assert((2 * nk) * lcap == 2 * (lcap * nk)) by (nonlinear_arith);
        assert(2 * (ng * nk) + 2 * nk <= 2 * (cap * nk)) by (nonlinear_arith) requires ng < cap, nk >= 0;
        assert(2 * (lg * nk) + 2 * nk <= 2 * (lcap * nk)) by (nonlinear_arith) requires lg < lcap, nk >= 0;
    }
    let _l1 = buf.ka.len();
    let _l2 = buf.ga.len();
    let _l3 = lb.ga.len();
    let _l4 = buf.kw.len();
    let _l5 = lb.kw.len();
    buf.ka[s] = (ng + 1) as u32;
    buf.eh[ng] = h;
    buf.rq[ng] = lb.rq[lg];
    buf.gd[ng] = lb.gd[lg];
    buf.gc[ng] = lb.gc[lg];
    let gbase = ng * na;
    let lbase = lg * na;
    let ghost a0 = buf.ga@;
    copy_i128(&mut buf.ga, gbase, &lb.ga, lbase, na);
    let ghost k0 = buf.kw@;
    let gs = 2 * (ng * nk);
    let ls = 2 * (lg * nk);
    copy_i64(&mut buf.kw, gs, &lb.kw, ls, 2 * nk);
    proof {
        let b = *buf;
        let mem2 = mem.push(lms);
        let pos2 = pos.push(s as int);
        let ng2 = ng + 1;
        reveal(tab_ok);
        assert forall|s2: int| 0 <= s2 < b.ka@.len() implies (#[trigger] b.ka@[s2] as int) <= ng2 by {
            if s2 != s {
                assert(b.ka@[s2] == b0.ka@[s2]);
            }
        }
        assert forall|g: int| 0 <= g < ng2 implies home(b.eh@[g], tsz as int) <= #[trigger] pos2[g] < b.ka@.len()
            && b.ka@[pos2[g]] as int == g + 1 by {
            if g < ng {
                assert(pos2[g] == pos[g]);
                assert(b.eh@[g] == b0.eh@[g]);
                assert(b0.ka@[pos[g]] as int == g + 1);
                assert(pos[g] != s);
            }
        }
        assert forall|g: int, s2: int| #![trigger pos2[g], b.ka@[s2]] 0 <= g < ng2 && home(b.eh@[g], tsz as int) <= s2 < pos2[g]
            implies b.ka@[s2] != 0 by {
            if s2 != s {
                assert(b.ka@[s2] == b0.ka@[s2]);
                if g < ng {
                    assert(pos2[g] == pos[g]);
                    assert(b.eh@[g] == b0.eh@[g]);
                    assert(pos[g] == pos[g] && b0.ka@[s2] != 0);
                }
            }
        }
        assert(tab_ok(b.ka@, ng2 as int, pos2, b.eh@, tsz as int));
        assert forall|g1: int, g2: int| 0 <= g1 < ng2 && 0 <= g2 < ng2 && g1 != g2 implies #[trigger] b.eh@[g1] != #[trigger] b.eh@[g2] by {
            if g1 < ng { assert(b.eh@[g1] == b0.eh@[g1]); }
            if g2 < ng { assert(b.eh@[g2] == b0.eh@[g2]); }
        }
        reveal(mem_ok);
        assert forall|g: int, r: int| 0 <= g < mem2.len() && 0 <= r < mem2[g].len() implies #[trigger] mem2[g][r] < bnd by {
            if g < ng {
                assert(mem2[g] == mem[g]);
            } else {
                assert(mem2[g] == lms);
            }
        }
        assert forall|g1: int, r1: int, g2: int, r2: int| 0 <= g1 < mem2.len() && 0 <= r1 < mem2[g1].len() && 0 <= g2 < mem2.len()
            && 0 <= r2 < mem2[g2].len() && #[trigger] mem2[g1][r1] == #[trigger] mem2[g2][r2] implies g1 == g2 && r1 == r2 by {
            if g1 < ng { assert(mem2[g1] == mem[g1]); } else { assert(mem2[g1] == lms); }
            if g2 < ng { assert(mem2[g2] == mem[g2]); } else { assert(mem2[g2] == lms); }
            if g1 < ng && g2 < ng {
                assert(mem[g1][r1] == mem[g2][r2]);
            } else if g1 < ng {
                assert(mem[g1][r1] != lms[r2]);
            } else if g2 < ng {
                assert(mem[g2][r2] != lms[r1]);
            } else {
                assert(lms[r1] == lms[r2]);
            }
        }
        assert forall|g: int| 0 <= g < ng2 implies #[trigger] g3_ok(*pl, iv, n, p, sh, mem2[g], b.rq@[g] as int, b.gc@[g] as int,
            b.gd@[g] as int, b.ga@, g * pl.na, b.eh@[g]) by {
            if g < ng {
                assert(mem2[g] == mem[g]);
                assert(b.rq@[g] == b0.rq@[g]);
                assert(b.gc@[g] == b0.gc@[g]);
                assert(b.gd@[g] == b0.gd@[g]);
                assert(b.eh@[g] == b0.eh@[g]);
                assert(g3_ok(*pl, iv, n, p, sh, mem[g], b0.rq@[g] as int, b0.gc@[g] as int, b0.gd@[g] as int, b0.ga@, g * pl.na, b0.eh@[g]));
                assert forall|j: int| 0 <= j < pl.na implies #[trigger] b.ga@[g * pl.na + j] == b0.ga@[g * pl.na + j] by {
                    lemma_cells_disj(g, ng as int, na as int, j);
                    crate::agent::aggregation::general_group_by::lemma_grid(g, j, na as int, cap as int);
                }
                lemma_g3_frame(*pl, iv, n, p, sh, mem[g], b0.rq@[g] as int, b0.gc@[g] as int, b0.gd@[g] as int, b0.ga@, b.ga@,
                    g * pl.na, b0.eh@[g]);
            } else {
                assert(g == ng);
                assert(mem2[g] == lms);
                reveal(g3_ok);
                assert forall|j: int| 0 <= j < pl.na implies #[trigger] b.ga@[g * pl.na + j] == lb.ga@[lg * pl.na + j] by {
                    assert(b.ga@[gbase + j] == lb.ga@[lbase + j]);
                }
            }
        }
        assert forall|g: int, kp: int| 0 <= g < ng2 && 0 <= kp < pl.keys@.len() implies #[trigger] kw_ok(*pl, iv, b.rq@, b.kw@, g, kp) by {
            if g < ng {
                assert(kw_ok(*pl, iv, b0.rq@, b0.kw@, g, kp));
                lemma_kslot_lt(g, kp, ng as int, 0, nk as int);
                let s2 = kslot(g, kp, nk as int);
                assert(b.kw@[s2] == k0[s2]);
                assert(b.kw@[s2 + 1] == k0[s2 + 1]);
                assert(b.rq@[g] == b0.rq@[g]);
            } else {
                assert(kw_ok(*pl, iv, lb.rq@, lb.kw@, lg as int, kp));
                let s2 = kslot(g, kp, nk as int);
                let s3 = kslot(lg as int, kp, nk as int);
                assert(s2 == gs + 2 * kp && s3 == ls + 2 * kp);
                assert(b.kw@[gs + 2 * kp] == lb.kw@[ls + 2 * kp]);
                assert(b.kw@[gs + (2 * kp + 1)] == lb.kw@[ls + (2 * kp + 1)]);
                assert(s2 + 1 == gs + (2 * kp + 1));
                assert(s3 + 1 == ls + (2 * kp + 1));
            }
        }
        assert(hbuf3_ok(b, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int));
        assert(st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem2, pos2, bnd, ng2 as int, b));
    }
}

/// The cells of one group (`ga[gbase .. gbase + na]`, members `ms`) merged with those of a chunk group
/// (`lga[lbase .. lbase + na]`, members `lms`): every accumulator `amerge`d (`false`: an `i128` overflow).
#[verifier::spinoff_prover]
fn cells_merge(pl: &HPlan, ga: &mut Vec<i128>, gbase: usize, lga: &Vec<i128>, lbase: usize, c0: i64, c1: i64,
    Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(ms): Ghost<Seq<int>>, Ghost(lms): Ghost<Seq<int>>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        gbase + pl.na <= old(ga)@.len(),
        lbase + pl.na <= lga@.len(),
        c0 as int == ms.len(),
        c1 as int == lms.len(),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c0 as int, c0 as int, old(ga)@[gbase + j] as int, mvals(*pl, iv, ms, j)),
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c1 as int, c1 as int, lga@[lbase + j] as int, mvals(*pl, iv, lms, j)),
    ensures
        final(ga)@.len() == old(ga)@.len(),
        forall|x: int| 0 <= x < old(ga)@.len() && !(gbase <= x < gbase + pl.na) ==> #[trigger] final(ga)@[x] == old(ga)@[x],
        ok ==> forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], c0 + c1, c0 + c1, final(ga)@[gbase + j] as int, mvals(*pl, iv, ms + lms, j)),
    no_unwind
{
    let ghost a0 = ga@;
    let ghost ms2 = ms + lms;
    let na = pl.na;
    let _gl = ga.len();
    let _ll = lga.len();
    let mut j: usize = 0;
    while j < na
        invariant
            hplan_wf(*pl),
            j <= na,
            na == pl.na,
            ga@.len() == a0.len(),
            a0 == old(ga)@,
            a0.len() <= usize::MAX,
            lga@.len() <= usize::MAX,
            gbase + na <= a0.len(),
            lbase + na <= lga@.len(),
            c0 as int == ms.len(),
            c1 as int == lms.len(),
            ms2 == ms + lms,
            forall|j2: int| 0 <= j2 < pl.na && #[trigger] pl.ops@[j2] != 5 ==>
                cellv(pl.av@[j2], pl.tys@[j2], c0 as int, c0 as int, a0[gbase + j2] as int, mvals(*pl, iv, ms, j2)),
            forall|j2: int| 0 <= j2 < pl.na && #[trigger] pl.ops@[j2] != 5 ==>
                cellv(pl.av@[j2], pl.tys@[j2], c1 as int, c1 as int, lga@[lbase + j2] as int, mvals(*pl, iv, lms, j2)),
            forall|j2: int| 0 <= j2 < j && #[trigger] pl.ops@[j2] != 5 ==>
                cellv(pl.av@[j2], pl.tys@[j2], c0 + c1, c0 + c1, ga@[gbase + j2] as int, mvals(*pl, iv, ms2, j2)),
            forall|x: int| 0 <= x < a0.len() && !(gbase <= x < gbase + j) ==> #[trigger] ga@[x] == a0[x],
        decreases na - j,
    {
        let op = pl.ops[j];
        if op != 5 {
            let s0 = ga[gbase + j];
            let s1 = lga[lbase + j];
            let z = match amerge_exec(op, c0, s0, c1, s1) {
                Some(z) => z,
                None => { return false; },
            };
            let ghost ga1 = ga@;
            ga[gbase + j] = z;
            proof {
                let jj = j as int;
                lemma_mvals_axs(*pl, iv, ms, jj);
                lemma_mvals_axs(*pl, iv, lms, jj);
                lemma_mvals_axs(*pl, iv, ms2, jj);
                lemma_axs_cat(*pl, iv, ms, lms, jj);
                assert(agg_shape(pl.av@[jj], pl.tys@[jj], pl.ops@[jj]));
                assert(s0 == a0[gbase + jj]);
                lemma_cellv_cat(pl.av@[jj], pl.tys@[jj], op, axs(*pl, iv, ms, jj), s0 as int, axs(*pl, iv, lms, jj), s1 as int);
                assert forall|j2: int| 0 <= j2 < j + 1 && #[trigger] pl.ops@[j2] != 5 implies
                    cellv(pl.av@[j2], pl.tys@[j2], c0 + c1, c0 + c1, ga@[gbase + j2] as int, mvals(*pl, iv, ms2, j2)) by {
                    if j2 < j {
                        assert(ga@[gbase + j2] == ga1[gbase + j2]);
                    }
                }
                assert forall|x2: int| 0 <= x2 < a0.len() && !(gbase <= x2 < gbase + j + 1) implies #[trigger] ga@[x2] == a0[x2] by {
                    assert(ga@[x2] == ga1[x2]);
                }
            }
        }
        j = j + 1;
    }
    true
}

#[verifier::spinoff_prover]
proof fn lemma_fm_join(pl: HPlan, iv: Seq<Vec<u32>>, n: int, p: int, sh: u32, cap: int, tsz: int, mem: Seq<Seq<int>>,
    pos: Seq<int>, bnd: int, ng: int, b0: HBuf, b: HBuf, g: int, lms: Seq<int>, lrq: int, lgh: u64)
    requires
        hplan_wf(pl),
        st_ok(pl, iv, n, p, sh, cap, tsz, mem, pos, bnd, ng, b0),
        0 <= g < ng,
        forall|r: int| 0 <= r < lms.len() ==> 0 <= #[trigger] lms[r] < n && tgood(pl, ids_tuple(iv, lms[r]))
            && hhash(pl.keys@, ids_tuple(iv, lms[r])) == lgh
            && hkrow(pl.keys@, ids_tuple(iv, lms[r])) == hkrow(pl.keys@, ids_tuple(iv, lrq)),
        lgh == b0.eh@[g],
        hkrow(pl.keys@, ids_tuple(iv, b0.rq@[g] as int)) == hkrow(pl.keys@, ids_tuple(iv, lrq)),
        lms_new(mem, lms, bnd),
        b.ka@ == b0.ka@, b.eh@ == b0.eh@, b.rq@ == b0.rq@, b.gd@ == b0.gd@, b.kw@ == b0.kw@,
        b.gc@ == b0.gc@.update(g, b.gc@[g]),
        b.gc@[g] as int == mem[g].len() + lms.len(),
        b.ga@.len() == b0.ga@.len(),
        forall|x: int| 0 <= x < b0.ga@.len() && !(g * pl.na <= x < g * pl.na + pl.na) ==> #[trigger] b.ga@[x] == b0.ga@[x],
        forall|j: int| 0 <= j < pl.na && #[trigger] pl.ops@[j] != 5 ==>
            cellv(pl.av@[j], pl.tys@[j], b.gc@[g] as int, b.gc@[g] as int, b.ga@[g * pl.na + j] as int, mvals(pl, iv, mem[g] + lms, j)),
    ensures
        st_ok(pl, iv, n, p, sh, cap, tsz, mem.update(g, mem[g] + lms), pos, bnd, ng, b),
{
    reveal(st_ok);
    let na = pl.na as int;
    let ms = mem[g];
    let ms2 = ms + lms;
    let mem2 = mem.update(g, ms2);
    assert(g3_ok(pl, iv, n, p, sh, ms, b0.rq@[g] as int, b0.gc@[g] as int, b0.gd@[g] as int, b0.ga@, g * pl.na, b0.eh@[g]));
    reveal(mem_ok);
    assert forall|g2: int, r: int| 0 <= g2 < mem2.len() && 0 <= r < mem2[g2].len() implies #[trigger] mem2[g2][r] < bnd by {
        if g2 != g {
            assert(mem2[g2] == mem[g2]);
        } else if r < ms.len() {
            assert(mem2[g2][r] == ms[r]);
        } else {
            assert(mem2[g2][r] == lms[r - ms.len()]);
        }
    }
    assert forall|g1: int, r1: int, g2: int, r2: int| 0 <= g1 < mem2.len() && 0 <= r1 < mem2[g1].len() && 0 <= g2 < mem2.len()
        && 0 <= r2 < mem2[g2].len() && #[trigger] mem2[g1][r1] == #[trigger] mem2[g2][r2] implies g1 == g2 && r1 == r2 by {
        let new1 = g1 == g && r1 >= ms.len();
        let new2 = g2 == g && r2 >= ms.len();
        if !new1 { assert(mem2[g1][r1] == mem[g1][r1]); }
        if !new2 { assert(mem2[g2][r2] == mem[g2][r2]); }
        if new1 { assert(mem2[g1][r1] == lms[r1 - ms.len()]); }
        if new2 { assert(mem2[g2][r2] == lms[r2 - ms.len()]); }
        if !new1 && !new2 {
            assert(mem[g1][r1] == mem[g2][r2]);
        } else if new1 && new2 {
            assert(lms[r1 - ms.len()] == lms[r2 - ms.len()]);
        } else if new1 {
            assert(mem[g2][r2] != lms[r1 - ms.len()]);
        } else {
            assert(mem[g1][r1] != lms[r2 - ms.len()]);
        }
    }
    assert(mem_ok(mem2, bnd));
    assert forall|g2: int| 0 <= g2 < ng implies #[trigger] g3_ok(pl, iv, n, p, sh, mem2[g2], b.rq@[g2] as int, b.gc@[g2] as int,
        b.gd@[g2] as int, b.ga@, g2 * pl.na, b.eh@[g2]) by {
        if g2 != g {
            assert(mem2[g2] == mem[g2]);
            assert(b.gc@[g2] == b0.gc@[g2]);
            assert(g3_ok(pl, iv, n, p, sh, mem[g2], b0.rq@[g2] as int, b0.gc@[g2] as int, b0.gd@[g2] as int, b0.ga@, g2 * pl.na, b0.eh@[g2]));
            assert forall|j3: int| 0 <= j3 < pl.na implies #[trigger] b.ga@[g2 * pl.na + j3] == b0.ga@[g2 * pl.na + j3] by {
                lemma_cells_disj(g2, g, na, j3);
                crate::agent::aggregation::general_group_by::lemma_grid(g2, j3, na, cap);
                assert(b0.ga@.len() == na * cap);
                assert(na * cap == cap * na) by (nonlinear_arith);
            }
            lemma_g3_frame(pl, iv, n, p, sh, mem[g2], b0.rq@[g2] as int, b0.gc@[g2] as int, b0.gd@[g2] as int, b0.ga@, b.ga@,
                g2 * pl.na, b0.eh@[g2]);
        } else {
            assert(mem2[g2] == ms2);
            reveal(g3_ok);
            assert forall|r: int| 0 <= r < ms2.len() implies 0 <= #[trigger] ms2[r] < n && tgood(pl, ids_tuple(iv, ms2[r]))
                && hhash(pl.keys@, ids_tuple(iv, ms2[r])) == b.eh@[g2]
                && hkrow(pl.keys@, ids_tuple(iv, ms2[r])) == hkrow(pl.keys@, ids_tuple(iv, b.rq@[g2] as int)) by {
                if r < ms.len() {
                    assert(ms2[r] == ms[r]);
                } else {
                    assert(ms2[r] == lms[r - ms.len()]);
                }
            }
        }
    }
    assert forall|g2: int, kp: int| 0 <= g2 < ng && 0 <= kp < pl.keys@.len() implies #[trigger] kw_ok(pl, iv, b.rq@, b.kw@, g2, kp) by {
        assert(kw_ok(pl, iv, b0.rq@, b0.kw@, g2, kp));
    }
    assert(hbuf3_ok(b, cap, tsz, pl.na as int, pl.keys@.len() as int));
}

/// Chunk group `lg` joins group `g` of its hash (`false`: another key row, or a count or sum beyond the representation).
#[verifier::spinoff_prover]
fn fm_join(pl: &HPlan, lb: &HBuf, lg: usize, Ghost(lcap): Ghost<int>, Ghost(ltsz): Ghost<int>, g: usize, ng: usize,
    cap: usize, tsz: usize, buf: &mut HBuf, Ghost(iv): Ghost<Seq<Vec<u32>>>, Ghost(n): Ghost<int>, Ghost(p): Ghost<int>,
    Ghost(sh): Ghost<u32>, Ghost(mem): Ghost<Seq<Seq<int>>>, Ghost(pos): Ghost<Seq<int>>, Ghost(bnd): Ghost<int>,
    Ghost(lms): Ghost<Seq<int>>) -> (ok: bool)
    requires
        hplan_wf(*pl),
        !pl.hasx,
        st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *old(buf)),
        lgrp_ok(*pl, iv, n, sh, *lb, lcap, ltsz, lg as int, lms),
        lms_new(mem, lms, bnd),
        g < ng,
        old(buf).eh@[g as int] == lb.eh@[lg as int],
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        ok ==> st_ok(*pl, iv, n, p, sh, cap as int, tsz as int, mem.update(g as int, mem[g as int] + lms), pos, bnd, ng as int,
            *final(buf)),
    no_unwind
{
    let ghost b0 = *buf;
    let na = pl.na;
    let ghost ms = mem[g as int];
    let ghost lrq = lb.rq@[lg as int] as int;
    let _l2 = buf.ga.len();
    let _l3 = lb.ga.len();
    proof {
        reveal(st_ok);
        assert(g3_ok(*pl, iv, n, p, sh, ms, b0.rq@[g as int] as int, b0.gc@[g as int] as int, b0.gd@[g as int] as int, b0.ga@,
            g * pl.na, b0.eh@[g as int]));
        assert(g3_ok(*pl, iv, n, -1, sh, lms, lrq, lb.gc@[lg as int] as int, lb.gd@[lg as int] as int, lb.ga@, lg * pl.na,
            lb.eh@[lg as int]));
        reveal(g3_ok);
        assert(ms[0] == b0.rq@[g as int] as int);
        assert(lms[0] == lrq);
        assert(na * cap == cap * na) by (nonlinear_arith);
        assert(0 <= g * na) by (nonlinear_arith) requires g >= 0, na >= 0;
        assert(g * na + na <= cap * na) by (nonlinear_arith) requires g < cap, na >= 0;
        assert(lg * na + na <= lcap * na) by (nonlinear_arith) requires lg < lcap, na >= 0;
        assert(lcap * na == na * lcap) by (nonlinear_arith);
        assert(0 <= lg * na) by (nonlinear_arith) requires lg >= 0, na >= 0;
    }
    if !kw_same(pl, &buf.kw, g, &lb.kw, lg, Ghost(iv), Ghost(buf.rq@), Ghost(lb.rq@)) {
        return false;
    }
    let c0 = buf.gc[g];
    let c1 = lb.gc[lg];
    if c0 < 0 || c1 < 0 || c0 >= 0x4000_0000 || c1 >= 0x4000_0000 {
        return false;
    }
    let gbase = g * na;
    let lbase = lg * na;
    if !cells_merge(pl, &mut buf.ga, gbase, &lb.ga, lbase, c0, c1, Ghost(iv), Ghost(ms), Ghost(lms)) {
        return false;
    }
    buf.gc[g] = c0 + c1;
    proof {
        lemma_fm_join(*pl, iv, n, p, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, b0, *buf, g as int, lms, lrq,
            lb.eh@[lg as int]);
    }
    true
}

proof fn lemma_fl_grow(mem: Seq<Seq<int>>, g: int, x: Seq<int>, k: int)
    requires 0 <= g < mem.len(), 0 <= k <= mem.len(),
    ensures cat_src(mem.update(g, x), k).len() == cat_src(mem, k).len() + (if g < k { x.len() - mem[g].len() } else { 0int }),
    decreases k,
{
    if k > 0 {
        lemma_fl_grow(mem, g, x, k - 1);
        let m2 = mem.update(g, x);
        assert(cat_src(m2, k) == cat_src(m2, k - 1) + m2[k - 1]);
        assert(cat_src(mem, k) == cat_src(mem, k - 1) + mem[k - 1]);
    }
}

pub open spec fn apart(mem: Seq<Seq<int>>, cm: Seq<Seq<int>>, lg: int) -> bool {
    forall|g: int, r: int, g2: int, r2: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() && lg <= g2 < cm.len()
        && 0 <= r2 < cm[g2].len() ==> #[trigger] mem[g][r] != #[trigger] cm[g2][r2]
}

/// Partition `p`'s groups: every chunk group of the partition merged into the table, chunk after chunk (`false`: a
/// full table, a probe beyond it, a collision, or a count beyond the representation); its tuple count.
#[verifier::spinoff_prover]
fn few_part(pl: &HPlan, chs: &Vec<FChunk>, n: usize, p: usize, sh: u32, cap: usize, tsz: usize, buf: &mut HBuf,
    Ghost(iv): Ghost<Seq<Vec<u32>>>) -> (r: (usize, usize, bool, Ghost<Seq<int>>, Ghost<Seq<int>>))
    requires
        hplan_wf(*pl),
        !pl.hasx,
        n < 0x1_0000_0000,
        fchs_ok(*pl, iv, n as int, sh, chs@),
        p < 0x1000,
        sh < 64,
        cap < 0x1000_0000,
        1 <= tsz,
        tsz + HXTRA <= usize::MAX,
        hbuf3_ok(*old(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
    ensures
        hbuf3_ok(*final(buf), cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
        r.2 ==> r.1 <= n && part_ok(*pl, iv, n as int, p as int, sh, r.1 as int, r.0 as int, r.4@, r.3@, final(buf).rq@,
            final(buf).gc@, final(buf).ga@, final(buf).gd@)
            && forall|g: int, kp: int| 0 <= g < r.0 && 0 <= kp < pl.keys@.len() ==> #[trigger] kw_ok(*pl, iv, final(buf).rq@, final(buf).kw@, g, kp),
    no_unwind
{
    let slen = tsz + HXTRA;
    let _kal = buf.ka.len();
    let mut z: usize = 0;
    while z < slen
        invariant
            z <= slen, slen == tsz + HXTRA, buf.ka@.len() == slen,
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            forall|s: int| 0 <= s < z ==> #[trigger] buf.ka@[s] == 0,
        decreases slen - z,
    {
        buf.ka[z] = 0;
        z = z + 1;
    }
    let ghost mut mem: Seq<Seq<int>> = Seq::empty();
    let ghost mut pos: Seq<int> = Seq::empty();
    let ghost mut bnd: int = 0;
    proof {
        reveal(st_ok);
        reveal(tab_ok);
        reveal(mem_ok);
        assert(st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, 0, *buf));
    }
    let mut ng: usize = 0;
    let mut cnt: usize = 0;
    let nt = chs.len();
    let mut t: usize = 0;
    while t < nt
        invariant
            hplan_wf(*pl),
            !pl.hasx,
            n < 0x1_0000_0000,
            fchs_ok(*pl, iv, n as int, sh, chs@),
            nt == chs@.len(),
            p < 0x1000,
            sh < 64,
            cap < 0x1000_0000,
            1 <= tsz,
            tsz + HXTRA <= usize::MAX,
            t <= nt,
            st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf),
            hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
            cnt == cat_src(mem, ng as int).len(),
            cnt <= n,
            0 <= bnd <= n,
            t < nt ==> bnd <= chs@[t as int].lo,
        decreases nt - t,
    {
        let c = &chs[t];
        let ghost cm = c.mem@;
        proof {
            assert(chs@[t as int].ok && fchunk_ok(*pl, iv, n as int, sh, chs@[t as int]));
            reveal(st_ok);
            reveal(mem_ok);
            reveal(mem_ge);
            // the members so far are below the chunk, so apart from all its groups
            assert forall|g: int, r: int, g2: int, r2: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() && 0 <= g2 < cm.len()
                && 0 <= r2 < cm[g2].len() implies #[trigger] mem[g][r] != #[trigger] cm[g2][r2] by {
                assert(mem[g][r] < bnd);
                assert(c.lo <= cm[g2][r2]);
            }
            assert(apart(mem, cm, 0));
            assert(mem_ok(mem, c.hi as int));
            bnd = c.hi as int;
            assert(st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf));
        }
        let cng = c.ng;
        let _ehl = c.buf.eh.len();
        let _gcl = c.buf.gc.len();
        let ordl = c.ord.len();
        if p + 1 >= c.goff.len() {
            return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
        }
        let sa = c.goff[p];
        let sb = c.goff[p + 1];
        if sb > ordl || sa > sb {
            return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
        }
        let mut nx: usize = 0;
        let mut i: usize = sa;
        while i < sb
            invariant
                hplan_wf(*pl),
                !pl.hasx,
                n < 0x1_0000_0000,
                fchs_ok(*pl, iv, n as int, sh, chs@),
                nt == chs@.len(),
                t < nt,
                *c == chs@[t as int],
                c.ok && fchunk_ok(*pl, iv, n as int, sh, *c),
                cng == c.ng,
                cm == c.mem@,
                p < 0x1000,
                sh < 64,
                cap < 0x1000_0000,
                1 <= tsz,
                tsz + HXTRA <= usize::MAX,
                nx <= cng,
                sa <= i <= sb,
                sb <= ordl,
                ordl == c.ord@.len(),
                st_ok(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf),
                hbuf3_ok(*buf, cap as int, tsz as int, pl.na as int, pl.keys@.len() as int),
                cnt == cat_src(mem, ng as int).len(),
                cnt <= n,
                bnd == c.hi,
                c.hi <= n,
                apart(mem, cm, nx as int),
            decreases sb - i,
        {
            let lg = c.ord[i] as usize;
            if lg < nx || lg >= cng {
                return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
            }
            proof {
                reveal(st_ok);
                assert(cm.len() == cng);
            }
            let ghost lms = cm[lg as int];
            proof {
                reveal(st_ok);
                assert(st_ok(*pl, iv, n as int, -1, sh, c.cap as int, c.tsz as int, cm, c.pos@, c.bnd@, cng as int, c.buf));
                assert(hbuf3_ok(c.buf, c.cap as int, c.tsz as int, pl.na as int, pl.keys@.len() as int));
                assert(lg < c.cap);
            }
            let h = c.buf.eh[lg];
            if (h >> sh) == p as u64 {
                proof {
                    reveal(st_ok);
                    reveal(mem_ok);
                    let cs = c.buf;
                    assert(g3_ok(*pl, iv, n as int, -1, sh, cm[lg as int], cs.rq@[lg as int] as int, cs.gc@[lg as int] as int,
                        cs.gd@[lg as int] as int, cs.ga@, lg * pl.na, cs.eh@[lg as int]));
                    assert(lgrp_ok(*pl, iv, n as int, sh, cs, c.cap as int, c.tsz as int, lg as int, lms));
                    assert forall|r: int| 0 <= r < lms.len() implies #[trigger] lms[r] < bnd by {
                        assert(cm[lg as int][r] < c.bnd@);
                    }
                    assert forall|r1: int, r2: int| 0 <= r1 < lms.len() && 0 <= r2 < lms.len() && r1 != r2 implies
                        #[trigger] lms[r1] != #[trigger] lms[r2] by {
                        if lms[r1] == lms[r2] {
                            assert(cm[lg as int][r1] == cm[lg as int][r2]);
                        }
                    }
                    assert forall|g: int, r: int, r2: int| 0 <= g < mem.len() && 0 <= r < mem[g].len() && 0 <= r2 < lms.len() implies
                        #[trigger] mem[g][r] != #[trigger] lms[r2] by {
                        assert(mem[g][r] != cm[lg as int][r2]);
                    }
                    assert(lms_new(mem, lms, bnd));
                    reveal(g3_ok);
                    assert(c.buf.gc@[lg as int] as int == lms.len());
                    assert(hpart(h, sh) == p as int);
                }
                let lc = c.buf.gc[lg];
                if lc < 0 || lc as u64 > (n - cnt) as u64 {
                    return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
                }
                proof {
                    reveal(st_ok);
                }
                let (s, v, okp) = probe(&buf.ka, &buf.eh, h, tsz, Ghost(ng as int), Ghost(pos));
                if !okp {
                    return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
                }
                if v == 0 {
                    if ng >= cap {
                        return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
                    }
                    fm_new(pl, &c.buf, lg, Ghost(c.cap as int), Ghost(c.tsz as int), h, s, ng, cap, tsz, buf, Ghost(iv),
                        Ghost(n as int), Ghost(p as int), Ghost(sh), Ghost(mem), Ghost(pos), Ghost(bnd), Ghost(lms));
                    proof {
                        lemma_fl_push(mem, lms, ng as int);
                        let m2 = mem.push(lms);
                        assert(cat_src(m2, ng + 1) == cat_src(m2, ng as int) + m2[ng as int]);
                        reveal(mem_ok);
                        assert forall|g: int, r: int, g2: int, r2: int| 0 <= g < m2.len() && 0 <= r < m2[g].len()
                            && lg + 1 <= g2 < cm.len() && 0 <= r2 < cm[g2].len() implies #[trigger] m2[g][r] != #[trigger] cm[g2][r2] by {
                            if g < mem.len() {
                                assert(m2[g] == mem[g]);
                            } else {
                                assert(m2[g] == cm[lg as int]);
                                if cm[lg as int][r] == cm[g2][r2] {
                                    assert(c.mem@[lg as int][r] == c.mem@[g2][r2]);
                                }
                            }
                        }
                        mem = m2;
                        pos = pos.push(s as int);
                    }
                    ng = ng + 1;
                } else {
                    let g = (v - 1) as usize;
                    if !fm_join(pl, &c.buf, lg, Ghost(c.cap as int), Ghost(c.tsz as int), g, ng, cap, tsz, buf, Ghost(iv),
                        Ghost(n as int), Ghost(p as int), Ghost(sh), Ghost(mem), Ghost(pos), Ghost(bnd), Ghost(lms)) {
                        return (0usize, 0usize, false, Ghost(Seq::<int>::empty()), Ghost(Seq::<int>::empty()));
                    }
                    proof {
                        let x = mem[g as int] + lms;
                        lemma_fl_grow(mem, g as int, x, ng as int);
                        let m2 = mem.update(g as int, x);
                        reveal(mem_ok);
                        assert forall|g1: int, r: int, g2: int, r2: int| 0 <= g1 < m2.len() && 0 <= r < m2[g1].len()
                            && lg + 1 <= g2 < cm.len() && 0 <= r2 < cm[g2].len() implies #[trigger] m2[g1][r] != #[trigger] cm[g2][r2] by {
                            if g1 != g || r < mem[g as int].len() {
                                assert(m2[g1][r] == mem[g1][r]);
                            } else {
                                assert(m2[g1][r] == cm[lg as int][r - mem[g as int].len()]);
                                if cm[lg as int][r - mem[g as int].len()] == cm[g2][r2] {
                                    assert(c.mem@[lg as int][r - mem[g as int].len()] == c.mem@[g2][r2]);
                                }
                            }
                        }
                        mem = m2;
                    }
                }
                cnt = cnt + lc as usize;
            } else {
                proof {
                    assert(apart(mem, cm, lg + 1));
                }
            }
            nx = lg + 1;
            i = i + 1;
        }
        proof {
            if t + 1 < nt {
                assert(chs@[t as int].hi <= chs@[t + 1].lo);
            }
        }
        t = t + 1;
    }
    proof {
        lemma_st_part(*pl, iv, n as int, p as int, sh, cap as int, tsz as int, mem, pos, bnd, ng as int, *buf, cnt as int);
        reveal(st_ok);
    }
    (ng, cnt, true, Ghost(gsts(mem, ng as int)), Ghost(cat_src(mem, ng as int)))
}

/// Partition `p`'s groups and its tuple count `m`.
pub struct FPart {
    pub part: HPart,
    pub m: usize,
}

/// One merge task: partition `p`'s groups of every chunk with a worker's buffers.
pub struct FTask2 {
    pub plan: Arc<HPlan>,
    pub ids: Arc<Vec<Vec<u32>>>,
    pub chs: Arc<Vec<FChunk>>,
    pub n: usize,
    pub p: usize,
    pub sh: u32,
    pub cap: usize,
    pub tsz: usize,
    pub buf: HBuf,
}

impl WorkerTask for FTask2 {
    type Output = FPart;

    open spec fn pre(&self) -> bool {
        &&& hplan_wf(*self.plan)
        &&& !self.plan.hasx
        &&& self.n < 0x1_0000_0000
        &&& fchs_ok(*self.plan, (*self.ids)@, self.n as int, self.sh, (*self.chs)@)
        &&& self.p < 0x1000
        &&& self.sh < 64
        &&& self.cap < 0x1000_0000
        &&& 1 <= self.tsz
        &&& self.tsz + HXTRA <= usize::MAX
        &&& hbuf3_ok(self.buf, self.cap as int, self.tsz as int, self.plan.na as int, self.plan.keys@.len() as int)
    }

    open spec fn post(&self, out: FPart) -> bool {
        &&& hbuf3_ok(out.part.buf, self.cap as int, self.tsz as int, self.plan.na as int, self.plan.keys@.len() as int)
        &&& out.part.ok ==> out.m <= self.n && part_ok(*self.plan, (*self.ids)@, self.n as int, self.p as int, self.sh,
                out.m as int, out.part.ng as int, out.part.src@, out.part.gst@, out.part.buf.rq@, out.part.buf.gc@,
                out.part.buf.ga@, out.part.buf.gd@)
            && forall|g: int, kp: int| 0 <= g < out.part.ng && 0 <= kp < self.plan.keys@.len() ==>
                #[trigger] kw_ok(*self.plan, (*self.ids)@, out.part.buf.rq@, out.part.buf.kw@, g, kp)
    }

    fn declared_rows(&self) -> (u64, u64) {
        (self.p as u64, self.p as u64)
    }

    fn run(self) -> (out: FPart) {
        let FTask2 { plan, ids, chs, n, p, sh, cap, tsz, buf } = self;
        let mut buf = buf;
        let pr: &HPlan = &*plan;
        let cr: &Vec<FChunk> = &*chs;
        let (ng, m, ok, gst, src) = few_part(pr, cr, n, p, sh, cap, tsz, &mut buf, Ghost((*ids)@));
        FPart { part: HPart { ng, buf, ok, gst, src }, m }
    }
}

// =========================================================================================== the driver

/// Tuples the few-groups test samples.
pub const FSAMP: usize = 0x1000;

/// Whether the list likely has at most about `FCAP` groups: of `FSAMP` tuples spread evenly over it, the Chao1
/// estimate of the group count from the sampled key-row hashes (`d + f1^2 / (2 f2)`: distinct hashes, hashes seen
/// once, seen twice) is at most `FCAP`; skewed lists (a few big groups among many small ones) estimate high, so the
/// path is not tried where a chunk would overflow its table. A cost rule only: it decides whether the path is tried.
fn few_likely(pl: &HPlan, ids: &Vec<Vec<u32>>, n: usize) -> (r: bool)
    requires hplan_wf(*pl), ids_len_ok(ids@, n as int),
{
    if n < 4 * FSAMP {
        return true;
    }
    let step = n / FSAMP;
    let tsz: usize = 4 * FSAMP;
    let mut tab: Vec<u64> = vec![0u64; tsz];
    let mut used: Vec<bool> = vec![false; tsz];
    let mut cnt: Vec<u32> = vec![0u32; tsz];
    let mut reps: usize = 0;
    let mut i: usize = 0;
    while i < FSAMP
        invariant
            hplan_wf(*pl), ids_len_ok(ids@, n as int), step == n / FSAMP, n >= 4 * FSAMP, i <= FSAMP, reps <= i,
            tab@.len() == tsz, used@.len() == tsz, cnt@.len() == tsz, tsz == 4 * FSAMP,
        decreases FSAMP - i,
    {
        proof {
            assert(i * step <= FSAMP * (n / FSAMP)) by (nonlinear_arith) requires i <= FSAMP, step == n / FSAMP;
            assert(FSAMP * (n / FSAMP) <= n) by (nonlinear_arith) requires n >= 0;
            assert(i * step < n) by (nonlinear_arith) requires i < FSAMP, step == n / FSAMP, n >= 4 * FSAMP, step >= 4;
        }
        let q = i * step;
        let h = match key_hash(&pl.keys, ids, q, Ghost(n as int)) {
            Some(h) => h,
            None => { return false; },
        };
        let mut sl = (h % (tsz as u64)) as usize;
        let mut seen = false;
        let mut k: usize = 0;
        while k < tsz
            invariant sl < tsz, tab@.len() == tsz, used@.len() == tsz, cnt@.len() == tsz, k <= tsz,
            decreases tsz - k,
        {
            if !used[sl] {
                used.set(sl, true);
                tab.set(sl, h);
                cnt.set(sl, 1);
                break;
            }
            if tab[sl] == h {
                seen = true;
                if cnt[sl] < 0xffff {
                    let c1 = cnt[sl] + 1;
                    cnt.set(sl, c1);
                }
                break;
            }
            sl = if sl + 1 < tsz { sl + 1 } else { 0 };
            k = k + 1;
        }
        if seen {
            reps = reps + 1;
        }
        i = i + 1;
    }
    // Chao1: distinct hashes plus f1^2 / (2 f2).
    let mut d: u64 = 0;
    let mut f1: u64 = 0;
    let mut f2: u64 = 0;
    let mut j: usize = 0;
    while j < tsz
        invariant cnt@.len() == tsz, j <= tsz, d <= j, f1 <= j, f2 <= j,
        decreases tsz - j,
    {
        let c = cnt[j];
        if c > 0 { d = d + 1; }
        if c == 1 { f1 = f1 + 1; }
        if c == 2 { f2 = f2 + 1; }
        j = j + 1;
    }
    let f2d: u64 = if f2 == 0 { 2 } else { 2 * f2 };
    assert(tsz == 0x4000);
    assert(f1 <= 0x4000 && d <= 0x4000);
    assert(f1 * f1 <= 0x1000_0000) by (nonlinear_arith) requires f1 <= 0x4000;
    let sq: u64 = f1 * f1;
    let est: u64 = d + sq / f2d;
    reps > 0 && est <= FCAP as u64
}

/// The slots of a table of `cap` groups: a power of two at least twice `cap` (at least `0x400`).
fn tab_size(cap: usize) -> (r: usize)
    requires cap < 0x1000_0000,
    ensures 0x400 <= r <= 0x4000_0000,
{
    let mut tsz: usize = 0x400;
    while tsz < 2 * cap
        invariant 0x400 <= tsz <= 0x4000_0000, cap < 0x1000_0000,
        decreases 0x4000_0000 - tsz,
    {
        tsz = tsz * 2;
    }
    tsz
}

/// Pass 1 of the few-groups path: one chunk task per worker (`None`: a chunk failed, e.g. more groups than its table).
#[verifier::spinoff_prover]
fn few_pass1(pl: &Arc<HPlan>, ids: &Arc<Vec<Vec<u32>>>, n: usize, np: usize, sh: u32, workers: usize,
    dispatch: &mut Dispatch) -> (r: Option<Vec<FChunk>>)
    requires
        hplan_wf(**pl),
        !pl.hasx,
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == pl.nin,
        n < 0x1_0000_0000,
        1 <= np <= 0x1000,
        sh < 64,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(o) ==> fchs_ok(**pl, (**ids)@, n as int, sh, o@) && forall|t: int| 0 <= t < o@.len() ==> (#[trigger] o@[t]).pc@.len() == np,
{
    let pr: &HPlan = &**pl;
    let mut nt: usize = n / HCH;
    if nt > workers {
        nt = workers;
    }
    if nt < 1 {
        nt = 1;
    }
    let cs0: usize = n / nt;
    let cs: usize = if cs0 < n { cs0 + 1 } else { n };
    let ne = pr.ev.len();
    let na = pr.na;
    let nk = pr.keys.len();
    let span = pr.span;
    proof {
        assert(ne <= 0x100);
        assert(na <= 0x100);
        assert(nk < 0x100);
    }
    let mut tasks: Vec<FTask1> = Vec::new();
    let mut lo: usize = 0;
    let mut q: usize = 0;
    while q < nt
        invariant
            1 <= nt <= MAX_WORKERS,
            q <= nt,
            lo <= n,
            tasks@.len() == q,
            *pr == **pl,
            hplan_wf(**pl),
            !pl.hasx,
            ids_len_ok((**ids)@, n as int),
            (**ids)@.len() == pl.nin,
            n < 0x1_0000_0000,
            1 <= np <= 0x1000,
            sh < 64,
            ne == pl.ev@.len(),
            na == pl.na,
            nk == pl.keys@.len(),
            ne <= 0x100, na <= 0x100, nk < 0x100,
            span == pl.span,
            forall|t: int| 0 <= t < q ==> (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == **pl
                && (*tasks@[t].ids)@ == (**ids)@ && tasks@[t].np == np && tasks@[t].sh == sh && tasks@[t].n == n
                && tasks@[t].hi <= lo,
            forall|t1: int, t2: int| 0 <= t1 < t2 < q ==> (#[trigger] tasks@[t1]).hi <= (#[trigger] tasks@[t2]).lo,
        decreases nt - q,
    {
        let hi = if q + 1 == nt || n - lo <= cs { n } else { lo + cs };
        let len = hi - lo;
        let cap = if len < FCAP { len } else { FCAP };
        let tsz = tab_size(cap);
        if !crate::agent::support::checked_arithmetic::mul_fits(na, cap) || !crate::agent::support::checked_arithmetic::mul_fits(2 * nk, cap) {
            return None;
        }
        let rem = len % FSUB;
        proof {
            assert(rem < FSUB);
            assert(ne * rem <= 0x100 * FSUB) by (nonlinear_arith) requires ne <= 0x100, rem < FSUB;
            assert(ne * FSUB <= 0x100 * FSUB) by (nonlinear_arith) requires ne <= 0x100;
        }
        let task = FTask1 {
            plan: pl.clone(), ids: ids.clone(), n, lo, hi, np, sh, cap, tsz,
            stk: padded(span, 0i64), av: padded(ne * FSUB, 0i64), av2: padded(ne * rem, 0i64), hs: padded(FHB, 0u64),
            buf: hbuf3_new(cap, tsz, na, nk), pc: padded(np, 0usize), ord: zv_u32(cap), goff: padded(np + 1, 0usize),
            cur: padded(np, 0usize),
        };
        let ghost t0 = tasks@;
        tasks.push(task);
        proof {
            assert forall|t1: int, t2: int| 0 <= t1 < t2 < q + 1 implies (#[trigger] tasks@[t1]).hi <= (#[trigger] tasks@[t2]).lo by {
                assert(tasks@[t1] == t0[t1]);
                if t2 < q {
                    assert(tasks@[t2] == t0[t2]);
                }
            }
            assert forall|t: int| 0 <= t < q + 1 implies (#[trigger] tasks@[t]).pre() && *tasks@[t].plan == **pl
                && (*tasks@[t].ids)@ == (**ids)@ && tasks@[t].np == np && tasks@[t].sh == sh && tasks@[t].n == n
                && tasks@[t].hi <= hi by {
                if t < q {
                    assert(tasks@[t] == t0[t]);
                }
            }
        }
        lo = hi;
        q = q + 1;
    }
    let ghost ts = tasks@;
    let outs = match fork_join(dispatch, tasks) {
        Ok(o) => o,
        Err(_) => { return None; },
    };
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            t <= outs@.len(),
            outs@.len() == ts.len(),
            forall|x: int| 0 <= x < t ==> (#[trigger] outs@[x]).ok,
        decreases outs@.len() - t,
    {
        if !outs[t].ok {
            return None;
        }
        t = t + 1;
    }
    proof {
        assert forall|x: int| 0 <= x < outs@.len() implies (#[trigger] outs@[x]).ok
            && fchunk_ok(**pl, (**ids)@, n as int, sh, outs@[x]) by {
            assert(ts[x].post(outs@[x]));
            assert(ts[x].pre());
        }
        assert forall|x: int| 0 <= x < outs@.len() implies (#[trigger] outs@[x]).pc@.len() == np by {
            assert(ts[x].post(outs@[x]));
        }
        assert forall|x1: int, x2: int| 0 <= x1 < x2 < outs@.len() implies (#[trigger] outs@[x1]).hi <= (#[trigger] outs@[x2]).lo by {
            assert(ts[x1].post(outs@[x1]));
            assert(ts[x2].post(outs@[x2]));
            assert(ts[x1].hi <= ts[x2].lo);
        }
    }
    Some(outs)
}

/// The largest partition's group count over the chunks (a size hint for the merge buffers).
fn few_cap(outs: &Vec<FChunk>, np: usize, n: usize) -> (r: usize)
    requires
        np < usize::MAX,
        forall|t: int| 0 <= t < outs@.len() ==> (#[trigger] outs@[t]).pc@.len() == np,
    ensures r <= n,
{
    let mut sizes: Vec<usize> = padded(np, 0usize);
    let mut t: usize = 0;
    while t < outs.len()
        invariant
            np < usize::MAX,
            sizes@.len() == np,
            t <= outs@.len(),
            forall|x: int| 0 <= x < outs@.len() ==> (#[trigger] outs@[x]).pc@.len() == np,
            forall|p: int| 0 <= p < np ==> #[trigger] sizes@[p] <= n,
        decreases outs@.len() - t,
    {
        let c = &outs[t];
        let mut p: usize = 0;
        while p < np
            invariant
                p <= np,
                sizes@.len() == np,
                c.pc@.len() == np,
                forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= n,
            decreases np - p,
        {
            let a = sizes[p];
            let b = c.pc[p];
            sizes[p] = if b <= n - a { a + b } else { n };
            p = p + 1;
        }
        t = t + 1;
    }
    let mut cap: usize = 1;
    let mut p: usize = 0;
    while p < np
        invariant p <= np, sizes@.len() == np, forall|p2: int| 0 <= p2 < np ==> #[trigger] sizes@[p2] <= n,
            cap <= n || cap == 1,
        decreases np - p,
    {
        if sizes[p] > cap {
            cap = sizes[p];
        }
        p = p + 1;
    }
    if cap > n { n } else { cap }
}

/// `GROUP BY` without a distinct argument through the chunk tables and their merge, the groups appended partition by
/// partition as `hash_group_by_driver`'s pass 2 appends them (`None`: not this path, the caller runs the general passes).
#[verifier::spinoff_prover]
pub fn hg_few(pl: &Arc<HPlan>, ids: &Arc<Vec<Vec<u32>>>, aggs: &Vec<EAgg>, n: usize, np: usize, sh: u32, workers: usize,
    wk: bool, dispatch: &mut Dispatch) -> (r: Option<HAsm>)
    requires
        hplan_wf(**pl),
        pl.av@ == view_aggs(aggs@),
        ids_len_ok((**ids)@, n as int),
        (**ids)@.len() == pl.nin,
        n < 0x8000_0000,
        1 <= np <= 0x1000,
        sh < 64,
        1 <= workers <= MAX_WORKERS,
    ensures
        r matches Some(h) ==> h.pi@.len() == n
            && asm_ok(**pl, (**ids)@, n as int, sh, h.pi@, h.gst@, h.gp@, h.pos@, h.acols@, h.done@)
            && (wk ==> asm_kc(**pl, (**ids)@, h.pos@, h.kcols@)),
{
    if pl.hasx {
        return None;
    }
    let ghost iv = (**ids)@;
    let pr: &HPlan = &**pl;
    let na = pr.na;
    let nk = pr.keys.len();
    proof {
        assert(*pr == **pl);
        assert(na <= 0x100);
        assert(nk < 0x100);
    }
    if !few_likely(pr, &**ids, n) {
        return None;
    }
    let outs = match few_pass1(pl, ids, n, np, sh, workers, dispatch) {
        Some(o) => o,
        None => { return None; },
    };
    let cap = few_cap(&outs, np, n);
    if !crate::agent::support::checked_arithmetic::mul_fits(na, cap) || !crate::agent::support::checked_arithmetic::mul_fits(2 * nk, cap) || cap >= 0x1000_0000 {
        return None;
    }
    let tsz = tab_size(cap);
    let ca = Arc::new(outs);
    let nw = if np < workers { np } else { workers };
    let mut pool: Vec<HBuf> = Vec::new();
    let mut w: usize = 0;
    while w < nw
        invariant
            w <= nw,
            na * cap <= usize::MAX,
            nk < 0x100,
            (2 * nk) * cap <= usize::MAX,
            0x400 <= tsz <= 0x4000_0000,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
        decreases nw - w,
    {
        let b = hbuf3_new(cap, tsz, na, nk);
        let ghost pool0 = pool@;
        pool.push(b);
        proof {
            assert forall|i: int| 0 <= i < pool@.len() implies hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int) by {
                if i < pool0.len() {
                    assert(pool@[i] == pool0[i]);
                }
            }
        }
        w = w + 1;
    }
    let gres: usize = if n < FCAP { n } else { FCAP };
    let mut pos: Vec<usize> = Vec::with_capacity(gres);
    let mut acols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut j0: usize = 0;
    while j0 < na
        invariant j0 <= na, acols@.len() == j0, forall|j: int| 0 <= j < j0 ==> (#[trigger] acols@[j])@.len() == 0,
        decreases na - j0,
    {
        let ghost ac0 = acols@;
        acols.push(Vec::with_capacity(gres));
        proof {
            assert forall|j: int| 0 <= j < j0 + 1 implies (#[trigger] acols@[j])@.len() == 0 by {
                if j < j0 {
                    assert(acols@[j] == ac0[j]);
                }
            }
        }
        j0 = j0 + 1;
    }
    let mut kcols: Vec<Vec<SVal<'static>>> = Vec::new();
    let mut k0: usize = 0;
    while k0 < nk
        invariant k0 <= nk, kcols@.len() == k0, forall|k: int| 0 <= k < k0 ==> (#[trigger] kcols@[k])@.len() == 0,
        decreases nk - k0,
    {
        let ghost kc0 = kcols@;
        kcols.push(if wk { Vec::with_capacity(gres) } else { Vec::new() });
        proof {
            assert forall|k: int| 0 <= k < k0 + 1 implies (#[trigger] kcols@[k])@.len() == 0 by {
                if k < k0 {
                    assert(kcols@[k] == kc0[k]);
                }
            }
        }
        k0 = k0 + 1;
    }
    let ghost mut pi: Seq<int> = Seq::empty();
    let ghost mut gst: Seq<int> = seq![0int];
    let ghost mut gp: Seq<int> = Seq::empty();
    let ghost mut dfn: spec_fn(int) -> bool = |y: int| false;
    proof {
        reveal(asm_pi);
        reveal(asm_gst);
        reveal(asm_keys);
        reveal(asm_vals);
        assert(asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn));
        reveal(asm_kc);
        assert(asm_kc(**pl, iv, pos@, kcols@));
    }
    let mut tot: usize = 0;
    let mut p0: usize = 0;
    while p0 < np
        invariant
            *pr == **pl,
            hplan_wf(**pl),
            !pl.hasx,
            pl.av@ == view_aggs(aggs@),
            ids_len_ok(iv, n as int),
            (**ids)@ == iv,
            n < 0x8000_0000,
            fchs_ok(**pl, iv, n as int, sh, (*ca)@),
            sh < 64,
            1 <= np <= 0x1000,
            1 <= nw <= MAX_WORKERS,
            na == pl.na,
            cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
            forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
            p0 <= np,
            tot == pi.len(),
            tot <= n,
            forall|y: int| #[trigger] dfn(y) ==> 0 <= y < p0,
            asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
            wk ==> asm_kc(**pl, iv, pos@, kcols@),
            kcols@.len() == nk,
            nk == pl.keys@.len(),
        decreases np - p0,
    {
        let p1 = if np - p0 > nw { p0 + nw } else { np };
        let mut ts: Vec<FTask2> = Vec::new();
        let mut p = p0;
        while p < p1
            invariant
                hplan_wf(**pl),
                !pl.hasx,
                (**ids)@ == iv,
                n < 0x8000_0000,
                fchs_ok(**pl, iv, n as int, sh, (*ca)@),
                sh < 64,
                na == pl.na,
                cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
                p0 <= p <= p1 <= np,
                np <= 0x1000,
                nk == pl.keys@.len(),
                ts@.len() == p - p0,
                forall|i: int| 0 <= i < ts@.len() ==> (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].tsz == tsz,
            decreases p1 - p,
        {
            let ghost pool0 = pool@;
            let buf = match pool.pop() {
                Some(b) => b,
                None => { return None; },
            };
            proof {
                assert(buf == pool0[pool0.len() - 1]);
                assert forall|i: int| 0 <= i < pool@.len() implies hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int) by {
                    assert(pool@[i] == pool0[i]);
                }
            }
            let task = FTask2 { plan: pl.clone(), ids: ids.clone(), chs: ca.clone(), n, p, sh, cap, tsz, buf };
            let ghost ts0 = ts@;
            ts.push(task);
            proof {
                assert forall|i: int| 0 <= i < ts@.len() implies (#[trigger] ts@[i]).pre() && ts@[i].p == p0 + i
                    && *ts@[i].plan == **pl && (*ts@[i].ids)@ == iv && ts@[i].n == n
                    && ts@[i].sh == sh && ts@[i].cap == cap && ts@[i].tsz == tsz by {
                    if i < ts0.len() {
                        assert(ts@[i] == ts0[i]);
                    }
                }
            }
            p = p + 1;
        }
        let ghost tsg = ts@;
        let mut res = match fork_join(dispatch, ts) {
            Ok(o) => o,
            Err(_) => { return None; },
        };
        while res.len() > 0
            invariant
                *pr == **pl,
                hplan_wf(**pl),
                !pl.hasx,
                pl.av@ == view_aggs(aggs@),
                (**ids)@ == iv,
                n < 0x8000_0000,
                na == pl.na,
                cap < 0x1000_0000, 0x400 <= tsz <= 0x4000_0000,
                p0 < p1 <= np,
                forall|i: int| 0 <= i < pool@.len() ==> hbuf3_ok(#[trigger] pool@[i], cap as int, tsz as int, na as int, nk as int),
                tsg.len() == p1 - p0,
                res@.len() <= tsg.len(),
                forall|i: int| 0 <= i < res@.len() ==> tsg[i].post(#[trigger] res@[i]),
                forall|i: int| 0 <= i < tsg.len() ==> (#[trigger] tsg[i]).p == p0 + i
                    && *tsg[i].plan == **pl && (*tsg[i].ids)@ == iv && tsg[i].n == n
                    && tsg[i].sh == sh && tsg[i].cap == cap && tsg[i].tsz == tsz,
                tot == pi.len(),
                tot <= n,
                forall|y: int| #[trigger] dfn(y) ==> (0 <= y < p0 || p0 + res@.len() <= y < p1),
                asm_ok(**pl, iv, n as int, sh, pi, gst, gp, pos@, acols@, dfn),
                wk ==> asm_kc(**pl, iv, pos@, kcols@),
                kcols@.len() == nk,
                nk == pl.keys@.len(),
            decreases res@.len(),
        {
            let ghost res0 = res@;
            let x = match res.pop() {
                Some(x) => x,
                None => { return None; },
            };
            let i = res.len();
            proof {
                assert(x == res0[i as int]);
                assert(tsg[i as int].post(x));
                assert forall|i2: int| 0 <= i2 < res@.len() implies tsg[i2].post(#[trigger] res@[i2]) by {
                    assert(res@[i2] == res0[i2]);
                }
            }
            let FPart { part, m } = x;
            if !part.ok {
                return None;
            }
            let p = p0 + i;
            if m > n - tot {
                return None;
            }
            let ghost d1 = dfn;
            let ghost d2 = |y: int| d1(y) || y == p as int;
            proof {
                assert(tsg[i as int].p == p);
                assert(!d1(p as int));
            }
            let gs = match hg_append(pr, aggs, &part, m, &mut pos, &mut acols, &mut kcols, wk, Ghost(iv), Ghost(n as int), Ghost(p as int),
                Ghost(sh), Ghost(pi), Ghost(gst), Ghost(gp), Ghost(d1), Ghost(d2)) {
                Some(g) => g,
                None => { return None; },
            };
            proof {
                pi = gs@.0;
                gst = gs@.1;
                gp = gs@.2;
                dfn = d2;
            }
            tot = tot + m;
            let ghost pool0 = pool@;
            pool.push(part.buf);
            proof {
                assert forall|i2: int| 0 <= i2 < pool@.len() implies hbuf3_ok(#[trigger] pool@[i2], cap as int, tsz as int, na as int, nk as int) by {
                    if i2 < pool0.len() {
                        assert(pool@[i2] == pool0[i2]);
                    }
                }
            }
        }
        p0 = p1;
    }
    if tot != n {
        return None;
    }
    Some(HAsm { pos, acols, kcols, pi: Ghost(pi), gst: Ghost(gst), gp: Ghost(gp), done: Ghost(dfn) })
}

} // verus!
