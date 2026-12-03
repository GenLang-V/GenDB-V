//! The pass-2 ordering of `partitioned_hash_group_by`: LSD radix passes over 11-bit digits of a 64-bit key read through the values
//! being ordered (`key[va[y]]`), with `radix_sort_pass::radix_pass` on the 32-bit window of each digit. Only the
//! rearrangement is proved (the values stay distinct and below their count); the order reached is checked by the
//! caller.
use vstd::prelude::*;
use crate::agent::aggregation::dense::radix_sort_pass::{radix_pass, inj_below, lemma_rearr_inj};
use crate::agent::support::radix_digits::RADIX;

verus! {

/// The values `va[0 .. m]` reordered by `key[va[y]]` over its low `nbits` bits (`false`: a pass that failed, which
/// cannot happen). The values stay distinct and below `m`.
pub fn sort_by(key: &Vec<u64>, m: usize, nbits: u32, ka: &mut Vec<u32>, kb: &mut Vec<u32>, va: &mut Vec<u32>,
    vb: &mut Vec<u32>, cnt: &mut Vec<usize>, cur: &mut Vec<usize>) -> (ok: bool)
    requires
        m <= key@.len(),
        nbits <= 64,
        m <= old(ka)@.len(),
        m <= old(kb)@.len(),
        m <= old(vb)@.len(),
        inj_below(old(va)@, m as int),
        old(cnt)@.len() == RADIX + 1,
        old(cur)@.len() == RADIX,
    ensures
        ok ==> inj_below(final(va)@, m as int),
        final(ka)@.len() == old(ka)@.len(),
        final(cnt)@.len() == RADIX + 1,
        final(cur)@.len() == RADIX,
        old(va)@.len() == old(vb)@.len() ==> final(va)@.len() == old(va)@.len() && final(vb)@.len() == old(va)@.len(),
        old(kb)@.len() == old(ka)@.len() ==> final(kb)@.len() == old(ka)@.len(),
    no_unwind
{
    let ghost (kl, vl, kbl, vbl) = (ka@.len(), va@.len(), kb@.len(), vb@.len());
    let mut sh: u32 = 0;
    while sh < nbits
        invariant
            m <= key@.len(),
            m <= ka@.len(),
            m <= kb@.len(),
            m <= vb@.len(),
            m <= va@.len(),
            ka@.len() == kl,
            kb@.len() == kbl,
            (va@.len() == vl && vb@.len() == vbl) || (va@.len() == vbl && vb@.len() == vl),
            vl == vbl ==> va@.len() == vl && vb@.len() == vl,
            inj_below(va@, m as int),
            cnt@.len() == RADIX + 1,
            cur@.len() == RADIX,
            nbits <= 64,
            kl == old(ka)@.len(),
            kbl == old(kb)@.len(),
            vl == old(va)@.len(),
            vbl == old(vb)@.len(),
        decreases nbits - sh,
    {
        let mut y: usize = 0;
        while y < m
            invariant
                m <= key@.len(),
                m <= ka@.len(),
                m <= kb@.len(),
                m <= vb@.len(),
                m <= va@.len(),
                ka@.len() == kl,
                kb@.len() == kbl,
                (va@.len() == vl && vb@.len() == vbl) || (va@.len() == vbl && vb@.len() == vl),
                vl == vbl ==> va@.len() == vl && vb@.len() == vl,
                inj_below(va@, m as int),
                cnt@.len() == RADIX + 1,
                cur@.len() == RADIX,
                sh < nbits,
                nbits <= 64,
                y <= m,
            decreases m - y,
        {
            let x = va[y] as usize;
            let k = key[x];
            let w = (k >> sh) & 0xffff_ffffu64;
            proof {
                assert(((k >> sh) & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
            }
            ka[y] = w as u32;
            y = y + 1;
        }
        let (ok, so) = radix_pass(ka, va, kb, vb, cnt, cur, m, 0);
        if !ok {
            return false;
        }
        proof {
            lemma_rearr_inj(va@, vb@, so@, m as int);
        }
        core::mem::swap(va, vb);
        if sh + 11 >= nbits {
            sh = nbits;
        } else {
            sh = sh + 11;
        }
    }
    true
}

} // verus!
