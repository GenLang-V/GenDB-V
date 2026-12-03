//! Appending a slice to a vector in one copy (`Vec::extend_from_slice`), for the integer element types the query
//! moves in bulk: the appended elements are the slice's (a copy of an integer is the integer).
use vstd::prelude::*;

verus! {

/// `dst` followed by `src`.
pub fn append_i64(dst: &mut Vec<i64>, src: &[i64])
    ensures final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    dst.extend_from_slice(src);
    proof {
        assert forall|i: int| d0.len() <= i < dst@.len() implies #[trigger] dst@[i] == src@[i - d0.len()] by {
            assert(vstd::pervasive::cloned(src@[i - d0.len()], dst@[i]));
        }
        assert(dst@ =~= d0 + src@);
    }
}

/// `dst` followed by `src`.
pub fn append_usize(dst: &mut Vec<usize>, src: &[usize])
    ensures final(dst)@ == old(dst)@ + src@,
{
    let ghost d0 = dst@;
    dst.extend_from_slice(src);
    proof {
        assert forall|i: int| d0.len() <= i < dst@.len() implies #[trigger] dst@[i] == src@[i - d0.len()] by {
            assert(vstd::pervasive::cloned(src@[i - d0.len()], dst@[i]));
        }
        assert(dst@ =~= d0 + src@);
    }
}

} // verus!
