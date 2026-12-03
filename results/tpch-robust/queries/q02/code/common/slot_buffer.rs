//! An append-only buffer of one worker task with a logical capacity: at most `capacity` values are pushed (a scan
//! that runs out of room reports it). The values live in a `Vec` that the thread that fills it allocates small and
//! that grows as values are pushed, so a buffer touches only the memory its values take, whatever the capacity.
//!
//! Layout: `slots` holds the pushed values in push order (the view); `cap` is the capacity.
use vstd::prelude::*;

verus! {

/// Slots allocated up front by a buffer (it grows beyond them as values are pushed).
pub const FIRST_SLOTS: usize = 0x1000;

/// The capacity of a lane's buffer for a guess of `n` values in a lane of `rows` rows: room for every row, so the
/// lane is never rescanned (the buffer's memory follows the values pushed, not the capacity).
pub fn zeroed_cap(n: usize, rows: usize) -> (c: usize)
    ensures c >= n, c >= rows,
{
    if n > rows { n } else { rows }
}

/// Append-only buffer of one worker task.
pub struct SlotBuffer<T> {
    slots: Vec<T>,
    cap: usize,
}

impl<T: Copy> SlotBuffer<T> {
    /// The pushed values, in push order.
    pub closed spec fn view(&self) -> Seq<T> {
        self.slots@
    }

    /// The number of values the buffer takes.
    pub closed spec fn capacity(&self) -> nat {
        self.cap as nat
    }

    /// Representation invariant: the pushed values fit in the capacity.
    pub closed spec fn wf(&self) -> bool {
        self.slots@.len() <= self.cap
    }

    /// An empty buffer of `capacity` values (allocates its first slots; called by the thread that fills it).
    pub fn new(capacity: usize, fill: T) -> (b: Self)
        ensures b.wf(), b.view() == Seq::<T>::empty(), b.capacity() == capacity,
    {
        let first = if capacity < FIRST_SLOTS { capacity } else { FIRST_SLOTS };
        let slots: Vec<T> = Vec::with_capacity(first);
        SlotBuffer { slots, cap: capacity }
    }

    /// The number of pushed values.
    pub fn len(&self) -> (n: usize)
        requires self.wf(),
        ensures n == self.view().len(),
        no_unwind
    {
        self.slots.len()
    }

    /// The number of pushed values, without the invariant (a size hint).
    pub fn used(&self) -> usize {
        self.slots.len()
    }

    /// Whether another value fits.
    pub fn has_room(&self) -> (r: bool)
        requires self.wf(),
        ensures r == (self.view().len() < self.capacity()),
        no_unwind
    {
        self.slots.len() < self.cap
    }

    /// Append `x` (requires room; the vector grows when its slots are used up).
    pub fn push(&mut self, x: T)
        requires old(self).wf(), old(self).view().len() < old(self).capacity(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().push(x),
            final(self).capacity() == old(self).capacity(),
    {
        self.slots.push(x);
    }

    /// The pushed values as a vector (calling thread).
    pub fn into_vec(self) -> (v: Vec<T>)
        requires self.wf(),
        ensures v@ == self.view(),
    {
        self.slots
    }
}

} // verus!
