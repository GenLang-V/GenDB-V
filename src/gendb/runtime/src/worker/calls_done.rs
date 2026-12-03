//! A timed cell's host lease held around the calls of one child only (lock protocol of timed cells,
//! `gendb_synthesis::query::host_locks`).
//!
//! The parent ([`super::spawn_leased`]) takes the caller's [`CallsLease`] right before it starts the child, and passes the
//! child the write end of a pipe as its standard input (descriptor 0, named in [`CALLS_DONE_FD_ENV`]; the one descriptor
//! a child started without a `pre_exec` closure, so without a `fork` of the controller, can be given). The child
//! writes one byte there when its last call has returned ([`signal_calls_done`]: before it turns its answers into text
//! and writes its result file), or when its watchdog stops a call. The parent then drops the lease, and reads the result
//! file and compares the answers without it. A child that ends without writing (a refusal, a crash) closes the pipe,
//! which ends the wait too.
//!
//! So the lease covers the child's start (an `exec`, the library's `dlopen`, one `mmap` per part file: no data is read
//! before the first call) and its calls, never the child's answer text, its result file, the parent's reading of that
//! file or the answer comparison, which can take far longer than the calls when the answers are large (a child can run
//! many times as long as its calls).

use std::cell::RefCell;
use std::fs::File;
use std::io::Read;
use std::os::fd::{FromRawFd, OwnedFd};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};

/// The environment variable that names the write end of the calls-done pipe in a leased child.
pub const CALLS_DONE_FD_ENV: &str = "GENDB_CALLS_DONE_FD";

/// A host lease that a parent holds around the calls of one child (module documentation): taken right before the child
/// starts, released when the child reports that its calls have ended.
pub trait CallsLease {
    /// Take the lease (it may wait for the host); it is held until [`CallsLease::release`]. An `Err` names why it could
    /// not be taken; no child is started then.
    fn take(&self) -> Result<(), String>;

    /// Release the lease taken last (nothing when none is held).
    fn release(&self);
}

/// The [`CallsLease`] of a function that takes a lease (`|| window.cell()`): the lease it returns is held until released.
pub struct LeaseFrom<'f, F, L> {
    take: &'f F,
    held: RefCell<Option<L>>,
}

impl<'f, F: Fn() -> Result<L, String>, L> LeaseFrom<'f, F, L> {
    pub fn new(take: &'f F) -> Self {
        LeaseFrom { take, held: RefCell::new(None) }
    }
}

impl<F: Fn() -> Result<L, String>, L> CallsLease for LeaseFrom<'_, F, L> {
    fn take(&self) -> Result<(), String> {
        let lease = (self.take)()?;
        *self.held.borrow_mut() = Some(lease);
        Ok(())
    }

    fn release(&self) {
        drop(self.held.borrow_mut().take());
    }
}

/// A lease taken with [`CallsLease::take`], released when dropped (also on an early return or a panic).
pub struct TakenLease<'l>(&'l dyn CallsLease);

impl<'l> TakenLease<'l> {
    /// Take `lease` now.
    pub fn take(lease: &'l dyn CallsLease) -> Result<Self, String> {
        lease.take()?;
        Ok(TakenLease(lease))
    }
}

impl Drop for TakenLease<'_> {
    fn drop(&mut self) {
        self.0.release();
    }
}

/// Child side: report once that this child's calls have ended (module documentation). A no-op in a child without the
/// variable, or when the descriptor it names is not a pipe.
pub(super) fn signal_calls_done() {
    static SIGNALLED: AtomicBool = AtomicBool::new(false);
    if SIGNALLED.swap(true, Ordering::SeqCst) {
        return;
    }
    let Some(fd) = std::env::var(CALLS_DONE_FD_ENV).ok().and_then(|value| value.parse::<libc::c_int>().ok()) else { return };
    // SAFETY: fstat writes into the zeroed struct it is given; an invalid descriptor only makes it fail.
    let mut stat: libc::stat = unsafe { std::mem::zeroed() };
    if unsafe { libc::fstat(fd, &mut stat) } != 0 || stat.st_mode & libc::S_IFMT != libc::S_IFIFO {
        return;
    }
    // SAFETY: `fd` is the pipe's write end that the parent passed (checked a FIFO above); one byte is written, then the
    // descriptor is closed. Nothing else in this process uses it.
    unsafe {
        libc::write(fd, b"d".as_ptr().cast(), 1);
        libc::close(fd);
    }
}

/// Parent side: the pipe of one leased child (module documentation).
pub(super) struct CallsDonePipe {
    read: File,
    /// The write end until it is given to the child's command ([`CallsDonePipe::pass_to`]).
    write: Option<OwnedFd>,
}

impl CallsDonePipe {
    /// A new pipe; both ends close on `exec` in this process (so no other child of this process inherits them).
    pub(super) fn new() -> std::io::Result<Self> {
        let mut fds = [0 as libc::c_int; 2];
        // SAFETY: pipe2 writes two new descriptors into `fds`.
        if unsafe { libc::pipe2(fds.as_mut_ptr(), libc::O_CLOEXEC) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        // SAFETY: both descriptors are new and owned by this value only.
        Ok(Self { read: unsafe { File::from_raw_fd(fds[0]) }, write: Some(unsafe { OwnedFd::from_raw_fd(fds[1]) }) })
    }

    /// Give `command`'s process (and what it executes: the guard, `timeout`, then the worker) the write end as its
    /// standard input, named by [`CALLS_DONE_FD_ENV`] (module documentation). The command holds this process's copy
    /// until it is dropped: drop it once the child started, before [`CallsDonePipe::wait`].
    pub(super) fn pass_to(&mut self, command: &mut Command) {
        if let Some(write) = self.write.take() {
            command.env(CALLS_DONE_FD_ENV, "0").stdin(std::process::Stdio::from(write));
        }
    }

    /// After the child started (and its command was dropped): wait until the child reports its calls done, or every
    /// process that holds the write end has ended (the child and `timeout` closed it).
    pub(super) fn wait(self) {
        let CallsDonePipe { mut read, write } = self;
        drop(write);
        let mut byte = [0u8; 1];
        loop {
            match read.read(&mut byte) {
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                _ => return,
            }
        }
    }
}
