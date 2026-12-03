//! Where the calling thread of a worker child runs its 1-worker calls: on the CPUs of the NUMA node that holds most of
//! the stored pages the query reads. Performance only: nothing here changes which calls run, their inputs, their order
//! or their answers, and no call runs while the binding changes (it changes only between calls).
//!
//! Why: a query reads its stored parts through read-only shared file mappings, so its data are page-cache pages, each
//! on the node where it was first read into the cache (by whichever process read the file first). Linux does not move
//! them toward a reader (automatic NUMA balancing skips read-only file mappings). The calling thread runs a 1-worker
//! call and the serial parts of every call; the OS places it when the child starts and it stays there, on the data's
//! node or on another one, child by child, so the same 1-worker call is slower when its calling thread reads most of
//! its pages from the other node. A baseline's single thread reads buffers it filled itself, which Linux allocates on
//! that thread's node.
//!
//! What ([`CallingThread`]): the node is chosen in two steps, each sampling the stored parts (at most [`MAX_SAMPLES`]
//! page addresses spread evenly over all their bytes) and asking each sampled page's node with `move_pages` without
//! moving anything:
//! - before the first call, when it has 1 worker ([`Probe::Resident`]), over a second, temporary mapping of the same
//!   parts (unmapped after, so the calls' own mappings stay untouched): the sampled pages that are in the page cache
//!   (`mincore`), each read once (one byte, a minor fault that maps it) so that its node can be asked: where the stored
//!   data lie, whether the query reads them or not;
//! - after the first 1-worker call ([`Probe::Touched`]), over the calls' mappings: the sampled pages present in the
//!   child's page tables, i.e. those the calls so far touched: where the query's data lie.
//!
//! Each step binds the calling thread to every CPU of the node holding the most of its counted pages, among the CPUs
//! the child was allowed when it started (ties: the lower node number), and moves the pages of the process's heap
//! (`[heap]`: the calling thread's allocator arena, which keeps what a call freed for the next) that lie on another
//! node to that node. Binding before the first call matters: when the first call ran on the other node, the first hot
//! call after moving the thread is slower than the next ones, even with the heap moved (a likely cause: the memory's
//! coherence directory still sends the reads of lines the other socket had read to that socket). The second step
//! corrects the first where the query's columns lie elsewhere than the stored data as a whole. Nothing is bound, and
//! the step says why, on a host or allowed CPU set with one node, when no sampled page counts, when the system's
//! topology or the pages' nodes cannot be read, or when the system refuses the binding; the thread then stays where it
//! is.
//!
//! Before each call ([`CallingThread::for_call`]) the binding follows the call's worker count: a 1-worker call runs on
//! the chosen node; a call with more workers runs with every CPU the child was allowed. There the pool threads do the
//! work and the calling thread mostly waits for them (a few milliseconds of its CPU per call), so its node has no
//! effect of its own on those calls and they are not bound.
//!
//! Only a query library on the pool runtime is bound: its tasks run on pool threads that bind themselves to their own
//! cores, from a placement it reads when the host prepares it, before the first step
//! ([`crate::abi::StorageQueryLibrary::prepare_pool`], `verus/rt/pool.rs`). A library that starts fresh threads for its
//! tasks (query entries v4 and v5, engines) would start them inside the calling thread's binding, on one node: it is
//! never bound.

use super::protocol::{CallingThreadPlacement, NodePages, PlacementStep};
use crate::parallel_runtime::placement::{allowed_cpus, bind_current_thread, node_lists};
use std::collections::BTreeMap;
use std::time::Instant;

/// `MPOL_MF_MOVE` of `move_pages` (Linux UAPI, `linux/mempolicy.h`): move pages mapped by this process only.
const MPOL_MF_MOVE: libc::c_int = 1 << 1;

/// The most heap pages asked or moved by one `move_pages` call.
const HEAP_CHUNK_PAGES: usize = 65_536;

/// The most page addresses sampled over a child's stored parts in one step (one `move_pages` query of 64 Ki entries;
/// before the first call also one `mincore` and at most one minor fault per sampled page: tens of milliseconds).
pub const MAX_SAMPLES: usize = 65_536;

/// One mapped stored part: the address of its first byte (page aligned: a whole-file mapping) and its length in bytes.
/// The mapping is readable, its file is not changed, and it stays mapped while a step reads it (the calls' mappings
/// until the process exits; the temporary ones until the step before the first call has returned).
#[derive(Clone, Copy, Debug)]
pub struct MappedRegion {
    pub start: usize,
    pub bytes: usize,
}

/// Which sampled pages a step counts (module documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {
    /// Before the first call: the sampled pages in the page cache, each read once.
    Resident,
    /// After the first call: the sampled pages present in this child's page tables.
    Touched,
}

/// The calling thread's placement: the CPUs it may use and the nodes, read once before any binding, its steps, the
/// node's CPUs the last step chose, and whether the thread is bound to them now.
pub(super) struct CallingThread {
    allowed: Vec<usize>,
    nodes: Vec<(usize, Vec<usize>)>,
    page: usize,
    record: CallingThreadPlacement,
    chosen: Option<Vec<usize>>,
    bound: bool,
}

impl CallingThread {
    /// Read the CPUs the calling thread may use (before any binding), the NUMA nodes and the page size. `Err` with the
    /// record of why nothing will be bound when one cannot be read.
    pub(super) fn of_system() -> Result<Self, CallingThreadPlacement> {
        let not_read = |why: &str| CallingThreadPlacement { not_bound: Some(why.to_string()), ..Default::default() };
        let allowed = allowed_cpus().ok_or_else(|| not_read("the CPUs this thread may use cannot be read"))?;
        let nodes = node_lists().ok_or_else(|| not_read("the NUMA nodes' CPU lists cannot be read"))?;
        let page = page_bytes().ok_or_else(|| not_read("the page size cannot be read"))?;
        let record = CallingThreadPlacement { allowed_cpus: cpu_list_text(&allowed), ..Default::default() };
        Ok(Self { allowed, nodes, page, record, chosen: None, bound: false })
    }

    /// One step over the stored parts mapped at `regions` (module documentation): sample, choose, bind, move the heap;
    /// recorded. Called only before a 1-worker call or right after one.
    pub(super) fn place(&mut self, probe: Probe, regions: &[MappedRegion]) {
        let started = Instant::now();
        let mut step = PlacementStep { probe: probe.name().to_string(), ..Default::default() };
        let decision = (|| {
            let addresses = sample_addresses(regions, self.page);
            step.sampled = addresses.len() as u64;
            let counted = match probe {
                Probe::Resident => read_resident(&addresses, self.page),
                Probe::Touched => addresses,
            };
            let present = present_pages_by_node(&counted).ok_or("move_pages refused the query")?;
            step.pages_by_node = present.iter().map(|(&node, &pages)| NodePages { node: node as u32, pages }).collect();
            let (node, cpus) = choose_node(&present, &self.nodes, &self.allowed)?;
            if !bind_current_thread(&cpus) {
                return Err("the system refused the binding");
            }
            step.bound_node = Some(node as u32);
            step.bound_cpus = Some(cpu_list_text(&cpus));
            step.heap_pages_moved = move_heap_to(node, self.page);
            (self.chosen, self.bound) = (Some(cpus), true);
            Ok(())
        })();
        if let Err(why) = decision {
            step.not_bound = Some(why.to_string());
        }
        step.took_ns = started.elapsed().as_nanos() as u64;
        self.record.steps.push(step);
    }

    /// Before a call with `workers` workers: a 1-worker call on the chosen node (if a step chose one), any other call
    /// with every CPU the child was allowed (module documentation). Nothing changes when the thread is already so; a
    /// refused binding leaves it as it was and is counted.
    pub(super) fn for_call(&mut self, workers: usize) {
        let target = match (workers == 1, &self.chosen) {
            (true, Some(cpus)) if !self.bound => Some((cpus.clone(), true)),
            (false, _) if self.bound => Some((self.allowed.clone(), false)),
            _ => None,
        };
        if let Some((cpus, bound)) = target {
            if bind_current_thread(&cpus) {
                self.bound = bound;
                self.record.changes_between_calls += 1;
            } else {
                self.record.refused_between_calls += 1;
            }
        }
    }

    pub(super) fn record(self) -> CallingThreadPlacement {
        self.record
    }
}

impl Probe {
    fn name(self) -> &'static str {
        match self {
            Probe::Resident => "resident stored pages before the first call",
            Probe::Touched => "stored pages touched by the first call",
        }
    }
}

/// Of `addresses` (page starts inside readable mappings that stay mapped during this call), those whose page is in the
/// page cache (`mincore`), each read once so that it is present in this process's page tables (a minor fault; nothing
/// is read from disk).
fn read_resident(addresses: &[usize], page: usize) -> Vec<usize> {
    let mut resident = Vec::with_capacity(addresses.len());
    for &address in addresses {
        let mut in_cache = 0u8;
        // SAFETY: `address` is a page start inside a mapping that stays mapped during this call; `in_cache` is a live
        // byte, and one page needs exactly one byte of the vector.
        let code = unsafe { libc::mincore(address as *mut libc::c_void, page, &mut in_cache) };
        if code == 0 && in_cache & 1 == 1 {
            // SAFETY: the same page start: inside a readable mapping that stays mapped during this call.
            unsafe { std::ptr::read_volatile(address as *const u8) };
            resident.push(address);
        }
    }
    resident
}

/// The node to bind to and its allowed CPUs: among the nodes with an allowed CPU (at least two), the one holding the
/// most present pages (ties: the lower node number); an error when one node is usable or no page is present on one.
fn choose_node(present: &BTreeMap<usize, u64>, nodes: &[(usize, Vec<usize>)], allowed: &[usize]) -> Result<(usize, Vec<usize>), &'static str> {
    let usable: Vec<(usize, Vec<usize>)> = nodes
        .iter()
        .map(|(node, cpus)| (*node, cpus.iter().copied().filter(|cpu| allowed.contains(cpu)).collect::<Vec<usize>>()))
        .filter(|(_, cpus)| !cpus.is_empty())
        .collect();
    if usable.len() < 2 {
        return Err("the allowed CPUs lie on one NUMA node");
    }
    let pages = |node: usize| present.get(&node).copied().unwrap_or(0);
    let (node, cpus) = usable
        .into_iter()
        .max_by_key(|(node, _)| (pages(*node), std::cmp::Reverse(*node)))
        .expect("at least two usable nodes");
    if pages(node) == 0 {
        return Err("no sampled stored page is present on a node with an allowed CPU");
    }
    Ok((node, cpus))
}

/// Page addresses spread evenly over the bytes of `regions` taken one after another: every `stride` bytes, the stride
/// the smallest multiple of the page size that gives at most [`MAX_SAMPLES`] addresses; each rounded down to its page.
fn sample_addresses(regions: &[MappedRegion], page: usize) -> Vec<usize> {
    let total: usize = regions.iter().map(|region| region.bytes).sum();
    if total == 0 {
        return vec![];
    }
    let stride = total.div_ceil(MAX_SAMPLES).div_ceil(page).max(1) * page;
    let mut addresses = Vec::with_capacity(total.div_ceil(stride));
    let mut region_start = 0usize; // the region's first byte on the axis of all regions' bytes
    let mut next = 0usize; // the next sampled position on that axis
    for region in regions {
        while next < region_start + region.bytes {
            addresses.push((region.start + (next - region_start)) & !(page - 1));
            next += stride;
        }
        region_start += region.bytes;
    }
    addresses
}

/// For the pages at `addresses` (in this process), the count of present pages per node; `None` when `move_pages`
/// refuses the query. A page that is not present (not touched by this process) or not mapped is not counted.
fn present_pages_by_node(addresses: &[usize]) -> Option<BTreeMap<usize, u64>> {
    let mut status = vec![0i32; addresses.len()];
    if page_nodes(addresses, None, &mut status) < 0 {
        return None;
    }
    let mut by_node = BTreeMap::new();
    for &node in status.iter().filter(|&&node| node >= 0) {
        *by_node.entry(node as usize).or_insert(0u64) += 1;
    }
    Some(by_node)
}

/// Move the pages of this process's heap (`[heap]` of `/proc/self/maps`) that are present on another node than `node`
/// to `node` (a page also mapped by another process stays). The count of pages moved; `None` when there is no heap,
/// the maps cannot be read, or the system refuses a query.
fn move_heap_to(node: usize, page: usize) -> Option<u64> {
    let maps = std::fs::read_to_string("/proc/self/maps").ok()?;
    let range = maps.lines().find(|line| line.ends_with("[heap]"))?.split_whitespace().next()?;
    let (start, end) = range.split_once('-')?;
    move_present_pages_to(usize::from_str_radix(start, 16).ok()?, usize::from_str_radix(end, 16).ok()?, node, page)
}

/// Move the pages of `start..end` (page aligned, mapped in this process) that are present on another node than `node`
/// to `node`, in chunks of [`HEAP_CHUNK_PAGES`]; the count moved; `None` when the system refuses a query.
fn move_present_pages_to(start: usize, end: usize, node: usize, page: usize) -> Option<u64> {
    let mut moved = 0u64;
    let pages: Vec<usize> = (start..end).step_by(page).collect();
    for chunk in pages.chunks(HEAP_CHUNK_PAGES) {
        let mut status = vec![0i32; chunk.len()];
        if page_nodes(chunk, None, &mut status) < 0 {
            return None;
        }
        let elsewhere: Vec<usize> = chunk.iter().zip(&status).filter(|&(_, &n)| n >= 0 && n as usize != node).map(|(&a, _)| a).collect();
        if elsewhere.is_empty() {
            continue;
        }
        let targets = vec![node as libc::c_int; elsewhere.len()];
        let mut after = vec![0i32; elsewhere.len()];
        if page_nodes(&elsewhere, Some(&targets), &mut after) < 0 {
            return None;
        }
        moved += after.iter().filter(|&&n| n >= 0 && n as usize == node).count() as u64;
    }
    Some(moved)
}

/// `move_pages` for this process over `addresses`: with `targets`, move each present page to its target node
/// (`MPOL_MF_MOVE`), else only ask; `status` gets each page's node or a negative error. The system call's result.
fn page_nodes(addresses: &[usize], targets: Option<&[libc::c_int]>, status: &mut [libc::c_int]) -> libc::c_long {
    assert!(status.len() == addresses.len() && targets.is_none_or(|t| t.len() == addresses.len()));
    if addresses.is_empty() {
        return 0;
    }
    // SAFETY: pid 0 names this process; `addresses`, `targets` (when given) and `status` are live arrays of
    // `addresses.len()` entries (asserted); the kernel reads the first two and writes the third. Without targets
    // nothing moves; with them only pages mapped by this process alone move, and their contents are unchanged.
    unsafe {
        libc::syscall(
            libc::SYS_move_pages,
            0 as libc::c_long,
            addresses.len() as libc::c_ulong,
            addresses.as_ptr(),
            targets.map_or(std::ptr::null(), <[libc::c_int]>::as_ptr),
            status.as_mut_ptr(),
            if targets.is_some() { MPOL_MF_MOVE as libc::c_long } else { 0 },
        )
    }
}

fn page_bytes() -> Option<usize> {
    // SAFETY: sysconf reads a configuration value and has no other effect.
    let bytes = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    usize::try_from(bytes).ok().filter(|bytes| bytes.is_power_of_two())
}

/// `cpus` as a Linux CPU list (`0-3,8`), ascending.
fn cpu_list_text(cpus: &[usize]) -> String {
    let mut sorted = cpus.to_vec();
    sorted.sort_unstable();
    sorted.dedup();
    let mut parts: Vec<String> = vec![];
    let mut k = 0;
    while k < sorted.len() {
        let first = sorted[k];
        while k + 1 < sorted.len() && sorted[k + 1] == sorted[k] + 1 {
            k += 1;
        }
        parts.push(if sorted[k] == first { first.to_string() } else { format!("{first}-{}", sorted[k]) });
        k += 1;
    }
    parts.join(",")
}

#[cfg(test)]
mod tests {
    //! The choice of the node (most present pages among usable nodes, ties, one node, no page), the sampling over
    //! several regions, CPU list text, and on this host: present pages moved to a node; pages a thread touched are found
    //! present on a node and the calling thread ends bound to that node's allowed CPUs; the binding follows each call's
    //! worker count; resident file pages are read once and counted, untouched ones are not.
    use super::*;
    use crate::parallel_runtime::placement::cpu_list;

    fn two_nodes() -> Vec<(usize, Vec<usize>)> {
        vec![(0, vec![0, 2, 4, 6]), (1, vec![1, 3, 5, 7])]
    }

    #[test]
    fn the_node_with_the_most_present_pages_among_the_allowed_cpus_is_chosen() {
        let all: Vec<usize> = (0..8).collect();
        let present = BTreeMap::from([(0, 270), (1, 730)]);
        assert_eq!(choose_node(&present, &two_nodes(), &all), Ok((1, vec![1, 3, 5, 7])));
        assert_eq!(choose_node(&BTreeMap::from([(0, 5), (1, 5)]), &two_nodes(), &all), Ok((0, vec![0, 2, 4, 6])), "a tie: the lower node");
        assert_eq!(choose_node(&present, &two_nodes(), &[0, 1, 2]), Ok((1, vec![1])), "only the allowed CPUs of the node");
        assert!(choose_node(&present, &two_nodes(), &[0, 2]).is_err(), "the allowed CPUs on one node: nothing to choose");
        assert!(choose_node(&present, &[(0, all.clone())], &all).is_err(), "one node");
        assert!(choose_node(&BTreeMap::new(), &two_nodes(), &all).is_err(), "no page present");
        assert!(choose_node(&BTreeMap::from([(1, 9)]), &two_nodes(), &[0, 2, 4, 6, 1]).is_ok());
    }

    #[test]
    fn samples_spread_evenly_over_every_region_and_stay_on_their_pages() {
        let page = 4096;
        let small = [MappedRegion { start: 1 << 20, bytes: 3 * page + 5 }, MappedRegion { start: 1 << 30, bytes: 2 * page }];
        // Few bytes: one sample per page, across both regions.
        assert_eq!(sample_addresses(&small, page), [1 << 20, (1 << 20) + page, (1 << 20) + 2 * page, (1 << 20) + 3 * page, 1 << 30, (1 << 30) + page]);
        let large = [MappedRegion { start: 1 << 32, bytes: 600 << 20 }, MappedRegion { start: 1 << 40, bytes: 200 << 20 }];
        let sampled = sample_addresses(&large, page);
        assert!(sampled.len() <= MAX_SAMPLES && sampled.len() > MAX_SAMPLES / 2, "{}", sampled.len());
        assert!(sampled.iter().all(|a| a % page == 0));
        let in_second = sampled.iter().filter(|&&a| a >= 1 << 40).count() as f64 / sampled.len() as f64;
        assert!((in_second - 0.25).abs() < 0.01, "a quarter of the bytes, a quarter of the samples: {in_second}");
        assert!(sample_addresses(&[], page).is_empty());
    }

    #[test]
    fn cpu_lists_are_written_as_linux_writes_them() {
        assert_eq!(cpu_list_text(&[3, 0, 1, 2, 8, 10, 11]), "0-3,8,10-11");
        assert_eq!(cpu_list_text(&[5]), "5");
        assert_eq!(cpu_list(&cpu_list_text(&[1, 3, 5, 6, 7])).unwrap(), [1, 3, 5, 6, 7]);
    }

    #[test]
    fn present_pages_move_to_the_given_node_and_the_heap_is_found() {
        let nodes = node_lists().unwrap();
        if nodes.len() < 2 {
            return;
        }
        let page = page_bytes().unwrap();
        assert!(move_heap_to(nodes[0].0, page).is_some(), "this process's heap is found, asked and moved");
        // The move itself, on a private region of this test: excluded from forks (other tests start processes, and a
        // page shared with a forked child is not moved).
        let pages = 32;
        // SAFETY: a new private anonymous mapping of `pages` pages, unmapped below.
        let region = unsafe {
            libc::mmap(std::ptr::null_mut(), pages * page, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0)
        };
        assert_ne!(region, libc::MAP_FAILED);
        // SAFETY: advice on the mapping made above.
        assert_eq!(unsafe { libc::madvise(region, pages * page, libc::MADV_DONTFORK) }, 0);
        let start = region as usize;
        // SAFETY: the mapping made above, writable, `pages * page` bytes.
        unsafe { std::ptr::write_bytes(region.cast::<u8>(), 1, pages * page) };
        let addresses: Vec<usize> = (0..pages).map(|k| start + k * page).collect();
        for &(node, _) in nodes.iter().take(2) {
            assert!(move_present_pages_to(start, start + pages * page, node, page).is_some());
            let mut status = vec![0i32; pages];
            assert!(page_nodes(&addresses, None, &mut status) >= 0);
            assert!(status.iter().all(|&n| n == node as i32), "every page on node {node}: {status:?}");
        }
        // SAFETY: the mapping made above, not used after.
        assert_eq!(unsafe { libc::munmap(region, pages * page) }, 0);
    }

    #[test]
    fn touched_pages_are_found_present_and_the_calling_thread_is_bound_to_their_node() {
        std::thread::spawn(|| {
            let page = page_bytes().unwrap();
            let pages = 64;
            let buffer = vec![1u8; pages * page + page];
            let start = (buffer.as_ptr() as usize).next_multiple_of(page);
            let region = MappedRegion { start, bytes: pages * page };
            let present = present_pages_by_node(&sample_addresses(&[region], page)).unwrap();
            assert_eq!(present.values().sum::<u64>(), pages as u64, "every touched page is present: {present:?}");
            let untouched = sample_addresses(&[MappedRegion { start: 4096, bytes: 4096 }], page);
            assert_eq!(present_pages_by_node(&untouched).unwrap(), BTreeMap::new(), "an unmapped page is not counted");
            let mut placement = CallingThread::of_system().unwrap();
            placement.place(Probe::Touched, &[region]);
            let record = placement.record();
            let step = &record.steps[0];
            let allowed = cpu_list(&record.allowed_cpus).unwrap();
            let nodes = node_lists().unwrap();
            if nodes.iter().filter(|(_, cpus)| cpus.iter().any(|c| allowed.contains(c))).count() < 2 {
                assert!(step.not_bound.is_some() && step.bound_node.is_none(), "{record:?}");
                return;
            }
            let node = step.bound_node.unwrap_or_else(|| panic!("{record:?}")) as usize;
            assert_eq!(node, *present.iter().max_by_key(|(n, p)| (**p, std::cmp::Reverse(**n))).unwrap().0);
            let node_cpus = &nodes.iter().find(|(n, _)| *n == node).unwrap().1;
            let expected: Vec<usize> = node_cpus.iter().copied().filter(|c| allowed.contains(c)).collect();
            assert_eq!(allowed_cpus().unwrap(), expected, "the thread now runs on its node's allowed CPUs");
            assert_eq!(step.bound_cpus.as_deref(), Some(cpu_list_text(&expected).as_str()));
            assert_eq!(step.probe, Probe::Touched.name());
            drop(buffer);
        })
        .join()
        .unwrap();
    }

    #[test]
    fn a_one_worker_call_runs_on_the_chosen_node_and_a_wider_call_with_every_allowed_cpu() {
        std::thread::spawn(|| {
            let page = page_bytes().unwrap();
            let buffer = vec![1u8; 9 * page];
            let region = MappedRegion { start: (buffer.as_ptr() as usize).next_multiple_of(page), bytes: 8 * page };
            let mut thread = CallingThread::of_system().unwrap();
            let allowed = allowed_cpus().unwrap();
            thread.for_call(1);
            assert_eq!(allowed_cpus().unwrap(), allowed, "no node chosen yet: nothing changes");
            thread.place(Probe::Touched, &[region]);
            let Some(node_cpus) = thread.chosen.clone() else {
                return; // one usable node on this host: nothing to bind (the step records why)
            };
            assert_eq!(allowed_cpus().unwrap(), node_cpus);
            thread.for_call(1);
            assert_eq!(allowed_cpus().unwrap(), node_cpus, "already bound: nothing changes");
            thread.for_call(32);
            assert_eq!(allowed_cpus().unwrap(), allowed, "a wider call: every allowed CPU");
            thread.for_call(64);
            thread.for_call(1);
            assert_eq!(allowed_cpus().unwrap(), node_cpus, "the next 1-worker call: the chosen node again");
            let record = thread.record();
            assert_eq!((record.changes_between_calls, record.refused_between_calls), (2, 0));
            drop(buffer);
        })
        .join()
        .unwrap();
    }

    #[test]
    fn resident_file_pages_are_read_once_and_counted_and_others_are_not() {
        let page = page_bytes().unwrap();
        let pages = 32;
        let dir = std::env::temp_dir().join(format!("gendb-calling-thread-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("part.bin");
        std::fs::write(&path, vec![7u8; pages * page]).unwrap(); // written: in the page cache
        let file = std::fs::File::open(&path).unwrap();
        // SAFETY: a read-only shared mapping of the whole file, unmapped below.
        let mapped = unsafe {
            libc::mmap(std::ptr::null_mut(), pages * page, libc::PROT_READ, libc::MAP_SHARED, std::os::fd::AsRawFd::as_raw_fd(&file), 0)
        };
        assert_ne!(mapped, libc::MAP_FAILED);
        let region = MappedRegion { start: mapped as usize, bytes: pages * page };
        let addresses = sample_addresses(&[region], page);
        assert_eq!(present_pages_by_node(&addresses).unwrap().values().sum::<u64>(), 0, "nothing present before reading");
        let resident = read_resident(&addresses, page);
        assert_eq!(resident.len(), pages, "every page of a file just written is resident");
        assert_eq!(present_pages_by_node(&resident).unwrap().values().sum::<u64>(), pages as u64, "and now present");
        // SAFETY: the mapping made above, not used after.
        assert_eq!(unsafe { libc::munmap(mapped, pages * page) }, 0);
        // SAFETY: a private anonymous mapping, never touched: not resident; unmapped below.
        let anonymous = unsafe { libc::mmap(std::ptr::null_mut(), 4 * page, libc::PROT_READ, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
        let untouched = sample_addresses(&[MappedRegion { start: anonymous as usize, bytes: 4 * page }], page);
        assert!(read_resident(&untouched, page).is_empty(), "an untouched page is not resident and is not read");
        // SAFETY: the mapping made above, not used after.
        assert_eq!(unsafe { libc::munmap(anonymous, 4 * page) }, 0);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
