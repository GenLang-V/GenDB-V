// FRAMEWORK FILE (TRUSTED): where the pool threads of the parallel runtime crate `gendb_rt` run
// (`runtime/verus/rt/placement.rs`). Performance only: nothing here changes what a task computes, which tasks run, or
// the contracts of `lib.rs`.
//
// Why (measured): without placement a child's pool threads stay
// where the OS placed them when they started, near the thread that started them: mostly on that thread's NUMA node,
// often two to a physical core. Long calls of such a child ran about 1.4x slower than one thread per task when that
// node held the smaller part of the data's pages, and 1.14-1.18x slower on compute-heavy queries on half the cores,
// while fresh threads per task are placed anew at every start and spread over both nodes.
//
// What: each pool thread binds itself once, when it starts, to the CPUs of one physical core. Thread `k` takes core
// `k mod cores` of an order that takes one core of each NUMA node in turn, so the first threads take distinct cores,
// alternate the nodes as fresh threads spread over them, and a thread shares a core with another only once every core
// has one. Within its core the OS picks the SMT sibling. Nothing is done per call.
// The order is read once per pool from the system, never from constants, on the calling thread at the pool's first
// call (`pool::begin_call`): the CPUs that thread may use then (its inherited affinity, `Cpus_allowed_list` of
// `/proc/thread-self/status`: the process's allowed set, before GenDB's worker child narrows its calling thread after
// the first call; no CPU outside it is ever named), each one's package and core
// (`/sys/devices/system/cpu/cpu<N>/topology`) and the NUMA nodes' CPU lists (`/sys/devices/system/node/node<M>/cpulist`;
// none: one node). When anything cannot be read, or the system refuses a binding, the thread keeps the CPUs it
// inherited (the OS places it, as before).
//
// Trusted beyond safe Rust: `bind_current_thread`, the crate's only `unsafe`: one call of the C library's
// `sched_setaffinity` for the calling thread with a pointer to a local mask and that mask's size in bytes.
//
// GenDB's worker child (`runtime/src/worker/calling_thread.rs`) compiles this same file to read the CPUs, the nodes and
// to bind its calling thread to the CPUs of one node; the crate itself uses only what is named above.

use std::collections::VecDeque;
use std::fs;

/// The CPUs (logical CPU ids) of the physical cores that pool threads take, in thread order (module documentation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Placement {
    cores: Vec<Vec<usize>>,
}

/// One CPU the process may use, with where it sits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cpu {
    pub id: usize,
    pub package: usize,
    pub core: usize,
    pub node: usize,
}

impl Placement {
    /// The placement of the CPUs the calling thread may use, read from the system; `None` when any of it cannot be read.
    pub fn of_system() -> Option<Placement> {
        let allowed = allowed_cpus()?;
        let nodes = node_lists()?;
        let cpus = allowed
            .iter()
            .map(|&id| {
                let topology = |file: &str| fs::read_to_string(format!("/sys/devices/system/cpu/cpu{id}/topology/{file}")).ok()?.trim().parse().ok();
                let node = nodes.iter().find(|(_, cpus)| cpus.contains(&id)).map_or(0, |(node, _)| *node);
                Some(Cpu { id, package: topology("physical_package_id")?, core: topology("core_id")?, node })
            })
            .collect::<Option<Vec<Cpu>>>()?;
        Placement::of_cpus(&cpus)
    }

    /// The placement over `cpus` (module documentation); `None` when there is no CPU.
    pub fn of_cpus(cpus: &[Cpu]) -> Option<Placement> {
        // Physical cores (package, core id), each with its CPUs, grouped by the node of its first CPU.
        let mut cores: Vec<(usize, (usize, usize), Vec<usize>)> = Vec::new();
        for cpu in cpus {
            match cores.iter_mut().find(|(_, key, _)| *key == (cpu.package, cpu.core)) {
                Some((_, _, ids)) => ids.push(cpu.id),
                None => cores.push((cpu.node, (cpu.package, cpu.core), vec![cpu.id])),
            }
        }
        for (_, _, ids) in &mut cores {
            ids.sort_unstable();
            ids.dedup();
        }
        cores.sort_by_key(|(node, _, ids)| (*node, ids[0]));
        let mut by_node: Vec<VecDeque<Vec<usize>>> = Vec::new();
        let mut last = None;
        for (node, _, ids) in cores {
            if last != Some(node) {
                by_node.push(VecDeque::new());
                last = Some(node);
            }
            by_node.last_mut()?.push_back(ids);
        }
        // One core of each node in turn.
        let mut order = Vec::new();
        while by_node.iter().any(|cores| !cores.is_empty()) {
            for cores in &mut by_node {
                order.extend(cores.pop_front());
            }
        }
        (!order.is_empty()).then_some(Placement { cores: order })
    }

    /// The CPUs pool thread `thread` binds itself to.
    pub fn cpus_of(&self, thread: usize) -> &[usize] {
        &self.cores[thread % self.cores.len()]
    }
}

/// The CPUs the calling thread may use (`Cpus_allowed_list` of `/proc/thread-self/status`); `None` when it cannot be read.
pub fn allowed_cpus() -> Option<Vec<usize>> {
    let status = fs::read_to_string("/proc/thread-self/status").ok()?;
    cpu_list(status.lines().find_map(|line| line.strip_prefix("Cpus_allowed_list:"))?)
}

/// The NUMA nodes and their CPUs (`/sys/devices/system/node/node<M>/cpulist`), by node number; empty when the system
/// has no such directory (one node); `None` when a list cannot be read.
pub fn node_lists() -> Option<Vec<(usize, Vec<usize>)>> {
    let Ok(entries) = fs::read_dir("/sys/devices/system/node") else { return Some(Vec::new()) };
    let mut nodes = Vec::new();
    for entry in entries {
        let name = entry.ok()?.file_name().into_string().ok()?;
        if let Some(node) = name.strip_prefix("node").and_then(|n| n.parse::<usize>().ok()) {
            nodes.push((node, cpu_list(&fs::read_to_string(format!("/sys/devices/system/node/{name}/cpulist")).ok()?)?));
        }
    }
    nodes.sort_unstable();
    Some(nodes)
}

/// A Linux CPU list (`0-3,8,10-11`; empty for none) as CPU ids; `None` when it is not one.
pub fn cpu_list(text: &str) -> Option<Vec<usize>> {
    let mut ids = Vec::new();
    for part in text.trim().split(',').filter(|part| !part.is_empty()) {
        let (first, last) = part.split_once('-').unwrap_or((part, part));
        let (first, last): (usize, usize) = (first.trim().parse().ok()?, last.trim().parse().ok()?);
        if first > last {
            return None;
        }
        ids.extend(first..=last);
    }
    Some(ids)
}

/// The most CPU ids a mask names (glibc's `cpu_set_t`: 1024 bits).
const MASK_WORDS: usize = 16;

/// Bind the calling thread to `cpus`; false (and nothing changed) when an id is outside the mask or the system refuses.
#[allow(unsafe_code)]
pub fn bind_current_thread(cpus: &[usize]) -> bool {
    unsafe extern "C" {
        fn sched_setaffinity(pid: i32, cpusetsize: usize, mask: *const u64) -> i32;
    }
    let mut mask = [0u64; MASK_WORDS];
    for &cpu in cpus {
        if cpu >= 64 * MASK_WORDS {
            return false;
        }
        mask[cpu / 64] |= 1 << (cpu % 64);
    }
    // SAFETY: pid 0 names the calling thread; the pointer and the size describe `mask`, a live, initialized local
    // array that the C library and the kernel only read during the call.
    unsafe { sched_setaffinity(0, std::mem::size_of_val(&mask), mask.as_ptr()) == 0 }
}

#[cfg(test)]
mod tests {
    //! The order over given topologies (nodes alternate, distinct cores first, only the given CPUs, wrap after every
    //! core), CPU lists, the topology of this host, binding a thread and the fallback when a binding is refused.
    use super::*;

    /// `nodes` nodes of `cores` physical cores with `smt` CPUs each, numbered as this host numbers its CPUs: CPU ids
    /// alternate the nodes, and the SMT siblings of a core are `nodes * cores` apart.
    fn host(nodes: usize, cores: usize, smt: usize) -> Vec<Cpu> {
        (0..nodes * cores * smt)
            .map(|id| {
                let first = id % (nodes * cores);
                Cpu { id, package: first % nodes, core: first / nodes, node: first % nodes }
            })
            .collect()
    }

    fn sets(placement: &Placement, threads: usize) -> Vec<Vec<usize>> {
        (0..threads).map(|k| placement.cpus_of(k).to_vec()).collect()
    }

    #[test]
    fn threads_take_one_core_each_alternating_the_nodes_and_share_a_core_only_after_every_core_has_one() {
        let cpus = host(2, 4, 2);
        let placement = Placement::of_cpus(&cpus).unwrap();
        let first = sets(&placement, 8);
        assert_eq!(first, [[0, 8], [1, 9], [2, 10], [3, 11], [4, 12], [5, 13], [6, 14], [7, 15]]);
        for (k, set) in first.iter().enumerate() {
            assert!(set.iter().all(|&id| cpus[id].node == k % 2), "thread {k} on node {}: {set:?}", k % 2);
        }
        assert_eq!(sets(&placement, 16)[8..], first[..], "thread 8 takes core 0 again, and so on");
        let one_smt = Placement::of_cpus(&host(2, 3, 1)).unwrap();
        assert_eq!(sets(&one_smt, 7), [[0], [1], [2], [3], [4], [5], [0]]);
    }

    #[test]
    fn only_the_given_cpus_are_named_and_unequal_nodes_take_turns_while_they_have_cores() {
        let cpus = host(2, 4, 2);
        // Node 0's cores 0, 1, 2 (CPUs 0, 2, 4, with core 0's sibling 8), node 1's core 0 (CPU 1).
        let allowed: Vec<Cpu> = [8, 0, 2, 4, 1].iter().map(|&id| cpus[id]).collect();
        let placement = Placement::of_cpus(&allowed).unwrap();
        assert_eq!(sets(&placement, 5), [vec![0, 8], vec![1], vec![2], vec![4], vec![0, 8]]);
        let named: Vec<usize> = (0..10).flat_map(|k| placement.cpus_of(k).to_vec()).collect();
        assert!(named.iter().all(|id| [8, 0, 2, 4, 1].contains(id)), "{named:?}");
        assert_eq!(Placement::of_cpus(&[]), None, "no CPU: no placement");
    }

    #[test]
    fn cpu_lists_are_read_as_linux_writes_them() {
        assert_eq!(cpu_list("0-3,8,10-11\n"), Some(vec![0, 1, 2, 3, 8, 10, 11]));
        assert_eq!(cpu_list("\t5"), Some(vec![5]));
        assert_eq!(cpu_list("\n"), Some(vec![]));
        assert_eq!(cpu_list("3-1"), None);
        assert_eq!(cpu_list("0-x"), None);
    }

    /// The CPUs the calling thread may use (`Cpus_allowed_list`).
    fn allowed() -> Vec<usize> {
        let status = fs::read_to_string("/proc/thread-self/status").unwrap();
        cpu_list(status.lines().find_map(|line| line.strip_prefix("Cpus_allowed_list:")).unwrap()).unwrap()
    }

    #[test]
    fn this_host_gives_every_allowed_cpu_one_core_and_the_first_cores_alternate_its_nodes() {
        let placement = Placement::of_system().expect("this host's topology can be read");
        let mut named: Vec<usize> = (0..placement.cores.len()).flat_map(|k| placement.cpus_of(k).to_vec()).collect();
        named.sort_unstable();
        assert_eq!(named, allowed(), "every allowed CPU in exactly one core, and no other");
        let nodes = node_lists().unwrap();
        if nodes.len() >= 2 {
            let node_of = |id: usize| nodes.iter().find(|(_, cpus)| cpus.contains(&id)).unwrap().0;
            assert_ne!(node_of(placement.cpus_of(0)[0]), node_of(placement.cpus_of(1)[0]), "threads 0 and 1 on different nodes");
        }
    }

    #[test]
    fn a_thread_binds_to_its_cpus_and_a_refused_binding_changes_nothing() {
        std::thread::spawn(|| {
            let before = allowed();
            let core = Placement::of_system().unwrap().cpus_of(0).to_vec();
            assert!(bind_current_thread(&core));
            assert_eq!(allowed(), core);
            assert!(!bind_current_thread(&[64 * MASK_WORDS]), "an id beyond the mask is refused before the call");
            let offline = (0..64 * MASK_WORDS).find(|id| !before.contains(id)).unwrap();
            assert!(!bind_current_thread(&[offline]), "a CPU outside the allowed set is refused by the system");
            assert_eq!(allowed(), core, "and the thread keeps its CPUs");
        })
        .join()
        .unwrap();
    }

    #[test]
    fn a_thread_restricted_to_some_cpus_reads_a_placement_within_them() {
        std::thread::spawn(|| {
            let host = Placement::of_system().unwrap();
            let subset: Vec<usize> = [host.cpus_of(0), host.cpus_of(2)].concat();
            assert!(bind_current_thread(&subset));
            let placement = Placement::of_system().unwrap();
            assert_eq!(sets(&placement, 3), [host.cpus_of(0).to_vec(), host.cpus_of(2).to_vec(), host.cpus_of(0).to_vec()]);
        })
        .join()
        .unwrap();
    }
}
