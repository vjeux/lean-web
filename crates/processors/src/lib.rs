#![forbid(unsafe_code)]
//! Processors that several programs share (spec 004 FR10). The steps of a landing run beside each other, so each keeps to a number of processors; and
//! a limit on how long a program may take counts only the time in which it could run, so that it means the same on a machine that is busy with
//! other things.

use std::collections::BTreeMap;
use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

/// How many processors a program may keep busy, for one that is started beside others. What it starts itself is told the same.
pub const SHARE: &str = "LEAN_WEB_PROCESSORS";

/// As many processors as this program may keep busy at the same time: its share, or all there are when nobody has said one.
pub fn share() -> usize {
    said(std::env::var(SHARE).ok().as_deref()).unwrap_or_else(all)
}

fn said(share: Option<&str>) -> Option<usize> {
    share?.trim().parse().ok().filter(|share| *share > 0)
}

/// All the processors that there are.
pub fn all() -> usize {
    std::thread::available_parallelism().map_or(1, usize::from)
}

/// What a function gives for each item, in their order, on as many processors as this program may keep busy. Each thread takes the next item: some take a hundred times as
/// long as others.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    in_parallel_up_to(usize::MAX, items, f)
}

/// The same with no more than so many at once: each takes memory, too.
pub fn in_parallel_up_to<T: Sync, R: Send>(most: usize, items: &[T], f: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = Vec::new();
        while let i = next.fetch_add(1, Ordering::Relaxed)
            && let Some(item) = items.get(i)
        {
            out.push((i, f(item)));
        }
        out
    };
    let mut out: Vec<(usize, R)> = std::thread::scope(|scope| {
        let threads = share().min(most.max(1)).min(items.len());
        let threads: Vec<_> = (0..threads).map(|_| scope.spawn(work)).collect();
        threads.into_iter().flat_map(|thread| thread.join().expect("no thread panicked")).collect()
    });
    out.sort_by_key(|(i, _)| *i);
    out.into_iter().map(|(_, one)| one).collect()
}

/// Whether a process has begun the program that it was started for. Until then it has the memory of whoever started it, and the system shows that as its own. `spawn` gives a process back at the moment in which this ends, and on a machine that is full it can stay like that for longer than
/// somebody waits who looks at its memory: runners that had 186 MB were ended at their limit of 400, for the program that started them had 507 (Jan 1 2027). Where the system says nothing, it has begun.
pub fn has_begun(process: u32) -> bool {
    stat(process).is_none_or(|(_, flags)| flags & NO_PROGRAM_YET == 0)
}

/// Whether the memory that the system shows for a process is that of whoever started it: until its program begins, and for one that goes on in the same program as long as it has taken next to nothing for itself. (Chromium's processes for pages do that, and soon have much.)
pub fn shares_its_memory(process: u32) -> bool {
    let Some((parent, _)) = stat(process).filter(|(_, flags)| flags & NO_PROGRAM_YET != 0) else {
        return false;
    };
    let (Some(own), Some(of_parent)) = (size(process), size(parent)) else { return true };
    own.abs_diff(of_parent) <= of_parent / 16
}

/// The system's mark for a process that was made from another one and has begun no program since; `ps` shows it as 1 in its column `F`.
const NO_PROGRAM_YET: u64 = 0x40;

/// Who started a process, and the system's marks of it.
fn stat(process: u32) -> Option<(u32, u64)> {
    let stat = fs::read_to_string(format!("/proc/{process}/stat")).ok()?;
    // `<pid> (<name>) <state> <parent> <group> <session> <terminal> <its group> <marks> …`: the name can have spaces and brackets.
    let mut fields = stat.rsplit_once(')')?.1.split_whitespace().skip(1);
    Some((fields.next()?.parse().ok()?, fields.nth(4)?.parse().ok()?))
}

/// The addresses that a process uses, in pages.
fn size(process: u32) -> Option<u64> {
    fs::read_to_string(format!("/proc/{process}/statm")).ok()?.split_whitespace().next()?.parse().ok()
}

/// How long a process could run: the time by the clock, without what it has waited for a processor. One that sleeps, waits for something else or hangs
/// could run all the time.
pub struct Had {
    process: u32,
    started: Instant,
    looked: Instant,
    threads: BTreeMap<u32, Thread>,
    waited: Duration,
    /// How long one of its threads ran, whichever that was between each two looks: the process could run in all of that.
    ran: Duration,
}

impl Had {
    /// From now on.
    pub fn of(process: u32) -> Had {
        let threads = threads(process).into_iter().map(|(id, now)| (id, thread_of(now))).collect();
        let now = Instant::now();
        Had { process, started: now, looked: now, threads, waited: Duration::ZERO, ran: Duration::ZERO }
    }

    /// How long that is up to now, or somewhat less: a wait that is not over can have begun right after the last look before it. The more often
    /// somebody asks, the better it is known.
    pub fn until_now(&mut self) -> Duration {
        let (now, threads) = (Instant::now(), threads(self.process));
        let between = waited(now - self.looked, &mut self.threads, threads);
        self.waited += between.waited;
        self.ran += between.ran;
        self.looked = now;
        let before = self.threads.values().map(|thread| thread.before).max().unwrap_or_default();
        // A wait counts whole at its end, and another thread may have run in the part of it that nobody had seen.
        (now - self.started).saturating_sub(self.waited + before).max(self.ran)
    }
}

/// What the system says of a thread: whether it runs or waits for a processor, and how long it has done each since it is there. It says how long a
/// wait was when that is over.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Says {
    wants_to_run: bool,
    ran: Duration,
    waited: Duration,
}

/// What is known of a thread since the last look.
#[derive(Clone, Copy, Debug)]
struct Thread {
    now: Says,
    /// How long it has waited in the wait that is not over, since the look that saw that first.
    counted: Duration,
    /// How long at most it had waited in it until that look: since then nobody knows when it began.
    before: Duration,
}

fn thread_of(now: Says) -> Thread {
    Thread { now, counted: Duration::ZERO, before: Duration::ZERO }
}

/// What a process did between two looks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Between {
    waited: Duration,
    /// How long that one of its threads ran that ran longest.
    ran: Duration,
}

/// How long a process has waited for a processor since the last look, which was so long ago: what the thread has that has waited most, for the others
/// may wait for that one. In the time in which one of them ran, it did not wait, or one with more busy threads than there are processors would wait all
/// the time. When a wait is over, what it had lasted before anybody saw it counts, too.
fn waited(time: Duration, threads: &mut BTreeMap<u32, Thread>, now: BTreeMap<u32, Says>) -> Between {
    let ran = |(id, now): (&u32, &Says)| {
        now.ran.saturating_sub(threads.get(id).map_or(Duration::ZERO, |old| old.now.ran))
    };
    let ran = now.iter().map(ran).max().unwrap_or_default().min(time);
    let idle = time - ran;
    let mut most = Duration::ZERO;
    // Of that, what lies between these two looks: a wait that ends now can have begun before the last one, whose `before` said so much of it.
    let mut of_now = Duration::ZERO;
    let mut next = BTreeMap::new();
    for (id, now) in now {
        let old = threads.get(&id);
        let is_waiting = |old: &&Thread| now.wants_to_run && now == old.now;
        if let Some(old) = old.filter(is_waiting) {
            most = most.max(idle);
            of_now = of_now.max(idle);
            next.insert(id, Thread { counted: old.counted + time, ..*old });
            continue;
        }
        let known = old.map_or(Duration::ZERO, |old| old.now.waited + old.counted);
        let before = old.map_or(Duration::ZERO, |old| old.before);
        let ended = now.waited.saturating_sub(known).min(idle + before);
        most = most.max(ended);
        of_now = of_now.max(ended.saturating_sub(before));
        next.insert(id, Thread { now, counted: Duration::ZERO, before: Duration::ZERO });
    }
    // One that has run and wants to again may have waited in all the rest of this time. Of one that is new nobody knows even that: a program could have others all the
    // time, and would never have had its time.
    let rest = idle.saturating_sub(of_now);
    for (id, thread) in &mut next {
        if thread.now.wants_to_run && thread.counted.is_zero() && threads.contains_key(id) {
            thread.before = rest;
        }
    }
    *threads = next;
    Between { waited: most, ran }
}

/// What the system says of each thread of a process; of none where it says nothing. Not every kernel says which processes another one has started, and
/// what we give a limit to does its work itself.
fn threads(process: u32) -> BTreeMap<u32, Says> {
    let mut found = BTreeMap::new();
    for thread in fs::read_dir(format!("/proc/{process}/task")).into_iter().flatten().flatten() {
        let read = |file: &str| fs::read_to_string(thread.path().join(file)).unwrap_or_default();
        let id = thread.file_name().to_str().and_then(|id| id.parse().ok());
        // How long it has run and how long it has waited for that, in nanoseconds, and how often it ran.
        let times = read("schedstat");
        let mut times = times.split(' ').map(|time| time.trim().parse().ok().map(Duration::from_nanos));
        // Its state is behind its name, which can have anything in it.
        let wants_to_run = read("stat").rsplit_once(") ").is_some_and(|(_, after)| after.starts_with('R'));
        if let (Some(id), Some(Some(ran)), Some(Some(waited))) = (id, times.next(), times.next()) {
            found.insert(id, Says { wants_to_run, ran, waited });
        }
    }
    found
}

/// Wait for what a process sends, for as long as it has had this time; nothing when that is over, or when nobody sends any more. `look` is asked
/// again and again while it lasts, and ends the waiting with what it finds.
pub fn receive<T, E>(
    from: &Receiver<T>,
    process: u32,
    most: Duration,
    look: impl FnMut() -> Result<(), E>,
) -> Result<Received<T>, E> {
    receive_and_count(from, process, most, look).0
}

/// The same, and how long the process has had until then.
pub fn receive_and_count<T, E>(
    from: &Receiver<T>,
    process: u32,
    most: Duration,
    mut look: impl FnMut() -> Result<(), E>,
) -> (Result<Received<T>, E>, Duration) {
    // Most answers come at once. The clock says how long these took, and nobody has to ask the system what each thread of the program has had: that takes ten times as long as such an answer.
    let start = Instant::now();
    let first = match from.recv_timeout(most.min(LOOK)) {
        Ok(it) => Ok(Received::It(it)),
        Err(RecvTimeoutError::Disconnected) => Ok(Received::Nobody),
        Err(RecvTimeoutError::Timeout) => match look() {
            Ok(()) => {
                // What it asked the clock for, and not what the clock says when this thread has its turn again: in a crowd that was twice as long, and all of it counted as the program's.
                let (before, mut had) = (start.elapsed().min(most.min(LOOK)), Had::of(process));
                let received = receive_while(from, &mut had, most.saturating_sub(before), look);
                return (received, before + had.until_now());
            }
            Err(why) => Err(why),
        },
    };
    (first, start.elapsed())
}

fn receive_while<T, E>(
    from: &Receiver<T>,
    had: &mut Had,
    most: Duration,
    mut look: impl FnMut() -> Result<(), E>,
) -> Result<Received<T>, E> {
    loop {
        let left = most.saturating_sub(had.until_now());
        if left.is_zero() {
            return Ok(Received::TooLate);
        }
        match from.recv_timeout(left.min(LOOK)) {
            Ok(it) => return Ok(Received::It(it)),
            Err(RecvTimeoutError::Disconnected) => return Ok(Received::Nobody),
            Err(RecvTimeoutError::Timeout) => look()?,
        }
    }
}

/// How often somebody looks what a program has had.
const LOOK: Duration = Duration::from_millis(100);

/// What came of waiting for a program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Received<T> {
    It(T),
    /// The program has had its time.
    TooLate,
    /// It has closed what it sends through.
    Nobody,
}

#[cfg(test)]
mod tests {
    use std::io::{BufRead as _, BufReader, Read as _};
    use std::process::{Child, Command, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};

    use super::*;

    /// spec 004 FR10: a program keeps to the number of processors that it was told, and takes all when nobody has said one.
    #[test]
    fn a_share_is_what_was_said() {
        assert_eq!((said(Some("12")), said(Some(" 3\n"))), (Some(12), Some(3)));
        for nothing in [None, Some(""), Some("0"), Some("-1"), Some("many")] {
            assert_eq!(said(nothing), None);
        }
        assert!(all() >= 1);
        // And to no more than what it starts has memory for.
        let (going, most) = (AtomicUsize::new(0), AtomicUsize::new(0));
        let twice = in_parallel_up_to(2, &[1, 2, 3, 4, 5, 6], |one| {
            most.fetch_max(going.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
            std::thread::sleep(Duration::from_millis(5));
            going.fetch_sub(1, Ordering::SeqCst);
            one * 2
        });
        assert_eq!(twice, [2, 4, 6, 8, 10, 12]);
        assert!(most.into_inner() <= 2);
    }

    /// spec 004 FR4, FR10: a process that has not begun its program has the memory of whoever started it, which is none of its own.
    #[test]
    fn one_that_has_not_begun_has_no_memory_of_its_own() {
        // A shell in brackets is such a process, and stays one until its input ends.
        let script = "exec 3<&0; (read line <&3; true) & echo $!; wait";
        let mut shell = Command::new("sh")
            .args(["-c", script])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut said = String::new();
        BufReader::new(shell.stdout.take().unwrap()).read_line(&mut said).unwrap();
        let inner = said.trim().parse().unwrap();
        assert!(has_begun(shell.id()) && !shares_its_memory(shell.id()));
        assert!(!has_begun(inner) && shares_its_memory(inner));
        drop(shell.stdin.take());
        shell.wait().unwrap();
        // Of one that is gone nobody knows anything.
        assert!(has_begun(inner) && !shares_its_memory(inner));
    }

    /// spec 004 FR10, FR4: how long a process has waited, from what the system says at each look: what it had waited when a wait was over, and while one goes
    /// on, what of that is certain, and what it may have been before the look that saw it first.
    #[test]
    fn waiting_for_a_processor_does_not_count() {
        let millis = Duration::from_millis;
        let says = |state: char, ran, waited| Says {
            wants_to_run: state == 'R',
            ran: millis(ran),
            waited: millis(waited),
        };
        // Threads at the start, and then at looks that are 100 ms apart, each with what is certain then, and what may be more.
        type Looks<'a> = &'a [(&'a [(u32, Says)], u64, u64)];
        let check = |start: &[(u32, Says)], looks: Looks| {
            let mut threads: BTreeMap<u32, Thread> =
                start.iter().map(|(id, now)| (*id, thread_of(*now))).collect();
            for (i, (now, certain, more)) in looks.iter().enumerate() {
                let now = now.iter().copied().collect();
                let found = waited(millis(100), &mut threads, now).waited;
                let before = threads.values().map(|thread| thread.before).max().unwrap_or_default();
                assert_eq!((found, before), (millis(*certain), millis(*more)), "look {i}");
            }
        };
        // One that sleeps, and one that runs all the time.
        check(&[(1, says('S', 5, 7))], &[(&[(1, says('S', 5, 7))], 0, 0), (&[(1, says('S', 5, 7))], 0, 0)]);
        check(
            &[(1, says('R', 5, 7))],
            &[(&[(1, says('R', 105, 7))], 0, 0), (&[(1, says('R', 203, 9))], 2, 0)],
        );
        // Of two threads the one that has waited longer; one that is new, and one that has ended.
        let two = [(1, says('S', 5, 500)), (2, says('S', 5, 0))];
        check(
            &two,
            &[(&[(1, says('S', 5, 530)), (2, says('S', 5, 60))], 60, 0), (&[(3, says('S', 1, 25))], 25, 0)],
        );
        // A wait of 350 ms, which begins 10 ms after the first look. From the first look that sees it all of it counts, and at its end it is known.
        let waits = says('R', 40, 10);
        let looks: Looks = &[
            (&[(1, waits)], 0, 90),
            (&[(1, waits)], 100, 90),
            (&[(1, waits)], 100, 90),
            (&[(1, says('R', 80, 360))], 150, 0),
            (&[(1, says('R', 180, 360))], 0, 0),
        ];
        check(&[(1, says('R', 30, 10))], looks);
        // One that slept at the last look, and has woken up and waits since then: it was 173 ms.
        let woken = says('R', 5, 7);
        let looks: Looks =
            &[(&[(1, woken)], 0, 100), (&[(1, woken)], 100, 100), (&[(1, says('S', 6, 180))], 73, 0)];
        check(&[(1, says('S', 5, 7))], looks);
        // One that sleeps most of the time and is seen each time when it wants to run: what it may have waited is never more than since the last look.
        let looks: Looks = &[
            (&[(1, says('R', 15, 0))], 0, 90),
            (&[(1, says('R', 25, 0))], 0, 90),
            (&[(1, says('S', 35, 0))], 0, 0),
        ];
        check(&[(1, says('R', 5, 0))], looks);
        // One thread waited 90 ms, and another one ran 80 of the 100: the process could run in all of these.
        let two = [(1, says('R', 5, 0)), (2, says('R', 5, 0))];
        check(&two, &[(&[(1, says('R', 85, 0)), (2, says('R', 15, 90))], 20, 0)]);
        check(&two, &[(&[(1, says('R', 5, 0)), (2, says('R', 105, 0))], 0, 0)]);
        // A wait that had begun before anybody looked counts from there on.
        check(&[(1, says('R', 5, 0))], &[(&[(1, says('S', 6, 700))], 99, 0)]);
        // Others all the time: nobody knows since when they are there.
        let looks: Looks = &[(&[(2, says('R', 1, 0))], 0, 0), (&[(3, says('R', 1, 0))], 0, 0)];
        check(&[(1, says('R', 5, 0))], looks);
        check(&[], &[(&[], 0, 0)]);
        // A rhythm of two threads that always want to run, in which each wait began before anybody saw it, and the other one ran in it: by the waits
        // alone it would never have had anything. One of them ran for 3 of the 300 ms at the start of the first of three looks, and for 95 at the end
        // of each of the other two.
        let one = |ran: [u64; 3]| {
            ran.map(|ran| Says { wants_to_run: true, ran: millis(ran), waited: Duration::ZERO })
        };
        let looks = [one([3, 98, 98]), one([3, 3, 98])];
        let mut threads: BTreeMap<u32, Thread> = [1, 2].map(|id| (id, thread_of(says('R', 0, 0)))).into();
        let ran = (0..3).map(|i| {
            let now = [(1, looks[0][i]), (2, looks[1][i])].into();
            waited(millis(100), &mut threads, now).ran
        });
        assert_eq!(ran.collect::<Vec<_>>(), [millis(3), millis(95), millis(95)]);
    }

    /// A program that a test starts, which ends with it.
    struct Program(Child);

    impl Program {
        /// It is there when it has said something: until then it may have waited for the disk.
        fn new(script: &str) -> Program {
            let script = format!("echo; {script}");
            let mut child = Command::new("sh").args(["-c", &script]).stdout(Stdio::piped()).spawn().unwrap();
            let mut said = [0];
            child.stdout.take().unwrap().read_exact(&mut said).unwrap();
            Program(child)
        }
    }

    impl Drop for Program {
        fn drop(&mut self) {
            drop(self.0.kill());
            drop(self.0.wait());
        }
    }

    /// Do something beside so many busy threads, which are quicker to start than processes, and as much in the way of others.
    fn in_a_crowd(count: usize, it: impl FnOnce()) {
        let is_over = AtomicBool::new(false);
        // Also when a test fails.
        struct Over<'a>(&'a AtomicBool);
        impl Drop for Over<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Relaxed);
            }
        }
        std::thread::scope(|scope| {
            let _over = Over(&is_over);
            let spin = || {
                while !is_over.load(Ordering::Relaxed) {
                    std::hint::spin_loop();
                }
            };
            (0..count).for_each(|_| drop(scope.spawn(spin)));
            it();
        });
    }

    /// spec 004 FR4, FR10: beside two busy threads for each processor, a busy program that is given a time has about as much on a processor, however long
    /// that takes by the clock; and one that sleeps is stopped too.
    #[test]
    fn a_limit_means_the_same_in_a_crowd() {
        // How long it takes by the clock until a program has had its time, and how long it ran of that.
        let until = |script: &str, limit: Duration| {
            let one = Program::new(script);
            let process = one.0.id();
            // Nobody sends anything.
            let (_send, receive_nothing) = std::sync::mpsc::channel::<()>();
            let started = Instant::now();
            let ended = receive(&receive_nothing, process, limit, || Ok::<_, ()>(()));
            assert_eq!(ended, Ok(Received::TooLate));
            (started.elapsed(), threads(process).values().map(|says| says.ran).max())
        };
        let limit = Duration::from_millis(500);
        in_a_crowd(2 * all(), || {
            let (time, ran) = until("while :; do :; done", limit);
            // Where the system says nothing, a limit is one of the clock.
            let Some(ran) = ran else { return };
            // By the clock it would be a third at most: the program shares its processor with two others.
            assert!(ran >= limit * 4 / 10, "it ran for {ran:?} of {time:?}");
            let (time, ran) = until("exec sleep 60", limit / 3);
            assert!(ran < Some(limit / 6), "it ran for {ran:?} of {time:?}");
        });
    }

    /// spec 004 FR4: what a wait that ends in a look had counted before that look is no part of the rest of this one, in which another thread may have waited. Two threads, one of which runs a
    /// little all the time; the other wakes up and waits for 150 ms, 90 of them before the second look, which the first had as what it may have waited. Of the second look's 90 ms that the first did
    /// not run, the wait has 60, and the first may have waited in the 30 that are left (Jan 1 2027: a program that was given 500 ms had 177 ms in a crowd).
    #[test]
    fn a_wait_counts_once() {
        let millis = Duration::from_millis;
        let says = |state: char, ran, waited| Says {
            wants_to_run: state == 'R',
            ran: millis(ran),
            waited: millis(waited),
        };
        let mut threads: BTreeMap<u32, Thread> = [(1, says('R', 5, 0)), (2, says('S', 5, 0))]
            .into_iter()
            .map(|(id, now)| (id, thread_of(now)))
            .collect();
        let mut look = |now: &[(u32, Says)]| {
            let found = waited(millis(100), &mut threads, now.iter().copied().collect()).waited;
            (found, threads.values().map(|thread| thread.before).max().unwrap_or_default())
        };
        assert_eq!(look(&[(1, says('R', 15, 0)), (2, says('R', 5, 0))]), (millis(0), millis(90)));
        assert_eq!(look(&[(1, says('R', 25, 0)), (2, says('R', 6, 150))]), (millis(150), millis(30)));
    }

    /// spec 004 FR4: a program that keeps more threads busy than there are processors is stopped too: some of them always run.
    #[test]
    fn many_threads_have_one_limit() {
        // Its threads are those of this test.
        in_a_crowd(2 * all(), || {
            let started = Instant::now();
            let mut had = Had::of(std::process::id());
            while had.until_now() < Duration::from_millis(300) {
                assert!(started.elapsed() < Duration::from_secs(60), "{:?}", had.until_now());
                std::thread::sleep(LOOK);
            }
        });
    }

    /// spec 004 FR4: what a program sends in its time is taken, a program that has gone is known at once, and whoever waits can end that.
    #[test]
    fn what_comes_in_time_is_taken() {
        let long = Duration::from_secs(60);
        let one = Program::new("exec sleep 60");
        let process = one.0.id();
        let (send, from) = std::sync::mpsc::channel();
        send.send(3).unwrap();
        assert_eq!(receive(&from, process, long, || Ok::<_, ()>(())), Ok(Received::It(3)));
        assert_eq!(receive(&from, process, long, || Err("too large")), Err("too large"));
        // And whoever wants to know is told how long the program has had, of an answer that comes at once and of one that comes later.
        send.send(4).unwrap();
        let (at_once, had) = receive_and_count(&from, process, long, || Ok::<_, ()>(()));
        assert!(at_once == Ok(Received::It(4)) && had < LOOK * 50, "{had:?}");
        let mut looks = 0;
        let (later, had) = receive_and_count(&from, process, long, || {
            looks += 1;
            if looks == 3 { send.send(5).map_err(|_| ()) } else { Ok(()) }
        });
        assert!(later == Ok(Received::It(5)) && had >= LOOK * 2 && looks == 3, "{had:?}, {looks}");
        drop(send);
        assert_eq!(receive(&from, process, long, || Ok::<_, ()>(())), Ok(Received::Nobody));
    }
}
