//! The programs this one starts, as the system sees them: how much memory they take, and how they end.
//! Memory is read from `/proc`; where there is none, nothing is said about it.

use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result, bail, ensure};
use processors::Had;
use serde::{Deserialize, Serialize};

/// How a program ended, in words. When memory runs out, the system stops a program with signal 9.
pub fn ended(status: ExitStatus) -> String {
    // A program that waits for another says its signal as 128 and the signal.
    let signal = std::os::unix::process::ExitStatusExt::signal(&status);
    match signal.or(status.code().filter(|code| *code > 128).map(|code| code - 128)) {
        Some(9) => "killed by signal 9 (out of memory?)".to_string(),
        Some(signal) => format!("killed by signal {signal}"),
        None => status.to_string(),
    }
}

/// Give a program its input, and return what it prints.
pub fn answer(program: &mut Command, input: &str) -> Result<String> {
    let mut child = program.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().context("starting it")?;
    child.stdin.take().context("no standard input")?.write_all(input.as_bytes())?;
    let out = child.wait_with_output()?;
    ensure!(out.status.success(), "{}", ended(out.status));
    String::from_utf8(out.stdout).context("what it prints is not UTF-8")
}

/// What a program wrote, and how it ended when that was no success.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Said {
    pub said: String,
    pub how: Result<(), String>,
}

/// Run a program that gets no input, for no longer than this, without what it waits for a processor. What it writes goes to a file.
pub fn within(program: &mut Command, log: &Path, most: Duration) -> Result<Said> {
    let output = fs::File::create(log).with_context(|| format!("creating {}", log.display()))?;
    program.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
    let mut child = program.spawn().context("starting it")?;
    let mut had = Had::of(child.id());
    let how = loop {
        if let Some(status) = child.try_wait()? {
            break if status.success() { Ok(()) } else { Err(ended(status)) };
        }
        if had.until_now() > most {
            child.kill()?;
            child.wait()?;
            break Err(format!("stopped after {} seconds", most.as_secs()));
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    let said = fs::read(log).with_context(|| format!("reading {}", log.display()))?;
    Ok(Said { said: String::from_utf8_lossy(&said).into_owned(), how })
}

/// A process and the most resident memory it has had, in MiB.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Largest {
    /// The program, and the module or crate it works on when its command line names one.
    pub name: String,
    pub megabytes: u64,
}

impl std::fmt::Display for Largest {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} MB in {}", self.megabytes, self.name)
    }
}

/// A running process as it is now.
fn largest(pid: u32) -> Option<Largest> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let program = status.lines().find_map(|line| line.strip_prefix("Name:"))?.trim();
    let arguments = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
    let name = match subject(&String::from_utf8_lossy(&arguments)) {
        Some(subject) => format!("{program} ({subject})"),
        None => program.to_string(),
    };
    Some(Largest { name, megabytes: peak(&status)? })
}

/// The memory that new programs may take, in MiB, for a machine that does not say it itself.
pub const MEMORY: &str = "LEAN_WEB_MEMORY";

/// The memory for everything that is started in a container that does not say how much it may take, in MiB. The limit can be one that nobody sees from inside: there
/// the machine has 200 GB free, and the system stops whoever takes more than 80 (Dec 30 2026).
const UNSAID: u64 = 60_000;

/// The memory that new programs can have, in MiB: what `LEAN_WEB_MEMORY` says or a container may still take, and no more than the machine has free.
pub fn free_memory() -> u64 {
    let free = || -> Option<u64> {
        let memory = fs::read_to_string("/proc/meminfo").ok()?;
        let line = memory.lines().find_map(|line| line.strip_prefix("MemAvailable:"))?;
        Some(line.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()? / 1024)
    };
    let said = || std::env::var(MEMORY).ok()?.trim().parse().ok();
    let groups = Path::new("/sys/fs/cgroup");
    // The group that has all others has no such file. What a container takes for that one is a group with others around it.
    let is_inside = groups.join("memory.max").exists();
    may_take(free(), left_in_groups(groups), said(), is_inside)
}

fn may_take(free: Option<u64>, in_groups: Option<u64>, said: Option<u64>, is_inside: bool) -> u64 {
    let limit = in_groups.into_iter().chain(said).min().or(is_inside.then_some(UNSAID));
    free.into_iter().chain(limit).min().unwrap_or(UNSAID)
}

/// As many programs that take this much memory, in MiB, as there are processors and memory for.
pub fn jobs(megabytes: u64) -> u64 {
    fitting(processors::share() as u64, megabytes)
}

/// No more programs than this, and no more than there is memory for when each takes so much, in MiB; one in any case.
pub fn fitting(most: u64, megabytes: u64) -> u64 {
    fitting_in(free_memory(), most, megabytes)
}

/// The same with so much memory.
pub fn fitting_in(free: u64, most: u64, megabytes: u64) -> u64 {
    most.min(free / megabytes.max(1)).max(1)
}

/// What the control group of this process and those around it leave, in MiB; nothing when none has a limit.
fn left_in_groups(root: &Path) -> Option<u64> {
    let groups = fs::read_to_string("/proc/self/cgroup").ok()?;
    let own = groups.lines().find_map(|line| line.strip_prefix("0::/"))?;
    let read = |group: &Path, file: &str| fs::read_to_string(root.join(group).join(file)).ok();
    let left = |group: &Path| {
        left_in_group(
            &read(group, "memory.max")?,
            &read(group, "memory.current")?,
            &read(group, "memory.stat")?,
        )
    };
    Path::new(own).ancestors().filter_map(left).min()
}

/// What a control group with this limit leaves, in MiB. Files that nothing uses any more make room.
fn left_in_group(limit: &str, used: &str, statistics: &str) -> Option<u64> {
    let limit: u64 = limit.trim().parse().ok()?;
    let used: u64 = used.trim().parse().ok()?;
    let files = statistics.lines().find_map(|line| line.strip_prefix("inactive_file ")?.parse().ok());
    Some(limit.saturating_sub(used.saturating_sub(files.unwrap_or(0))) >> 20)
}

/// The peak of the resident memory in a `/proc/<pid>/status`, in MiB.
fn peak(status: &str) -> Option<u64> {
    let line = status.lines().find_map(|line| line.strip_prefix("VmHWM:"))?;
    Some(line.trim().strip_suffix(" kB")?.trim().parse::<u64>().ok()? / 1024)
}

/// The module that `lean` or `leanchecker` works on, or the crate that `rustc` does, by the arguments of
/// the process, each with a zero byte after it.
fn subject(arguments: &str) -> Option<String> {
    let arguments: Vec<&str> = arguments.split_terminator('\0').collect();
    let (program, rest) = arguments.split_first()?;
    match program.rsplit('/').next()? {
        "lean" => {
            let file = rest.iter().find_map(|argument| argument.strip_suffix(".lean"))?;
            let inside = file.rsplit_once("/lean/").map_or(file, |(_, inside)| inside);
            Some(inside.strip_prefix("lean/").unwrap_or(inside).replace('/', "."))
        }
        "leanchecker" => rest.iter().find(|argument| !argument.starts_with('-')).map(|m| m.to_string()),
        "rustc" => {
            let at = rest.iter().position(|argument| *argument == "--crate-name")?;
            rest.get(at + 1).map(|name| name.to_string())
        }
        _ => None,
    }
}

/// The processes below one.
fn below(pid: u32) -> Vec<u32> {
    below_in(&who_started_which(), pid)
}

/// The processes that each one has started: not every kernel lists a process's children.
fn who_started_which() -> BTreeMap<u32, Vec<u32>> {
    let mut started: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for entry in fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(pid) = entry.file_name().to_str().and_then(|name| name.parse().ok()) else { continue };
        // `<pid> (<name>) <state> <parent> …`: the name can have spaces and parentheses.
        let stat = fs::read_to_string(entry.path().join("stat")).unwrap_or_default();
        let after = stat.rsplit_once(") ").map_or("", |(_, after)| after);
        if let Some(parent) = after.split(' ').nth(1).and_then(|parent| parent.parse().ok()) {
            started.entry(parent).or_default().push(pid);
        }
    }
    started
}

fn below_in(started: &BTreeMap<u32, Vec<u32>>, pid: u32) -> Vec<u32> {
    let mut found = Vec::new();
    let mut open = vec![pid];
    while let Some(pid) = open.pop() {
        let children = started.get(&pid).into_iter().flatten();
        open.extend(children.clone());
        found.extend(children);
    }
    found
}

/// What a process and all that it has started take.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Took {
    pub largest: Option<Largest>,
    /// All of them now, each without what it reads of files, in MiB.
    pub together: u64,
    /// How long processors have worked for those that are there now, all of them together, and for those that these have seen end, in milliseconds.
    pub worked: u64,
}

/// What each of these takes now, with all processes below it.
pub fn taken_below(pids: &[u32]) -> Vec<Took> {
    let started = who_started_which();
    let of = |pid: &u32| {
        let all: Vec<u32> = below_in(&started, *pid).into_iter().chain([*pid]).collect();
        Took {
            largest: all.iter().filter_map(|pid| largest(*pid)).max_by_key(|own| own.megabytes),
            together: all.iter().filter_map(|pid| own_memory(*pid)).sum(),
            worked: all.iter().filter_map(|pid| own_time_with_ended(*pid)).sum(),
        }
    };
    pids.iter().map(of).collect()
}

/// Do something, and look at the processes that it starts meanwhile, again and again, however far below this one.
fn looking<T, S: Send>(
    work: impl FnOnce() -> T,
    mut found: S,
    look: impl Fn(&mut S, Vec<u32>) + Send,
) -> (T, S) {
    /// Says that the work is over, also when it panics.
    struct Over<'a>(&'a AtomicBool);
    impl Drop for Over<'_> {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Relaxed);
        }
    }
    let over = &AtomicBool::new(false);
    std::thread::scope(|scope| {
        let watcher = scope.spawn(move || {
            while !over.load(Ordering::Relaxed) {
                look(&mut found, below(std::process::id()));
                std::thread::sleep(Duration::from_millis(20));
            }
            found
        });
        let done = {
            let _over = Over(over);
            work()
        };
        (done, watcher.join().expect("the watcher only reads"))
    })
}

/// Do something, and find the largest process it starts, however far below this one.
pub fn watch<T>(work: impl FnOnce() -> T) -> (T, Option<Largest>) {
    // A process that was just started is a copy of this one until its program is loaded.
    let this = largest(std::process::id()).map(|this| this.name);
    looking(work, None, move |most: &mut Option<Largest>, all| {
        for found in all.into_iter().filter_map(largest) {
            let is_larger = most.as_ref().is_none_or(|most| most.megabytes < found.megabytes);
            if is_larger && this.as_ref() != Some(&found.name) {
                *most = Some(found);
            }
        }
    })
}

/// What a module took of a processor and of the memory while one process was at it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Size {
    /// For itself, in MiB.
    pub megabytes: u64,
    /// Of all processors together, in milliseconds. It is nearly the same whatever else the machine does, and the clock is not.
    pub milliseconds: u64,
}

impl Size {
    /// What a running process has taken until now.
    fn now(pid: u32) -> Option<Size> {
        Some(Size { megabytes: own_memory(pid)?, milliseconds: own_time(pid)? })
    }

    pub fn max(self, other: Size) -> Size {
        Size {
            megabytes: self.megabytes.max(other.megabytes),
            milliseconds: self.milliseconds.max(other.milliseconds),
        }
    }
}

/// Do something, and find what each module took which this Lean built meanwhile, each in a process of its own. What takes less than a moment can go by unseen, and takes neither gigabytes nor minutes.
pub fn watch_modules<T>(lean: &Path, work: impl FnOnce() -> T) -> (T, BTreeMap<String, Size>) {
    let lean = lean.to_string_lossy().into_owned();
    looking(work, BTreeMap::new(), move |most: &mut BTreeMap<String, Size>, all| {
        for pid in all {
            let arguments = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
            let module = built_by(&lean, &String::from_utf8_lossy(&arguments));
            if let Some((module, size)) = module.zip(Size::now(pid)) {
                let own = most.entry(module).or_default();
                *own = own.max(size);
            }
        }
    })
}

/// The module that a process builds, by its arguments: it is this Lean and not another one, which can build beside it.
fn built_by(lean: &str, arguments: &str) -> Option<String> {
    subject(arguments).filter(|_| arguments.split('\0').next() == Some(lean))
}

/// How the process of one job ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ended {
    pub job: String,
    /// What it wrote, or how it failed.
    pub result: Result<String, String>,
    /// How long it ran.
    pub time: Duration,
    /// The most memory that it had for itself, without what it reads of files, which all processes share, and how long it was on a processor.
    pub size: Option<Size>,
}

struct Running {
    job: String,
    child: Child,
    log: PathBuf,
    /// What is kept free for it.
    expected: u64,
    size: Option<Size>,
    started: Instant,
}

/// How many jobs go at once: as many as there are processors, as long as there is memory for what they take together.
#[derive(Clone, Copy, Debug)]
pub struct Room {
    pub processors: u64,
    /// In MiB.
    pub memory: u64,
    /// What a job counts with that nobody has seen yet.
    pub unseen: u64,
}

impl Room {
    /// What there is for this program.
    pub fn here(unseen: u64) -> Room {
        Room { processors: processors::share() as u64, memory: free_memory(), unseen }
    }

    /// Whether one more starts beside so many that take this much. One always does.
    fn has(&self, running: usize, taken: u64, more: u64) -> bool {
        running == 0 || (running as u64) < self.processors && taken + more <= self.memory
    }
}

/// What each job took the last time, beside what they wrote.
const RUNS: &str = "runs.json";

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Run {
    milliseconds: u64,
    megabytes: Option<u64>,
}

/// The jobs in the order in which they are done soonest: the one that took longest the last time comes first, or it would go on alone at the end. One
/// that nobody knows comes before those. What is remembered is only for this and for the memory that is kept free, so whatever it says, every job runs.
fn longest_first(jobs: Vec<String>, runs: &BTreeMap<String, Run>) -> VecDeque<String> {
    let mut jobs = jobs;
    jobs.sort_by_key(|job| std::cmp::Reverse(runs.get(job).map_or(u64::MAX, |run| run.milliseconds)));
    jobs.into()
}

/// Where jobs come from while others run.
pub trait Source {
    /// Those that can start by now; nothing when no more will come. It is asked again and again, and told whether all that it gave are over. A job that it gives a second time runs a second time, after the
    /// first one is over.
    fn more(&mut self, are_over: bool) -> Result<Option<Vec<String>>>;

    /// What there is for them now.
    fn room(&self) -> Room;

    /// The process of one that starts now.
    fn command(&self, job: &str) -> Command;
}

/// How often a source is asked for more.
const ASK: Duration = Duration::from_millis(100);

/// The jobs that run. What is left of them when this is dropped is stopped: nobody would wait for them any more.
#[derive(Default)]
struct Going(Vec<Running>);

impl Drop for Going {
    fn drop(&mut self) {
        for one in &mut self.0 {
            let _ = one.child.kill();
            let _ = one.child.wait();
        }
    }
}

/// Run a process for each job, as many at once as there is room for. Each runs once: one that is killed has failed. What a
/// process writes goes to a file in `logs`.
pub fn each(
    jobs: Vec<String>,
    room: Room,
    logs: &Path,
    command: impl Fn(&str) -> Command,
) -> Result<Vec<Ended>> {
    struct All<F>(Option<Vec<String>>, Room, F);
    impl<F: Fn(&str) -> Command> Source for All<F> {
        fn more(&mut self, _: bool) -> Result<Option<Vec<String>>> {
            Ok(self.0.take())
        }

        fn room(&self) -> Room {
            self.1
        }

        fn command(&self, job: &str) -> Command {
            self.2(job)
        }
    }
    as_they_come(&mut All(Some(jobs), room, command), logs)
}

/// Run a process by itself, and say what it took; an error when it fails.
pub fn one(job: &str, command: Command, logs: &Path) -> Result<Size> {
    let command = std::cell::RefCell::new(Some(command));
    let take = |_: &str| command.borrow_mut().take().unwrap_or_else(|| Command::new("false"));
    let done = each(vec![job.to_string()], Room { processors: 1, memory: u64::MAX, unseen: 0 }, logs, take)?;
    let done = done.into_iter().next().context("a job ends")?;
    match done.result {
        Ok(_) => done.size.with_context(|| format!("nobody has seen what {job} took")),
        Err(why) => bail!("{job}: {why}"),
    }
}

/// The same for jobs that come while others run, in the order in which they end. With an error of their source all that run are stopped.
pub fn as_they_come(source: &mut dyn Source, logs: &Path) -> Result<Vec<Ended>> {
    fs::create_dir_all(logs).with_context(|| format!("creating {}", logs.display()))?;
    let runs = logs.join(RUNS);
    let known = fs::read_to_string(&runs).ok();
    let mut known: BTreeMap<String, Run> =
        known.and_then(|text| serde_json::from_str(&text).ok()).unwrap_or_default();
    let mut waiting: VecDeque<String> = VecDeque::new();
    let mut going = Going::default();
    let mut done = Vec::new();
    let (mut will_come, mut asked) = (true, None::<Instant>);
    loop {
        let are_over = waiting.is_empty() && going.0.is_empty();
        if will_come && (are_over || asked.is_none_or(|at| at.elapsed() >= ASK)) {
            asked = Some(Instant::now());
            match source.more(are_over)? {
                Some(more) if more.is_empty() => {}
                Some(more) => waiting = longest_first(waiting.into_iter().chain(more).collect(), &known),
                None => will_come = false,
            }
        }
        let room = source.room();
        let expected = |known: &BTreeMap<String, Run>, job: &str| {
            known.get(job).and_then(|run| run.megabytes).unwrap_or(room.unseen)
        };
        let running = &mut going.0;
        // The first that has room, so that small ones go beside a large one that waits; a large one is before them again when there is more.
        let taken = |running: &[Running]| -> u64 {
            running.iter().map(|one| one.expected.max(one.size.map_or(0, |size| size.megabytes))).sum()
        };
        while let Some(next) = {
            let taken = taken(running);
            waiting.iter().position(|job| {
                // Two of one name would write to one file.
                running.iter().all(|one| one.job != *job)
                    && room.has(running.len(), taken, expected(&known, job))
            })
        } {
            let job = waiting.remove(next).context("it was there")?;
            let log = logs.join(format!("{job}.txt"));
            let output = fs::File::create(&log).with_context(|| format!("creating {}", log.display()))?;
            let mut command = source.command(&job);
            command.stdin(Stdio::null()).stdout(output.try_clone()?).stderr(output);
            let started = Instant::now();
            let child = command.spawn().with_context(|| format!("starting a process for {job}"))?;
            let expected = expected(&known, &job);
            running.push(Running { job, child, log, expected, size: None, started });
        }
        if running.is_empty() && waiting.is_empty() && !will_come {
            // Nobody needs it, so it is no failure when it cannot be written.
            let _ = serde_json::to_string(&known).map(|text| fs::write(&runs, text));
            return Ok(done);
        }
        std::thread::sleep(Duration::from_millis(5));
        for mut one in std::mem::take(running) {
            let Some(status) = one.child.try_wait()? else {
                let now = Size::now(one.child.id());
                one.size = now.map(|now| now.max(one.size.unwrap_or_default())).or(one.size);
                running.push(one);
                continue;
            };
            let text = fs::read(&one.log).with_context(|| format!("reading {}", one.log.display()))?;
            let text = String::from_utf8_lossy(&text).into_owned();
            let result = match status.success() {
                true => Ok(text),
                false => Err(format!("{}\n{}", ended(status), text.trim()).trim().to_string()),
            };
            let time = one.started.elapsed();
            let milliseconds = time.as_millis().try_into().unwrap_or(u64::MAX);
            let megabytes = one.size.map(|size| size.megabytes);
            known.insert(one.job.clone(), Run { milliseconds, megabytes });
            done.push(Ended { job: one.job, result, time, size: one.size });
        }
    }
}

/// The memory that a process has now for itself, in MiB. Where one process has 21 GB, as slean's Lake, each that it starts would be counted with as much until its program begins.
fn own_memory(pid: u32) -> Option<u64> {
    if processors::shares_its_memory(pid) {
        return Some(0);
    }
    own_memory_in(&fs::read_to_string(format!("/proc/{pid}/status")).ok()?)
}

/// How long processors have worked for a process that is there, all of its threads together.
pub fn worked(pid: u32) -> Option<Duration> {
    own_time(pid).map(Duration::from_millis)
}

/// How long a process has been running on a processor, all of its threads together, in milliseconds.
fn own_time(pid: u32) -> Option<u64> {
    own_time_in(&fs::read_to_string(format!("/proc/{pid}/stat")).ok()?)
}

/// The same with those that it has started and seen end, and those that they have.
fn own_time_with_ended(pid: u32) -> Option<u64> {
    let stat = fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    Some(time_in(&stat, 11)? + time_in(&stat, 13)?)
}

/// The same for all processes that this one has started and seen end, with those that they have: what this is more behind the end of one is what that one took.
pub fn time_of_ended() -> Option<Duration> {
    let stat = fs::read_to_string("/proc/self/stat").ok()?;
    time_in(&stat, 13).map(Duration::from_millis)
}

fn own_time_in(stat: &str) -> Option<u64> {
    time_in(stat, 11)
}

/// The system counts in hundredths of a second, for programs and for itself. The name of the program is in brackets in front, and can have spaces and brackets in it.
fn time_in(stat: &str, first: usize) -> Option<u64> {
    let mut fields = stat.rsplit_once(')')?.1.split_whitespace().skip(first);
    let mut next = || fields.next()?.parse::<u64>().ok();
    Some((next()? + next()?) * 10)
}

fn own_memory_in(status: &str) -> Option<u64> {
    let of = |name: &str| -> Option<u64> {
        let line = status.lines().find_map(|line| line.strip_prefix(name))?;
        line.trim().strip_suffix(" kB")?.trim().parse().ok()
    };
    Some((of("RssAnon:")? + of("RssShmem:").unwrap_or(0)) / 1024)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR6, spec 004 FR10: in a container, the memory is what its limit leaves, and not what the whole machine has.
    #[test]
    fn a_container_has_its_own_memory() {
        let mib = |n: u64| format!("{}\n", n << 20);
        let files = format!("anon 5\ninactive_file {}\nactive_file 9\n", 1 << 30);
        assert_eq!(left_in_group(&mib(4096), &mib(3072), ""), Some(1024));
        assert_eq!(left_in_group(&mib(4096), &mib(3072), &files), Some(2048));
        assert_eq!(left_in_group(&mib(4096), &mib(5000), ""), Some(0));
        assert_eq!(left_in_group("max\n", &mib(5000), ""), None);
        // A container that says nothing does not take all that the machine has: there can be a limit that nobody sees.
        assert_eq!(may_take(Some(200_000), None, None, true), UNSAID);
        assert_eq!(may_take(Some(9_000), None, None, true), 9_000);
        assert_eq!(may_take(Some(200_000), None, None, false), 200_000);
        assert_eq!(may_take(None, None, None, false), UNSAID);
        assert_eq!(may_take(Some(200_000), None, Some(150_000), true), 150_000);
        assert_eq!(may_take(Some(200_000), Some(80_000), Some(150_000), true), 80_000);
        assert_eq!(may_take(Some(100_000), Some(120_000), Some(150_000), true), 100_000);
        assert_eq!(fitting_in(100 << 10, 160, 2048), 50);
        assert_eq!([6 << 10, 0].map(|free| fitting_in(free, 4, 1024)), [4, 1]);
    }

    /// spec 004 FR10, spec 003 FR6, spec 005 FR3: jobs that run together have no more memory than there is, by what each took the last time; small ones go beside a large one, and one
    /// that is larger than all there is runs alone.
    #[test]
    fn jobs_share_the_memory() {
        let logs = std::env::temp_dir().join(format!("lean-web-room-{}", std::process::id()));
        fs::create_dir_all(&logs).unwrap();
        // The large one ends only when the small one has run beside it, and none may be there with the other large one.
        let script = "case $1 in \
            large) mkdir one || exit 4; n=0; while [ ! -e small ]; do sleep 0.01; n=$((n+1)); [ $n -lt 9000 ] || exit 5; done; rmdir one;; \
            other) mkdir one || exit 6; sleep 0.05; rmdir one;; \
            all) mkdir one || exit 7; [ ! -e running ] || exit 8; sleep 0.05; rmdir one;; \
            small) mkdir running; touch small; sleep 0.05; rmdir running;; esac";
        let command = |job: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script, "sh", job]).current_dir(&logs);
            command
        };
        let run = |milliseconds, megabytes| Run { milliseconds, megabytes: Some(megabytes) };
        let runs =
            [("large", run(9, 700)), ("other", run(8, 600)), ("all", run(7, 5000)), ("small", run(6, 200))];
        let runs: BTreeMap<&str, Run> = runs.into();
        fs::write(logs.join(RUNS), serde_json::to_string(&runs).unwrap()).unwrap();
        let jobs = runs.keys().map(ToString::to_string).collect();
        let done = each(jobs, Room { processors: 9, memory: 1000, unseen: 1 }, &logs, command).unwrap();
        fs::remove_dir_all(&logs).unwrap();
        let wrong: Vec<&Ended> = done.iter().filter(|own| own.result.is_err()).collect();
        assert!(done.len() == 4 && wrong.is_empty(), "{wrong:?}");
        assert_eq!(own_memory_in("RssAnon:\t  2048 kB\nRssFile:\t 900 kB\nRssShmem:\t 1024 kB\n"), Some(3));
        assert_eq!(own_memory_in("Name:\tkthreadd\n"), None);
        let stat = "17 (a) (b) c) R 1 17 1 0 -1 4194560 900 0 0 0 250 31 7 9 20 0 1 0 99 1000 20\n";
        assert_eq!(own_time_in(stat), Some(2_810));
        assert_eq!(own_time_in("17 (a"), None);
        let here = own_time(std::process::id()).unwrap();
        let mut sum = 0u64;
        while own_time(std::process::id()).unwrap() < here + 20 {
            sum = std::hint::black_box(sum.wrapping_add(1));
        }
    }

    /// spec 002 FR10: the jobs that took longest the last time come first, and before them those that nobody knows; every job runs once, whatever is
    /// remembered.
    #[test]
    fn the_longest_jobs_go_first() {
        let names = |names: &[&str]| names.iter().map(ToString::to_string).collect::<Vec<_>>();
        let runs = [("a", 5), ("b", 90), ("gone", 70), ("c", 30)];
        let run = |milliseconds| Run { milliseconds, megabytes: None };
        let runs: BTreeMap<String, Run> = runs.map(|(name, time)| (name.to_string(), run(time))).into();
        assert_eq!(longest_first(names(&["a", "b", "new", "c"]), &runs), names(&["new", "b", "c", "a"]));
        let one_by_one = Room { processors: 1, memory: 1, unseen: 1 };
        let logs = std::env::temp_dir().join(format!("lean-web-times-{}", std::process::id()));
        let run = || {
            let command = |job: &str| {
                let mut command = Command::new("sh");
                command.args(["-c", if job == "slow" { "sleep 0.2" } else { "true" }]);
                command
            };
            let done = each(names(&["quick", "slow", "other"]), one_by_one, &logs, command).unwrap();
            done.into_iter().map(|own| own.job).collect::<Vec<_>>()
        };
        assert_eq!(run(), ["quick", "slow", "other"]);
        assert_eq!(run()[0], "slow");
        // What cannot be read says nothing.
        fs::write(logs.join(RUNS), "{\"slow\":").unwrap();
        assert_eq!(run(), ["quick", "slow", "other"]);
        fs::remove_dir_all(&logs).unwrap();
    }

    /// spec 004 FR9, FR10: jobs start as they come, and one that comes a second time runs a second time, after the first; more room holds for what comes then. An error of what gives them stops all that run.
    #[test]
    fn jobs_run_as_they_come() {
        let logs = std::env::temp_dir().join(format!("lean-web-coming-{}", std::process::id()));
        /// Gives these, a list each time that it is asked, and then an error or nothing more.
        struct Lists<'a>(Vec<Vec<&'static str>>, bool, &'a Path, &'static str);
        impl Source for Lists<'_> {
            fn more(&mut self, _: bool) -> Result<Option<Vec<String>>> {
                match self.0.is_empty() {
                    true if self.1 => anyhow::bail!("no more"),
                    true => Ok(None),
                    false => Ok(Some(self.0.remove(0).into_iter().map(str::to_string).collect())),
                }
            }

            fn room(&self) -> Room {
                Room { processors: 9, memory: 100, unseen: 1 }
            }

            fn command(&self, job: &str) -> Command {
                let mut command = Command::new("sh");
                command.args(["-c", self.3, "sh", job]).current_dir(self.2);
                command
            }
        }
        // The first of a name takes longer than the second, and each notes when it starts and ends.
        let script = "echo +$1 >> order; mkdir $1 2>/dev/null && sleep 0.4; echo -$1 >> order; echo done";
        let lists = vec![vec!["a"], vec!["b"], vec!["a", "c"]];
        let done = as_they_come(&mut Lists(lists, false, &logs, script), &logs).unwrap();
        let order = fs::read_to_string(logs.join("order")).unwrap();
        fs::remove_dir_all(&logs).unwrap();
        assert!(done.len() == 4 && done.iter().all(|end| end.result.as_deref() == Ok("done\n")), "{done:?}");
        let of_a: Vec<&str> = order.lines().filter(|line| line.ends_with('a')).collect();
        assert_eq!(of_a, ["+a", "-a", "+a", "-a"], "{order}");
        let at = |line: &str| order.lines().position(|own| own == line).unwrap();
        assert!(at("+b") < at("-a") && at("+c") < at("-a"), "{order}");

        // Nothing but the process itself is stopped, so it starts no other one: a `mkdir` of it went on, and made its directory in `logs` while that was being removed.
        let started = Instant::now();
        let mut long = Lists(vec![vec!["a", "b"]], true, &logs, "exec sleep 61");
        let failed = as_they_come(&mut long, &logs).unwrap_err();
        fs::remove_dir_all(&logs).unwrap();
        assert!(failed.to_string() == "no more" && started.elapsed() < Duration::from_secs(30), "{failed}");
        // Other tests of this program have others that sleep.
        let sleeps = |pid: &u32| {
            let line = fs::read_to_string(format!("/proc/{pid}/cmdline")).unwrap_or_default();
            line.split('\0').take(2).eq(["sleep", "61"])
        };
        assert!(!below(std::process::id()).iter().any(sleeps));
    }

    /// spec 005 FR3, spec 002 FR13: each job has an end of its own: what it wrote, how it failed, or that
    /// it was killed; no job runs twice, and no more at once than asked.
    #[test]
    fn each_job_has_its_own_end() {
        let logs = std::env::temp_dir().join(format!("lean-web-processes-{}", std::process::id()));
        // A directory per running job: with two at once there is never a third.
        let script = "echo $1 >> runs; mkdir one 2>/dev/null && mine=one || { mkdir two && mine=two; }; \
            sleep 0.05; rmdir $mine; \
            case $1 in bad) echo no; exit 3;; dead) echo half; kill -9 $$;; esac; echo yes";
        let command = |job: &str| {
            let mut command = Command::new("sh");
            command.args(["-c", script, "sh", job]).current_dir(&logs);
            command
        };
        let jobs = ["bad", "dead", "good", "last"].map(str::to_string).to_vec();
        let two = Room { processors: 2, memory: 1000, unseen: 1 };
        let mut done = each(jobs, two, &logs, command).unwrap();
        let runs = fs::read_to_string(logs.join("runs")).unwrap();
        fs::remove_dir_all(&logs).unwrap();
        done.sort_by(|a, b| a.job.cmp(&b.job));
        let ends: Vec<Result<&str, &str>> =
            done.iter().map(|end| end.result.as_deref().map_err(String::as_str)).collect();
        let killed = "killed by signal 9 (out of memory?)\nhalf";
        assert_eq!(ends, [Err("exit status: 3\nno"), Err(killed), Ok("yes\n"), Ok("yes\n")]);
        assert_eq!(runs.lines().count(), 4, "{runs}");
    }

    /// spec 002 FR10: the processes below one are found, however far below.
    #[test]
    fn processes_below_are_found() {
        if !Path::new("/proc/self/stat").exists() {
            return;
        }
        let mut child = Command::new("sh").args(["-c", "sh -c 'sleep 30; :' ; :"]).spawn().unwrap();
        let mut names = Vec::new();
        // A minute is enough also when everything else is busy.
        for _ in 0..3000 {
            let found = below(child.id());
            names = found.iter().filter_map(|pid| largest(*pid)).map(|l| l.name).collect();
            if names.iter().any(|name| name == "sleep") {
                for pid in found {
                    let _ = Command::new("kill").arg(pid.to_string()).status();
                }
                break;
            }
            std::thread::sleep(Duration::from_millis(20));
        }
        let _ = child.kill();
        child.wait().unwrap();
        assert_eq!(names, ["sh", "sleep"]);
        assert_eq!(watch(|| 1).0, 1);
    }

    /// spec 002 FR10: the line about a process says how much it took, and which module or crate it was on.
    #[test]
    fn the_module_of_a_process_is_named() {
        for (arguments, expected) in [
            ("/t/bin/lean\0/w/lean/Ecma/Machine/Step.lean\0-o\0/w/x.olean\0", Some("Ecma.Machine.Step")),
            ("lean\0lean/Ecma/Laws.lean\0", Some("Ecma.Laws")),
            ("/t/bin/leanchecker\0--verbose\0Ecma.Laws\0", Some("Ecma.Laws")),
            ("rustc\0--crate-name\0xtask\0src/main.rs\0", Some("xtask")),
            ("lake\0build\0", None),
            ("", None),
        ] {
            assert_eq!(subject(arguments).as_deref(), expected, "{arguments:?}");
        }
        assert_eq!(peak("Name:\tlean\nVmHWM:\t  2097152 kB\nVmRSS:\t 1024 kB\n"), Some(2048));
        assert_eq!(peak("Name:\tkthreadd\n"), None);
        // Two Leans can build at once.
        let of = |arguments: &str| built_by("/x/bin/lean", &arguments.replace(' ', "\0"));
        assert_eq!(of("/x/bin/lean ././lean/Ecma/A.lean -o a.olean").as_deref(), Some("Ecma.A"));
        assert_eq!(of("/y/bin/lean ././lean/Ecma/A.lean -o a.olean"), None);
        assert_eq!(of("/x/bin/leanchecker Ecma.A"), None);
    }

    /// spec 002 FR13: a kill is called one, also when it is told by the program that started the killed one.
    #[test]
    fn a_kill_is_called_one() {
        let end = |script: &str| ended(Command::new("sh").args(["-c", script]).status().unwrap());
        assert_eq!(end("kill -9 $$"), "killed by signal 9 (out of memory?)");
        assert_eq!(end("sh -c 'kill -9 $$'; exit $?"), "killed by signal 9 (out of memory?)");
        assert_eq!(end("kill -15 $$"), "killed by signal 15");
        assert_eq!(end("exit 2"), "exit status: 2");
    }
}
